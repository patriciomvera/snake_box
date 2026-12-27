import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 1646665) (lf 131407143526599)) (node (node (lf 110512261111943) (lf 125355600674856) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 16040845519) (lf 69826572574799)) (node (node (lf 99516071190675) (lf 138555109113976) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 47834326425623) (lf 141303956185273)) (node (lf 119859250946194) (lf 8389107757) (lf 17114603743) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487942) (lf 936859236700815496) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 62127843385361) (lf 140203773255855)) (node (lf 10256632912558071889926) (lf 101717107957927) (lf 6376087635) (lf 17114816731)) (node (lf 10403111055) (lf 12819292335) (lf 53332622934048) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 26940249612297) (lf 117661166649416) (lf 26940249612297) (lf 26940249612297)) (lf 97318390276241) (lf 132505178579089) (lf 132507192107217)) (node (lf 14429642887) (lf 101716973658265) (lf 8389369947) (lf 141304224653501)) (node (lf 123705863905425) (lf 125907571875973) (lf 1859683) (lf 3195173))) (node (node (node (lf 13745036271621) (lf 100065759117336) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 5436465223) (lf 132507057823917)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 1794259) (lf 9445818463007429755056)) (node (lf 88520954929289) (lf 12819341499) (lf 53332690001999) (lf 141304358985967)) (node (lf 125905692598437) (lf 12027736550504854511622) (lf 1062977070778040516) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (lf 10847144907794660253702) (lf 44535120437257) (lf 1071984270166999206)) (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 1712209) (lf 13503521126143398363182)) (node (lf 10268876933) (lf 846777897163571348) (lf 47834259308566) (lf 16712007864)) (node (lf 2214764557) (lf 103916332548268) (lf 140202699579599) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 1044949476249731208) (lf 132506789388457)) (node (node (lf 112161729937549) (lf 136351656640566) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 101553901350691461298487312) (lf 1144045712428351662)) (node (lf 100615582834835) (lf 105015642742935) (lf 14967087323) (lf 2072701)) (node (lf 999903581619568790) (lf 1144019321196298414) (lf 141302345490653) (lf 3178761))) (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 14027432133) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 131954818023496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 132506252353681) (lf 141303419347177)) (node (lf 1253401) (lf 833265998702641304) (lf 8389369933) (lf 1153060609606910140)) (node (lf 55528357437477) (lf 1026932878649892996) (lf 15436906723) (lf 3162407))) (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (lf 7315365933) (lf 7449731143) (lf 139104127590605)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 14698569875) (lf 811091)) (node (lf 101715094446217) (lf 12819325083) (lf 69825364418639) (lf 140204578824415)) (node (lf 99517413499013) (lf 127008023060679) (lf 1062977070777794724) (lf 3326257)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 43985364631560) (lf 132506789404901)) (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 53331750412305) (lf 132507192058063)) (node (lf 1237015) (lf 1499191) (lf 122060220809414) (lf 8389615707)) (node (lf 6241394701) (lf 1564735) (lf 9371954918371161194702) (lf 1157564758855909600))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (lf 22542538801160) (lf 1794253) (lf 136905372803273)) (node (node (lf 113809185431687) (lf 1753174) (lf 113809185431687) (lf 113809185431687)) (lf 26941055115281) (lf 132506252353743) (lf 62129856716849)) (node (lf 14429659287) (lf 855785096552431766) (lf 16846151899) (lf 68727664771132)) (node (lf 1318945) (lf 55530236715013) (lf 123709890896033) (lf 3162391))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 14832738501) (lf 62129722466349)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961228892078224) (lf 8855446076609906933904) (lf 132507057660081)) (node (lf 18143619751945) (lf 1116994424494424216) (lf 15101305037) (lf 2089087)) (node (lf 29140078338053) (lf 43435608825863) (lf 59380406698052) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 4058707078566841466894) (lf 1135039063399366860)) (node (node (lf 1677893651) (lf 139653278580836) (lf 1677893651) (lf 1677893651)) (lf 33538661720085) (lf 14765670596) (lf 2056419)) (node (lf 828746454143238280) (lf 9224227824150620029082) (lf 123710025195735) (lf 1153061709118423230)) (node (lf 810742502202318980) (lf 118211393151111) (lf 61029808136231) (lf 3326271)))) (node (node (node (node (lf 2483200005) (lf 3162451) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 110514274869385) (lf 136905372803303)) (node (node (lf 1155085) (lf 136351522422836) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 53331750395921) (lf 132507191861423)) (node (lf 47830433718279) (lf 34088551858214) (lf 999917328870719638) (lf 8255135803)) (node (lf 414364152811913228) (lf 1432213954964701230) (lf 53332689952801) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 11745222791) (lf 1966192) (lf 11745222791) (lf 11745222791)) (lf 11216124826914795126800) (lf 132505178579145) (lf 62129789599792)) (node (lf 12282159251) (lf 136901614297269) (lf 9224371956933029675162) (lf 141304224768189)) (node (lf 53328528744465) (lf 125907840344261) (lf 1153045214564941984) (lf 3293463))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 14832738445) (lf 13429788193594314162220)) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 5839151123) (lf 9445818464107210014896)) (node (lf 13745371906056) (lf 4228341811) (lf 1135030266232520908) (lf 69827176546398)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 130307766132933) (lf 3244331))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 14027448463) (lf 1957999)) (node (node (lf 3556974613) (lf 139653412798566) (lf 3556974613) (lf 3556974613)) (lf 32988905898004) (lf 14765555860) (lf 1859763)) (node (lf 1270064576834265106) (lf 8389107771) (lf 140202833862871) (lf 141304359002353)) (node (lf 30239724216359) (lf 963883583378350214) (lf 60480052314150) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 44535120453701) (lf 127008828350631)) (node (node (lf 84122371432581) (lf 126455112319016) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 14966972559) (lf 69826572574767)) (node (node (lf 10268876947) (lf 139654620758136) (lf 10268876947) (lf 10268876947)) (lf 101716973625493) (lf 52232641372183) (lf 17181909224)) (node (lf 2214813717) (lf 11658900734477227950124) (lf 140202699612375) (lf 141304224751857))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 112709673787525) (lf 125356540198966) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 62128917192721) (lf 1144046262788341966)) (node (lf 10256777027746147745798) (lf 105015777091751) (lf 8255168603) (lf 17114816699)) (node (lf 12819030159) (lf 140200551833775) (lf 436900847076114464) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 5167947789) (lf 9150666052578913616040)) (node (node (lf 44533509529617) (lf 123158724870216) (lf 44533509529617) (lf 44533509529617)) (lf 132503030833321) (lf 132506252353737) (lf 132507192074417)) (node (lf 14429905047) (lf 136901614280873) (lf 68725987057741) (lf 141304224522429)) (node (lf 123156108083344) (lf 15369609413) (lf 6913040483) (lf 3227941))) (node (node (node (lf 22541129293829) (lf 1245208) (lf 22541129293829) (lf 22541129293829)) (lf 7315267629) (lf 6376005711) (lf 139104396091597)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 1728659) (lf 1007715)) (node (lf 101715631349911) (lf 12685107355) (lf 69825498701911) (lf 141304358985919)) (node (lf 99517145063557) (lf 118211393167559) (lf 1062977070778040484) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 10847144912193109417990) (lf 43985364631620) (lf 1044962122311188646)) (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 53331750412361) (lf 13503584177088541343790)) (node (lf 12147957909) (lf 828761849185206420) (lf 51682885550102) (lf 140754200363192)) (node (lf 4093911061) (lf 138551150198964) (lf 14967038159) (lf 1157564759124410608))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 745551) (lf 136904835899593)) (node (node (lf 112161729912964) (lf 138550679928886) (lf 112161729912964) (lf 112161729912964)) (lf 26941189333009) (lf 123709085573321) (lf 1974385)) (node (lf 118207768879251) (lf 855785096552530086) (lf 16846135515) (lf 68726792364093)) (node (lf 999903581619568782) (lf 1613893) (lf 123710025212065) (lf 3211529))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 14832771277) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 136352864600136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961229026328744) (lf 8855446076609906966728) (lf 132507057856721)) (node (lf 18143619768341) (lf 1116994424628740264) (lf 15101305051) (lf 1153060609606779068)) (node (lf 29139809902597) (lf 1630279) (lf 1876069) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 3984766962290204639244) (lf 5302181903) (lf 139104127590573)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (lf 837769598330101906) (lf 14832787653) (lf 811059)) (node (lf 6789122479188201341064) (lf 16845889723) (lf 12913153249393756520526) (lf 140204578824383)) (node (lf 125906229502117) (lf 118210990497927) (lf 1892455) (lf 3309885)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 100616656707719) (lf 43985364615176) (lf 136904835916005)) (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 53331750395977) (lf 132507192058031)) (node (lf 30238247673875) (lf 34638307680295) (lf 122060220809366) (lf 8389615675)) (node (lf 6241624097) (lf 69823216705591) (lf 1843297) (lf 1157563659344281824))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 26391030841352) (lf 1794255) (lf 136905372803241)) (node (node (lf 11745239183) (lf 1835104) (lf 11745239183) (lf 11745239183)) (lf 62125695672361) (lf 123709085573265) (lf 62129722499121)) (node (lf 100615582834823) (lf 855784546461073558) (lf 14967070875) (lf 68726725247036)) (node (lf 2214797329) (lf 1459208065542299652) (lf 141302345474209) (lf 3211543))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 163831125229612) (lf 15906480325) (lf 68726792429645)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 8855446076609772716176) (lf 141303419314385)) (node (lf 144128933447761928) (lf 1531963) (lf 16980386013) (lf 69827243663455)) (node (lf 55528894341157) (lf 56630687899719) (lf 59380406698020) (lf 3326247))) (node (node (node (lf 79790579942186610048679940) (lf 138548666662936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 14027448519) (lf 1080994217999302828)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 32988906012708) (lf 14765670548) (lf 2056403)) (node (lf 828750302635278472) (lf 1548349) (lf 140202833862875) (lf 1153061708313116862)) (node (lf 1026915284316102788) (lf 127007486173319) (lf 60480052543558) (lf 3350935)))) (node (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 1140957189) (lf 1490998) (lf 1140957189) (lf 1140957189)) (lf 16040468655) (lf 62127843418129) (lf 140203773452495)) (node (lf 47832447000599) (lf 34088551858198) (lf 1794139) (lf 17114833147)) (node (lf 10805764239) (lf 12819325111) (lf 53332555735073) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 13892706439) (lf 2031736) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 114912724066449) (lf 62129655382064)) (node (lf 14429642899) (lf 101717107875993) (lf 1810525) (lf 139105067180253)) (node (lf 10805780625) (lf 112713432342661) (lf 9445746397716005126304) (lf 3326231))) (node (node (node (lf 22541666164743) (lf 139647641436176) (lf 22541666164743) (lf 22541666164743)) (lf 12483674284) (lf 15906480269) (lf 13429788191944442740780)) (node (node (lf 3025491222364862709779) (lf 139652339056726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 6107586579) (lf 8892402629997261095088)) (node (lf 17593863946248) (lf 4228341787) (lf 1826911) (lf 69827176546366)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 130307766132901) (lf 3260715))) (node (node (node (lf 110510650499207) (lf 1376296) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 14966972615) (lf 69826572574823)) (node (node (lf 29138736029701) (lf 136355548954736) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447603) (lf 1761367) (lf 1728691)) (node (lf 12550627475) (lf 4094074925) (lf 15101321431) (lf 141304359002337)) (node (lf 56628003282983) (lf 1035941177416278150) (lf 131407277777095) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 92918464454789) (lf 131952670539816) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 16040714383) (lf 69826438291535)) (node (node (lf 12147925139) (lf 139654889193596) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 51682885648454) (lf 140754200363192)) (node (lf 4093911067) (lf 139100906021045) (lf 14967070935) (lf 141304224751841))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1044945627757707400) (lf 136905372803301)) (node (node (lf 112711552868493) (lf 126456051843126) (lf 112711552868493) (lf 112711552868493)) (lf 16040452239) (lf 101553310987325458780586000) (lf 1080995317645164718)) (node (lf 10256777044238822162438) (lf 105015777091735) (lf 6376087579) (lf 16846119099)) (node (lf 855771900466610318) (lf 17114325175) (lf 53332622835744) (lf 3326211))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 7315628109) (lf 1941613)) (node (node (lf 114910844690577) (lf 125357748158536) (lf 114910844690577) (lf 114910844690577)) (lf 132503030833297) (lf 123709085524113) (lf 141303419363537)) (node (lf 118209782145159) (lf 136901614280857) (lf 6510321741) (lf 139104127525053)) (node (lf 1351717) (lf 13758931077) (lf 194620404039779) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 7449747535) (lf 139104396091565)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 14698602707) (lf 1007699)) (node (lf 101715094462601) (lf 16845873339) (lf 69825498701903) (lf 141304358887647)) (node (lf 125906229469349) (lf 127007486189767) (lf 1044961022799544484) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 360328107062231048) (lf 1071984270166769830)) (node (node (lf 110512261111941) (lf 100067638165556) (lf 110512261111941) (lf 110512261111941)) (lf 3154436111) (lf 62127843434569) (lf 13503584176538181550126)) (node (lf 12147925125) (lf 846776247694688404) (lf 122609976631495) (lf 2056315)) (node (lf 6241394709) (lf 138551150198956) (lf 17114587351) (lf 1157564759124410592))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 181425459019852) (lf 136904835899561)) (node (node (lf 9731956871) (lf 139650191573046) (lf 9731956871) (lf 9731956871)) (lf 62125695688745) (lf 132505178595529) (lf 62129856946257)) (node (lf 10268893319) (lf 855785096552530070) (lf 14832853147) (lf 68727664902236)) (node (lf 999903581619536014) (lf 55530505183301) (lf 141302345490593) (lf 3326221))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 385069) (lf 15906513101) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 138551887888456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080961229026328720) (lf 8855378520966094717072) (lf 141303419347153)) (node (lf 13745439023113) (lf 1116994424628740248) (lf 139103322218715) (lf 1139548160517701820)) (node (lf 55528894308389) (lf 47834058006599) (lf 55531981545509) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 7449862223) (lf 130307497500845)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 14161584277) (lf 679987)) (node (lf 720660063086346376) (lf 12550824091) (lf 12913288357932669026382) (lf 1153061709118554334)) (node (lf 125905692565637) (lf 127007083520135) (lf 61029808365607) (lf 3211583)))) (node (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 110512261243017) (lf 126455917625396) (lf 110512261243017) (lf 110512261243017)) (lf 4058562945784431820814) (lf 62127843418185) (lf 140203907735759)) (node (lf 47830433718291) (lf 30239992635415) (lf 118211594469526) (lf 8523833435)) (node (lf 6241624085) (lf 69823216672815) (lf 53332690051153) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030824968) (lf 14631420108) (lf 132506789159081)) (node (node (lf 13892722831) (lf 1867876) (lf 13892722831) (lf 13892722831)) (lf 62125695639569) (lf 132505178595473) (lf 62129789829200)) (node (lf 118207768879239) (lf 101717107974313) (lf 14698569883) (lf 141304224768237)) (node (lf 6509830169) (lf 1459221259950268420) (lf 1153045214564942032) (lf 3227927))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 13758931085) (lf 68726792429613)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 1728595) (lf 141303419314353)) (node (lf 144128933447761928) (lf 4228358203) (lf 139103322218701) (lf 69827243532351)) (node (lf 55528894275589) (lf 47833655336967) (lf 55531914428452) (lf 3162411))) (node (node (node (lf 79791760605864921497911300) (lf 139648178307096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 3556941843) (lf 136354877866086) (lf 3556941843) (lf 3556941843)) (lf 32988906012692) (lf 14094467220) (lf 2056371)) (node (lf 828750302635262088) (lf 4094124085) (lf 15101321435) (lf 1148555359906676926)) (node (lf 1026919682362613892) (lf 127008023044231) (lf 60480052543526) (lf 3178821)))) (node (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 128106595131529) (lf 132506789404841)) (node (node (lf 3020038157) (lf 109963377180726) (lf 3020038157) (lf 3020038157)) (lf 12819226791) (lf 62128917192777) (lf 140203773452463)) (node (lf 47832446984211) (lf 30239925518358) (lf 6376104027) (lf 16980599003)) (node (lf 12819112087) (lf 140200551866551) (lf 53332622934096) (lf 3252619))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 128105521225897) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 13892968591) (lf 2064508) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 132506252353741) (lf 132507192107241)) (node (lf 118209782145171) (lf 136901614297257) (lf 68725987057755) (lf 139105067180221)) (node (lf 15100813465) (lf 15369576645) (lf 1153045214564843680) (lf 3277083))) (node (node (node (lf 40133852209159) (lf 92369177608216) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 8707854109071898083468) (lf 139104396091621)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 1522266157846519826) (lf 9445818464107209818288)) (node (lf 17593863929864) (lf 8254906427) (lf 53332690034775) (lf 69827176415294)) (node (lf 99517413531813) (lf 12027664488512367419398) (lf 128108474179749) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 16040714439) (lf 62129856897103)) (node (node (lf 3556941829) (lf 138554572243056) (lf 3556941829) (lf 3556941829)) (lf 101716973740181) (lf 52232641470535) (lf 137454121795762)) (node (lf 14698111123) (lf 68723570810925) (lf 140202833862863) (lf 141304358969585)) (node (lf 30239321546759) (lf 1035945575462789254) (lf 131407277777063) (lf 3162439))))) (node (node (node (node (node (lf 141838207991812) (lf 3162443) (lf 141838207991812) (lf 141838207991812)) (lf 10846928735012546469894) (lf 44535120453641) (lf 1071984270166999238)) (node (node (lf 110510650499205) (lf 136350717116456) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 8781650092566125265038) (lf 69826438291503)) (node (lf 99516071190661) (lf 846777897163571364) (lf 51682885648406) (lf 17181909176)) (node (lf 6241345557) (lf 139100905971885) (lf 17114587355) (lf 141304224686305))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 1044949476249747592) (lf 132506789388489)) (node (node (lf 112159850864772) (lf 131953610063926) (lf 112159850864772) (lf 112159850864772)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 1144046262788145326)) (node (lf 10268893331) (lf 101717107859607) (lf 4501428942933745877018) (lf 1144052860663316666)) (node (lf 999887088542466190) (lf 17114325167) (lf 53332488618016) (lf 3350935))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 3984911095072614285324) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 132505178546321) (lf 132507191877809)) (node (lf 7896026202252887867526) (lf 136901614182553) (lf 8389402717) (lf 1153060609606910172)) (node (lf 29140078370853) (lf 15369543813) (lf 15504023779) (lf 3326245))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 6375989319) (lf 132507057627309)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 12282388627) (lf 14430134419) (lf 1007667)) (node (lf 101715631349909) (lf 12819325107) (lf 69825364451415) (lf 141304358887615)) (node (lf 125905424130181) (lf 113812943986823) (lf 1062975421309026468) (lf 3309873)))) (node (node (node (node (lf 9798992004) (lf 3293515) (lf 9798992004) (lf 9798992004)) (lf 96218610196615) (lf 40136872591368) (lf 1071983720075411622)) (node (node (lf 92919001391241) (lf 1474612) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 62128917192783) (lf 140203907735783)) (node (lf 810731505810817156) (lf 846777897163456660) (lf 118211661586583) (lf 8523849851)) (node (lf 4093911053) (lf 138551150149804) (lf 17114587343) (lf 1157564759124345056))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (lf 26391030841380) (lf 1695949) (lf 128108474212521)) (node (node (lf 96216999387271) (lf 1638472) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688721) (lf 114912858284177) (lf 62129856946225)) (node (lf 12282175639) (lf 828762948696850582) (lf 14967070931) (lf 68727664902204)) (node (lf 999903581216882830) (lf 42336097181701) (lf 141302345474257) (lf 3178773))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 14027432077) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 139651399532616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026295952) (lf 8855446076609906966672) (lf 141303419347121)) (node (lf 18143619768329) (lf 1116994424628641944) (lf 16980353243) (lf 1153060608667254972)) (node (lf 55528088969221) (lf 56630151028807) (lf 59930162274341) (lf 3260711))) (node (node (node (lf 40134926016521) (lf 131951596797976) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 7449731087) (lf 139104127393965)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 14832672917) (lf 67076786634802)) (node (lf 828750302635278484) (lf 16845856923) (lf 12913288357382577635406) (lf 1153061709118554302)) (node (lf 125906229436549) (lf 127008023109831) (lf 56631493189671) (lf 3277119)))) (node (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 7379454317793297612932) (lf 131953475846196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702695) (lf 62128917192781) (lf 140203907735727)) (node (lf 30238247673863) (lf 34638307581975) (lf 122060220711062) (lf 8523833403)) (node (lf 414364153214615564) (lf 1432179320012849198) (lf 53332690051105) (lf 3187075))) (node (node (node (lf 1105927) (lf 3260783) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 1679437) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 1884262) (lf 113811198713999) (lf 113811198713999)) (lf 11215841098488869093392) (lf 123709085556937) (lf 62129789829168)) (node (lf 118209782161559) (lf 101717107974297) (lf 16846119067) (lf 141304224768221)) (node (lf 6509830161) (lf 13758963909) (lf 1013431976714698912) (lf 3277079))) (node (node (node (lf 7305658333200028598407) (lf 136349106503696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 6107619411) (lf 9445818464107210014928)) (node (lf 17593863946260) (lf 4094124083) (lf 16980353229) (lf 69826438225983)) (node (lf 10773132750418941878276) (lf 56629748359175) (lf 59380406452260) (lf 3195179))) (node (node (node (lf 84122371432583) (lf 98967321215016) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 16040730831) (lf 1135037413527748780)) (node (node (lf 1677893637) (lf 138553901154406) (lf 1677893637) (lf 1677893637)) (lf 29140413874196) (lf 120960373522580) (lf 1859795)) (node (lf 6107389979) (lf 68723570860085) (lf 123710025162959) (lf 141304359002361)) (node (lf 1368103) (lf 1035945575865450695) (lf 56631426072614) (lf 3227973)))) (node (node (node (node (lf 2508919334607006007301) (lf 3293535) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 819750800968704134) (lf 1044949476249747652) (lf 136904835915977)) (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 53331750363153) (lf 131407143362735)) (node (lf 47832446984199) (lf 34088551759894) (lf 6241869907) (lf 16980598971)) (node (lf 14966841505) (lf 17114325179) (lf 436900847076114464) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 128105521160329) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 927837190414786694) (lf 2080894) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 123709085556881) (lf 141303419363565)) (node (lf 12282159239) (lf 136901614297241) (lf 6510321755) (lf 141304224653533)) (node (lf 15100813457) (lf 13490495621) (lf 1153045214430625952) (lf 3178789))) (node (node (node (lf 40134925950983) (lf 98966247473176) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 1695823) (lf 132507057823949)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 1761491) (lf 9445818464106941382832)) (node (lf 101715094462613) (lf 4501284810151336230938) (lf 69825498701915) (lf 69826371108926)) (node (lf 95119098552453) (lf 12027736546106405347334) (lf 130307497435301) (lf 3326251))) (node (node (node (lf 110511187370119) (lf 123156577386536) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 13893165199) (lf 62129856897071)) (node (node (lf 10182836929063844724740) (lf 139654083887216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 103916265447589) (lf 52232641470487) (lf 2039929)) (node (lf 14698373275) (lf 8389107765) (lf 15101321423) (lf 141304358969569)) (node (lf 56628540153895) (lf 1035945575865442438) (lf 128108608413863) (lf 3211591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb2483c3d30a09 0x1c3c3ae490985be 0x2436372875c9217 0x243e03f808b001d) (w 0xc72488c5890a21 0x142a489c5f70dd6 0x7e418c491587a6 0x1f640ec8253072a)) (q (w 0x1e6c3cb879d0f7e 0x2fa48bc0070f2a 0x1be430440bf854a 0x246e33d875a9233) (w 0x10d405580b10195 0x2476379876c8163 0x13cc32e80310791 0x138438e874709e2))) (q (q (w 0x2486036815a923f 0x10d2491c6e70635 0x141a492c57f0aea 0x1bcc27949278dda) (w 0xb5418d49298e8e 0x24b638d87469257 0x145a497c1310a25 0x13d2498c57707c6)) (q (w 0x1bcc499c10d077e 0xb9c1728180926b 0x1f3e41c87ce926f 0x24e60b387091175) (w 0x22ec49dc34710f5 0x24fe3bb892c927b 0x22f44a0c7851165 0x25160de81729287)))) (q (q (q (w 0x17ca4a3c34110f5 0x42c27949498b86 0x25363bb88bc9297 0x24f4385494f917e) (w 0x22d432e892c92a3 0x254e45e88bf1172 0x1d2a4aac8431011 0x6f40b649578e36)) (q (w 0x1c6c1c3874a92b3 0xe9c12d495b8ef6 0x257e3bb870292bb 0xcc24b0c94f1175) (w 0x18dc3854963874a 0x259e1d2832c92cb 0x21ec45d862d1169 0x22bc31788b492d3))) (q (q (w 0x18bc2f0496b90f6 0x21ec19d889a92db 0x226a4b8c86312df 0x14524b9c8bf12ce) (w 0x24f4431497587d2 0x25e62bd851292ef 0x14144bdc6e50eb1 0x25fe4a3886292fb)) (q (w 0x1d224c0c3b709e1 0xfac28b49838e36 0x25961a18964930b 0x4824c3c77b12ad) (w 0x77412d49898f66 0x48e3d981229317 0xa36148828d0631 0x16fa148c3b709f1))))) (q (q (q (q (w 0xb5417b47b38986 0x14ec322874c931b 0x264631b8708931f 0x1ee24c9c65d0e9d) (w 0x251c44747a38f46 0x251e08588968f73 0x10b43ee8821101d 0x384007499584a6)) (q (w 0x4141718308932f 0x266e082800e9333 0x11ae235846f12f9 0xcb2237c3eb001d) (w 0x1e9c3ef499d8722 0x137c27947df84a6 0x26861098330933f 0x96a4d1c6eb0ba9))) (q (q (w 0x163449749a58e3e 0x1ed641f87b4925f 0x269e43b833b1119 0x269c1a0833710f1) (w 0x10942248426934f 0x1eee3d387ba9353 0x14524d5c26d04b5 0x158c2d249ad87d6)) (q (w 0x26c6173800e935f 0x96a4d9c20d0661 0x1ddc382439d873a 0x26de2d6874a936b) (w 0x145a4dcc6450e9d 0x1c543ae49bb8af6 0x26fe37d832e937b 0x94a4e0c5550b69)))) (q (q (q (w 0x16042de47dd8fba 0x19ec3af49c3837a 0x188c10b8248938b 0xfb44d8832e938f) (w 0x114421a49c9842a 0x3a4e6c5291397 0x1cc24e7c1350256 0x266a4e8c54706fe)) (q (w 0xb5417a499b821a 0x275622b843493a7 0xe3421480250619 0xedc27c85570896) (w 0x13842718435001e 0x14ac37e49d78df6 0x3c21a82e313b3 0x13d427983bf076e))) (q (q (w 0x95412c899b13ae 0x275e1a18339043e 0xedc214844b09f1 0x13842718435121e) (w 0x19dc36d878e93b7 0x14a42a7852b0eea 0xedc1de8415086a 0x10564ed84f509e6)) (q (w 0x276e0848103001d 0x2440b64415882a 0x122402c842893bb 0xf14295855893bf) (w 0x1bf44f0c4f509e6 0x144a4f1c9cf05d6 0x4ac4f149e589be 0x273427949e382be)))))) (q (q (q (q (q (w 0x279e4ed89cd89ea 0x144a4f4c70f0e61 0x273a4f5c4df13ce 0x273e26f815f13c2) (w 0x217e42f833910c1 0x217c19f83451119 0x2236386873090bf 0x13cc17587370df9)) (q (w 0x137c4f5815f0256 0xbca4f0c21f04b2 0x14cc2c849ed839a 0x27be0d681a508f6) (w 0x27c637e873709e5 0x17fc02a83e50829 0xef42f244158c0a 0x27d639286fc93e7))) (q (q (w 0x1cc24fbc37f05e5 0x275c38449f98dce 0x27ee37682f493af 0x14124fec3910631) (w 0x12742d249ff8ac6 0x280e06e800e9403 0x281621689551065 0x14ec2ce4a078d12)) (q (w 0x282e1d5840a9413 0x1db2506c2d50631 0x6c42d24a0f8e36 0x284e41f879a9423) (w 0x19d250ac0070fb2 0x285e2f085e504f2 0x13da50cc38704b5 0xc2c18786fb0e86)))) (q (q (q (w 0x28760e6822e9437 0x102a50cc3851431 0x284c4054a1f8796 0x6ba509c42d000e) (w 0x169a510c32d126e 0x7dc18e4a238a8e 0x289e1e38a16944b 0xbca514c6470d75)) (q (w 0x1b8c2e94a2b85aa 0x28be16f830a945b 0x1752518c6690bc1 0xda41d44a33839a) (w 0x1e921d4c1ad034e 0xb8c07647a58f4e 0xe6c13a825a8f4f 0xb7c484830b0612))) (q (q (w 0x28de17286fc946b 0x1bf251cc0870851 0xb9412d4a3b8a6a 0x28fe38e86fc947b) (w 0x10d2520c49d0b4d 0x1b7c36c84730cce 0x1b7c13986d69487 0x291e2ff8702948b)) (q (w 0x19de36b8a450ced 0x8e614b8239043d 0x1042524c72304b5 0x29360388a4b893a) (w 0x142a527c0710821 0xb5418e4a518236 0x29562b18a5094a7 0x193c3974a57914e))))) (q (q (q (q (w 0x296e07c815c94b3 0x56a528ca511135 0x128c2d24a5d8222 0x298624485a694bf) (w 0x1e6e3ce879b000d 0x56a3cec3730e61 0x13944fa4a6380d6 0x2996038840e93eb)) (q (w 0x55a533c6450db5 0x11043964a698222 0x86451e832c94d7 0x29be16f830694db) (w 0x1d6a538c21104b5 0x28541294a738722 0x29d619c8a2e942b 0x94a53bc49d0815))) (q (q (w 0x1bac18c47d98fb2 0x29ee37185d094f3 0x10b253ec1b102b9 0x1df447e480b9016) (w 0xbc1844a7f8eee 0x2a0e13a83089503 0x1bf41b68367035d 0x3a417543678e3e)) (q (w 0x2a1619c8a6e81d3 0x178a543c3391211 0x1b9c3ae4a898cd6 0x1e5c3ca80069517) (w 0x1e5e0da85a08f2b 0x142a546c11b0a11 0x161c3ba4a8f8222 0x156c2d04a918e42)))) (q (q (q (w 0x2a5608b815a9527 0x1dba54bc0ef02ad 0xe4418f4a998e36 0x2a7607d815c9537) (w 0x22c254fc06702b9 0x14ec2794aa18ac6 0x153c21a4aa381de 0x13d42798451154b)) (q (w 0x2aa62ab8aa4954f 0x374007803109e2 0xfbc26f8513154e 0x2a862ad8aa100aa) (w 0x1c2419389e51161 0x37c0c04aab8bfe 0x13540d7836713e2 0x11fc21983cb13fe))) (q (q (w 0xd9e27d83f908f6 0x6d45328a011109 0x1bf439b84f10756 0x2aac458850d115e) (w 0x180c02a83cb06ce 0x218c5238aa10f06 0xc841918327042a 0x10d21b3c5ff0e12)) (q (w 0x1bf438e87371302 0xf9445889ff09aa 0x1c24190836707d2 0x291c30185ff0796) (w 0x22c41e58a5086cf 0x22ba286caa107d2 0x6d445c89f19402 0x1434550878314a3))))))) (q (q (q (q (q (q (w 0x253c4318a4706ce 0x275a1b3ca470e52 0x180c2ff805507ca 0x158c29d87968a1b) (w 0x2a86013800e93af 0x1c22555c4e3001d 0xc72556c5ff0686 0x142a557c5090dda)) (q (w 0x46c5574ab18ac6 0x2ad6556887a9567 0xe3255bc3c70bc9 0x2ae612c825506ce) (w 0x56a55dc6ed0a11 0x144c0388111036a 0xfbc26f89cd115e 0x2ad402a899b10c6))) (q (q (w 0xcc00749cd8a1a 0x1bec271830d156b 0x1544cd84f309f2 0x164c1b385591572) (w 0x27341fc8433085e 0x56a286c0550a1a 0xce438449cd80e2 0x2ab4286821f1573)) (q (w 0xe32286c5ff00aa 0x1dd2556c27d06ca 0x7341184abd874a 0x2b061d58a76957f) (w 0xbd2561c9f905e9 0x2b1e07c8ac586fe 0xd9c4318ac9917a 0x2b1a565c89b05aa)))) (q (q (q (w 0x158c2ce4acd85aa 0x2a3e1e58a8e959f 0x55a568c53b0b4d 0x1bb44ff4ad381f2) (w 0x2b5e38789d095ab 0x169256cc5630b41 0x2b764248adb893e 0x218a56fcad7117d)) (q (w 0x2a4c3ba4ae1836a 0xc8c2a3837f111a 0x17fc56f8ae10e12 0x296a191cacb0c0a) (w 0x296e038888d836a 0xc8e1b383231179 0x5721b3c3c709f1 0x15642794a9380e2))) (q (q (w 0x2b8e0388abe9597 0x2b9643e85631115 0x2b9e27182e70df9 0x223a574c4d713fd) (w 0x1dd2191c50d0646 0x85443d450d873e 0xbd2576c89b15d7 0xd144474aef8dce)) (q (w 0x17fc579c70915e3 0x20c0644af58646 0x2be619f870895ef 0x278257dc3230bfe) (w 0xfbc3848703068e 0xc8c30185ff00aa 0x278657d8af505da 0x1c2257ac08f019d))))) (q (q (q (q (w 0x1e0c36f4afd868e 0x33404180aa95ff 0x10bc580c1bb019e 0x8ca581c47f08e6) (w 0x2c0c424806f056a 0xfe40fb88af1172 0x89410f829704aa 0x87c14b8aff00aa)) (q (w 0x1541fc8473044a 0x2bfc49e870895ff 0xc8c30285ff0dfe 0x10524f0c9e115f6) (w 0x8e410f8255053a 0x27843848703068e 0xc8c2c985ff00aa 0x3ac37e49e195f6))) (q (q (w 0x278445e4aff8302 0x2c0e323872c93c3 0x28ea57fc72715fd 0x6bc0748aff0a6e) (w 0x87c12c829f053a 0xbb402a8709068e 0x164429789e681d3 0x11ec2c9805513d6)) (q (w 0x180c2ff8afb01d2 0x3a64f087290646 0x2ac2297c3ef13d5 0x27ae45881110796) (w 0x9644f584df13c5 0x1c2419f8347043e 0x164c30185ff00aa 0xbb44f087290646)))) (q (q (q (w 0xdb437e40e981d2 0xdf4397436d86de 0x3a445f436f8c9e 0x10b44aa881c81d3) (w 0x14322b7c56f0c07 0x444557450d8e46 0x6b449c8aca92ab 0x11ec3ba86f312aa)) (q (w 0x10541fc842f0866 0x87c12a829f053a 0xcfc1a382391136 0x1bfc0fb88b10e12) (w 0x18142ff80550796 0x278439483230b26 0x1b94282441581d2 0x279c4e787749273))) (q (q (w 0xd1c10f829d0a5e 0x15438484df067e 0x1ca42c986050bfe 0x10541f7832313c2) (w 0xd1438440e981d2 0x3a45788322868f 0xc8e13a838c81d3 0x1c2220ac2c715e9)) (q (w 0xe3a074c5ff01d2 0x1c0a1c5c38b04ae 0x1c12074c5ff01d2 0x1c4119438f8672) (w 0x255607c82f48a5f 0x1ada4e7c3ab09f1 0x19142f149e18c8a 0x279e26f84f493c7)))))) (q (q (q (q (q (w 0x22fc4f5c77f1165 0xcb251dc0e9148e 0x174a523c33f025e 0x2bd617b8acb8dd6) (w 0x2bee28486e90be5 0x1d6257fc0b3019d 0x13142104b058cf6 0x2c262e3860a960f)) (q (w 0x1a7412d4b0b8c26 0x2c3e2bb8510961b 0x2a0616f8a811509 0x2c4609e84e70a29) (w 0x602589c4df0a29 0x1ac4254b1589c2 0x16043b8484b80e2 0x2c662e185f4962f))) (q (q (w 0x25ca58dc62b0e11 0x1541974b1d8222 0x7141874b1f80a6 0x2c8e23e86a69643) (w 0x2c9634286871329 0x1822593c6e90bed 0x187c3844b298b8e 0x2cb60ff85f89657)) (q (w 0x1240b94b2f8cf6 0x2cce33d8b189663 0x41c0ba80250615 0x2cde37185f2966b) (w 0x16fa59cc10b0615 0x19143a44b3b896e 0x2cfe3878758967b 0x16f25a0c4b10b79)))) (q (q (q (w 0x15dc2de4b438af6 0x191c3974b458962 0x2d261e5860e968f 0x2d2e28a85ff065d) (w 0x13e25a6c53b09f1 0x184c3844b4f804e 0xc241b0832296a3 0x42c18443238616)) (q (w 0x2d56250841296a7 0x2cc1534b5780de 0x2d6e10c832a96b3 0x1d3a5aecb270a11) (w 0xeac2ea4b5f8aa6 0x2d8e32e874896c3 0x182a4d5c2991355 0x42c27a4b658096))) (q (q (w 0x2da633d8b3e96cf 0xc1a5b5c6f10edd 0xeac2094b6d8df2 0x2dc637c830a96df) (w 0x1a5b9c4df16cd 0x1c3c39647a58f4a 0x171c308860a96eb 0x2de6037841296ef)) (q (w 0x216a5bdc21d065d 0x17e25bec8ff056a 0xe8c1ce4b7f87a6 0x2e0612c838c873b) (w 0xcaa5c1c1ef0615 0xe8c3b78b858542 0xa7419743a38e36 0x1ae25c3c2df1212))))) (q (q (q (q (w 0xfb42134b898cf6 0x2a0e541830a9717 0xcc25c6c5790a25 0x2e460fb8b8f8722) (w 0x2c825c9c67b0d6d 0x7044244b2186e6 0x2e5e2d98174972b 0x17da5ccc4a10d75)) (q (w 0x2e761e98b9b8b86 0x28d25cfc26d0595 0x2d42434a35970e 0xb7c1d18a189743) (w 0x2e8e1de81f28747 0x2e96261861b084d 0x17e25d3c0510655 0x13ca5d4c3d30cf6))) (q (q (w 0xee42f04bab8aa6 0x171c3034bad8cbe 0x2ec615a88b8975f 0x17643a34bb39092) (w 0x2ede387875a976b 0x29225d2c3ed1749 0x2ee63b987710d2e 0x2eee16f812f12cd)) (q (w 0x1a3c286895d1771 0x1d1c37885e6977b 0x96c1cf8770977f 0x9dc0f94bc19492) (w 0x121405f4bc38056 0x1cf639e8aac817f 0x271a556c3371775 0xce454049c78102)))) (q (q (q (w 0x254637f89509503 0x2c724c8c33d1321 0x15a42354b1d8236 0x1e863d0800688d7) (w 0x1a3ccc799000d 0x1f5412940078f3e 0x1f563eb82528f3f 0x10b2129c7db04a5)) (q (w 0x202421647d7900e 0x201e406842c8fb7 0x10b2404c80f0859 0x206c26e442d9022) (w 0x137640c84dc901b 0x1712407c8270b89 0x20942e248119056 0x206e41485c49033))) (q (q (w 0x1ec22e2c8230b89 0x21043e447b19082 0x1ff642087fc8f93 0x1f5a3cfc8410f3d) (w 0x210426e47d79082 0x171642085c489bb 0x1e623e0c8430f81 0x210c3ea47999086)) (q (w 0x1f6e42187da8fab 0x1f0a40cc8431031 0x20fc3e647c3907e 0x1fde41f87f68f9b) (w 0x203a400c83f1001 0x20e441b480f907e 0x1e41c80069047 0x201a129c83904a5)))))))) (q (q (q (q (q (q (q (w 0x20843fc48079072 0x200e41088028ff3 0x207a40bc821102d 0x20843d0481f9042) (w 0x202641088088f43 0x1f1a3f8c7f30fe1 0x1fcc3e947c78fe6 0x1eb63f987ac8fa7)) (q (w 0xcc23f4c7f30fd1 0x10c448f47f394da 0x2c600480b09043 0x2bd2412c6eb05ed) (w 0x4a40074827839a 0x19142f348298266 0x14ec37b87331057 0x175a41bc4f909ea))) (q (q (w 0x268c1794839839a 0x15f421a483f839a 0x210e03f8ba49083 0x138c48fc3bf001d) (w 0x154c27984f914db 0xb6416b8a1495eb 0xbe417a81cb1777 0x189c1de8428978b)) (q (w 0x940f94bc78986 0xbca5e4c30b1506 0x8543054bcb9596 0x197c25e86d6979b) (w 0x21062b98840979f 0x19cc5e8c27d0e95 0x13e422986f317a7 0x2f562a9892909e6)))) (q (q (q (w 0x1c8c541838d0611 0xb8c1854bd78dea 0x2f6e1ce832c97b3 0x2f7630e868f0db1) (w 0x142c26c83d50f35 0x78c1854bdf8a0e 0x3a5f1c2df17c3 0x1d1a5f2c9bf0426)) (q (w 0x12c42da4bd397a6 0x252a5f4c57d17cf 0x114c5e94beb9556 0x24b438d8bed89e2) (w 0x1ac11a4bef8aa6 0xeac27b4bf1856a 0x2d1c37389ec97e7 0x183c33c875a97eb))) (q (q (w 0xc1a5fbc6f10e1a 0x1b8c3964bf9805e 0x12742094bfb8ba6 0x2ffe24b85a697fb) (w 0x2692600c2790ce5 0x26963a7874b04e6 0x300e0fd82011429 0x1e6a602c71b0ee1)) (q (w 0x7fc2fa4c078226 0x183a604c5c30cf6 0x157c4de4c0b8d4e 0x123c24b842c937b) (w 0x303e38a8526981b 0x1452608c6490d69 0x3dc0ae4c138de6 0x305e0ff8b18982b))))) (q (q (q (q (w 0x263e2d3898f0d75 0x3066273813b01d9 0x1e09280070f6d 0x306e404882f0cb5) (w 0xc6a60ec05b0f49 0x30860898c1f85ba 0x10d2611c55f0b41 0x19e435c4c258b06)) (q (w 0x30a6376831a984f 0x332615c71f0e95 0x4ec0074c2d816a 0x308a618c141185f) (w 0x11540554c238a7e 0x30d601983c89867 0x17da61bc10d001d 0x30ee2e18c3983fe))) (q (q (w 0x1d2a61ec3e70841 0xf8c4884c3f88ae 0x310e2ab89809883 0x10d2622c10d09e5) (w 0x1e82623c58b0b0a 0x19ec2f94c4981e2 0x1b9c18c4c4b8b86 0x313e0fe831c989b)) (q (w 0x31463f88717072d 0x2792603c117180d 0x31560a18c538b1a 0x17424c2c1411309) (w 0x1c3c5a34c578c8e 0x316e12987ee98b3 0x317e1aa8c5d8732 0x1cb24d6c1411359)))) (q (q (q (w 0xb6c3774c618a8e 0x31962c5851698c7 0xde4633c7130e61 0x31ae3d087c498d3) (w 0x31b633f81fb0be9 0x31be14382890eb5 0x31c614382890ebd 0xd3a639c0ef02b9)) (q (w 0x31d6187830d05be 0x31de3eb882d0cb1 0x20ba63cc263087a 0x31346374c7b9012) (w 0x1d62626c287050a 0x1e7c3f04c7d8d12 0x175a640c2b918ff 0x1f5c4094c838036))) (q (q (w 0xc62253c4a71027 0xfa42884c858726 0x32261f18434990f 0x1fea642c2db1909) (w 0x32361d98c8b8f4a 0xe845ac4c8f8036 0x32463bc8a0e96b3 0x2792649c3a51809)) (q (w 0x325e0ad8c958222 0x286264cc49f115d 0x305c45b4c9b8542 0x51409e800e993b) (w 0x32863f4842c993f 0xc7a651c0ad001d 0xc62652c287050a 0x29ec3964ca7850e)))))) (q (q (q (q (q (w 0x22fa654c6530872 0x1042fb4cab8b1a 0x32be2e185d2995b 0x119c658c46d0be5) (w 0x32b601f8cac9967 0x1b7a65ac4390765 0x170c2e84cb78d1e 0x320e0e78c829973)) (q (w 0x32ee45e8a190619 0x175a65ec48b1015 0x1e6a65fc43f088a 0xcca660c80b01e2) (w 0x1bd43a54cc38286 0x1c5c3ae4cc5861a 0x33263bc88b8998f 0x1742665c8bd117e))) (q (q (w 0xfa43034ccd888a 0x334626f84f6999f 0x1d62669c6450e8d 0x15942d28cd588ca) (w 0x1954130872e99af 0x336e53d872e99b3 0x336632a8a2d19b1 0x8c266ec05b1529)) (q (w 0x1a3c3c94cdf8032 0x8d2670c7710eea 0x25d2671c1cf00ca 0x8a418e4ce589be) (w 0x33a61c8875c99cf 0x175a04fc09f032d 0x20d43444ceb838a 0x33be16286dc99db)))) (q (q (q (w 0x1562678c7170eb5 0x260a679c4f508a2 0x33ba67ac3870cca 0x12d40664cf78cf2) (w 0x19e45394cf9816a 0x33ee3bc895694e7 0x33f608881f70665 0x33fe404882f0cad)) (q (w 0x1cc2680c83d0d11 0x73c2ea4d038e22 0x1a4c10c86089a0b 0x34263bc8cf49a0f) (w 0xeac685c0710825 0x343e37887749a1b 0x34461f581450a29 0x33d4689c39d0ee1))) (q (q (w 0x146267ac71b0ef2 0xec42074d1589be 0x34662e185d49a2f 0x8c268dc5570869) (w 0x10f43964d1d83fe 0x321e26f8c869a3f 0x32a690c6790eb1 0x145a0cdc0d10336)) (q (w 0x12e421a4d238796 0xf22693c4ad1a4b 0x34a627984f508a2 0x1562695c00b020a) (w 0x1c7c3a44d2d8866 0x34c603888ae9a5f 0xce45378a8103e5 0x286433287489503))))) (q (q (q (q (w 0xeac2074d3384b6 0x325e6988c969a6b 0x168269bc53b0b41 0x272c27a4d398a8e) (w 0x1bc430349cb89e6 0xe9c5dc4d3b8eda 0x15942af88089a7b 0x15942af880a9a7f)) (q (w 0x350e24585a49a83 0x16142c58c731395 0x351e30c87029a8b 0x35126a4c77d0e05) (w 0x325e64b8d3109be 0x260a698c58b0869 0x156c2d24d458eee 0x353623e87749a97))) (q (q (w 0x169a6a7c4730995 0xf2c28c4d518932 0xc226aac1111aa7 0x6d464b4d578df6) (w 0x356626f8932992f 0x356e25d83bb0851 0x14426aec7110e59 0x32226afc3e30b16)) (q (w 0x279428a8533076e 0x41409d80ed09ea 0x3a076c4df05c6 0x137c6ac80ed135a) (w 0x14ce03d842681db 0x182c30382a1043d 0x356e0438d5a9ac3 0x358e2138027083d)))) (q (q (q (w 0x13d2076c0ed192d 0x2fe41844c97820a 0x105c64b800e97f3 0x105e6ac84df07d6) (w 0x35126b2c2a30d49 0x44418f4c3f987e 0x2cf61b98b3c9acf 0x1ada6b4c52b0e4d)) (q (w 0x35ae2e98b19044e 0x19da6b6c4e7001d 0x155c49646778d2a 0x2cc0664d6f8cc6) (w 0xe9c3b74d71857e 0xe8c5404d738d2e 0xe845ad4a818672 0x35d605680c696b7))) (q (q (w 0x2a043a482791509 0xce43bb871b0746 0x35de1e58c3a9503 0xc326bcc2e30619) (w 0x3b44584d7b89de 0x170c33d8d6a81db 0x35f623b86a69ad7 0x1e76186870d0f39)) (q (w 0x105e26f84170a21 0x1742658c3cf1961 0xf226bfc3ad0ca6 0x119c2054d8188a6) (w 0x36161e7840a9b07 0xf72659ccb30b49 0x81418e4d878086 0x1f743ec87a1180e))))))) (q (q (q (q (q (q (w 0x119423085f29b13 0x3a659ccb31b17 0x1bba6c6c079010a 0x20cc3454d8f85a6) (w 0x33c01080cc9b23 0x3656106832a9b27 0x75a6cbc5830a21 0x1b943984d9984ce)) (q (w 0x181c51d86089b37 0x11f41fd4a3b8ea2 0x10d26cfc5fb1b3b 0x368e2a88da18a96) (w 0x2b6a6d2c1b51a71 0x177c27b4adb8372 0x33c01080aa9b4f 0x4441984021819a))) (q (q (w 0x36ae3c287069b53 0x2aa6d6c77f0e0d 0x33c138802908b2 0x11ec1ff40298192) (w 0x36c632386b69b5f 0x36ce045810702e9 0x26da6dac5b309f1 0x1e1c3a345ab8b56)) (q (w 0x36de2a984f8936f 0x2f4a6dcc65d0e8d 0x1bec5b34dbb8bb2 0x36fe59a80271b7b) (w 0xfea6cfcd9f0ed9 0x4c44bc4dc18096 0x2d960248b649b87 0x3716197804902e1)))) (q (q (q (w 0x1c1a6e3c08302e9 0x1fc0074dc98f06 0x144c23d83fa9b97 0x373e2738dcd8a2a) (w 0x1dc0dd812d02e5 0x19f41e785f29ba3 0x375609a81729ba7 0x375e01985dd03e5)) (q (w 0x37660b7804702e9 0x7ca5d1c3bf1745 0x37761858ddb9506 0x13da6efc66b0e99) (w 0x2c9c4834de189c2 0x378e1b989e8964f 0x178a6f2c6790a19 0x2dd26f3c66103d6))) (q (q (w 0x3a43044de98c8e 0x171c2f14deb8c0e 0x37be31287049bdb 0x37c630985c70bc1) (w 0x13e25c2c2a31709 0x8745854ba39746 0xb7c5d38a869be7 0x184c2e38dea974f)) (q (w 0x37de08d85069beb 0x1e926fcc6810eb1 0x2f7c6fdc1150232 0x11c26fec80b085a) (w 0x1a041e6846b88d6 0x37fe2e18c5688e3 0x13c2700c3e9083d 0xac0634e0389be))))) (q (q (q (q (w 0x381e1de84f09c0b 0xc2a704c06d16a9 0x122435c4e0b9746 0x383e0a28b129c1b) (w 0x13ca708c5c70df9 0x169a709c4f10062 0xb8c55a4e15836a 0x2b4a70bc30f0612)) (q (w 0x6f42dc4e19836a 0x1a5e34b87729c37 0x16ea70ec4c30b69 0x181a70fc7870992) (w 0x1a3c3b64e2187ca 0x24be26f892e9c47 0x1dca712c059081d 0x38a634a8e278afa))) (q (q (w 0x5b2715c7811385 0x11e40d64e259c4a 0x38be13c81f09c5b 0x1dca718c3bd09e9) (w 0xfa42124e338b02 0x1a542c787729c6b 0x38e62e389f29c6f 0x35ca71dc3bd0bd1)) (q (w 0x11ec28a4d738e36 0x6ec4ee4e3d8a26 0x38fe1a2830893bb 0x1d72720c6311a91) (w 0x23c0b54e438ac6 0x1ddc6024e458376 0x392630f87029c8f 0x392e279845109e9)))) (q (q (q (w 0x2442679ccf309e5 0x137c6e14e4d87de 0x394630987029c9f 0x1c0a729c55109f1) (w 0x6fc2de4e558efe 0x396626f85109caf 0x396e28880530a25 0x39760a083f10a2d)) (q (w 0x1a9a72fc4df1cb5 0x182c303821b0902 0x11d427284349cc3 0x109c4d485150a2e) (w 0x14624d4c04900a2 0x1e243814e638282 0x399e32e85e29ccb 0x16d2734c0510a29))) (q (q (w 0x16d2735c4890ab6 0x17643814e6d8afe 0x1dc2737c9291b6e 0xc6a738c76d1aca) (w 0x46c0ad4e738236 0x71407788369ceb 0xbd273bc2f305ea 0x137c6214e7981de)) (q (w 0xfc61f885189cf7 0x14d629a852d09e5 0x396a73ec3ed0849 0x15ec4c24e7f8de6) (w 0x3a0e16a8ac49d03 0x42c742c3bd09f1 0x3a262bc85b49d0f 0x19d2697c65d1a5d)))))) (q (q (q (q (q (w 0x138c7184e8b84fe 0x3a3e2e385e49d1b 0x14e2748c57f0b6d 0x1dca749c5730e42) (w 0x1d1a74ac47508ee 0x11342788e978de6 0x6f42df4e998892 0x3a762a885be9d37)) (q (w 0x19d272bc5811cad 0x139472d4e9f84fa 0x3a8e31087089d43 0x1c1a74cc44b1d31) (w 0x139c4ba4ea5868a 0x35844d4860a9d4f 0x35ca4d4c61f07d2 0x3bc4e94d738ef2))) (q (q (w 0x5744ef85a69d53 0x3aae1de841e93bf 0x3ab61f184ad0c4e 0x109a757c6990db1) (w 0xa44ee4eb187ca 0x11d42104eb3816a 0x3ad609a851700fe 0x5d275bc3fb0a21)) (q (w 0x42c4cf4eb9812a 0x3af61de8e029d77 0x144a75fc3910665 0x4240b84ec189ca) (w 0x3b1609b89e49d87 0x1782763c6f70bc1 0x38be37b85e51c5e 0x91a764c4c30851)))) (q (q (q (w 0x40c7464ecb842a 0x4cc03f81729d9b 0x37160998dc49d9f 0x264a768c3a50665) (w 0x1de43a34ed38f0e 0x1a2a76ac71b0cba 0x1e0c3824ed7851e 0x3b6e30c87089db3)) (q (w 0x13c276ec0950851 0x1dec4964edf8aa6 0x8541974ee18aa6 0x3b960de816e9dc7) (w 0x3b9e013803102e1 0xc2a774c62b15f1 0x7c2775c1e50202 0xcd41844eed84ee))) (q (q (w 0xcd40f28a2e9ddf 0x3bce04384209de3 0x3bd644d811b12ed 0x1e0421784b10ced) (w 0x3bde493831c8cef 0x145c28983f51ad9 0x3be614d86a69adb 0xc1e0f282e1060d)) (q (w 0x10a423e804b07fd 0x14742164efb883e 0x1a3c3064efd888a 0xe4c1ca89949dff) (w 0x3c0e01981f09e03 0x81a782c5e104ea 0x3c1e2f985f7051e 0x102a784c5c71799))))) (q (q (q (q (w 0x193424a872d087e 0x2e862578ba09e17 0x3c3627181050f4d 0xe6c50c8ddf04b5) (w 0xda40c04ddf8742 0x12ac25b843486d3 0x3c461ce8a989e1f 0x3c4e08d89270635)) (q (w 0x1d1c13e836104b5 0x1e9477e4f158e96 0x1cc417a872f0032 0x4bc1984f1785e6) (w 0x2eee5dd82f49e33 0x69a6cbc4e51b2d 0xdf43984f1b86d2 0x77c16082449e3b))) (q (q (w 0x4dc28b4f1f810a 0x3c8e33685e69e43 0x2602784c6171e11 0x313c0ec49818aa2) (w 0x1f643d087c3023e 0x99c3994f258fba 0xa9424286a49e4f 0xdf479382f29e53)) (q (w 0xc7402185089e4f 0x11841ef4f2b823e 0x3cbe2b185069e5b 0x2f82798c53b13d1) (w 0x191c5fd4be1821a 0x2d865b084f69e67 0x3cd619a82df17c1 0x2ca279bc55b0a0d)))) (q (q (q (w 0x19142e94b298432 0x3cee0e080ce9e73 0x5724bdc97b0a0d 0x154c75d4f3d80d6) (w 0x3d0637d830a9e7f 0x2a627a1c4df1c61 0x1eec6064f458d1e 0x3d261b9874c9e8f)) (q (w 0x333a7a5c10b1c89 0x11042054ccf8b8e 0x3d3e403880c9e9b 0x14627a8c77d0e09) (w 0x156c5824f538de6 0x1c3c2b187589eab 0x39161a08e449eaf 0x1a2a7acc1b302b9))) (q (q (w 0x11f41fc4a05940a 0x1ad27aec6091eb7 0x52c2854f5f8cf2 0x3d8e1de84f69ec3) (w 0x182a7aecf5d1799 0x17827b2c21707da 0x46c77b4f67889a 0x3dae3478a3a9ed3)) (q (w 0x26e27b6c33d0e11 0xcfc6d549b986e6 0x3dc61e98a4c9edf 0x273a7b9c6f309ed) (w 0xaec57f4f7581de 0x3de604a816c9eef 0x27fa7bdc4750b7d 0x3df666b84610dca))))))))) (q (q (q (q (q (q (q (q (w 0x3a9a7b5c6191ed5 0x12f43704ea78256 0x137c5d54f7f8cc6 0x2b065608cd09f03) (w 0x2e9a745c45b1d15 0x1de47a24ba78672 0x2f8e19a8be29e8b 0x3baa5f4c78117d1)) (q (w 0x153c4104eeb8682 0x2f5e38d8bd69043 0x373a63cc6b318f1 0x1c6c61f4dcf801a) (w 0x3e0e3c28702987f 0x2fba4a9cccb12a5 0x97c66c4bef8ef6 0x34b62178d2c99b3))) (q (q (w 0x382a238c56908e1 0x9541684e0b9506 0x10bc26842cf859e 0xb8c77542d189a6) (w 0x134e2718d2a89a3 0x32a261fc777187d 0x12342384ca98876 0x34ae0e6898c88e3)) (q (w 0x3122519c5c31465 0x1bcc6d34c4981ee 0x3bae3a5874f198a 0x19ca7c2c1431135) (w 0x32b450a4f8788b6 0xbcc143835501a6 0x283418e822f05ee 0xbca7c4c1ff05aa)))) (q (q (q (w 0xb547c4822f04c2 0x4c17b4f8983fe 0x7fc11882d51f12 0xeca7c4c1cd0b86) (w 0x3e364058f8b8fee 0xbda7c7c8110ddd 0x16c1184f9183aa 0x1dec5074f938402)) (q (w 0x34246b98bc09f2b 0x3e5e0ff831c9ae7 0x1d3a7ccc2bf1091 0xc041e48f9b88a6) (w 0x2eac76f8553021a 0x1c1c43180ed1166 0x3e764588ea509be 0x1c1a7cfc1ff1739))) (q (q (w 0x3e7c44d8fa18672 0x1e0c3128f9d116a 0x18c44578619116e 0x27327cec63310f6) (w 0x3e743814fa3836a 0x7fc77b4f9d8f06 0x136408a85089f4b 0xc627d4c3d31f4f)) (q (w 0x17d27d5c35506ae 0xa241438a7994f2 0xcc2ee83c89f5b 0x3ebe1e985f28bbb) (w 0x13545f94fb18b86 0x3ed6282840b1f67 0x35f27dbc11b02b1 0x1c6c37e4fb98536))))) (q (q (q (q (w 0x19941c3874e9f77 0x3efe08a85069f7b 0x3f063ed881d0ad9 0x17427e1c3d30a11) (w 0x3f1637483ad0c92 0xc727e3c99b09e5 0x1a327e4c11d05ba 0x97c0ed4fcb851e)) (q (w 0x371e0838dc69f9b 0x376e0858ddb1671 0x127c7e7c1b70b4d 0x151c3994fd18a8e) (w 0x3f563b086fc9fa7 0x2d1a7ebc69d0ee9 0x183a516c647145a 0x99c32c4b0d961a))) (q (q (w 0x3f6637485d50ba2 0x283a7bdcf7b0b71 0x14842ce4fdb8eee 0xa3c35c451f8a3e) (w 0x1b946fc4fdd850a 0x1ae41318c1a9fbf 0x14844064fe18d6a 0x3bbe16f8eee901b)) (q (w 0x145a7f1c78f0e0d 0x3bca7f2c0470096 0x159c3ac4ef3877e 0x248c3ad4fe78e2a) (w 0x3fae40283de9fd3 0x3fb62b385691329 0x3fbe25f84b30869 0x13da7f8c77b1925)))) (q (q (q (w 0x10ec2d04ff38dee 0x1e0c3814ff58b4a 0x3db63168f6c9fef 0x3fe64ca83ad0ba1) (w 0x2c927fdc6490d75 0x1f441044ffd83a6 0x38e446a4fff8f42 0x333a71cc8c111a6)) (q (w 0xf5c2fb4ccf8c2a 0x85430b8608a003 0x83412d50038b8e 0x401637a871f065e) (w 0x401e13c826d0db5 0x402603a87950f51 0x81a635cc6b03b1 0x1ae2805c7d90f9a))) (q (q (w 0x1bac2fa500d893a 0xe54506500f863a 0x11447cd50118406 0x3e6e0e682f688a3) (w 0x1822809c6f50e8d 0x2e1a80ac6f90c46 0x3ac58a5017866e 0xbd400c8c6a81d7)) (q (w 0x118c35a4b1585e6 0x1412635c6810eb2 0x262280cc569079a 0x9641c449898f32) (w 0xcd4537501b84aa 0x15842ae880aa03b 0x2f6c1068a3ca03f 0xcdc5c14a3d8662)))))) (q (q (q (q (q (w 0x11342db4bdb820e 0x42427c502188ae 0x8c2105023877e 0x13da812c3bf09f2) (w 0x1c3c48d5027821a 0x40a60fb8b489237 0x8d2739c2d51ce5 0x87c307502b839a)) (q (w 0x40be2b1890aa05b 0x1822818c04b07f1 0x385c6de50338c22 0x36f60858dd90612) (w 0x40d630480550c0d 0xf7a81bc0711f6d 0x398a81cc80b1002 0x7fc18c4e6387ea))) (q (q (w 0x3740ba503b85aa 0x47c509503d82e6 0x7fc119503f823a 0x410e40984a4a083) (w 0x411672f84df1d6d 0x2652691cd230bf1 0x7fc52950478c9e 0x412e0ff8f68a093)) (q (w 0x8ca826c3cb1895 0x41460ff904f80d6 0x1832829c3d30815 0x1e947f550558796) (w 0x415e1b98c589fd7 0x183c547ca8f0665 0xc743768a8ca0b3 0x4176037902aa0b7)))) (q (q (q (w 0x3c0e2f18f030bc1 0x179a82fc4d90ddd 0x4742835061878e 0x4196028821ea0c7) (w 0x5c2598c0511661 0xea2833c12b0206 0x3a834c053009e 0x2ce2018c03101be)) (q (w 0x376a835c2df066e 0xc62836c2df066e 0x30a4546506f9516 0x137c76f50718236) (w 0x154c26f8e12a0e7 0x41de4df8512a0eb 0x251604a812f1289 0x75a78cc33b1e31))) (q (q (w 0x9a42e950798032 0x78c123507b84ca 0xb64601507d8112 0x1e64091507f85ae) (w 0x2c9e1e98b268247 0x2d761ed811f16b9 0x1f62840c1ff164d 0x42160eb90838f86)) (q (w 0x38ca58bc3a5162d 0x1bb42824e338722 0x4445c7890ca10f 0x42260388234971f) (w 0x370628a8dc102d9 0x39a26d4c3911b51 0x1f7c41e4e6980aa 0x1bba846c68b2117))))) (q (q (q (q (w 0x1541fd508f89fa 0x424e33f8994a123 0x32ba84ac33f0e0d 0x42663239097839a) (w 0x2bea84dc70f0e5d 0x42761e9867b0236 0x427e78387a10fa1 0x312a850c1c505f1)) (q (w 0x7fc5d450a387a6 0x384c1e484f09753 0x429e2448a4ea14b 0x1752567c49d159d) (w 0x1e6c854c1cf0762 0x19ec80650ab9016 0x192c3248994a15b 0x42c61d58b4ca15f))) (q (q (w 0xfea859c1b51481 0x7142f350b5809e 0x42e660387d8a16f 0x55a85dc53d0b39) (w 0x36642e850bd8226 0xb5c1794d998baa 0x43066428c80a17f 0x1d62861c1110a0d)) (q (w 0x16da862c5650d0a 0x159c28250c78af6 0x20b2864c3d309ae 0xb6400350cb8f3e) (w 0x204e40984a8a19b 0x433e10083db1735 0x124c209843f0b4d 0xeb466685a6a1a3)))) (q (q (q (w 0x3f7c2824ccd8926 0x89c6574fdf88c2 0x1ac25242279632 0x43561458232a1a7) (w 0x435e3ec81fd0f35 0x4366388851d0e59 0x303286dc92705ed 0x43762d085a50a7a)) (q (w 0x437e38983770e5d 0x2792870c6830fb1 0x43960a190e38af6 0xfe2873c2611329) (w 0x98c35a50e980a6 0xeb420550eb8d72 0xf401d905aa1db 0x71451650ef8236))) (q (q (w 0x43ce3ea87caa1e3 0x1934396843b0d69 0xeac2318d82a1eb 0x43ce87982089b07) (w 0x5d287bc0150f35 0x7dc18f50f9804e 0x43f65e4816aa1f7 0x2c1487fc6e30be9)) (q (w 0x150c6a851018cf6 0x440e14986b89aa3 0x2d72882c11f0f35 0xa4c2fa4b5d840a) (w 0x16469a51078516 0x442e0e28240a213 0x1672886c2690d75 0x13c0d3510f893a))))))) (q (q (q (q (q (q (w 0x16c08c8158a223 0x44560218232a227 0x1ae288bc3df007a 0x3fc288cc46d08c6) (w 0x47c3d24ff18b02 0x1e941ed8508a237 0x11a459f511d9bf6 0x44867968504a23f)) (q (w 0x16041d287810ee5 0x3fc445f51238d1e 0x82a892c8b31136 0x82e1188235050a) (w 0x2eda893c5692249 0x10c11851298722 0x44b634686b4a257 0x44be3a6870d0eb1))) (q (q (w 0x1cba898c2df1da1 0x44c445f51338e26 0x324c45f51319136 0x3f3411951359136) (w 0x35e40074fcd8462 0xb6c3ee4d799786 0xf640fd8994a26f 0x44045c889c4a273)) (q (w 0x44ee10e860a9723 0x44f63868ce90659 0x1d3c662864519d5 0x337e0098cde998b) (w 0x10b289fc7cb0415 0x1d7423491418e2a 0x98c11a51438ebe 0xbe41348658a28b)))) (q (q (q (w 0x245a32cc1cd104e 0x179a48bc2d5038e 0x73448b51478cd6 0x45260568056922f) (w 0x452e38b83550eb9 0x4536308868f175d 0x1bba8a7c8091035 0xab43ec481b9036)) (q (w 0xe7419951518566 0x197431385e8a2a7 0x42fe1bb90bea2ab 0x223a8abc6e70e59) (w 0x42845df4cbb9976 0x428632e899306e6 0x8c2895c03d2255 0x44ac284803f0072))) (q (q (w 0x45663c388b2a257 0x3bb28adc4410d75 0x10b2776c5e70056 0x306a8adcc0d22b6) (w 0x1dec459515d8882 0x226a8b0c8bf22bf 0x226a8b1c71b157a 0x3d2417a51659926)) (q (w 0x71c1bd82f89e93 0x45a616c87a4a2cf 0x14228b5c11d01b5 0x1d547c7516d823a) (w 0x3e3e18e831b03fe 0x40ce2e3868f2065 0x45be1ea805f081d 0x206a8b8c2871419))))) (q (q (q (q (w 0x1f123a9c7530cf6 0x1bc42f0481b8ff2 0x218c55688bea2e7 0x45de34e8f94a2eb) (w 0x307a8bcc6110bc1 0x5c1184c1f823a 0x45ee7e487a5003a 0xf7a8bec66b03e1)) (q (w 0x191485b517f83fe 0x45e62e39178a16f 0x76a189c3130ddd 0x34c4c441db84ce) (w 0x1a3415686baa303 0x49c00751838d6a 0x1c4e3898c62a30b 0xcc2631d1751135))) (q (q (w 0x2c843995175827e 0xa2c5db4b2197f6 0x3c047e05187851e 0x462e080800ea313) (w 0x2c828c6c6f10ed9 0xe9451e4b218c8e 0x1a5e1d38696947b 0x3c6c0d6518f9432)) (q (w 0x3c1a78dc12d0176 0x1b9c1795191995a 0x3a3e30b8e8ea327 0x35ca8c9d1930e61) (w 0xf542844d738ef2 0x465e1d38c04a32b 0x1dca794cf290359 0xe9c7eb5199874e)))) (q (q (q (w 0x466e33c87729faf 0x33ea8cac11f2329 0x175a67dc779231e 0x794747518f8c8e) (w 0x36561ce8d94a33b 0x96a4d0c1331341 0x40728cfc2bd0586 0xe6c12d51a183ca)) (q (w 0x170c78351a38742 0x469678488f89e0f 0x2122783c7cb1e0d 0x163c21a51a78946) (w 0x2e402b51a98b0e 0x9d43a751ab841e 0x46be522839ca35b 0x46c643182df1639))) (q (q (w 0x104a8d9c6690869 0x1f48d551b58912 0x1a3c16186d8a36f 0xb7c77151b98c3a) (w 0x3b8c37c8bcca377 0x8228dfc623237b 0x3f2460f91c18516 0x471609c800ea387)) (q (w 0xe8419891c7827e 0x2f8c7778a19041a 0x45d6109917497c7 0x83406f837104b5) (w 0x40148ba8331001e 0x40745fc81dd2346 0x26ca802cbe305be 0x40141c38a192346)))))) (q (q (q (q (q (w 0x407600887a49367 0x1d6a8e4c13f001d 0x468c78c51cb8d06 0x286414c8240a39b) (w 0x3c245919002a39f 0x474e13382f2a3a3 0x47563c384b10b75 0x46f28ebc6830d6d)) (q (w 0x19748b951bd8c3a 0x21228b9cdb90c52 0xa2c62851d98366 0x27264e491be98a3) (w 0x202a8edc1d905ed 0x477e10391dd8f9a 0x3b9221dc43b0815 0x2c8c3044ee5825e))) (q (q (w 0x3a2e7458034a3c3 0x405419882a31645 0x405610a91bf1dc6 0x255a8dfc305239d) (w 0x40c412449578eee 0x478e00887a0a39f 0x3a8f2c1e11511 0x47a609391e7825a)) (q (w 0x55a8f5c6930c11 0x15fc21a51ed8236 0x1d1c22685baa3df 0x1c6c3bd858117a6) (w 0x47ce02c8b54a3e3 0x36e28fac43d0815 0x19ac12d51f78f0e 0x2db4544825aa3f3)))) (q (q (q (w 0x92c14b8a19060e 0x465c50c4307848e 0x29ec5814b6d861e 0x465e2ad890694f7) (w 0x47ee2f184530ce9 0x3a6a8fec79b203d 0x47fe5e98747089a 0x48063ad86790c11)) (q (w 0x475a183c1e5060d 0x1a0c7ff520398de 0x262a902c75b00ce 0x262e184830f05c2) (w 0x481e2b083d90a15 0x19fc904c2030be9 0x411e3269046a417 0x3ffa888c0532221))) (q (q (w 0x119435b520d9fba 0x8f4067520f8d76 0x1a843ba423d847e 0x10c2f88fea847f) (w 0x2f02908ca8d0eb6 0x122450f4d3d9a7a 0x22403e800e943f 0xc1e2688629060e)) (q (w 0x484e32f83b90bd1 0x15562a685550869 0x246423e919f239d 0x85477191bd05ca) (w 0x473e02e8158a37b 0xffa90ac3cb0a09 0x485e212842908e6 0xfe290cc6790c19))))) (q (q (q (q (w 0x1d9c198521b8d36 0x284a90ec2152006 0x2c7c007521f87aa 0x48863168708963f) (w 0xc74911c28b18bd 0x432e8658656a44b 0x1672913c4b10869 0xe841995121a242)) (q (w 0x48ae10a91d12453 0x249a916c4bd0b7d 0x4a4197522f8ab6 0x291e1d28a46a463) (w 0x48ce8c887cd203d 0x48d61ed83d91425 0x183a91bc2051429 0xf2c90c52398df2))) (q (q (w 0x48ee84181d8a433 0x2a6291ec3f90c1d 0x260a91fc69d074e 0x1846fd52418cd6) (w 0xb948f5825aa487 0x49168d183330df2 0x491e4528f6f11bd 0x492608c83db15f5)) (q (w 0x20e248bc1cb122d 0xea2925c74f0c8a 0x493634f8481090a 0x493e28381111721) (w 0x23a2928c49f16f1 0x228a474c6190c4a 0x3012929c89d0c56 0x495638d876f0902)))) (q (q (q (w 0x462a7adcf5b1ac1 0x47a40b9816f00fe 0x6e45314db39b66 0x3cf60dc8f3ca317) (w 0x82c11a87cd22a1 0x49668b38bc4a4af 0x10d292dc5290869 0x497e5e9925d8e3a)) (q (w 0x498617c89b9104d 0xe9c50c92411781 0x1a443065241980a 0x49967ce888ea4c7) (w 0x45f62f0917d0bc9 0x499e1e081ef0bc9 0x1822934c0510c15 0xa6c594526b8d3a))) (q (q (w 0x49be8f0860aa4db 0x6b40d28575126d 0x49ce0358f58a4e3 0x498a93ac6e31609) (w 0x444922526387ca 0x46e633291b8a4ef 0x49ae12d8a7124d5 0x1822518c3b91461)) (q (w 0x10d412d8a710d3e 0x3a93cc71d0e3e 0xc241978101043a 0x49ee16f83371052) (w 0x341c3a7866504b5 0x49f63a586f10e3e 0x1b6293fc39f04b5 0x2bfa940c66504de)))))))) (q (q (q (q (q (q (q (w 0x1a447104aff857e 0x4a163318434a507 0x7c235ec6bd1e21 0x9b42f152878012) (w 0x7dc90c52899e06 0x1af633286bca433 0x21b24aec39f12b9 0x18446f65247a48e)) (q (w 0x4a2e3528a989bdb 0x39b2946c55b1925 0x468c3f9528f8956 0x4a4609781728fe7) (w 0x171c46f5293867e 0x4a5e48b82f2a52b 0x56a8c0c0412301 0x11345e9529980b6))) (q (q (w 0x4a2e92a928aa537 0x1d1a94ec3610711 0x864914529ba536 0x19ac8d68a88a453) (w 0x46b634e8b289513 0x2af2849c67d2125 0x3ca61d2812f1e52 0x247294fc1c705e5)) (q (w 0x17c11952a18d36 0x4a961f9860aa547 0x48f2953c077001d 0x2e605e80b9054a) (w 0x2f6a619c02d1865 0xcec4d04bdb85be 0x46ee19a91ba9343 0x498a909c6272425)))) (q (q (q (w 0x1e1c7bf523d8c36 0x41f61a0907c9eff 0x4a0a4a2c33b1289 0xb748b552638c36) (w 0x449e2b0912685bb 0x1af2183c341060d 0x3478d46bd8d92 0x45ae3a891b09e37)) (q (w 0x2e28d8c69b2499 0x80c7d640b9853e 0x44f637a913c9f5b 0x46fa802c3352009) (w 0x148e151bf8602 0x46f630e91bc800b 0x3f7a8e1c6f124f1 0x136416e4fdf88c6))) (q (q (w 0x2f8e19a8be285bb 0x392278dc4331e35 0xd14595524d8f0a 0x30148bb8f14a4f3) (w 0xeac1e5841ea2ef 0x4aa61cf8d32a507 0x4aae2ba854d0b69 0x4ab624a80691425)) (q (w 0x40ea957c06d02b9 0x3bec36b52b18722 0x4ace37a83329df7 0x109c30684790d4d) (w 0xfb410b80572356 0x46f423e90e8a357 0x28f2874d0031e12 0x1fc21352b580a6))))) (q (q (q (q (w 0x4ae613486b6a56f 0x4ab620592ad081d 0x3d1295dc58119f5 0x1de438d923f2552) (w 0x163c34d8ba0a553 0x4afe845868ca57b 0x8fa960c1cb05ed 0x5b211fc58f074e)) (q (w 0x1a6c51d52c38106 0x43f2962c5c70c26 0x43f619b82df025e 0x233a963c7831a8d) (w 0x83412452c9936a 0x3bbc1c28a19233e 0x262e50c898aa597 0x27fc83792190ebd))) (q (q (w 0x15d42dc506f8ac6 0x12ac74852cd8a9a 0x4b3e37c832c9d23 0x3c162e38f051bd9) (w 0xe72968c3ed001d 0x46e63bc8f452372 0x1d7a51ec33b1479 0x1be433c83330722)) (q (w 0xf2c088860b0c1a 0x4b4e2b189ff0a0e 0x2f728dec33b2379 0x37b43bc9033046e) (w 0xcec96742378cba 0x30ac12d4bdd825e 0x1bc43a54c2b9432 0x474615191d0a59f)))) (q (q (q (w 0x232296ad1a30665 0x2d6296bc86f012a 0x7349304b59857e 0xbda96cc55324c3) (w 0x4540ab52db85b2 0x4b7e08c8156a5bb 0x472a970c645104d 0x3e0c43f52e38dce)) (q (w 0x4b3421a52e5910e 0x6c42df8f7b1d32 0xbc5d152cd8aa6 0x17848be82790e7e) (w 0x4b9e1de89f30e06 0x36da974c3cb1a69 0xef44f9917d005e 0x3b4a975c5c70c2a))) (q (q (w 0x4bb6308865d1e0a 0xf94977c3b70869 0x303421384290a36 0x1943d285a50912) (w 0x158c0ae805900b6 0x4bc630f81cd25b6 0x4bc2979c07b2291 0x22e4394894f036a)) (q (w 0x223c30f87030f06 0x2a4c45752f1916a 0x4bc697881b525eb 0x4bde39489430e05) (w 0x250c45992d91169 0x4b66978888f0e52 0x4bc62ad85632269 0x184c97b81b502b9)))))) (q (q (q (q (q (w 0x4b9c43d88af00e2 0x21ec96c86130b8e 0x21160db8844a5b3 0x1b7a96cd2d910c5) (w 0x4b6445d52f78d26 0x4be601784f8a5b3 0x44f297dc3c7156e 0x2f4449652fd8ac6)) (q (w 0x4bc42d04bd18e36 0x171c30a8a88a5e3 0x44493088b50fe6 0x223c1a888af02ae) (w 0x3032544c6ff1526 0x14ec54452ff8f4a 0x37f2978d2d925e2 0x19c245840715d2))) (q (q (w 0x226c978887a95d3 0x24dc0d452f1836a 0x1684088855b065a 0x2d421a493782ae) (w 0x164c49b81c31442 0x16842ad81570222 0x28861d288be926f 0x155c2a78563126e)) (q (w 0x1bfc1a8853b0b42 0x1bd497e8972926f 0x4bf641388b492e7 0x4c06322866b111e) (w 0xdcc981c2f5111d 0xb4c37a93010e9a 0x1b9c7215301865a 0x1d341b993031996)))) (q (q (q (w 0x25cc3c886ab0cca 0x1fcc9808391074a 0x4bc42c98729126e 0x1bfc1a881570222) (w 0x169249bc87b25b2 0x24dc44d49739efa 0x495c16b82f6926f 0x448426b8c0c9c87)) (q (w 0xfb497951218b3a 0x6d449b5257843a 0x4bc610c825a926f 0x218a4c4d12b1311) (w 0x154c4594937926e 0x2a2643d8a8925e7 0xedc980c0a508b9 0x209c2ba84350c8a))) (q (q (w 0x6fc45a85b71d22 0x21243f992eb098a 0x1d448ac8791115e 0x1bfc979835122c2) (w 0x5740888a9300d6 0x4b6449b887b1512 0x2a260ab889b111e 0x2f14979c3912395)) (q (w 0x1d1c1b9832d0e1a 0x19ac45c8b5f2026 0x498412e88b525da 0x22cc89285530fe6) (w 0x82a976c6ff06a2 0x140c20753038396 0x22bc3a683ab227a 0x171c975866b0bce))))) (q (q (q (q (w 0x4440e281cd116a 0x26748e5513d8aa6 0xbd45e282d30dce 0x974721913d06e6) (w 0x44948ac87f31172 0x444c49b92ed1166 0x444544814f0bd6 0x223c96c86ff06a2)) (q (w 0x7342ad90da829f 0x4bac26288b50b6e 0x22cc45788490aa6 0x1c454481b1126e) (w 0x1fce0a7815900d6 0x249428384d51885 0x154c26285b70ab6 0x1fcc4498891108e))) (q (q (w 0x53c0ac807100d6 0x21ec54481b1126e 0x2d40d6414f9136 0x1752423c57f0fe7) (w 0x27ca492c6eb0766 0x179a49bc5c70c2a 0x1aea4cec6690786 0x218a544c26704be)) (q (w 0x3be4122414f829e 0xa6614c825a9c87 0x3d72534ca691da1 0x125435a4f5d842a) (w 0x22fc4eb927ca1b7 0x4b4a4ebd1b91166 0x223c45988bf13f6 0x46e44eb837313f7)))) (q (q (q (w 0x282496749d7842a 0x1a0c3ef8609181a 0xbdc3ac82650cf2 0x452c37686e509ae) (w 0x22fc4fd856325a6 0x495289ec88f1166 0x153c510c4351442 0x1c6c4c1874b08ae)) (q (w 0x288289ed13d0ea2 0x28863a8854f0aae 0x454c3b88111245d 0xb4c5108bd1073a) (w 0xdcc4fd82f50e36 0x275c44788b9227a 0x79c55b49d7842a 0x246454749fb8b8e))) (q (q (w 0x1d641c886790c1a 0x158c96986e5121a 0xb048d3898e9443 0x49ac0e282450552) (w 0xb4c37c82e505ee 0x57408880591da2 0x1c6c3948ccb02ae 0x6d410a8a21117e)) (q (w 0xb4c0da8a68951f 0x22fc547837305ea 0x275c44788b31442 0x390a4ebc14f042a) (w 0xbdc5e681c508fa 0x85416986f91232 0x18343638fb894d3 0x156c1e582450b76))))))) (q (q (q (q (q (q (w 0x564493850900b2 0x11047f646c78dda 0x2a2c8e585d50ba6 0xbbe37386eb05de) (w 0x2d947ae808d001d 0x29a637c82e714d2 0x19cc7f7845b0191 0xdc43a6817f0342)) (q (w 0x381412241a18e3e 0x68412d82bb0166 0x468c0ef8eca8343 0x4fc09c800f064a) (w 0xdc68e8900283bf 0x49141998a732501 0x55c0d886c694e7 0x1b9c0e28a730222))) (q (q (w 0xdcc17a82f905a6 0x3fc410a878724fa 0x29ce8f08bf68d8f 0xbe417b82d705dd) (w 0x29ce3788a7285df 0x138c547c3c91dbd 0x212478f8d8d0126 0x91402c815d0366)) (q (w 0x8543a682730cde 0x4645dd4bcd8aa6 0x1b9c02c91cb02b2 0xdcc13782f5048a) (w 0x7140ea8a73179a 0xe448d1825d05de 0x48ac1999229116a 0x1b1c53488b9042a)))) (q (q (q (w 0x29ce27d8ff10aa6 0x154c0d981a11091 0x3c7c8ec41a18362 0x309c30641a18342) (w 0xf47f584070552 0x142489382450796 0x1bb416c8927038a 0x6841b982f505f2)) (q (w 0x16400881df13f6 0x4e40ab8159001e 0x29a45398111027e 0x3fc489286c71172) (w 0x164c10a85eb09f6 0x275c0a7888f0aa6 0x1bec5f690128343 0x36043a641df8dea))) (q (q (w 0xeb424a84468d8f 0x135c60749d78c92 0x192486d4a698ace 0x1f72539cfe7085a) (w 0x2eea5e6c37506f6 0x1a0c5e682f903a6 0x4546fd87a114e6 0xec44d14c0f8232)) (q (w 0x36a4d1c1d51f22 0x10b43d284d905b2 0x63c0c289d714d2 0x1a0c53940db8326) (w 0xb640e987a51776 0x17406d82f505f2 0x11c4607815702b2 0x187445c8593224a))))) (q (q (q (q (w 0x22bc30b88b51346 0x3f1440540db8c46 0x2eee2838bdf09ae 0x1b1a607c4490791) (w 0x151450946c786e6 0x45408c85610aba 0x6d40ab8a011482 0x22d44d180db1166)) (q (w 0x185c44788b9115e 0x53c0d0861d0c46 0x310c37989b681b7 0x16048bb414f8cc6) (w 0x226a0d0c71b0ef6 0x1e48a440db81b6 0x363616b82f4984f 0xcaa06dc0db10c5))) (q (q (w 0x19e41c8860f0df2 0x142c4bd890d0796 0x2d242824e058a0e 0x390e3af890d0cf2) (w 0xc7c60f92051f6d 0x46c491907107aa 0x19e482a90709d97 0x46c87d811b1fd2)) (q (w 0x6862a981a09e3f 0x3ffa7dcc4c50851 0xd548794fc589b2 0x274c14590ef04ca) (w 0x2634739831d1f6e 0x25ea86dc11b05aa 0x295477b90fba432 0x13e4271810ea24f)))) (q (q (q (w 0x44f61de85531c0e 0xb544c68ce721b5 0x17ac7db888f0236 0xe547e240db81b6) (w 0x46c7898ef70a0e 0x3f160da815699cf 0x449e2b1811b224d 0x41ba06dc0db10c5)) (q (w 0x142a837c563121a 0x47c18e80438086 0x454e3108348a293 0x45de378870d2401) (w 0x41628e8c4770c1d 0x1bc437a870d1a42 0x25f2674c70d19d2 0x3c2480183cb0cf2))) (q (q (w 0x2f2e0e68bca92fb 0x36a690c3c30869 0x85451040db81f2 0x104a82cc61d2007) (w 0x487a4e7c489139e 0x47662098411075a 0x33b27d9cfb3081d 0x142c4bd8bdf08d2)) (q (w 0x13dc24a8d0c99db 0x2f7c26a84d71016 0x1e6489f4bdf8a0e 0x44fe26a85069a1b) (w 0x103a8f0c7f50769 0x46494c52018872 0x486606d888ea40b 0x25ec23484d7094d)))))) (q (q (q (q (q (w 0x158c285918b0a0e 0x400e3119002a43f 0x2432674c21919d1 0x33b44bd85070526) (w 0x48448ca8ffe99db 0x3c4c27e831f0ad2 0x46c491811b20e2 0x3bdc0218ce69247)) (q (w 0x39445ea40438236 0xfb45364ce78f0a 0x187c213842909e6 0x138c5b2800e94db) (w 0x13cc27c80270dee 0x339a536c61f14da 0xeac5324ce7a58e 0x48462458cc09e27))) (q (q (w 0x2f527d9c3d51f65 0x48ae3bd85531d0a 0xe22917c69b1a41 0x9c064526b86c6) (w 0x4a661e4927d805a 0x159c969c4d70a0d 0x486690c8862a5b3 0x135c67691810a09)) (q (w 0x1bdc5b251818ace 0x1ae432890e0a5db 0x202c8a884950d76 0x438600c82f28ca3) (w 0x32f2831c4d920c5 0x32f67fa85a51846 0x4c161ca81f91419 0x3b7a983c0ad24e1)))) (q (q (q (w 0xcec80a53098756 0xb4c75f82eea02b 0x2bdc24185b685df 0xf140168fef086a) (w 0x120e27984e109f2 0x122469084810b6d 0x12c20986430c1e 0x8740b6805916ca)) (q (w 0x13e41d584010266 0x15e2428056a617 0x1bd41b886c705e9 0xcbc1988edf05a6) (w 0x154c10a833b137e 0x34821b8c10901de 0x45dc5fb864307e6 0x171c6c044858e3a))) (q (q (w 0xe4424286fd0e9a 0x31a363c21d0666 0x2d9442480af24da 0x21ec5ab8c3304b6) (w 0x1d346c0866b0bb2 0x1b1c37a86f905ca 0x2be1d584010aa6 0x1b9c92c92f30665)) (q (w 0xdcc17a887b05a6 0x3b7c10e8037015e 0xfcc02b860e815f 0x191433492fc80af) (w 0xbd497192588d8f 0x10d4363874d06e6 0x5a44b7839100ae 0x1bdc27089bf0666))))) (q (q (q (q (w 0x22fc05786f30df6 0x10041b880ef0622 0x424007821d006e 0x2d5a057c5530206) (w 0x212443d89bf2612 0xdc405781c102ce 0x424007821d0802 0xdc2057c8b90206)) (q (w 0xbbc45c4371a02a 0x459c45a81cd1f36 0x22fc457887b25d6 0x3bc007821d06e2) (w 0x2bc90c81030212 0x4c2a057d219025e 0x25bc45c8b57172a 0xbbe1888dc50676))) (q (q (w 0x70445c8b571091 0x9c773816d12de 0x154c18882ef001e 0x138427186f70df6) (w 0xbbe6db83ab1756 0x1fc1db80570869 0x22ba1b8c21d115e 0xbbc1b8800f2046)) (q (w 0x138c37b8db70aa6 0x2bc0978bab09c2 0x2be44788b32432 0x102c26683cb184d) (w 0x3c6c2db84890892 0x322177c3ab0802 0x1c347a44371815a 0x302a363c75d1516)))) (q (q (q (w 0x40843a6901b20d2 0x2fde31191aa972b 0xe54605c7a11799 0x114c45a86c71f22) (w 0x15d483184351a42 0x154c177855b0afe 0x3bc4e982d5006e 0x2f34143914285df)) (q (w 0x21243d087a51732 0x156c1b890630a0a 0x116c21b8b95089a 0x1d347c884350c8a) (w 0x1bdc27088b500ae 0x13c474786f309aa 0xdcc5fb88af05de 0xb544c689d3038a))) (q (q (w 0x85c4b788bf1172 0xdc0b38169044a 0x3bc0818109001e 0x15e1a592190aa6) (w 0x1ae460f875720c5 0xdd415a84a1122e 0x22e4424887b115e 0x226c45f898d13a6)) (q (w 0x5cc03b807d00fe 0x15c00781bd006e 0x42408180ef015e 0x2a840b64057a432) (w 0xbbe5d584e31b6e 0xbbc03e834b02dd 0x486402b81bd02da 0x10d202bc88f015e)))))))))) (q (q (q (q (q (q (q (w 0x479a177c44908ee 0x4742550c1030212 0xb5418e843503ee 0xf2c2db889b0892) (w 0x44428385090ab6 0x13546db8553037a 0x2a845d584e10dee 0x223c02b9219015e)) (q (w 0x3e3c14587de80af 0x4747e48c1f20c6 0xb54695891709b2 0x2be4c689d304ca) (w 0x2bc224c11f189d 0x1e843a940af85aa 0xc6c60f81fd09fe 0xe4c7d58cf12296))) (q (q (w 0x263469581cb015e 0x15c45940af85aa 0x2a861b9883e80af 0x20845cac4bd0869) (w 0x154c3d985bf1ef6 0x15c5fbc1bd0f0e 0x48a412d4057a432 0x1bd438f8665189f)) (q (w 0x27b2747c74b0e9e 0x19145e54acb9596 0x3d266dc874711ba 0x20fc7c7c0ef17e5) (w 0x44ac5095015a4c2 0x6c1d691812032 0x20fc17c86ed05b2 0xbe2810c1cd13da)))) (q (q (q (w 0x3dd60e6883f1eea 0x1e82680c7df1a01 0x37b2834c0f501fa 0x15c45951438cba) (w 0x3a643798a8ea303 0x59c30985bf23fe 0x154c3c2924d0212 0x4b1c6738dab1f06)) (q (w 0x48648c088b32357 0x1d3405c91f8a303 0xccc95982e524e2 0x41a45e651d18b8e) (w 0x1bd438f8c4ea0d3 0x313e3a7874b0cd6 0x38c28f3c2d513d9 0x19741de86271d8e))) (q (q (w 0x47e607e8f909d8f 0x47fe17c82d9191d 0x153c938c4e109e1 0x258e0978962a5c7) (w 0x47b2975c37b18bd 0x46c70c52f381f2 0x35bc8d48770a5fb 0x414c45753098e36)) (q (w 0x1b741d58489095a 0x274c07784f504de 0x1a544c1891d06e6 0x153c12d84350cca) (w 0x1a5c9848f15073e 0x35bc38d88b72352 0x384c4148a3ca0a7 0x28f62a784e117a2))))) (q (q (q (q (w 0x226c985c3a52611 0x35bc8d45053a0a6 0x4c36829871b1c46 0x3c12987c0f91525) (w 0x4762782c65d0c22 0x167c1d883cd0a7e 0x1bc24f92510822 0x4c4637485048b3f)) (q (w 0x20e2989c1b523d9 0x1ba45b04f8f9f1e 0x46c8c54b6189aa 0x7ac6bd85e6a317) (w 0x10d41cf8e369af7 0x138437e4d339a66 0x199413786dca62b 0x1c6c1d38f14a62f))) (q (q (w 0x4c6e3188702a633 0xb5484b8b3d13d9 0x45cc38e8d20967b 0x289430551739b72) (w 0xc743768fc2a63b 0x114c27c531f83fe 0x4c8638d892d17a6 0x2a6e0ff8a9b1c8d)) (q (w 0x21fc46e909711bd 0x1bcc7a448939126 0xeac41c4f49a02a 0x1bcc32284f72647) (w 0xdcc3a5874f264b 0x3d2693080ef1e92 0x4c144c6844920d1 0x3ce44db532785aa)))) (q (q (q (w 0x40544f686f30dd6 0x1d2a79cc1cd0aa6 0x3ce41b98b5f264a 0x3ce62a9926101de) (w 0x428627b80ef2141 0x388a992c4810db9 0x163c34b53298ae6 0x2a5e0d88a96a657)) (q (w 0x1ece2a987b31756 0x2ce25f9cbf31989 0xcdc8368db70066 0x4aea662c10b05be) (w 0x6ba95dc8bf0aa6 0x121a996c0bd0afe 0x14242ad83cb017a 0x468c996532f8a0e))) (q (q (w 0x12c434c932f0222 0x3ac4db8663086a 0x154c37984d509c2 0x30d4185469984b2) (w 0x36dc37d86631c16 0x4cbe2a98bab1252 0x96a998c4d7120d 0x1c7c8f2919f1d5e)) (q (w 0x3abe314865d0de2 0x24a2999c1b31241 0x14e299ac821250a 0x1d2c332857524d6) (w 0x154c38e84e1136e 0x154c0859334a66f 0x3ffe7ff831ca673 0xeac2e886eb0b86)))))) (q (q (q (q (q (w 0x3dc07890ef09ee 0x46c0ab815b01de 0x4cf67d888b6a677 0x3dfc36e861d0cf2) (w 0x26dc38f919f1eff 0x4cdc21a8663097a 0x4cde45a8553115e 0x130c955814f0869)) (q (w 0x212299bc553266e 0x387e0d881b31c3e 0x468c99fd175001d 0x226c79a83352683) (w 0x14e40be8e1f2676 0x13844db86450aea 0x30ac14182250e3a 0x5f645a85531f7a))) (q (q (w 0x10d433184bd1efd 0x4ce4457886302fa 0x3ef461582bd116a 0xf220bec553266e) (w 0xd046db86fb17c2 0x3dfe2a9894b0216 0x2a3e2a98e13151d 0x6fc07c92af1091)) (q (w 0x218c2bf91d50362 0x22bc2a9888f17ee 0x3abe7579172a3ab 0x2d7490582db1429) (w 0x32bc0e7831d1f92 0x45ce08d81ff0b86 0x4abe2a9810b2641 0x32bc0e491732249)))) (q (q (q (w 0x7fc55951738ea2 0x3a4c4a5926aa673 0x3a4e2a9898709c2 0x49ae0ff83d31565) (w 0x3a5448e894b2539 0x4cee2be85b508ee 0x1a7c10d83f30c1d 0x374c26b8a12a687)) (q (w 0x270a509cfc31f52 0x270e2a9871b2536 0x13dc26a8f371809 0x39cc4e9839101de) (w 0x6c48f84c058236 0x154c5ea80ef02ae 0x47c689f84f69e6f 0x466a9a2c7512249))) (q (q (w 0x46c8388afb0722 0x4d2625585b4a68f 0x16d29a5c0dd021d 0x3ce4447534d896e) (w 0x4d4684a889aa69f 0x3b7a9a9c6f3151d 0x1d2c6c093558de6 0x3606180810d16be)) (q (w 0x36ac1888bf70691 0x4d6635e8ee0a6af 0x198c3658e6d0869 0x1b72365c8210aa6) (w 0x10bc74c826f0d52 0x1c7c80d8a8f0712 0x1b2c5af89b70de6 0xd24381855326b2))))) (q (q (q (q (w 0x1b2e9638dab0292 0x135425891970b69 0x465e2a98bab266a 0x4cd4736c4b11cd9) (w 0x154c6c053358aa6 0x1c46399196a6b3 0x2fdc4358c73a59a 0x2204462870311d2)) (q (w 0x4a6c74c9352918b 0x154c73748e98aa6 0x1c745da92e29cdf 0x1d2c2ec9354976b) (w 0x46ca2ecc55316be 0x3b7a8cbcee10afa 0x154c69091b31d2e 0x17662ec8f829d2f))) (q (q (w 0x2f4494e901b2515 0x31da76fc553130e 0x27b465783ad20f6 0x46ce2e181cd1466) (w 0x142a966cfbd1855 0x4d1e08d93470ab6 0x1f7205dc0bb090d 0x4a0478853538726)) (q (w 0x226c32286791306 0x3e246578fb10c7e 0x22d40e686ff0bd6 0x388a940c87b115e) (w 0x1c6c94088b72352 0x4cac93f52819ade 0x32c43454e379c6e 0x3ec4483883303f6)))) (q (q (q (w 0x6c6478799173a 0x27b417c86ed01aa 0x1104322898306e6 0x7348678a33195e) (w 0x22da06ac5c30ea2 0x49fe4478f9f2552 0x49fc44d91a919e9 0x22d444788af10f6)) (q (w 0x34ca67ad2811ade 0x46a467d86970a9e 0x241c18b890c8d2f 0x10b267dcb27122a) (w 0x29a42ce84930916 0x1e6c65e8183031a 0x274c17980190f4a 0x34ce16a914920c6))) (q (q (w 0x7344f69327117d 0x46ca93fc2d510f6 0x3ec437684d70d0a 0x158c4579281920e) (w 0x21ec3558729117e 0x209c5348c76a553 0x122c0c5818506f6 0x14ec2ce85a10926)) (q (w 0x4bc81083731d1e 0x22dc44d92190292 0x158c43d86ab0e52 0x4aa445782ed117e) (w 0x10b48b491b29d1f 0x4a0422083b10ace 0x237c4498a33219e 0x2aa4473918108be))))))) (q (q (q (q (w 0x3a3c43f88c31e92 0x33d4355872924fe 0x22ba449c8b505da 0x116c0104e8f9f3e) (w 0x2cc22dcd710dba 0x122442481bb057e 0x7a2cfc5a50b3e 0x1e6c0e783b100d2)) (q (w 0x14fc1e683d51016 0x3ed42a28191031a 0x122422d401f8b3a 0x212415f80b3003e) (w 0x1a4c2cf81b1036e 0x6460858fbd1856 0x116e12a82bf0041 0x32ec5e18af703e5))) (q (q (w 0x33ba2cfc25b05c2 0x2d422d859f0cca 0x127c0d886911092 0x16742d084350912) (w 0x64429d854f0aae 0x646394810b116e 0x39d257bc1b510d9 0x3d260388cef836a)) (q (w 0x418c447819110c6 0x22fc2b1887b1d1e 0x646457889319ea 0x43f40d881bb15b9) (w 0x484256ec10b1136 0x3fd461180f70232 0x6d40ae815b0b4a 0x223c56e886300e2)))) (q (q (q (w 0x22fc2b1819110f6 0x22cc4578cf51126 0x224e2a285a68323 0x1ba44ff4add8926) (w 0x42c0dd90fc99eb 0x45a607b8dfaa1fb 0x175c2098c790469 0x45bc3d081cf00d2)) (q (w 0x22d263cc809075a 0x138c6e541918322 0x1e928d9c4f302da 0x4b7c21684a700c2) (w 0x308c07c815d25ba 0x1862b185a51fea 0x1684647853b2495 0x418c0c592119fea))) (q (q (w 0x492e1b98d2b0802 0x49fe38d8e23116d 0x1124925855b117e 0x492e16a8f8913da) (w 0x24b41b986451595 0x2b2e38d81cd0e96 0x3d1434791af1135 0x167424488b70c36)) (q (w 0x1aac06a8acb0a76 0x48446478aa081ab 0x2d84283912b01a6 0x168429d926101de) (w 0x550c1cd1fea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,3173083187703512612868),(15,299473075657111427540825306303290205806610),(16,62871669684270893737582734),(20,66800826099900788803485832),(24,108312298430598),(33,314467601055266492132563820548),(43,628950013665689320725053964375),(48,2576143347552223279466818176286745),(79,5435913577717680563731221784428548),(87,314470925342898921741421453332),(88,539804728798110070748749037703),(92,8523413693230765957263),(93,8781650092566125265031),(95,131401304367238),(106,2854842515467903044444173862913516638382235689),(109,76473081297118850762317849),(116,1121523314164293729),(117,14161494171),(118,815204864639705113),(145,3172948079714691497988),(167,9335137992517053161673),(190,5192923329040899391451793896841303),(200,5192923329040899386944893586710615),(205,7674638251220450508936),(208,140204712976609),(237,10773389486384832880644),(239,9445872508401713119411),(261,88859811120683203371794438),(275,4058770141607484596265),(283,9408979020804251230377),(284,833265998501306502),(286,70427603671345663134802062),(287,140204511453359),(297,220455974060076),(326,30239925592079),(328,120960038019220),(332,105015844151468),(359,131953274978448),(360,1080987069898621072),(366,391843405895991315),(375,131406270963909),(387,9335137994713458876569),(393,4501446951832817950759),(401,9298019301845659697300),(419,136904768397465),(435,125908846542981),(436,119859586490514),(438,124258908332187),(439,563017031214342189),(440,7674566190327542120583),(453,16912982196),(455,1153058409375260853),(462,140200551833772),(465,77380661434328480975610037),(468,76774980719648480066453646),(504,8191322758109539254407),(522,72845455238512379174199438),(523,1049460773398061237),(534,224306412503116),(541,418877101442646084),(548,391843407506776071),(552,1153060606586691772),(557,72845455396146612939137166),(565,38387453479846891496267846),(567,968384434159108228),(568,572019280922140745),(577,68010194641375386232037509),(578,2821385952321448669247605760115924944408272958),(595,33853243727977340482420752),(616,1031423831812808851),(617,125357748822163),(622,1751949738842415122),(646,140203706269883),(655,53332421533776),(663,328789163828887577),(665,8560226109437932347527),(666,14698111124),(682,139103322218702),(695,4649007398023202455628),(719,20828717855859361617867446092591617619339355586612),(725,9335178524913900683425),(738,213861857525859),(748,9445872513349582594236),(750,1049450876786745509),(769,192970331111500),(808,980486898678163469707078221865),(812,901257829432690471489281269780),(827,77078319244940828349309135),(843,77380661434362019905634485),(844,626470505961019393814465708119),(862,9408979020804653916343),(867,626468994618899083486350974996),(869,42540427931314017563018960382043947033),(905,563003834994483255),(926,16846266557),(937,1000293939306824141793743487026),(970,213856219611140),(971,53332622934041),(972,216055242866692),(973,218254266122244),(974,75866773703903567129059420),(975,213858904293420),(976,222652312633348),(977,3318039),(978,224851335888900),(979,7748447747163028619411),(982,3350797),(984,3186967),(985,633901773564549394950024011798),(986,3252503),(988,101715093651496),(989,3350807),(992,3219749),(993,3252517),(995,3350821),(996,3186983),(998,3252519),(999,3285287),(1001,3350823),(1002,216057927548972),(1003,213861052039244),(1004,217707194990636),(1005,216060075294796),(1006,222105241501740),(1007,224854020571180),(1012,3350833),(1016,3350847),(1017,8191286718314249896081),(1019,3252549),(1020,3318085),(1022,3187015),(1024,3252551),(1025,3318087),(1027,220458121805900),(1028,222657145061452),(1029,217709342736460),(1030,1801492083522560018),(1031,218259904036963),(1032,224307217989731),(1033,33853465129440271045066768),(1035,3318097),(1036,216060880781411),(1037,2662693),(1039,3318111),(1040,1153060609002791112),(1041,3285359),(1042,54429382639636),(1043,486444288650321940),(1044,100615582834820),(1045,1031448572636463213),(1051,8449491581455825870908),(1052,486444289657053225),(1055,454900949786730537),(1056,140202833862860),(1057,8892371098750474723463),(1058,684626314707345432),(1059,8301967182756507205777),(1061,900799093062967305),(1071,1121498015665127448),(1094,53329870921736),(1097,53331683287072),(1122,42540427931314017563018960381238083671),(1140,77380587588826834210005192),(1155,463922444504809545),(1156,855785096552554646),(1157,69827377741886),(1158,69825297276990),(1159,110511187443849),(1160,1148536116574019782),(1161,463909248217432086),(1162,463922444504735766),(1163,314454301432251563378183651334),(1164,1071984270166614182),(1165,572025879736934462),(1166,1153061708313116883),(1167,110514140233862),(1168,328780366661992465),(1169,21103563454285419167940409969057349636),(1170,97926717973401010002231300),(1171,51682885394454),(1172,1153060608667254932),(1173,34088551882774),(1174,1153061709319864540),(1175,17114521753),(1176,1013428127551529110),(1177,115462211281029),(1178,138002199650437),(1179,127008962584740),(1180,67626274054214),(1181,136901614051368),(1182,101715094208552),(1183,1148557009912430812),(1184,141304224751712),(1185,141303955292256),(1186,1013420429359259801),(1187,1080948033208582196),(1188,60480052568134),(1189,120960373399705),(1190,141304358969468),(1191,141303955308668),(1192,1153058409375014952),(1193,990861195576475748),(1194,32988906012697),(1195,1148557009912299708),(1196,1013394038865428616),(1197,9408979012007419617453),(1198,17114325164),(1199,140204713124072),(1200,141295700902008),(1201,1148519072331514009),(1202,1153058407294869673),(1203,1148519072331612310),(1204,128101158518824),(1205,128099816112168),(1206,8707894651363880632489),(1207,101715093667880),(1208,101708449775640),(1209,4685909895568966672416),(1210,1040449725517078678),(1211,101712878960664),(1212,123709488251030),(1213,572017632124526614),(1214,69823915515782242878865495),(1215,101716972601368),(1216,123709152665801),(1217,1153061709319864508),(1218,122060220735623),(1219,1148557008301686972),(1220,1764772674006149489202814628544516),(1221,9334881263145949929620),(1222,30240126828564),(1223,626473224678613065226743316512),(1224,136902688039081),(1225,9445872508951536042172),(1226,3320765255823988736044),(1227,98416291004548),(1228,103366442524819),(1229,12147925126),(1230,1139536614974398628),(1231,14765711508),(1232,855784545856987271),(1233,454903698095767557),(1234,9445872497403912134830),(1235,833250047327371304),(1236,75264155684704446714396840),(1237,105015844151461),(1238,118211594494087),(1239,572010484829126688),(1240,100617327526020),(1241,9334881264245931319446),(1242,1148557009912398008),(1243,9335178533710866424028),(1244,1153060607592603709),(1245,123709488152726),(1246,69825498669118),(1247,950360688727212182),(1248,9445872500154973159629),(1249,77380661434356521475252377),(1250,572019281996005438),(1251,8523301086745796616327),(1252,69822882502625414171771012),(1253,119860861976724),(1254,328785314934104086),(1255,990906826919321608),(1256,68727664812085),(1257,32989040254996),(1258,130306960736462),(1259,4169419074803425943564),(1260,1017935026519163058),(1261,10268876934),(1262,905307647808536721),(1263,574464933982412659306904363028),(1264,130299712094256),(1265,1044961022799282285),(1266,14899929238),(1267,14430011540),(1268,69827377725500),(1269,141304358969440),(1270,454896551270432809),(1271,628941247698974383220416757902),(1272,900782054391398432),(1273,1044961022799585444),(1274,1017933926738911410),(1275,68723033915428),(1276,68725651243059),(1277,1044962122512277637),(1278,105007051849766),(1279,572010484829143110),(1280,508960090515644448),(1281,83023128215684),(1282,38085295888482371839295534),(1283,33854018585810625662386222),(1284,121502545199184),(1285,108307264643142),(1286,34088551882790),(1287,1153061709319880926),(1288,88517196365904),(1289,18777434771313657467564969080142217220),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,139100905971886),(1293,77682818845547915690410132),(1294,454892702644117542),(1295,114912320364612),(1296,70126220757660545743331415),(1297,68725986951200),(1298,91812912316438),(1299,76171182117838041390874757),(1300,563012082606932016),(1301,32989040255012),(1302,563012082606768164),(1303,828762948898160788),(1304,9335097462319832735945),(1305,463926291520200745),(1306,828762948898046100),(1307,1126024165750956215),(1308,8560226109437798129797),(1309,9408961004756541432034),(1310,77380661434344973582803097),(1311,1139534965237235890),(1312,508960090381426720),(1313,633898146676441616215547707565),(1314,9445818464106941382829),(1315,1148554806459515033),(1316,140204578291884),(1317,508960089106333704),(1318,4169401049959085973529),(1319,360328107062009881),(1320,1080973868242026521),(1321,30240126844950),(1322,4685909891719534927897),(1323,594266229667752448791673356313),(1324,563017031214399533),(1325,436889299586457625),(1326,83015275585544),(1327,508960090515308561),(1328,114905475416096),(1329,184665178586136593),(1330,328801260268757017),(1331,8892402627796626964589),(1332,572007736318550042),(1333,563017029805252677),(1334,9187519001181518635156),(1335,846777897297813668),(1336,1040433780048076967),(1337,1010197459621102680942528020553),(1338,1121496924677243028),(1339,508960089106333764),(1340,495452588020785190),(1341,4612194984565687418948),(1342,88512363921416),(1343,1157565308677881968),(1344,77078356174455570743861416),(1345,828761849185280148),(1346,1121499673590669476),(1347,1121500773102297238),(1348,62127776047141),(1349,69825297104947),(1350,391858252256043033),(1351,9335079445721226248392),(1352,140203706245310),(1353,328785314934104084),(1354,247715573369208839),(1355,88520685461526),(1356,1153061709319880894),(1357,631425893781112969947026628630),(1358,238708374114467845),(1359,328780366661976069),(1360,42540427564840239660691293481608749088),(1361,14093623317),(1362,139103053660364),(1363,139102315462804),(1364,16980353230),(1365,14161068164),(1366,140200014946457),(1367,391851654179504150),(1368,572010484829044758),(1369,391851654179504153),(1370,108312969494662),(1371,1044961022799282309),(1372,136904768413877),(1373,47833453846550),(1374,1148555359906676919),(1375,454892702174330888),(1376,66498852845351173483995206),(1377,563000534983155732),(1378,68723033915412),(1379,68723033915417),(1380,138542022279193),(1381,77380661434345517834739753),(1382,68723168157721),(1383,4685981954812607651913),(1384,121502545084448),(1385,29139205824534),(1386,572010484829044787),(1387,69827377766453),(1388,572010485164728352),(1389,436900845800595473),(1390,53331481927712),(1391,139646366130229),(1392,10201341985),(1393,3726571094801937383449),(1394,9371909852130196578344),(1395,137454121574547),(1396,2576106208444350366860598569017353),(1397,127005875298344),(1398,127004800630824),(1399,67623992074260),(1400,136901614051380),(1401,136904768167988),(1402,1139534414272954502),(1403,1035911484024823841),(1404,136904768413849),(1405,495452589698629654),(1406,136904768299161),(1407,8892267488468502978696),(1408,62871669684270893267820686),(1409,563017031214735452),(1410,572024230469492830),(1411,8301940165559205372040),(1412,1044962122512515238),(1413,1121523316177813670),(1414,77077544414117043620905126),(1415,1013428127752904902),(1416,118210789040275),(1417,14430027926),(1418,247606143699950350403966746630),(1419,1153061709118447799),(1420,60480052568102),(1421,136904567234744),(1422,6789203529133858168855),(1423,7342632904285098229892),(1424,55617266090229096805867612),(1425,1144046262788087982),(1426,38387490413869084560539692),(1427,463922444504735782),(1428,8781695141208258961583),(1429,136904701452472),(1430,495452588557656105),(1431,4685981958109665878057),(1432,828754151395762311),(1433,572019281996062758),(1434,6789217068524942598277),(1435,67627347927110),(1436,828761849185206425),(1437,9445746396615486808224),(1438,633901773896041289189075361833),(1439,69827377872990),(1440,9445818456959444705440),(1441,1153045214095081632),(1442,9445818456958974943392),(1443,563017031214735420),(1444,1071983720075149383),(1445,576949881706115761722038304918),(1446,13154549853),(1447,120956212289669),(1448,136904701681848),(1449,846777897163571353),(1450,508946894630821896),(1451,508946894631018513),(1452,8892402600856377409681),(1453,1040432681274720431),(1454,56630687752199),(1455,1153060608667295932),(1456,990873288660639780),(1457,9445872513900143747260),(1458,1044962122310688903),(1459,115461875736729),(1460,572025879736934494),(1461,1153061708313157822),(1462,633902378470167534939766292628),(1463,108307264643080),(1464,1022418282630906004),(1465,118210654806169),(1466,69827377856604),(1467,1085494519158849702),(1468,360328106927792145),(1469,8523224525002509566087),(1470,9372026932528314458153),(1471,495452589698654246),(1472,138551150108844),(1473,8449437547608159715461),(1474,1076461478293684399),(1475,828762948898250902),(1476,572019281995890736),(1477,8560329696077853819015),(1478,1148541614467727510),(1479,55617339958271283173154839),(1480,55617339886213690410459230),(1481,572019282331623472),(1482,1085491219885859022),(1483,77681785940469776760602760),(1484,508966136420106257),(1485,56631627399206),(1486,463926292795432998),(1487,1080961229026295973),(1488,8781650092015966797969),(1489,8117472710526579810452),(1490,8892371098750474584199),(1491,1121500773102297223),(1492,38387564200843729929953321),(1493,139103322128532),(1494,8892375604550803497161),(1495,1071984270167023814),(1496,131944684003345),(1497,131951059410985),(1498,9445872504553489531099),(1499,69827377872958),(1500,9445881516150320775340),(1501,279804977723820953424692953092),(1502,9445881516150925017260),(1503,77380587570812985120686244),(1504,1153061707238981804),(1505,125355601207437),(1506,18135842856281025699545094),(1507,1085493419378811016),(1508,68915560935102388437680265),(1509,486444289120182313),(1510,222105442885678),(1511,77380144857964065217847501),(1512,1153061709319733421),(1513,77380587633869427754893516),(1514,9445872508401713160340),(1515,1148555906038276244),(1516,828761848245551251),(1517,1031424932129742981),(1518,1022421581300048025),(1519,299473075900492913028457381847289347358724),(1520,828761849185247365),(1521,1139511323186765972),(1522,63777626210742464689619076),(1523,9445818456959444811983),(1524,1148550411231920335),(1525,990891434092576900),(1526,633901773896658357116427010258),(1527,9408979020254294057170),(1528,508929300297359377),(1529,633901772789718577763843211365),(1530,4612194980714644938793),(1531,139104395993241),(1532,846777897163571333),(1533,563009333827960868),(1534,508960089106317320),(1535,508960090381459488),(1536,1080994217999302821),(1537,31131979875570177766735876),(1538,42540468506030397138876679232380379161),(1539,1787959290313760772),(1540,4685981958111746252841),(1541,2250741493062791380996),(1542,1837530776884428881),(1543,1026935627428962436),(1544,508967237811044429),(1545,138003139313814),(1546,17593863831557),(1547,495452590638030889),(1548,968371786755506323),(1549,37480722248671019093557292),(1550,15089621313624238792708),(1551,47832917008403),(1552,34088551653395),(1553,69825498669088),(1554,1148540514956067020),(1555,7305671852795540676743),(1556,45633893752854),(1557,9445872497403442348204),(1558,7674777876553801015436),(1559,118207634522244),(1560,14429642884),(1561,13221855373),(1562,1026932878649893029),(1563,99515802730630),(1564,463924642386993193),(1565,463926291654434857),(1566,7674777890300112208007),(1567,1148557009912176828),(1568,1148536116574019785),(1569,139102315454665),(1570,120960373399685),(1571,14967038156),(1572,222652782518278),(1573,572019281996062790),(1574,69822679752751),(1575,633901773195632533371029479574),(1576,15090008677071282683943),(1577,17114521750),(1578,17114521783),(1579,563012082607079492),(1580,572025879736918076),(1581,175375997321260),(1582,567488191557648428),(1583,567488191758975020),(1584,68727664902241),(1585,99514258472984),(1586,118211393142934),(1587,68725651243067),(1588,8389361723),(1589,572024230469533775),(1590,508963389318750249),(1591,69827176046639),(1592,69825296998447),(1593,42540427911502140197607248055096385561),(1594,74960337607122626161082516),(1595,37480832969667857997201452),(1596,8214682929137367047065519568265234),(1597,200666912505932),(1598,906210496653181138927253831726),(1599,167679415926828),(1600,4132331908230449299472),(1601,486444287844851717),(1602,69822948237350),(1603,127008492937417),(1604,981902929958609095),(1605,178671847522308),(1606,2804229396311381688324),(1607,2804229396311583113222),(1608,1148557009375576286),(1609,1153061709319749815),(1610,14899929111),(1611,115461875736723),(1612,109957673000977),(1613,1139542110049312935),(1614,1035888394213187625),(1615,118209782145156),(1616,167681563672652),(1617,80274080784516),(1618,30239858483222),(1619,247725470584791078),(1620,68726255394893),(1621,14967038078),(1622,56631425687559),(1623,59380540940324),(1624,463924644064911433),(1625,463924644199129120),(1626,1459210814321369092),(1627,77380661380308928101482672),(1628,59380540940356),(1629,6567824606745649446964),(1630,14610393316863263711264),(1631,55531578957860),(1632,27203708975691972105781252),(1633,968378385771675814),(1634,76472970819333440476086425),(1635,69825297104955),(1636,141304359002224),(1637,141295700902000),(1638,3726683708984293662752),(1639,1071983720276877513),(1640,120960709066900),(1641,1153060609606778989),(1642,572024229194244175),(1643,572024229395554336),(1644,68726255132717),(1645,563009333827764284),(1646,247720521641435143),(1647,22542538678277),(1648,631425591586668718407550746814),(1649,454889953395154949),(1650,127008023060630),(1651,1139547610426384532),(1652,75868618400834982125486167),(1653,90716957876292),(1654,314470623664994976676645617668),(1655,436896996301938696),(1656,69826370846779),(1657,1135030266031128724),(1658,572011585011900486),(1659,77380144848943668064821359),(1660,8892262985418631422092),(1661,4685936917166730846263),(1662,855784546460033047),(1663,33853944789827131569438764),(1664,33854018585804027250196524),(1665,68725651497020),(1666,454917442997919749),(1667,8892375605650314944687),(1668,1148557009375109293),(1669,360328106927792153),(1670,252556090025577527100190015492),(1671,1148548762098712766),(1672,968389382095954055),(1673,9445881521098123042988),(1674,122060220711062),(1675,454903699236519941),(1676,56631627382820),(1677,139103053758670),(1678,463901000940683272),(1679,563017029805285453),(1680,125908712800453),(1681,8191322725117680476198),(1682,1085487370991157449),(1683,132505782591689),(1684,1026936177184374916),(1685,454893802491289620),(1686,138553499295951),(1687,9445872508951535780027),(1688,122610177990860),(1689,314466089897991983743042510901),(1690,108306794856456),(1691,121502545199136),(1692,68725987065888),(1693,77380661366798129219485894),(1694,1153061708514443436),(1695,1824027674583752780),(1696,1783495277937418316),(1697,436900846203641888),(1698,1148557009912430780),(1699,140754200436967),(1700,140204444623080),(1701,122602056712224),(1702,9408965499558397796542),(1703,8855446076609772716231),(1704,563003284902903825),(1705,999917328870326343),(1706,999917328869679127),(1707,950362887817699476),(1708,118210990350469),(1709,1044947826981871749),(1710,68726725247067),(1711,118211594543305),(1712,70126220951332925597876358),(1713,1044949476249747589),(1714,1080995317645164735),(1715,83017289097254),(1716,1144052860663341242),(1717,4685981960860659916841),(1718,1040453574142902404),(1719,1153061709319905485),(1720,8892267488468502978700),(1721,1148557009375445173),(1722,6493974569610130817159),(1723,896272957474005033),(1724,564557484106133333718791667844),(1725,584376917884796147473245946029),(1726,1144046262788169902),(1727,563005485335814217),(1728,5192923325111779774718509143466133),(1729,108308271325257),(1730,463914747386470468),(1731,12027664488512367419431),(1732,2089231806845254059076751080964100),(1733,56631426162767),(1734,32989308690452),(1735,98414478770258),(1736,14462814868921438027822),(1737,7674638256168252850309),(1738,77075810226508335091646633),(1739,140202431144134),(1740,88255311515560969450618884),(1741,68725651431484),(1742,1076486768202145926),(1743,633902378359536630985406341254),(1744,123709890871500),(1745,15101305038),(1746,68725987065881),(1747,8744788136213368578196),(1748,828762947890700311),(1749,139104932864184),(1750,140204444491960),(1751,1035950524204638342),(1752,563012083211083824),(1753,905324692319240345),(1754,1157548812446998676),(1755,139103322013844),(1756,9445872513900143747292),(1757,5192923331761425261500518847054021),(1758,846777897163423897),(1759,6789217058628868055173),(1760,4665486586532983400160371099746452),(1761,123709488251033),(1762,6789226075723727536263),(1763,6789217058628868120709),(1764,139104932995256),(1765,905307647540011140),(1766,8486470663288422318214),(1767,1035946125218201747),(1768,101165338599559),(1769,508963389319012425),(1770,7932928701997742358663),(1771,1049447026616762533),(1772,828750302635262087),(1773,68915560935102388437721220),(1774,68915560935102388437680260),(1775,76473782494107423842164917),(1776,120960977502356),(1777,103912372674652),(1778,140202632241263),(1779,8892375604550803300525),(1780,572025879736918108),(1781,9187550532977523703905),(1782,1085497268072390820),(1783,1153058409979617464),(1784,1121526065091354820),(1785,9187519006128649724039),(1786,1121527164602982497),(1787,423386199232012313),(1788,572024230469419087),(1789,1842020078028251140),(1790,232759931426677612220204130308),(1791,563012082741321796),(1792,8560329699926614810820),(1793,14765711556),(1794,571983915489803958286568579094),(1795,125908847050953),(1796,508946894630887441),(1797,66498336498684085033828500),(1798,114906549305392),(1799,118210789040263),(1800,1126026915805282482),(1801,14765670533),(1802,53332488618009),(1803,7268863942938726662278),(1804,53329870921750),(1805,1153045214564941977),(1806,9445818456959444811977),(1807,76473450434700800017309721),(1808,8781695141208057831625),(1809,9445881521099398504670),(1810,48362678163893034976591940),(1811,9445881514501254799550),(1812,9445881516150522241214),(1813,1148550411231821977),(1814,8191295734861366821014),(1815,70126147096801536703266948),(1816,125908175888532),(1817,1153061708313141311),(1818,8560329699926145007752),(1819,1153061708514320556),(1820,70125593482758460514418760),(1821,1062977070777835684),(1822,118211594543254),(1823,9187325324955051303060),(1824,140204444623049),(1825,69823804758733514997424190),(1826,6678482547142590365841),(1827,1148557009912316094),(1828,140754200355017),(1829,14094540948),(1830,1148544913002610895),(1831,15101255833),(1832,140754200355045),(1833,123708817047700),(1834,140204444549345),(1835,1153061707440586897),(1836,14899929286),(1837,122060220809351),(1838,122060220784775),(1839,14899929223),(1840,628946084066479763374172848263),(1841,1040453574143393927),(1842,136905372795105),(1843,9335137996365948010660),(1844,118211594215559),(1845,1153045214429700177),(1846,1153054010859290831),(1847,9445872513349582594196),(1848,77380661420845722727334094),(1849,391847256133115929),(1850,391843406298685448),(1851,8449491560009442959410),(1852,81917643235378),(1853,139102650998985),(1854,8560329692229227577479),(1855,138003609215111),(1856,123709488177287),(1857,68723168157716),(1858,125908846977172),(1859,1031445274437263513),(1860,9445881507354093740240),(1861,623994324093648022934819766405),(1862,125907571474579),(1863,7379161555776615931945),(1864,1013430876330598560),(1865,9408979012007352434841),(1866,1153061706366836926),(1867,9445872502354197823694),(1868,140754468610253),(1869,1153045214430625945),(1870,1153045213625295008),(1871,1135039063399170237),(1872,122060489285767),(1873,136904701313193),(1874,140754199945369),(1875,1040449724912705683),(1876,81917643251765),(1877,1044961021591625926),(1878,1085493418707771593),(1879,77380587638373577205186729),(1880,8560329696078257004680),(1881,4482927568032689358721454687002760),(1882,64987400661665223802036359),(1883,69521425950599287018160262),(1884,7416419872882147139732),(1885,120960708944025),(1886,125908847091913),(1887,824256599484973119),(1888,122060489285782),(1889,828746454143139973),(1890,122060220588185),(1891,1139543212245459092),(1892,8892375602350102446216),(1893,21103786597936816965403925563062820884),(1894,125907571515539),(1895,7416419880578728534151),(1896,1148518522240155798),(1897,9335137994716412084412),(1898,1148557009375502556),(1899,13503584177088541343783),(1900,1139547611097530552),(1901,136905372786872),(1902,8560226109437798326425),(1903,77380661434356521609470132),(1904,140204713017569),(1905,8523224525002509721750),(1906,1013411083510292628),(1907,887310291930628229),(1908,1121522214787014809),(1909,77380587539282837779161236),(1910,71335072983970160288530573),(1911,846777347407683732),(1912,1031424932129874068),(1913,936859236700397701),(1914,6826115028381251993623),(1915,423386197419933718),(1916,1144046262788145329),(1917,5192893616968946864281896246386884),(1918,1837528577726980174),(1919,9408924972660920205478),(1920,38386715538020300621275180),(1921,71335183677961894102401192),(1922,76473450461726243993059496),(1923,118478530806414892184436742),(1924,1040457421293019305),(1925,4612235519709502054470),(1926,99516138307731),(1927,123709689569481),(1928,9445881522748464226476),(1929,887249263464357913),(1930,9445872513898734149806),(1931,2535603286540910613948541442342918),(1932,855784545857093785),(1933,999912927468396679),(1934,563017029805056045),(1935,70126220505415531538866201),(1936,999917328065290393),(1937,8449626711987856973988),(1938,16617114660564635238629881849370001412),(1939,563000534513369133),(1940,631424986754742959874925396121),(1941,391858251249369095),(1942,12027736547755672788998),(1943,572010484829143062),(1944,121504558719036),(1945,563012082607030308),(1946,100617462030469),(1947,633902378470248623925266423830),(1948,77380587593328776247156777),(1949,68009751991575211039375496),(1950,436871705521192977),(1951,1139534415212748953),(1952,950360688592978068),(1953,125908511432852),(1955,1256566424953634897),(1956,3579060203603099983897),(1957,6789217063576670486673),(1958,490936345016475718),(1959,3320801288470640820242),(1960,1148554810352271544),(1961,1130525566690705558),(1962,1004372544080191591),(1963,572025879535558743),(1964,13745237663752),(1965,4848070369274782622717381442863238),(1966,574474002033391393988452622470),(1967,131399223705680),(1968,3468379737510098706453),(1969,1031445275041407124),(1970,8560329705973458739335),(1971,8560320698774741164228),(1972,423386197419933721),(1973,1148554810352263394),(1974,136904567087273),(1975,1139547610023387289),(1976,34155954870289455863111705),(1977,138003474841748),(1978,990847447385677865),(1979,7674633757517434462344),(1980,7416352313939464470676),(1981,1153045214430617760),(1982,4685909891720273322016),(1983,626466576952074130418507784345),(1984,139103322169492),(1985,139104932921569),(1986,14429642806),(1987,1080994217999040653),(1988,463926290647785513),(1989,1787970838340345860),(1990,3320765255824928448516),(1991,66498668197759851270840341),(1992,454892702778163205),(1993,463893304023654407),(1994,1148557009174143198),(1995,463901001544704022),(1996,132503030849552),(1997,454892702778335252),(1998,139104932995253),(1999,3800484190580187258921),(2000,140754199961781),(2001,436889298781020182),(2002,3800452665381587591190),(2003,47833453633555),(2004,463918595274121235),(2005,33539064520742),(2006,56628540219439),(2007,495452590436966473),(2008,495452590638293065),(2009,66496380706909224848916487),(2010,66496380738436621734060102),(2011,391843405828882440),(2012,8560302670631463428232),(2013,1148557008368713906),(2014,9445872508950931742893),(2015,423386199231766547),(2016,4649011904371877331020),(2017,463918595878494230),(2018,53327991848980),(2019,120960373399686),(2020,47832447107091),(2021,13503584176538181550119),(2022,88255274414892394825711620),(2023,53332488618001),(2024,68725986893841),(2025,68726725287996),(2026,9482775003198496850098),(2027,1148555359436914863),(2028,110016824881920224040419396),(2029,1148557009912447198),(2030,62127776063527),(2031,572019280922157135),(2032,307043285955912527111399260236),(2033,9372081033455855206584),(2034,122060220211335),(2035,69826371084375),(2036,572017629976780822),(2037,30830486416546749686530052),(2038,38386900045993434027507756),(2039,123709689569425),(2040,140204712927415),(2041,124809335308436),(2042,53332622811168),(2043,139104932995304),(2044,2190750330704319398414422263578668),(2045,508962288599408688),(2046,2576140873486050001007670894960677),(2047,2068941968090061800866585428148228),(2048,463924642588180487),(2049,69822882498114115143999575),(2050,9334899278644440801430),(2051,8892402627796626940069),(2052,21762140573662811898560516),(2053,17531416839961858464342022),(2054,508967237542551600),(2055,495452587550883862),(2056,572013781216305199),(2057,1153060608667254963),(2058,633901772789718529926966452265),(2059,824258249356419222),(2060,572004986935435337),(2061,12685050031),(2062,224859053506566),(2063,1783478785128718412),(2064,172882053656833598018851055430945588191256),(2065,120959769190533),(2066,990906280721301637),(2067,990907379897245829),(2068,1071983720074371111),(2069,454892702644117512),(2070,589329282504743889796995547270),(2071,572025878663061566),(2072,963883583378350217),(2073,1148550411634647206),(2074,1071984270166999175),(2075,3210062261837581459476),(2076,30830929165428868883472390),(2077,463904850171043881),(2078,828750302635253896),(2079,27204041026120537960800260),(2080,463901001410486280),(2081,29017540449518823783596048),(2082,1035949974515990728),(2083,37783101318059662709833774),(2084,463901001746030614),(2085,3800452665381587591193),(2086,896286152419237989),(2087,216195324652494865),(2088,3800277003554703745041),(2089,77380661434357071364153397),(2090,1071984270166507591),(2091,851250156950921317),(2092,72846303851795110653861975),(2093,3210048751038498021398),(2094,3726571094802407170065),(2095,549493036447842323),(2096,1062975421308764293),(2097,51682885427219),(2098,819750800968704151),(2099,968375085223272584),(2100,274748717414916102),(2101,100617461989529),(2102,8412539555860442194052),(2103,70126220505421030774784055),(2104,391851654649405465),(2105,139103322169540),(2106,139103322169477),(2107,8191322743814277611670),(2108,10773132750418941878293),(2109,55531914371117),(2110,8560104494653659881605),(2111,31131795439656287464644612),(2112,3800452665382795665449),(2113,161082346160172),(2114,17531343052985563626119172),(2115,51682885550131),(2116,328789163828871193),(2117,201764276387884),(2118,38085295888475773427105836),(2119,4501446958981254275122),(2120,1035941177416278183),(2121,34156250045217882449068076),(2122,140754199961753),(2123,486445391383273513),(2124,4612194981816908029993),(2125,69827377856572),(2126,38387564200843729929953305),(2127,255045269358156281734655688708),(2128,633901773564567414846697013301),(2129,4685981958111746515017),(2130,1026941675414061256),(2131,941292458992803865),(2132,454917443333464069),(2133,2048766033420227623070914335358982),(2134,4685981958111477964848),(2135,34156176249234388490338350),(2136,9932873797),(2137,508960090381426713),(2138,1035941177416278159),(2139,1031448572636012581),(2140,17531453733450004876681220),(2141,563003286044237904),(2142,247715573369307155),(2143,68723436593188),(2144,314470621930798349222781698064),(2145,83019436843090),(2146,572024229798355023),(2147,1013430876867526816),(2148,572013783632502857),(2149,33853944789819433645621292),(2150,25993897608793307228454916),(2151,463926292795170823),(2152,436891499951816712),(2153,6815127335798129937043953392230409),(2154,283753167957860360),(2155,143617668984422448746939432964),(2156,68726725271643),(2157,30830818381368988665061396),(2158,15053106176229332729888),(2159,68726724976693),(2160,270245118055981061),(2161,15101255830),(2162,15101255863),(2163,27203708975711765798461486),(2164,596756922851208703378961391785),(2165,62129789599789),(2166,454907547997511750),(2167,391843405828792327),(2168,743162665576996924),(2169,30829748429675369062522886),(2170,563017031214809165),(2171,1787949394239234054),(2172,7268845915344198598789),(2173,574473998380395573308752715798),(2174,8412539555860442194065),(2175,67627347927078),(2176,572019281996005414),(2177,508950742586228783),(2178,14647106637931078631428),(2179,56631426015279),(2180,108311089848390),(2181,6789194545579405934629),(2182,508950742452011053),(2183,508960090515800137),(2184,999908529421893767),(2185,391835709247488007),(2186,319781964573900807),(2187,98531217785703672605704233),(2188,62128782958640),(2189,15089828495700107870212),(2190,123616465476733266517180420),(2191,572025878461669447),(2192,67797240130366780028640221297373675526),(2193,1148550411634614455),(2194,139096677417014),(2195,70126220505421030774726681),(2196,105011884302446),(2197,391858250309730311),(2198,906210194089666827543739220014),(2199,76473265944723366846775390),(2200,815242802086527030),(2201,68726724984891),(2202,1153060607726960694),(2203,1819484489450373164),(2204,2089311044680134223620899460161575),(2205,8560329705973257527431),(2206,76473007712831483432599684),(2207,116004785676310),(2208,1837538475210555468),(2209,1139543212379906212),(2210,490917101146767368),(2211,9335083949869669654692),(2212,423386197420032007),(2213,69825297096763),(2214,1148550411634647238),(2215,3763586205431351590988),(2216,1783487578738401321),(2217,75264229494182245739954328),(2218,9335137994714801275044),(2219,68726725247027),(2220,141304224686176),(2221,123314603001751481291939888),(2222,37480722248671019093499948),(2223,141304359002208),(2224,141304223744096),(2225,1148557009174118454),(2226,1153061709319749686),(2227,29140078370836),(2228,1842020078028251157),(2229,77075810226509982814887959),(2230,391858252256043027),(2231,391853304319385607),(2232,247727119852232742),(2233,42374274095081010997535841344859480089),(2234,855785096552456327),(2235,9261310487120478986302),(2236,1085497268072390852),(2237,123615875099843272185790470),(2238,626467786025566774630070681732),(2239,807160482324201356930176049158),(2240,9372085527155850346583),(2241,906210194089666827543739220009),(2242,84122774061188),(2243,69827377356839),(2244,237713202851774116047855476780),(2245,3579060193706555678737),(2246,1153061708313157854),(2247,563012082606833700),(2248,88859848212345678522023959),(2249,563000534983155748),(2250,391858252457369607),(2251,9408979014206778761434),(2252,1153061708313116847),(2253,1153061707239112815),(2254,1040457421158785193),(2255,132503634845865),(2256,1031427681043259561),(2257,12819292332),(2258,76775239046128054444212326),(2259,79172421296209),(2260,17114587340),(2261,1139547610426384537),(2262,9408884439714383716527),(2263,633902378027517761154866208951),(2264,8818584112558756855958),(2265,66498336390582298934935684),(2266,114903864606728),(2267,7305698876042773708935),(2268,9408979020804250853545),(2269,1040432131384615062),(2270,596756922297743321426035941526),(2271,626455393059973521956687487112),(2272,10847144917140509089798),(2273,76473819401112418329657513),(2274,100615448477828),(2275,12282159236),(2276,100615448576132),(2277,572024230469156911),(2278,824253301151547545),(2279,328776518169952263),(2280,23112570688101369780689708677646502398000314450070),(2281,490925348289396781),(2282,9335137992516180705460),(2283,572019282331172911),(2284,2048746225472978488259036617703428),(2285,722987208043732522256977526788),(2286,162184005533772),(2287,222852783928999253625931096070),(2288,1747451636101980164),(2289,222660030251014),(2290,9335097462319832473769),(2291,454896551404675113),(2292,10268893316),(2293,8892375605650314879142),(2294,391843406298685460),(2295,123710025187532),(2296,8117450179329336729622),(2297,617055276256231441),(2298,490934695480574020),(2299,9335178533710396661980),(2300,55528894382085),(2301,623994323909329235073576566948),(2302,29319956398883712532529156),(2303,188188649182051792399852929030),(2304,364833905914200072),(2305,572024230469533743),(2306,391835709717291015),(2307,463924093772226582),(2308,495452590436704303),(2309,508963389318815791),(2310,279805279438555332391464910852),(2311,62129655373872),(2313,1085493418036633764),(2314,109407715909714),(2315,70126184003803232857030790),(2316,1139537711398584407),(2317,77077839584549018143350918),(2318,636378257737113081443870122134),(2319,21103766303147813216090663786872250390),(2320,136904567095465),(2321,567488191758958631),(2322,38083487882363923601915926),(2323,1085491219885859020),(2324,1040432131183337622),(2325,9408979020254092533908),(2326,9445818456959310471328),(2327,9408915964911775596741),(2328,6789226075724599992467),(2329,17115798362061032546993464388738154519),(2330,31133160660864922755940356),(2331,255033179546521786635035754500),(2332,1071983718196207782),(2333,30225285519868054475153412),(2334,1085494517682479270),(2335,1153061709319823535),(2336,9445881522747860566197),(2337,15089828479207433445385),(2338,72846340961463739788607638),(2339,76473745605057998487994392),(2340,495452589698260999),(2341,348491185450966089011711473010913657135145),(2342,1139547610426384585),(2343,455617247499249268558897274962),(2344,436889300593090577),(2345,9187527987482803634230),(2346,1153061709319626942),(2347,8523301086194295775367),(2348,2213848004916915896326),(2349,122610379243724),(2350,139105066926284),(2351,77380587588826833874436300),(2352,77380587498685011130130452),(2353,1085494518957596873),(2354,139104932995124),(2355,8560320698774204096645),(2356,8560329705973257265287),(2357,3800421132487614603289),(2358,8560329707621518287023),(2359,76775645027646455489609894),(2360,14765744324),(2361,22541666254865),(2362,572019281996046430),(2363,72846340961463739788607511),(2364,1121523314298626201),(2365,8523242539401220399236),(2366,7674732831760427630725),(2367,9445881522748665872486),(2368,21104009729206094655926453907719888937),(2369,1044949476248707141),(2370,1139543212782469326),(2371,810742502202318983),(2372,71335183677961894102442152),(2373,77380661434356521609183406),(2374,1153061709319430239),(2375,1153045214430617801),(2376,828762947488784520),(2377,1121496923267866760),(2378,1031449124270817376),(2379,2576014589999930154452790685089798),(2380,564563529583925776382690467982),(2381,77380587633869427754893521),(2382,105016045502636),(2383,270245118056177705),(2384,9445881510652762808527),(2385,328789163828887559),(2386,8560329705973861367943),(2387,689131017068421252),(2389,1153060607929049296),(2390,2292135137996457148764911801876486),(2391,633902378470248623925267701913),(2392,860244157368016937),(2393,1130507972356915350),(2394,77076363633336894583283847),(2395,8560226109437932413063),(2396,508967235126427693),(2397,1139543211976859774),(2398,9408879922918737887377),(2399,38085258954455229361668140),(2400,238718270792957957),(2401,5903647236803349586053),(2402,1148554809681158351),(2403,139104932995303),(2404,76473745614119079718666312),(2405,5132046386947294934277022154915976),(2406,9445872508950931742894),(2407,1153060608063275196),(2408,1040442028197036164),(2409,51683154124822),(2410,824256599887757462),(2411,8855198339041673674776),(2412,69825095983126),(2413,29139474219027),(2416,1067408640581115924),(2417,16980336836),(2418,9335097428777613656104),(2419,626472924070994128539286405288),(2420,109414628007944),(2421,567488191759032366),(2422,1044962121304055943),(2423,119860593500357),(2424,1040433780786299047),(2425,391843407708028953),(2426,900742467610157076),(2427,77380144830941916288123055),(2428,120959433744517),(2429,1044961022799741061),(2430,436896996302168089),(2431,34155733477832071730741252),(2432,71334740861516989100040337),(2433,727939572700690847966047551493),(2434,571987392802971689),(2435,557130448407167381872397394055),(2436,1153061709319905470),(2437,1153061709319905463),(2438,9445881522748664766517),(2439,328791912607907865),(2440,54432134520902),(2441,436896996301938708),(2442,137454121869490),(2443,77380587593335930254500013),(2444,1153061709319733439),(2445,140754200436937),(2446,70126220951332917074083862),(2447,3800421132487614603286),(2448,77380661434356521475211412),(2449,887268506998317097),(2450,77380144848951916751347888),(2451,38386604780983119155372068),(2452,77380661420846272550281435),(2454,8301967182757513871510),(2455,5192923329040899391439697993859220),(2456,463922444773285961),(2457,40133852315665),(2458,9445872508951267442836),(2459,5192923329040899391451792554664023),(2460,3800421130838347161625),(2461,633902377437140872257697317017),(2462,1035888394213449801),(2463,7010591510957722321028),(2464,6789226072426266378372),(2465,1040455772629491847),(2466,140204711870518),(2467,77380660758732454125559833),(2468,9445746397716005118153),(2469,810731505945059460),(2470,9445746397716005101769),(2471,77380587593328781549150249),(2472,140754199715894),(2473,14905541203348301398060),(2475,76473745654665219992256567),(2476,633901773084934043534945067157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44d206ac0d5117d 0x223c92580d50ab6 0x1c6c34b40d590f6 0x3d1645f86979ade) (w 0x27b206ac19101aa 0x44d60e682d5264e 0x828d9d0232365 0x46cc4315211816a)) (q (w 0x2d8428381110296 0x6c40e6926101de 0x4bc0488eb296c3 0x12240db88631092) (w 0x155c2ce81b5086a 0x226c5b0853b0a9e 0x100455081b1226a 0x46c90f4aa18ac6))) (q (q (w 0x408c8f491b296c3 0x73c2e18fea9d67 0x27fc2eb85d10922 0x13541d586451092) (w 0x13e449489dd006e 0x42c8f48beb1296 0x2d8429d88632046 0x10047fa85a50b42)) (q (w 0x3bca248c56320c6 0x4448f4850b0796 0x212408584c713ba 0x12440da81b710c6) (w 0x2a842b186ab111e 0x45a479e449190f6 0x32cc253842d16c3 0x41b6811906ca26b)))) (q (q (q (w 0x48a445b85c32269 0x41b4431921f0222 0x1684611853b259a 0x10043558ff50b4a) (w 0x124444d82df0ac6 0x44d643d8aa1111e 0x6dc43190fd1091 0x223c44d9135036a)) (q (w 0x35443d8aa10922 0x35645988b50322 0x19744c18f0520a5 0x6467a2888f117e) (w 0x11248318393252d 0x33f448a449185aa 0x226c45b88af164e 0x428478283bd0922))) (q (q (w 0x1bcc32e901305da 0x1d741c8899306e6 0x6442b18db90e1a 0x1b7425a8d209327) (w 0x212408582bf09ee 0x2a860da81b710c6 0xafc3138c991091 0x169424486dd0dae)) (q (w 0x264c44792cd1542 0x1c3438e87590cf2 0x158c32e8db90de6 0x331c48b49938322) (w 0x418c24882f30892 0x9ec010449185aa 0xd8c0d24aa1819a 0x2a841628389253a))))) (q (q (q (q (w 0xdcc248889b025e 0x33dc3ac41a585da 0x2d8c697870d04b6 0x212405a845b034a) (w 0x10d40da81b710c6 0x155c2a785630cba 0x35ec12d41a58362 0x2d8c69786f10dea)) (q (w 0x212405a845b1432 0x6944478435036e 0x16842ce81b10912 0x264c29d854f0aae) (w 0x21ec0c885630cba 0x38c445740d581aa 0x69615480ce8323 0xc165df830509ed))) (q (q (w 0x22ca15fc2bf04b5 0x2f2c45a40d581aa 0x21ec447864506e6 0xdcc80a88b49327) (w 0x2efe379887b111e 0x13e24c9c9930e8e 0x3dc6604c998216 0x46c66e8157198f)) (q (w 0x1adc11388b699bb 0x218a113c6790d3a 0x14fc2478c9919ba 0x466267bc5a10b4a) (w 0x32644314cfd8ab6 0x33f467b8d2f836a 0x114c1138f111136 0x24b45e98645086e)))) (q (q (q (w 0x30ac45c88bf0e36 0xc048f84227916a 0xb7c9148b5b0222 0x32644318cdd1136) (w 0x158c61185a51efa 0x34bc67bcd6b116e 0x1914339843708a6 0x89c45a8c2b1172)) (q (w 0x33da697c38710f6 0x280435688af076e 0x35ee21b85630b4a 0x13dc0d683c523d1) (w 0x218c424810b0166 0x35ec0d881b5036e 0x1d642c884350722 0x1bcc386871d0eba))) (q (q (w 0x1d442b18d2f0e8e 0x21ec45c8c2b044e 0x13ec4c98387116a 0x2efc5e9422781aa) (w 0x33d42e84993885e 0x33dc40083ab222e 0x280435686b11016 0x158c7fa85a51846)) (q (w 0x4a646a78606977f 0x2dc27b8eb30c86 0x6dc43188490216 0x22dc5df81b1036a) (w 0x158c3ac8b050cf2 0x21ec45c88bf1856 0x1c6c4c98387116a 0x2f4c37886f30e1a)))))) (q (q (q (q (q (w 0x1bfc113842f08be 0xb548b240b781aa 0x22d444788bf13da 0x89e1b9855b0ac6) (w 0xb6449380fd1311 0x27b417c86ed05aa 0x22d444781b5039a 0x52c00d89889327)) (q (w 0xbe437682d9124e 0x124441f81cd13da 0x89c4c985a09313 0x46a48cc422786e6) (w 0x13544994bbf8d42 0x30ae08891e90a0e 0x33de0858cf593ba 0x6d40db88631092))) (q (q (w 0x158c56785a1115e 0x10d450c8bbf117e 0x155c43d82271172 0x35405b853b0a9e) (w 0x89e7c79260816f 0x10b489580f50f49 0x174c64184390dd2 0x15840e688271072)) (q (w 0x16842d38c838aba 0x2f2e5e588270316 0x6dc2448c2d1091 0x30b62d0859d0362) (w 0x6ec02c8e7510c5 0x212405a80cd0196 0x34be2d384890946 0x166435a8679141d)))) (q (q (q (w 0x30b42ad91651a5e 0x14ec2a78273086a 0x191422b867304fe 0x22fc38d89830e96) (w 0x73c65a4d2f9172 0x27fc37485d30ba2 0x202c3fb8801222e 0x3fd45008c230d62)) (q (w 0x35ee6b585630b4a 0x6d4431810b17e5 0x1d64635888f1af6 0x1914379870d044e) (w 0x22d42b1874f0e96 0x13d43798748844f 0xa41388c330ce6 0x24405a80c9019e))) (q (q (w 0x122445788631092 0x10d40d881b5036e 0x155c2d0859d159e 0x22e4113853b0a9e) (w 0x2dc43d8d2f0ac6 0x485421040b781aa 0x89e621809109aa 0x1e923a4c0d51171)) (q (w 0xb544e9844901fa 0x303444d8bf3a0c6 0xdcc35b86791e22 0x24b43228bd10b4a) (w 0x3032697c5a10a7e 0xd4c4ca4bf397e6 0xacc5e88d7b8712 0x123c7fa8d2f055a))))) (q (q (q (q (w 0x223c2d0853f0b4a 0x36e61ce92549a5f 0x3d1644d91a91a25 0x14fc743886319ba) (w 0x24b43348d2f115e 0x3fd42d0871b17a2 0x22fc2d2848f1402 0xa241598d7a9a5f)) (q (w 0x169c35a86bb0a8a 0x3f407a92fe9af7 0x3e3e16a89d30892 0x15841b98d7b1136) (w 0x156c38d8d130aba 0x2cb4281900e9af7 0x35ee6bd888ea02b 0x22dc33c81ff2029))) (q (q (w 0x459412d923f19fa 0x24b43228d7b070a 0x34bc45f855b17a2 0x33f605b887b0e92) (w 0x15742d383731f1d 0x2efc50c4d2f8b42 0x34bc6bdc88f086a 0x22fc2d0855b22ca)) (q (w 0x33f429d854f0aae 0x1f7267ec87b0e92 0x1b8c38c903b220e 0x2fcc26b85272242) (w 0x60c0c6859d093a 0x1e943d081c713a6 0x72c83187990ffe 0x1c6616a844905e6)))) (q (q (q (w 0xa2434692b10ee5 0x20ec35a86bb0cf2 0x1e842ad85610b32 0x11244e980f50e32) (w 0xdcc16a82f30396 0x141238cc92d0c8a 0x1bb44938bc50082 0x1aec17a91670512)) (q (w 0x166e2cd818d0d6a 0x2f4438d87191e89 0x3d7a38cc92d0cd2 0x4c644578773093a) (w 0x218c4478e872352 0x19143348719036a 0xb2a38cc8bf125a 0x11dc5074bf384de))) (q (q (w 0x46a405a8bf31542 0x406c21a81b71092 0x153c0d880d505da 0x155c2a78d7b0aae) (w 0x33f405b8719117e 0x2c0238cc87b0e92 0x2efc05a88630596 0x10d4424889b25e6)) (q (w 0x122468988b90946 0x1c6c2d085a70ab6 0x841cf8e948e93 0x2124165825b016a) (w 0x6c421a81b7177e 0x19a433580d50e92 0x153c29d80b71306 0xe7e38c871b0e96))))))) (q (q (q (q (q (q (w 0xe7c44791a92481 0x1c6405b89830cd2 0x244214439f917e 0x2c141ae83968e33) (w 0x3144582435d938a 0x37e23a4c9c52202 0x459c17a8c1b0dce 0x15140c6859b0a7e)) (q (w 0x1c34669459b8ac6 0x3c1f384349307 0x89c81192e30842 0x22bc1de80911d9a) (w 0x2c14372924e9543 0x48641a888b71603 0x1bfc17684911136 0x86430a8a2086a3))) (q (q (w 0xa0c3f8835d116e 0x337450c8c0d1136 0x218c1a8888f1846 0x122424788491542) (w 0x16947fa8a5f0a76 0x158c50088af0b42 0x11fc21a428386e6 0x4b8c1138421019e)) (q (w 0x22bc24483bd0122 0x166c4248acf0b3a 0xd4480d8bf3036e 0x158c2e5872905da) (w 0x22e414181b106e6 0x35405b839f10f6 0x45ec0fb860e86a3 0x1e6c2e380690826)))) (q (q (q (w 0xf4c1ea8679116e 0x3f84405842d0796 0x3a1c45784711f6a 0x167429d85450a7e) (w 0x158c831810b0b96 0x297e26a90c28b37 0x2efe457819113ba 0xcdc1e98b5b116d)) (q (w 0x14ec44d8fb505be 0x2efc24e8acf0b36 0x286443188490216 0xd4444781b5036e) (w 0x22e414185630e52 0x2dc1cf80d510f6 0x2c1437289068507 0x2bc178932686a3))) (q (q (w 0x1782057c5630922 0x4d0c21a44918c8a 0x334e0ff910098a3 0x22dc33c86151c41) (w 0x1c745828759086a 0x1d2c96786690e1a 0x1684457853b0e9e 0x12742cd4cdd9402)) (q (w 0x2bc447810b0322 0x96c45b8ce91136 0x1bcc386871f160a 0x1ca43a7874b0cd6) (w 0xa45df40af8ac6 0x22bc4248091016a 0x2b3c21a84890946 0x14ec2a785570b3a))))) (q (q (q (q (w 0x158c66e81b1015e 0x22e42b18cdd15c2 0x3541cf828310f6 0x7fc80740af816e) (w 0x2c144c18b92816f 0x3f410087a48507 0x71c8b3822f01ea 0x1ae421e842d1836)) (q (w 0xe7e33d8b931fce 0x22ca2cdc67b016d 0x4bc51a40af815e 0x25ea4c1c10b066e) (w 0x19ec625924f0a02 0x81c3e787ee99bb 0xf6c145811b06ba 0x312c58c89c512f6))) (q (q (w 0x30546fe47cf8cf6 0x125c4494ae995d2 0x34cc940902099d3 0x30cc27c4cfd8ac6) (w 0x42c1c38a191ae2 0x87c3064d2f8376 0x2d405980ad07f2 0x1b3c33186650042)) (q (w 0x1d72332c6bf0d92 0x44bc3868689072a 0x22dc69786650e9a 0x6ec87e889b1f3e) (w 0x127c4248cfd111e 0x52443d84fb0802 0x20ec24485a10a76 0x3fd42d28f7d1012)))) (q (q (q (w 0x332c45a8c230ac6 0x164c05787290d56 0x32d607e8cb48d93 0x346267ec659107e) (w 0x27fc3d28f2d039e 0xeac26a803720c6 0x32644a58beb1136 0x408c67e888f20da)) (q (w 0x14ec43d86c9115e 0x2024417842d0b42 0x3df440588010fee 0x158c7fa8c230b4a) (w 0x22d439486ab1996 0x31f2364c593015e 0x9a483d8caf0dc6 0x19641c1824d0392))) (q (q (w 0x20ec364914b032a 0x3df440487eb105e 0x308c7fa85a10b4a 0x1ca43558ccb0ac6) (w 0x164c05788b510f6 0x1b26504801e8707 0x34bc3a686f31295 0x364c03b8d788fd7)) (q (w 0x167c16280cf019a 0x1d0c21a80b508b6 0x19943f5854f0aae 0x3e7c45b86c90912) (w 0x6c445a84fb0802 0x43f444d90630216 0x332c2b181b71092 0x22ba2cfc7290d56)))))) (q (q (q (q (q (w 0x2624085859f19ea 0x1aac66585631326 0x212445a887b0e52 0x164c0578383036e) (w 0x19642cf888e8ccb 0x124c2458809105e 0x167e45a87290d56 0x1b9c21e8cd518ed)) (q (w 0x19661bd8f9b104e 0x22bc32c8cf7111d 0x6142ce8a690b3e 0x212433281930316) (w 0x332c2b18383036e 0x22d443d87290d56 0x129a1c1c593015e 0x2ba4216921f16c2))) (q (q (w 0x308c7fa85a51efa 0x218c253c563036a 0x1aac66583830b3f 0x21ec2c980af0e52) (w 0x20fc65a82f88707 0x297c8d94659839a 0x4b843a6466589e6 0x14ec32c8373032a)) (q (w 0x42c0dd86648d93 0x21243fb86c9111e 0x128c38d88af1016 0x22e43c88a01091e) (w 0x169429d853f116a 0x2bc37f8ff50b42 0x1b261c1887b0b26 0xbe23f5c3831171)))) (q (q (q (w 0x20fa4c4c193031a 0x20fe0e689ed23fe 0x249c09085271e8d 0x34ac37386ed05b2) (w 0x20fc0c581851f36 0x1acc50e82350076 0x16745e58497093a 0x22ba293c1cd1312)) (q (w 0x318c3329063003e 0x1e444c987510216 0x1bfc2ce853b0326 0xe0c43d8593015e) (w 0x7e36481b10292 0x2440858c2b02d9 0x1274424888f115e 0x52443d8527003e))) (q (q (w 0x1fac36481b70362 0x11243cd401f916a 0x34ac16a80f501fa 0x42bc16b89ec8a4f) (w 0x1ae435a82ad179a 0x40c65180288d93 0x27740dd874d0212 0x22bc42483730122)) (q (w 0x127425186450cb2 0x19e436484891906 0x226c38d9163025e 0x20243fb85270f22) (w 0x156c2c986ff1016 0x158c665855d0ac2 0x191489645278e52 0x28644c7874d055a))))) (q (q (q (q (w 0x14ec38d88b71fae 0x341491a46598b4e 0x7fc2fb917b1f92 0x3bca364c5c3219e) (w 0x153c2ab843507ca 0x6ec4ee8eb323d2 0x127425188af1092 0x1b2445b86590912)) (q (w 0x20240858c631076 0x149c3c8888f085a 0x5242c986ff19d2 0x332c2ae85610ab6) (w 0x2f2a32cc7290ac6 0x158c66585270c92 0x2bc32c85970e52 0x2e7c06645278b26))) (q (q (w 0x18341868d4f1786 0x1a6c78d821f1232 0x153c2ab8435016a 0x3f5c50c8aad0216) (w 0xe4460f46c98e36 0x19e441d877518f2 0x1d3432286b52306 0x22dc7eb8a190d92)) (q (w 0x1ca42008f9f0c86 0xf9431d46c98e36 0xefc25784210852 0x153c2ab91e9086a) (w 0x22bc759809113ba 0x21240858c630d92 0x16642938791111e 0x1bfc32c81b1036e)))) (q (q (q (w 0x156c0a4838310f6 0x158c665855d0ac2 0x164c0578729003e 0x129c437401f916a) (w 0x1946fd44a79996 0x1966831911a8a4f 0x1e9432c89272291 0x15142ce4659a0c6)) (q (w 0x16c66046c9892e 0x1fae6fd815702b6 0x1fac4c9c0651829 0x169429f848f181a) (w 0x1b2443181b50b42 0x2a723f5c729094e 0x3c460e4a0980ca 0x264c6fd815702b6))) (q (q (w 0x6d46748a5f885a 0x2ba63948ccb10c6 0x2d862b185610aba 0xf644a447eb8fd6) (w 0x7c3f54b9f8cfa 0xe0c2c980af10f6 0xe0e059845a803f 0x25ca22dc4d90a11)) (q (w 0xa2c1ae47eb8ac6 0x49621aed101138a 0x13645e6879b21c2 0x24540fd803f0dda) (w 0x1b6a5e1cb27120e 0x3c14944912f0cf2 0x2f2e32e86110b8e 0x189c8118e2f09e1)))))))) (q (q (q (q (q (q (q (w 0x22dc5e188af077a 0x158c00f888f1796 0x2bc39486ab1996 0xcdc1984bcb8b26) (w 0x142c44d83910222 0xf4c0fb81ff121a 0x332c2b18b27120e 0x8c418b897a982b)) (q (w 0x19641ca80690d12 0x286260ec56320de 0x307444d927b1a0e 0x171c6f681c503de) (w 0x22bc60a88b70c22 0x20244198bcb1d0e 0x308c3ed880b085a 0x25cc00f865d10f6))) (q (q (w 0x169424485a10a76 0x1ca43558ccb0ac6 0x332c2cf8593015e 0x164c05787290d56) (w 0xa4c344459f90f6 0x1b944868bcb8eb2 0x2a865508848983b 0x201c3f78cd306b9)) (q (w 0x168429f85a5091e 0x141c02090389857 0x128c5504c798a0a 0x14ec24488b91402) (w 0xed263ec5a10b4a 0x1274525840b00d2 0x1a341268c1a9907 0x320c1e9824da306)))) (q (q (q (w 0x1f5c3ed87f51066 0x274a346c49d1fc2 0x223c0778c99979a 0x458c1de8e8709f2) (w 0x19e433f8791115e 0x1bfc2d38fe10a76 0x332c346855b0b26 0x202439485cb0ac6)) (q (w 0x32d663e85610aba 0x3f2482090f7045d 0x2cb45ae81ff0d62 0x108479483cb1136) (w 0x1c6c1de80910376 0x128c3c888af1092 0x1bfc2f58cb50912 0x332c346855b0b26))) (q (q (w 0x202c39485cb0ac6 0x32d663e85610aba 0x10a2126c24d1fc1 0xef40488cd58c2a) (w 0x128c4578849116e 0x20cc65a824d0912 0x1574665868d0fb6 0x172c63e85630ac2)) (q (w 0x14fc574424d8e52 0xc5c4304ae98b42 0xc0c0e28909045e 0x21b47b189372432) (w 0x142c0888a5f10ca 0x1d641c886b1222e 0x1ffc37284d5121a 0x2ba461587db18f2))))) (q (q (q (q (w 0x14ec29f849d091e 0x1ca42d085a5094e 0x167c1268b61049a 0x164c057801f10f6) (w 0x158c6748cca849b 0x2bc394824d1fea 0x171c320424d8b26 0x19140e285e70bd2)) (q (w 0x2de435d82350756 0x129e20082b500de 0x20cc11585f72305 0x17c22087990d76) (w 0x13f4525840b00d2 0x15842b186e909b2 0x8a497582f28b3f 0xb5418d831d03f2))) (q (q (w 0xbcc07f81989213 0xb6c7d5831906b6 0x1e543cd87af22a2 0x307207fc6bb023a) (w 0x3ed41e688091076 0xbd4447810b182a 0x14ec0c9818d0a8a 0x135c3768ccb0b3a)) (q (w 0x30545e1888e8333 0x2024405883b183a 0x135c0cc84930916 0xcdc0b541999996) (w 0x223c32c810b1136 0x262402c8069085a 0x1674209853f0a8a 0xc5c83747af8362)))) (q (q (q (w 0x8c40fb8a211136 0x7141d587af080e 0x18442e38ded0bc2 0x241c28388b70222) (w 0x332c0cc90190a0a 0x1ca445c865d1172 0x93400f8593015e 0x17c645419990f6)) (q (w 0x292c64184d900d2 0x14fc34683cd0a0a 0x1d4424e859d0d92 0x1ca40cc86ab0f22) (w 0x172c2c980af0dfe 0x3fa0ccc87b003e 0x11040ff86bb045a 0x226c034805f0886))) (q (q (w 0x3f0c7948a4b0816 0x22fc0a485eb07a6 0x7dc8bd422d8d56 0x19e441e860f22c6) (w 0x332c22086b52306 0x379412d47af8e52 0x3f5c322866b0d6a 0x1a6c816490d8e36)) (q (w 0x1d342a784351e36 0xc44484888f1432 0x242645f871b1fae 0x3443a6827b04b5) (w 0x132c154854f02fe 0x1a6c0d486b9086a 0x458c09783a50cf2 0x2ff402c89091136)))))) (q (q (q (q (q (w 0xf2c28183d50f5e 0x129c42484370802 0x3f5c2e386ff0d56 0x167c11688b7121a) (w 0x172c2ae868d0e36 0x6c443d85610b2e 0x1ca42b18ccb117e 0x9342cc8593015e)) (q (w 0x5fe00f81990ab6 0x71411580ff22c5 0x17842f386bb0bf6 0xeac22184410f5e) (w 0x102c284806900be 0x171c486817f1496 0x156c0d8822d116e 0x167c45f871b0b2e))) (q (q (w 0x172c2b0855d0d1a 0x1ca42b18ccb003e 0x9342cc8593015e 0x2b840a4887b0332) (w 0x30b421a40ff849a 0x310c4c4826d04ee 0x42c37b888f03e2 0x4b8c2f081c5005e)) (q (w 0x189c8aa8ec70cba 0x158c45788b9077a 0x164c05787291996 0x5fe07f824d003e) (w 0x66625d84af0869 0x3ca48d484bb044d 0x47a46e8834b24ae 0x2efc0858109001e)))) (q (q (q (w 0x22bc76683bd0dfe 0xe941a542278e36 0x47a46e880ad035a 0x3b348118e87001e) (w 0x9b637b85e6845b 0xa400781910056 0x12bc05a8f1b0192 0x8b42ab873f086a)) (q (w 0x212404882270ab6 0x1bfc3c881b1036e 0x4b8c7668593015e 0x5fc35588af077a) (w 0x2b8407f824d003e 0x4644285401f849a 0x3fe48383d30dd2 0x5fe2ae853f0b41))) (q (q (w 0x274a0c8d2351fd5 0x1674113c193031a 0x936500849d045b 0x16942d0853f1819) (w 0x9ee07e89a284ef 0x2492221c67b1fcd 0x74c17c82f301fa 0x141402081208977)) (q (w 0x1bb416c89270f6e 0x63429f82f5100e 0x10b22cbc6c90326 0x16942458ff50cb2) (w 0x22d22cfc5a10a7e 0x22fa2cfc59f04f6 0xd044c545fba61a 0x35bc8d4927e8683))))) (q (q (q (q (w 0x22fc34b888e8d1b 0x1cfe3bc88be8d2f 0x1a5e39f85fb0d2d 0x223c42491e91e95) (w 0x4439fc2250f72 0x308c2cf842d0cb2 0x3fd44b9801f093e 0x31ec7ec47af8b4a)) (q (w 0xeac1e5850509ae 0x25431a8429084e 0x12243d788b5115e 0x1ca44b985a51fea) (w 0x1ebe34b86ab003e 0x418c13d8c0b1a65 0x41bc1ca82d52292 0x7c45a88b70c3a))) (q (q (w 0x1cfa3dbc69719f6 0x6dc538861d20fa 0x33ec12a8259116e 0x1ee4447810b1316) (w 0x1a5c3db801f044a 0x153c8d946978f5e 0x3c21a91e90206 0x2d405683bf076e)) (q (w 0x212426384150852 0x22bc04a8635036e 0x7c3d781b10d2e 0x1f443d181208d2f) (w 0x3fc48a803f09b2 0x46e445b8b27120e 0x7c11288bf1136 0x2e3a090c6970292)))) (q (q (q (w 0x2c9c483891503ee 0x25bc44d9059116e 0x431440547a3844a 0x3fc37284d70f9a) (w 0x1e8c09047af920e 0x223a090c697003e 0x414c6dc87a39a12 0x35bc51e91b9086a)) (q (w 0x1ca445f8ccb1136 0x1ede34b86ab003e 0x25242ea84d71ff9 0xf2c1d585c30a0a) (w 0x400c2138429116e 0x22bc44d80950c6a 0x16942448ff5116a 0xb5c73c81708fa3))) (q (q (w 0x1f4404a812f2296 0x8944b788af1136 0x18d408592ca8fa3 0x22bc44d888f012a) (w 0x4843e88225134e 0x1ede3db801f0d2e 0x40f43e8c109001d 0x226c04a8eb91d9e)) (q (w 0x2426112896f115e 0x4843db89258362 0xd02090c01f0d2e 0x3ddc2cf8897128e) (w 0x127c42a808f0376 0x1224090801f1402 0x196413b43418b4a 0xb5475980ef1f22))))))) (q (q (q (q (q (q (w 0x128c424873f0376 0x22d445788b92046 0x14ec2d28121003e 0x404a1a0c3410b42) (w 0x3b8c068879104fe 0x4bc0dd82c1074a 0x23cc10a91cd1e32 0x5fc40587cd01fe)) (q (w 0x229c42a833b011e 0x1bfc500848b093e 0x48400f82250b26 0x14ec2d284891fea) (w 0x17520bfc3410b42 0xe741d582c12216 0x84c4d084f1117e 0x3c5f28cdd0b86))) (q (q (w 0x5c44e48103116e 0x408c25188291092 0x22bc44d88b9012a 0x5fc112896f116a) (w 0x16942d0853b0682 0x2eea0bfc121003e 0x3ed40888341879a 0x14ec0858e450022)) (q (w 0x9342ce888f0e7e 0x22d445c8849093a 0x5fc090801f036e 0xbd41e690868b3f) (w 0x42c44785978b2e 0x16740b5818d0326 0x212424e812f011e 0x6dc45c896f1136)))) (q (q (q (w 0x167c0d88149044a 0x167e0bf8121003e 0x452424784d70321 0x1674283850b0022) (w 0x14ec08891e905aa 0x3ae433289dd0f72 0x6464579063044a 0x8f41608c330851)) (q (w 0x16742448371019e 0x3c1138173015a 0x424081888f23d2 0x25436481910216) (w 0x6dc45788b91092 0x48400f81918362 0x167c484859f02fe 0x48600f817f0362))) (q (q (w 0x3f436383951799 0x19644a9888f1a66 0x19741838809085a 0x28047fa85cb0e52) (w 0x14fc29d85a50916 0x7c50088b90b42 0x2d4354417f8242 0x6ec04784151eee)) (q (w 0xdec780423d8db6 0x19e4699875f1fce 0x122c37086db1996 0x89c2ce84890926) (w 0xc1c424888f058e 0x1ca435586290cba 0x5fc0db8121003e 0x2f8437d9026844f))))) (q (q (q (q (w 0x223c39f853b078e 0x1274126859d0f72 0x5fc0db82271172 0x5fe090801f044a) (w 0x226c4a9897d116d 0x10b43e980ff0b96 0x3fd4245853b0a7e 0x89439485a50b42)) (q (w 0x23c0b942278d56 0x25bc44d8849025e 0x89411381b1036e 0x89e0bf8121003e) (w 0x3d748f292b511fd 0x171c30b897d1e12 0x10b43e980ff11e6 0x122c29f88a70676))) (q (q (w 0x16942d08ff51402 0x3fe200822509f6 0x16740c9818d0b2d 0x42c778424d893a) (w 0x22e4126889b111e 0x52400f822701fe 0x23e207fc17f0242 0x22b20bfc8ad237a)) (q (w 0xef476e4227a34a 0x10a2126c629115e 0x23241de84158c5e 0x2a822cbc14925ae) (w 0x169424485a10a76 0x10522cfc0ff0242 0x167a20ac3bd012a 0x3fc12685970946)))) (q (q (q (w 0x7c09085a50912 0x1224116888e8b2f 0x48400f8307049a 0x165c0c8859701fe) (w 0x165a090c0ff003e 0x7c07f8121124a 0x486163823c81ff 0x408c08591e902e1)) (q (w 0x646457888f012a 0x8b63bc93192611 0x1e6a11ec11d2209 0x3d48ec824d8076) (w 0xc6c14592eb13a6 0x2b7480f823d063a 0xb542ae85610ac6 0xc1e45c849d04f6))) (q (q (w 0x7c45a82250f72 0x3334502459781fe 0x2e747d885c30406 0x167e35587790d1a) (w 0x158c45a88bf0b2e 0x165e07f855d0ac2 0x22fc2ae85610b3d 0x22d418380ff0ac6)) (q (w 0x19e43ba430781fe 0x3f5c1d388b71f62 0x22fc085898b0e36 0x165c183888f116a) (w 0x3fc2b1855b003e 0x1f6c1478d90860f 0x17ea2cbcfb1173a 0x1aac2b187291996)))))) (q (q (q (q (q (w 0xed22eac0ff0b3f 0x1966208840b002e 0x140c1e98fcb0639 0x1fdc4198fe10cb2) (w 0x15842b1901f0fb6 0x182a332c49d0aba 0x22dc0fb85c70c2e 0xf2c28183d3063a)) (q (w 0x169c332843f0816 0x172c39488b9093a 0x3fc00f82d50baa 0x47a48db45d5860e) (w 0x8fc1e3800f07ee 0x2db44c58a1b1fae 0x79408584d10e36 0x8943dc888f117e))) (q (q (w 0x13ec18385d5047f 0x3fc2b1855b003e 0x1de48b243078802 0x4cf2268c55b07ef) (w 0x2af478c867915da 0x1c6c45a889b074a 0x156c00f88bf044a 0xc1c2eac0ff0ac6)) (q (w 0x19643fb901e8d1b 0x1b1e205843f0d2f 0x19e42d385451fc1 0x1ca445c9163093a) (w 0xfdc2e5855d0ac2 0xc1c34680ff0ab6 0x1b26631888e87ef 0x216a363c6c70b4d)))) (q (q (q (w 0x1b1c244849f0242 0x1974874817f07a6 0xcec2e584010c52 0x13ec2b188ad025e) (w 0xf2c1e982268243 0x1b1c24e88fe82ff 0x158c0bf85cb0242 0x7c183868d07ee)) (q (w 0x43b42cb412181fe 0x388c45b88b507a6 0x158c2ad86ab0ef2 0x4842cc855d0ac2) (w 0x116a0bfc71b01fe 0xeb480f879b047a 0xf4c5ae840b0762 0x1a6c5548bd0844f))) (q (q (w 0x1c6c7eb8a0f1782 0x19e460887da860f 0xe4410487750f96 0xf5418e831b0516) (w 0xc72104c55b0a06 0x1f3411e8005049a 0x10441d883ad203e 0x22e411382090816)) (q (w 0x1c6c2ae8561044a 0x3fc0908599003e 0x5fe45a817f05aa 0x89c4c58fd7116d) (w 0x1ee445a888f0216 0x1c6c2cc855b044a 0x7c07f812102fe 0x1e6426c916c82ff))))) (q (q (q (q (w 0x304039c0730f56 0x22e433284410d76 0x102c20880170b3e 0x89439483d316ba) (w 0x4842cc8149003e 0xb540bf85cb01fe 0xf2c281931c8183 0xeac48685e08413)) (q (w 0x8dc45c82090816 0x30445b85c70c2e 0x4842cc855b003e 0x30616a817f01fe) (w 0x102c208801700e5 0x8fa039c3d316ba 0x7c27d817f0182 0x3fc20085630ab6))) (q (q (w 0x30607f8563117e 0x48720bfc6f10c1d 0x226c7948c93025e 0x8944b785d509a2) (w 0x6c407f855b003e 0x22fc38d80c10242 0x3a060c0ff0ac6 0x13cc3d284e3006e)) (q (w 0x4bac4e980ef01ea 0x8f418e831b0516 0x151480f842d23f2 0xb542ae85610ac6) (w 0x22bc45a90230a76 0x30407f85a70a76 0x8263bc85fa8243 0xe6425d835b013d)))) (q (q (q (w 0xc7418d828b25d6 0x1eb43fb91f9047a 0x22d4606901f0fe2 0x4842ca84a3092e) (w 0x82445c82d50aba 0x27e07f85630182 0x6145e682dd0f41 0xadc7fd412193a6)) (q (w 0x1e940e987e3085a 0x62c07a82f30f32 0x2d742e1920b0242 0x309a090c2d523f2) (w 0x40c007821707da 0x89e8118eb323d2 0x10d411bc4af1d61 0x188c113854f0aae))) (q (q (w 0x6dc4248121116e 0x166445788b5012a 0x1584112809f0362 0x30410488b90aba) (w 0x27e00f80ff0ac6 0x381c090c6f71461 0x169c239853b086a 0xef424492e3084a)) (q (w 0x22bc4b58095082a 0x172c00f80c1044a 0x212497181988413 0x22bc0db8415077a) (w 0x30400f809f0412 0x6ec8d385a6813f 0x36cc29d88b90362 0x1ee444781911ae6))))))))) (q (q (q (q (q (q (q (q (w 0x7c112809f115e 0x22fc06080ff0ab6 0x5c204fc0ff0ac6 0x26845ee8ae70fa2) (w 0x226c04a83a5025e 0x1c6c112896f115e 0x22fc04f80c1003e 0x4d1a04fc0ff0ac6)) (q (w 0x3cc3d240c187a6 0x101c28540ff81f6 0x82656e901f0b4a 0x142c230853f1981) (w 0x89e2d285a11fea 0x89c80f84991125 0x1e643d5820900ea 0x43bc00980f10f36))) (q (q (w 0x46c112815702b6 0x27c00f8863036a 0x89e04f88628413 0x7dc2f78d8f0665) (w 0xe1c6ca8a18847f 0x17ca126c2df066a 0x22e216ec6e909fa 0x3ec804422d845a)) (q (w 0x141c0ab815b09b2 0x17d21adc50b07b6 0xb5c1bd823f2126 0xbdc17c86e70dd6) (w 0x14fc0ae9009002a 0x444112850101f2 0x8fe1d281150232 0x1ba426b91dd2321)))) (q (q (q (w 0x226c1ad823f0a0a 0x8b4500848f0946 0x16942d08ff50a76 0x89c104801f044a) (w 0x1ebc45f422d911e 0x8fe104801f044a 0x8fc45f897300c1 0x186113822d1fea)) (q (w 0x19ec3f68fe70fb5 0x123c45f823f86ba 0x8242d28ff500c2 0x486445b888f045a) (w 0x4a344534061813e 0x20948c8422d9992 0x5742818dfb002a 0x10b43e680f902ae))) (q (q (w 0x33a42ae8561203e 0x7c11284d1045a 0x223c45f82270412 0x486445b80610ac6) (w 0x44fc7dd4061813e 0x9348b591a10b92 0x17ac44d833505be 0x7c030809f0412)) (q (w 0x8b6104889a813f 0xd6e19a81111365 0x48d402c80f702a9 0x136431a850b0492) (w 0x55648a8507115e 0xe1450c919f041a 0x1d32106c35b066a 0x467c4d2871f0d9e))))) (q (q (q (q (w 0x3c1098155057a 0xd6c1068eef020a 0xcd411388bf1846 0x3fd400f80611e6a) (w 0x8b445c85a10a76 0x22b43a4827682ab 0x83604f81550412 0x27c0aa8b01117d)) (q (w 0x184106801f066a 0xe94082933e813f 0x226c19a8f3517c6 0x18bc4f94155917e) (w 0x5562b18154841b 0x184104801f013e 0x5400b85d6813f 0xe6670288be86b7))) (q (q (w 0x2bb40ee839d0655 0x8941268a6f116e 0x22da1fbc2df066a 0x4441cc445b813e) (w 0xfdc22d91bb042a 0x7c19a809f0412 0x7c0aa822d00c2 0x89c0da80610412)) (q (w 0xef49688424803f 0x1864fd80951d9a 0x11cc21a81211885 0x25420a92e3084a) (w 0xaf497b409f877a 0x79490c4121a59a 0x218a030c93700c2 0x456406a815597ee)))) (q (q (q (w 0x4d3c45a4209803e 0x22dc93588ae842b 0x82443d889b044f 0x217479c886a845b) (w 0x21b47cf886a8733 0xfde432885d10c2 0x38742ad913f0f65 0x412c0aa445b8aa6)) (q (w 0x156c43d889b116e 0x456406a85531c3a 0x116a06ac22d003e 0x2ba116c7870236) (w 0x2992057c01f22b2 0x1e1c10a445b87a6 0x428210ac0af10f6 0x223c1e980711a6a))) (q (q (w 0x8548fb86f3115e 0x154c5fb886310f6 0x24a224cc0af0f0e 0x2ce46db932f0bbe) (w 0x1e1c2a983370216 0x6cc7cc44bb85be 0x122433c8a930dbe 0x1c42088fb101de)) (q (w 0x22bc34c8bab07a6 0x18fc43188b510f6 0x1e1c7de92cd0dfe 0x35424c84bb0aa6) (w 0xf4c78944d1815e 0x1bcc4578863060a 0x197476991f710f6 0x35424c84bb09a2)))))) (q (q (q (q (q (w 0x22dc05787870aa6 0xef43138efa860b 0x310c21a44998cba 0x4b3434c8e6d2556) (w 0x154c06a82151f7a 0x1e1c18284c30932 0x53a057c4fb015e 0x7c45940d58aa6)) (q (w 0x428c56588be829f 0x154c45c88b5111e 0x53c05788b7115e 0x40748be421590f6) (w 0x17e42e08201085a 0xeac21c84711f5e 0xf4c22d8fa9149e 0x316a182c67b1fce))) (q (q (w 0xd740fd87170566 0xd768808b050506 0x19a499d8e930869 0x154c770898717a2) (w 0xd442ad8e1a8933 0x12ee2a98499117e 0x218c93583052249 0x7c45c88af0976)) (q (w 0x2bc3208215116e 0x85643d814f0dfe 0x4bec2448a0b22f9 0xc1443181bd0b6e) (w 0x428c7d788b50b82 0x19ec1e983510ab6 0x458445b88b9115e 0x190400f887b042a)))) (q (q (q (w 0x53c2a986ff015e 0x19e44ad8f10842b 0x3e7c7d888bf1136 0x15cc8cb4305a146) (w 0x154c38d895b1a26 0x156c0df85ba89a3 0x212426888bf06a2 0x293c44d84890942)) (q (w 0x22d425d886324d6 0x22e445783d3060a 0x154c057887b116e 0x1d6a182c215029e) (w 0x44437181f71d7e 0xb7c57d8faf0bf2 0x19ec1e98b2d1136 0x21ec45b88b9115e))) (q (q (w 0x7c10a830522c2 0x42c5ea4215815e 0x12ee33c8e32860b 0x38ba268c0ef1f35) (w 0x4abc76f45458212 0x49d46c5459f8ef6 0x19ec1cf86b90ad2 0x33c41ac908e873f)) (q (w 0x192489c823f0e2e 0x302458c8fe70c96 0x458433d8d6b1896 0x8d21accb9f0b86) (w 0x1f6c133881521a6 0x1ae421e8fdf1836 0x175633d8fe71726 0x49844318305111d))))) (q (q (q (q (w 0x154c5ea80ef116a 0xd5441f888e860b 0x226c89c8cc519e2 0x312c6048b191fce) (w 0x35ac3258649219e 0x458443188b50cf6 0x100400f88b9060a 0x2bc10a814f10f6)) (q (w 0x3b843229172860b 0x1ae22fdc8b9003e 0xa0e33d82831cd6 0x8ac0ac850306b9) (w 0x312c6048b190506 0x21ec2fd88bf0cf6 0x22e45ea80ef0aa6 0x22d4057814f060a))) (q (q (w 0x22e41ac88b48457 0x21ec057801f0456 0x10a4025841e8457 0xc1624c88628507) (w 0x16d42ad8cd306b9 0x22fc33d86b50912 0x1d1c322830506b3 0x22e42a98e070de6)) (q (w 0x13c79d884886bb 0xe7c21082a9056a 0x3c447807f1e1e 0x458443190231d0e) (w 0x7c39488b906ba 0x138c1de92e30b96 0x10d21aec5531c0e 0x4b8c8cb839fa692)))) (q (q (q (w 0x1bcc3a38669077a 0x22e41ac85531c0e 0x381c37987470c8a 0xf6411f43598aa6) (w 0x10d46698505086e 0x6fc2db8e910ab6 0x175415a8849098a 0xd741ac91611172)) (q (w 0x172c200801f0e52 0x381c26a83bd25c6 0x4fc199423f8aa6 0x53c11f822a86b3) (w 0x22dc10a80af10f6 0x45648ea9336815f 0x5540a74215803e 0x8ae85188be82ab))) (q (q (w 0x22e445a859f115e 0x1ad211fc14f02aa 0x265485788490936 0x3c0e98375184e) (w 0x3bc08182f705ea 0x226c7bc82d52416 0x7dc4a281bd23d2 0x312c58c8fe70796)) (q (w 0x170c2a99023173e 0x22fc45a88b90cf6 0xd743dc819086bb 0x89411f84010b3e) (w 0x5540a78553015e 0x1d5c45f415590c6 0x46c8389347122a 0xe84153419187a6))))))) (q (q (q (q (q (q (w 0x64444d817d017a 0x7dc10a92cd057a 0x22bc7d88b9d0cf2 0x154c00f9159015e) (w 0x2f645a8155029e 0x130c955928f0869 0x7c8ac855301aa 0xc4a05ec14f017a)) (q (w 0x213a06acfe90eaa 0x30149a241918366 0x22cc2a9898706e6 0x46c79b4215803e) (w 0x854447824d1136 0x3b844c38bd308a6 0x7c45985530e36 0x4d249a6925e847f))) (q (q (w 0x1f3c851855b115e 0x22e4112823f117e 0x22d400f88b30aa6 0x3f7432491de8627) (w 0x46fc802435d8d6a 0x3c0409175027e 0x223c5f18335020a 0x16dc81281b115a6)) (q (w 0x35444d835d0912 0x22bc1e583db03ee 0x3f9c2ad850309fa 0x1f3c8518c4b1632) (w 0x2e7c18991610cf6 0x22e445a85530b86 0x7c0aa80bd1166 0x3f0a05ec0af044a)))) (q (q (q (w 0x97c5c941559852 0xd760338d168627 0x126608c83db0a15 0x427a24dc4d91f7d) (w 0x47da27ec3d31f52 0x22fa2eac5531d5e 0x7c8b0814f060a 0x1996317809e8bf7)) (q (w 0x17e22fdc5fb0179 0x19ec346cafb062e 0x1b3e8ac85d48d8f 0x22bc1e986c71171) (w 0x2bc05e86cf0cca 0x53c2fd8863003e 0x17e40fb8f188d8f 0xf4c45c889b0cf6))) (q (q (w 0x2f43678665115e 0x1b1c431801f015e 0x1b1e0a785fb0722 0x1d6c3718faf115d) (w 0x1b3c33288b90cf6 0x218c00f80af017a 0x17ee2fd814f0d8e 0x8322eac7870ba9)) (q (w 0x4682106ce070dee 0x4d1c45f424d849a 0x199400f91248ccb 0x2bea363c01f22c2) (w 0x46c73989150eae 0x19c20846cf87a6 0x1f2c3ed8799092a 0x1b8c3ad828b040e))))) (q (q (q (q (w 0x49247f38faf0bf2 0x1b3c45c867b08e2 0x8941e98fa90d8e 0x22ba103c14f0baa) (w 0x83210ac215077a 0x854467913d03ce 0x154c0a4801f22c2 0x175445c421585da)) (q (w 0x17bc16e80d48bab 0x175433d868d12f6 0x46c16a8e73063a 0x3560a78207042a) (w 0x3c8d1821306b1 0x1bec27181e103ce 0x22bc44d8e07041a 0x53c2a9820701aa))) (q (q (w 0x22bc1e9866481ab 0x794126820d1136 0x7c8b0888f117e 0x17ec06a814f0aa6) (w 0x142a103c0af017a 0x46c8388afb0eae 0x4141c39340842b 0x3bc479a91a1066a)) (q (w 0xf4c10a888f1136 0x794106424d81aa 0x934106c88f115e 0x53c2a980d5040e) (w 0x2be05780bd0bf6 0x103a05ec23b0851 0x20743cc83af00ce 0x135c236856d1f82)))) (q (q (q (w 0x2d745468afb0a16 0x3567d483d30236 0x270a057c0af116d 0x33ac18642078ef6) (w 0x13e432286fb0756 0x8ee085874d1296 0x15a126c3410a15 0x7c37f8bf7040e)) (q (w 0x15e0a780af2432 0x81e37b86231ec9 0x2fac8f48b6502d9 0x2d5c42481bd0906) (w 0x22bc10488b90c86 0x1bdc0a480af0dfe 0x21ec0858db70756 0x53c02b85531296))) (q (q (w 0xedc6288af48413 0x22d411d8a190412 0x1bdc0858db7015e 0x154c4a586f309c2) (w 0xc32104c14f00ae 0x286211dc74d1802 0x15a1a0caf518a2 0x387a241c14f2576)) (q (w 0x1c4676815b0ab6 0x1756355887b115e 0x22bc2ea80f7206d 0x2bc2f5848310f6) (w 0x824431811b0aa6 0x1a645d54483829e 0x3ef496684831136 0x15c0a785530f0e)))))) (q (q (q (q (q (w 0x21ec81b88ae8907 0x6cc5ac88488bf7 0x22bc34982191526 0x17ec44d92cd10f6) (w 0x1e1c10480af10c6 0x17ee0a7855300ae 0x22fa241c48301de 0x218c08d86659e6e)) (q (w 0x8240a7801f22c2 0xacc0e4826a8d8f 0x29a44eb90af132a 0x62c0c681890306) (w 0x11c41ca839302b6 0x46c78f8071206e 0x21ec45a88af1172 0x82405786c710c6))) (q (q (w 0x1b1e37f84830c86 0x1b3e6248a9f0f41 0x77c9ac8b1d0cc9 0x4584431848317aa) (w 0x53c02b8553003e 0x2ad465d41df8412 0xf2c3058219043a 0x1b1c53286431136)) (q (w 0x218c43d88af0906 0x36dc37d86f70756 0x2bc37f87291756 0x134c0a7820905da) (w 0x824431448380ae 0x31c9768a8e8ccb 0x1d34139827f0cde 0x28641c891a322ee)))) (q (q (q (w 0x21249148333015a 0x5640d881b30222 0x1c4549821d05be 0x21ec457800f1136) (w 0x134c0a78553015e 0x190c02b810d03be 0x1bfc24180ef0bf6 0x1eca0efc6c70cca)) (q (w 0x4b3410c869924ee 0x186c7de822d1136 0x77c43180af0f0e 0x53c2a980570412) (w 0x1bec1a78e0a845b 0x30ca241c5531756 0x33c064842104e2 0x21241f684c5015a))) (q (q (w 0x6c443d806b001e 0x4347db91ed00b2 0xc4424180ef020a 0x120e0a780af0dfe) (w 0x13841db83410475 0x36dc37986fb0dee 0x212211dc5531756 0x226c09f925724e6)) (q (w 0x414086887b001e 0x8b4241823b01de 0x82402b80af10c6 0xd620efc14f03be) (w 0x6f46ec4209843a 0x134c6db83c5001e 0x25fc0a7810b1efe 0x218c0ef822500ae))))) (q (q (q (q (w 0x5f42588120845b 0x77c30e80570aa6 0x5f60a78787015e 0x8b40ef823f117d) (w 0x8fe00f916102fa 0x29cc3ab86831245 0x3c487780430f4a 0x11c40ab815b0026)) (q (w 0x22e405785eb0236 0x8fc0be88b5115e 0xd060ef8225045a 0x10b43d28fb32329) (w 0x60c0788a6913ae 0x54407b818d0312 0x1f4c00287a48313 0x19c021875714e6))) (q (q (w 0x11c4765815921de 0xd040c480438236 0x6245f1889a8313 0x22d445788b908e2) (w 0x53c2a980af0bd6 0x8b40ef822500ae 0x46ea0c4c23f02fa 0x3c021889b027e)) (q (w 0x43445a88af1172 0x8fc0c480ef020a 0x2bc2f5822d02fa 0x10e0ef822500ae) (w 0x188c3c384c30241 0x271c180874c8243 0x1ad477c871d0c8a 0x19e424484ab05de)))) (q (q (q (w 0x1094306842717de 0xfb410b8081040e 0x22e4082810d001e 0x10c31181210476) (w 0x15c0a78553015e 0xbfc124404383be 0x369c3a64057848a 0xc32090c6f50df6)) (q (w 0x6263a6817d8bbe 0x46040a4915f0609 0x10c057801f2432 0x32ec2ef874c83bf) (w 0x3c21a93431432 0x138c27083c3078e 0x252c6db86f30df6 0x154c2e387290216))) (q (q (w 0xeac6f0420785da 0x12fc2598d0b086a 0x2f7c2ad85bb0912 0x22fc2ea88b908e2) (w 0x3dc0d888490342 0x46c81b815b2666 0x17ac43d886300e2 0x53c0ef82070aa6)) (q (w 0x103a0d0c0af0086 0xeac14b829b1692 0x171c4ce85e70042 0x1e6c21b880a845b) (w 0x8c415481fd0042 0x2cc11681c5046a 0x861c387411432 0x8463a81210611)))))))) (q (w 0x6340c1884914d2 0x273c07880f70362 0x11c481b815b2666 0xd3c45c80710236) (w 0x1e1c8b0887b10c6 0x154c00f86ff0342 0x10c0a781df040e 0x10c311015e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,3173083187703512612868),(15,139096341880919),(16,626458112368155758595244892215),(20,66800826099900788803485832),(24,108312298430598),(33,139103522725975),(43,70124671222156655263531144),(48,76473118420332918026346583),(57,255041945181172799619350069264),(79,9335097462318154719385),(87,139103656943703),(88,539804728798110070748749037703),(91,495452587550908438),(92,8523413693230765957263),(93,8781650092566125265031),(94,70125372288514444963946661),(95,131401304367238),(96,77380660758732454326886425),(106,38084963779533401053650969),(109,76473081297118850762317849),(116,1121523314164293729),(117,14161494171),(118,815204864639705113),(127,1842001386330562566),(145,3172948079714691497988),(167,139103254290519),(170,3800421132488084480022),(190,71637304308265030409142420),(191,1130534363857469606),(196,5132068668962635935038549425275028),(200,1008885487810912281),(204,119860794826897),(205,7674638251220450508936),(210,7674566190327676338225),(237,10773389486384832880644),(239,1139534412863447127),(259,9335092958720138059929),(260,1040435979809603719),(261,88859811120683203371794438),(262,1031445272288886836),(266,4685936913317299150873),(275,8486403041664314974233),(277,9371454952833972625481),(283,8560329695528098078856),(284,833265998501306502),(286,1787976884513071108),(294,34155881069802362142638084),(297,220455974060076),(310,1062975420302393508),(315,1837530776884461600),(317,55530236583941),(321,1044949476249731207),(326,30239925592079),(328,120960038019220),(332,105015844151468),(351,1085469776657350801),(359,131953274978448),(360,1080987069898621072),(366,495452590235639891),(375,131406270963909),(387,1153061709319823582),(393,4685981960860659458085),(401,9298019301845659697300),(419,136904768397465),(424,4685981958111276752969),(429,59380405968901),(430,454903699236659205),(435,125908846542981),(436,119859586490514),(438,124258908332187),(439,563017031214342189),(440,7674566190327542120583),(449,8892267504412428337297),(453,16912982196),(455,1153058409375260853),(460,5192923329040899391430899953737752),(462,140200551833772),(463,77379554490089514666131657),(465,77380661434328480975610037),(468,76774980719648480066453646),(504,8191322758109539254407),(507,569521334222510337301735464984),(522,1031438677367398553),(523,1049460773398061237),(534,224306412503116),(541,418877101442646084),(545,572019281995980887),(548,391843407506776071),(552,1153060606586691772),(557,3800421132488487018521),(565,38387453479846891496267846),(567,968384434159108228),(568,572019280922140745),(578,2821385952321448669247605760115924944408272958),(584,1044961022799544429),(588,463922444504342535),(589,51682885181459),(595,5030631862141673035567899817091089),(605,1153061707439792191),(616,671091873372586025),(617,125357748822163),(622,1751949738842415122),(638,2089330851720652032669765043535876),(646,140203706269883),(655,53332421533776),(659,15089828488003660734473),(663,328789163828887577),(665,8560226109437932347527),(666,14698111124),(674,574473397016998188673163010197),(682,139103322218702),(695,4649007398023202455628),(715,2555860939762476901350322098241609),(717,4685981958108659130390),(719,77078356133924276629414041),(725,9335178524913900683425),(738,213861857525859),(748,9445872513349582594236),(750,1049450876786745509),(769,192970331111500),(808,980486898678163469707078221865),(812,11953940563712092479558),(827,77078319244940828349309135),(838,4058747614811174461495),(843,247617327813474940895273492550),(862,9408979020804653916343),(868,69272856854552),(869,42540427931314017563018960382043947033),(871,14942191480071398768646),(905,563003834994483255),(908,8560226109437798195345),(926,16846266557),(937,1000293939306824141793743487026),(970,213856219611140),(971,53332622934041),(972,216055242866692),(973,218254266122244),(974,75866773703903567129059420),(975,213858904293420),(976,222652312633348),(977,1148557009375043636),(978,224851335888900),(979,7748447747163028619411),(984,3186967),(986,3252503),(988,101715093651496),(989,3350807),(992,3219749),(993,3252517),(995,3350821),(996,3186983),(998,3252519),(1002,216057927548972),(1003,213861052039244),(1004,217707194990636),(1005,216060075294796),(1006,222105241501740),(1007,224854020571180),(1012,3350833),(1013,572010484829118496),(1016,3350847),(1017,8191286718314249896081),(1019,3252549),(1020,3318085),(1022,3187015),(1024,3252551),(1025,3318087),(1027,220458121805900),(1028,222657145061452),(1029,217709342736460),(1030,1801492083522560018),(1031,218259904036963),(1032,224307217989731),(1033,33853465129440271045066768),(1035,3318097),(1036,216060880781411),(1037,2662693),(1039,3318111),(1040,1153060609002791112),(1041,3285359),(1043,486444288650321940),(1044,100615582834820),(1045,1031448572636463213),(1051,8449491581455825870908),(1052,486444289657053225),(1055,30528181174660752589791238),(1056,140202833862860),(1057,8892371098750474723463),(1058,684626314707345432),(1059,8301967182756507205777),(1061,900799093062967305),(1071,1121498015665127448),(1094,53329870921736),(1122,42540427931314017563018960381238083671),(1140,77380587588826834210005192),(1155,463922444504809545),(1157,69827377741886),(1159,110511187443849),(1160,1148536116574019782),(1161,463909248217432086),(1162,463922444504735766),(1163,314454301432251563378183651334),(1164,1071984270166614182),(1165,572025879736934462),(1166,1153061708313116883),(1167,110514140233862),(1168,328780366661992465),(1172,1153060608667254932),(1173,34088551882774),(1174,1153061709319864540),(1175,17114521753),(1176,1013428127551529110),(1177,115462211281029),(1178,138002199650437),(1179,127008962584740),(1180,67626274054214),(1181,136901614051368),(1182,101715094208552),(1183,1148557009912430812),(1184,141304224751712),(1185,141303955292256),(1188,60480052568134),(1189,120960373399705),(1190,141304358969468),(1191,141303955308668),(1192,1153058409375014952),(1194,32988906012697),(1195,1148557009912299708),(1196,1013394038865428616),(1198,17114325164),(1199,140204713124072),(1200,141295700902008),(1201,1148519072331514009),(1202,1153058407294869673),(1203,1148519072331612310),(1204,128101158518824),(1205,128099816112168),(1206,8707894651363880632489),(1208,101708449775640),(1210,1040449725517078678),(1211,101712878960664),(1212,123709488251030),(1213,572017632124526614),(1215,101716972601368),(1216,123709152665801),(1217,12282405017),(1218,122060220735623),(1220,51130847756321),(1222,30240126828564),(1223,626473224678613065226743316512),(1224,136902688039081),(1225,22542136057861),(1226,3320765255823988736044),(1227,98416291004548),(1228,103366442524819),(1229,12147925126),(1230,1139536614974398628),(1231,14765711508),(1233,454903698095767557),(1236,75264155684704446714396840),(1237,105015844151461),(1238,118211594494087),(1239,572010484829126688),(1240,100617327526020),(1242,1148557009912398008),(1243,9335178533710866424028),(1244,1153060607592603709),(1245,123709488152726),(1246,69825498669118),(1247,950360688727212182),(1248,9445872500154973159629),(1250,572019281996005438),(1253,119860861976724),(1254,328785314934104086),(1256,68727664812085),(1257,32989040254996),(1258,130306960736462),(1259,4169419074803425943564),(1260,1017935026519163058),(1261,10268876934),(1262,905307647808536721),(1263,574464933982412659306904363028),(1264,130299712094256),(1265,1044961022799282285),(1266,14899929238),(1267,14430011540),(1268,69827377725500),(1269,141304358969440),(1270,454896551270432809),(1271,628941247698974383220416757902),(1272,900782054391398432),(1273,1044961022799585444),(1274,1017933926738911410),(1275,68723033915428),(1276,68725651243059),(1277,1044962122512277637),(1278,105007051849766),(1279,572010484829143110),(1280,508960090515644448),(1281,83023128215684),(1283,33854018585810625662386222),(1284,238713322386694149),(1286,34088551882790),(1287,1153061709319880926),(1288,88517196365904),(1289,18777434771313657467564969080142217220),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,139100905971886),(1294,454892702644117542),(1295,114912320364612),(1296,70126220757660545743331415),(1297,68725986951200),(1298,91812912316438),(1299,76171182117838041390874757),(1300,563012082606932016),(1301,32989040255012),(1302,563012082606768164),(1303,828762948898160788),(1304,9335097462319832735945),(1305,463926291520200745),(1306,828762948898046100),(1307,1126024165750956215),(1308,8560226109437798129797),(1309,9408961004756541432034),(1311,1139534965237235890),(1312,508960090381426720),(1313,633898146676441616215547707565),(1314,9445818464106941382829),(1315,1148554806459515033),(1316,140204578291884),(1318,4169401049959085973529),(1319,360328107062009881),(1320,1080973868242026521),(1321,30240126844950),(1322,4685909891719534927897),(1323,594266229667752448791673356313),(1324,563017031214399533),(1325,436889299586457625),(1326,83015275585544),(1328,114905475416096),(1329,184665178586136593),(1330,328801260268757017),(1331,8892402627796626964589),(1332,572007736318550042),(1333,563017029805252677),(1334,9187519001181518635156),(1335,846777897297813668),(1336,1040433780048076967),(1338,1121496924677243028),(1339,508960089106333764),(1340,495452588020785190),(1341,4612194984565687418948),(1342,88512363921416),(1343,1157565308677881968),(1344,77078356174455570743861416),(1345,828761849185280148),(1346,1121499673590669476),(1347,1121500773102297238),(1348,62127776047141),(1349,69825297104947),(1350,391858252256043033),(1352,140203706245310),(1353,328785314934104084),(1354,247715573369208839),(1355,88520685461526),(1356,1153061709319880894),(1357,631425893781112969947026628630),(1358,238708374114467845),(1361,14093623317),(1362,139103053660364),(1363,139102315462804),(1364,16980353230),(1365,14161068164),(1366,140200014946457),(1367,391851654179504150),(1368,572010484829044758),(1369,391851654179504153),(1370,108312969494662),(1371,1044961022799282309),(1372,136904768413877),(1373,47833453846550),(1375,454892702174330888),(1376,66498852845351173483995206),(1377,563000534983155732),(1378,68723033915412),(1379,68723033915417),(1380,138542022279193),(1382,68723168157721),(1383,4685981954812607651913),(1384,121502545084448),(1385,29139205824534),(1386,572010484829044787),(1387,69827377766453),(1388,572010485164728352),(1389,436900845800595473),(1390,53331481927712),(1391,139646366130229),(1392,10201341985),(1393,3726571094801937383449),(1394,9371909852130196578344),(1395,137454121574547),(1397,127005875298344),(1398,127004800630824),(1399,67623992074260),(1400,136901614051380),(1401,136904768167988),(1403,1035911484024823841),(1404,136904768413849),(1405,495452589698629654),(1406,136904768299161),(1407,8892267488468502978696),(1408,55617339782623201728381015),(1409,563017031214735452),(1410,572024230469492830),(1411,8301940165559205372040),(1412,1044962122512515238),(1413,1121523316177813670),(1414,77077544414117043620905126),(1415,1013428127752904902),(1416,118210789040275),(1417,14430027926),(1418,247606143699950350403966746630),(1419,1153061709118447799),(1420,60480052568102),(1421,136904567234744),(1422,6789203529133858168855),(1423,7342632904285098229892),(1424,55617266090229096805867612),(1425,1144046262788087982),(1426,38387490413869084560539692),(1427,463922444504735782),(1428,8781695141208258961583),(1429,136904701452472),(1430,495452588557656105),(1431,4685981958109665878057),(1432,828754151395762311),(1433,572019281996062758),(1434,6789217068524942598277),(1435,67627347927110),(1436,828761849185206425),(1437,9445746396615486808224),(1438,633901773896041289189075361833),(1439,69827377872990),(1440,9445818456959444705440),(1441,1153045214095081632),(1442,9445818456958974943392),(1443,563017031214735420),(1445,576949881706115761722038304918),(1446,13154549853),(1447,120956212289669),(1448,136904701681848),(1449,846777897163571353),(1450,508946894630821896),(1451,508946894631018513),(1453,1040432681274720431),(1454,56630687752199),(1455,1153060608667295932),(1457,9445872513900143747260),(1458,1044962122310688903),(1459,115461875736729),(1460,572025879736934494),(1461,1153061708313157822),(1463,108307264643080),(1464,1022418282630906004),(1465,118210654806169),(1466,69827377856604),(1467,1085494519158849702),(1469,8523224525002509566087),(1470,9372026932528314458153),(1471,495452589698654246),(1472,138551150108844),(1473,8449437547608159715461),(1474,1076461478293684399),(1475,828762948898250902),(1476,572019281995890736),(1477,8560329696077853819015),(1478,1148541614467727510),(1480,55617339886213690410459230),(1481,572019282331623472),(1482,1085491219885859022),(1483,77681785940469776760602760),(1484,508966136420106257),(1485,56631627399206),(1487,508963389520404559),(1488,8781650092015966797969),(1489,8117472710526579810452),(1490,8892371098750474584199),(1491,1121500773102297223),(1492,38387564200843729929953321),(1493,139103322128532),(1494,8892375604550803497161),(1495,1071984270167023814),(1496,131944684003345),(1497,131951059410985),(1498,9445872504553489531099),(1499,69827377872958),(1500,9445881516150320775340),(1502,9445881516150925017260),(1504,1153061707238981804),(1506,18135842856281025699545094),(1507,1085493419378811016),(1508,68915560935102388437680265),(1509,906210496653181138927253831743),(1510,222105442885678),(1511,77380144857964065217847501),(1512,1153061709319733421),(1514,9445872508401713160340),(1515,1148555906038276244),(1516,828761848245551251),(1517,1031424932129742981),(1520,828761849185247365),(1523,9445818456959444811983),(1524,1148550411231920335),(1526,633901773896658357116427010258),(1528,508929300297359377),(1529,1080967826297438376),(1530,4612194980714644938793),(1531,139104395993241),(1532,846777897163571333),(1533,563009333827960868),(1534,508960089106317320),(1535,508960090381459488),(1537,31131979875570177766735876),(1539,1787959290313760772),(1540,4685981958111746252841),(1541,2250741493062791380996),(1542,1837530776884428881),(1543,1026935627428962436),(1544,508967237811044429),(1545,138003139313814),(1547,495452590638030889),(1548,968371786755506323),(1549,37480722248671019093557292),(1551,47832917008403),(1552,34088551653395),(1553,69825498669088),(1554,1148540514956067020),(1559,118207634522244),(1560,14429642884),(1561,13221855373),(1562,1026932878649893029),(1563,99515802730630),(1564,463924642386993193),(1565,463926291654434857),(1566,7674777890300112208007),(1567,1148557009912176828),(1568,1148536116574019785),(1569,139102315454665),(1570,120960373399685),(1571,14967038156),(1572,222652782518278),(1573,572019281996062790),(1574,69822679752751),(1575,633901773195632533371029479574),(1577,17114521750),(1578,17114521783),(1579,563012082607079492),(1580,572025879736918076),(1582,567488191557648428),(1583,567488191758975020),(1584,68727664902241),(1586,118211393142934),(1587,68725651243067),(1588,8389361723),(1589,572024230469533775),(1590,508963389318750249),(1591,69827176046639),(1592,69825296998447),(1593,42540427911502140197607248055096385561),(1594,74960337607122626161082516),(1595,37480832969667857997201452),(1599,167679415926828),(1600,4132331908230449299472),(1602,69822948237350),(1603,127008492937417),(1604,981902929958609095),(1606,2804229396311381688324),(1607,2804229396311583113222),(1608,1148557009375576286),(1609,1153061709319749815),(1610,14899929111),(1611,115461875736723),(1612,1819484489584590868),(1613,1139542110049312935),(1614,1035888394213187625),(1615,118209782145156),(1616,167681563672652),(1617,80274080784516),(1618,30239858483222),(1619,247725470584791078),(1620,68726255394893),(1621,14967038078),(1622,56631425687559),(1623,59380540940324),(1624,463924644064911433),(1625,463924644199129120),(1627,77380661380308928101482672),(1628,59380540940356),(1630,14610393316863263711264),(1631,55531578957860),(1633,968378385771675814),(1635,3320765255821773938694),(1637,141295700902000),(1639,1071983720276877513),(1640,120960709066900),(1641,4685981958111276490793),(1642,8523427200731180466312),(1643,572024229395554336),(1644,68726255132717),(1645,563009333827764284),(1647,22542538678277),(1648,631425591586668718407550746814),(1649,454889953395154949),(1650,127008023060630),(1651,1139547610426384532),(1652,62128917159968),(1654,314470623664994976676645617668),(1655,436896996301938696),(1656,69826370846779),(1657,1135030266031128724),(1660,8892262985418631422092),(1663,33853944789827131569438764),(1664,33854018585804027250196524),(1665,68725651497020),(1667,8892375605650314944687),(1669,360328106927792153),(1670,252556090025577527100190015492),(1671,1148548762098712766),(1672,968389382095954055),(1674,122060220711062),(1676,56631627382820),(1677,139103053758670),(1678,463901000940683272),(1679,563017029805285453),(1680,125908712800453),(1681,8191322725117680476198),(1682,1085487370991157449),(1683,132505782591689),(1684,1026936177184374916),(1685,454893802491289620),(1686,138553499295951),(1688,122610177990860),(1691,121502545199136),(1692,68725987065888),(1693,77380661366798129219485894),(1694,1153061708514443436),(1695,1824027674583752780),(1696,1783495277937418316),(1697,436900846203641888),(1698,1148557009912430780),(1699,140754200436967),(1700,140204444623080),(1701,122602056712224),(1702,9408965499558397796542),(1704,563003284902903825),(1705,999917328870326343),(1706,999917328869679127),(1707,950362887817699476),(1708,118210990350469),(1709,1044947826981871749),(1710,68726725247067),(1711,118211594543305),(1712,70126220951332925597876358),(1713,1044949476249747589),(1714,1080995317645164735),(1715,83017289097254),(1716,1144052860663341242),(1718,1040453574142902404),(1719,1153061709319905485),(1722,6493974569610130817159),(1723,896272957474005033),(1726,1144046262788169902),(1727,563005485335814217),(1728,5192923325111779774718509143466133),(1729,108308271325257),(1730,463914747386470468),(1731,12027664488512367419431),(1732,2089231806845254059076751080964100),(1733,56631426162767),(1734,32989308690452),(1737,7674638256168252850309),(1739,140202431144134),(1740,88255311515560969450618884),(1741,68725651431484),(1742,1076486768202145926),(1743,633902378359536630985406341254),(1744,123709890871500),(1745,15101305038),(1746,68725987065881),(1748,828762947890700311),(1749,139104932864184),(1750,140204444491960),(1751,1035950524204638342),(1752,563012083211083824),(1753,905324692319240345),(1754,1157548812446998676),(1755,139103322013844),(1757,5192923331761425261500518847054021),(1758,846777897163423897),(1759,6789217058628868055173),(1760,4665486586532983400160371099746452),(1761,123709488251033),(1762,6789226075723727536263),(1763,6789217058628868120709),(1764,139104932995256),(1765,905307647540011140),(1766,8486470663288422318214),(1767,1035946125218201747),(1768,101165338599559),(1769,508963389319012425),(1770,7932928701997742358663),(1771,1049447026616762533),(1772,828750302635262087),(1773,68915560935102388437721220),(1774,68915560935102388437680260),(1775,76473782494107423842164917),(1776,120960977502356),(1777,103912372674652),(1779,8892375604550803300525),(1780,572025879736918108),(1781,9187550532977523703905),(1782,1085497268072390820),(1783,1153058409979617464),(1784,1121526065091354820),(1785,9187519006128649724039),(1786,1121527164602982497),(1787,423386199232012313),(1789,1842020078028251140),(1790,232759931426677612220204130308),(1791,563012082741321796),(1792,8560329699926614810820),(1793,14765711556),(1794,571983915489803958286568579094),(1795,125908847050953),(1796,508946894630887441),(1798,114906549305392),(1799,118210789040263),(1800,1126026915805282482),(1801,14765670533),(1802,53332488618009),(1803,7268863942938726662278),(1804,53329870921750),(1806,9445818456959444811977),(1809,9445881521099398504670),(1810,48362678163893034976591940),(1811,9445881514501254799550),(1812,9445881516150522241214),(1813,1148550411231821977),(1814,8191295734861366821014),(1815,70126147096801536703266948),(1816,125908175888532),(1818,8560329699926145007752),(1819,1153061708514320556),(1820,70125593482758460514418760),(1821,1062977070777835684),(1822,118211594543254),(1823,9187325324955051303060),(1824,140204444623049),(1825,69823804758733514997424190),(1827,1148557009912316094),(1828,140754200355017),(1829,14094540948),(1830,1148544913002610895),(1831,15101255833),(1832,140754200355045),(1833,123708817047700),(1834,140204444549345),(1835,1153061707440586897),(1836,14899929286),(1837,122060220809351),(1838,122060220784775),(1839,14899929223),(1840,628946084066479763374172848263),(1841,1040453574143393927),(1842,136905372795105),(1843,9335137996365948010660),(1844,118211594215559),(1847,9445872513349582594196),(1848,77380661420845722727334094),(1849,391847256133115929),(1850,391843406298685448),(1851,8449491560009442959410),(1853,139102650998985),(1854,8560329692229227577479),(1855,138003609215111),(1856,123709488177287),(1857,68723168157716),(1858,125908846977172),(1859,1031445274437263513),(1860,9445881507354093740240),(1861,623994324093648022934819766405),(1862,125907571474579),(1863,7379161555776615931945),(1867,9445872502354197823694),(1868,140754468610253),(1869,1153045214430625945),(1870,1153045213625295008),(1871,1135039063399170237),(1872,122060489285767),(1873,136904701313193),(1874,140754199945369),(1875,1040449724912705683),(1876,81917643251765),(1877,1044961021591625926),(1878,1085493418707771593),(1881,990902429678772372),(1882,64987400661665223802036359),(1883,69521425950599287018160262),(1885,120960708944025),(1886,125908847091913),(1887,824256599484973119),(1888,122060489285782),(1889,828746454143139973),(1890,122060220588185),(1891,1139543212245459092),(1892,8892375602350102446216),(1894,125907571515539),(1896,1148518522240155798),(1898,1148557009375502556),(1899,13503584177088541343783),(1900,1139547611097530552),(1901,136905372786872),(1906,1013411083510292628),(1907,887310291930628229),(1908,1121522214787014809),(1909,77380587539282837779161236),(1910,71335072983970160288530573),(1912,1031424932129874068),(1913,936859236700397701),(1914,6826115028381251993623),(1915,423386197419933718),(1916,1144046262788145329),(1918,1837528577726980174),(1919,9408924972660920205478),(1920,38386715538020300621275180),(1921,71335183677961894102401192),(1923,118478530806414892184436742),(1925,4612235519709502054470),(1926,99516138307731),(1927,123709689569481),(1930,9445872513898734149806),(1931,2535603286540910613948541442342918),(1933,999912927468396679),(1934,563017029805056045),(1935,70126220505415531538866201),(1936,999917328065290393),(1937,8449626711987856973988),(1938,16617114660564635238629881849370001412),(1939,563000534513369133),(1940,631424986754742959874925396121),(1941,391858251249369095),(1943,572010484829143062),(1944,121504558719036),(1945,563012082607030308),(1948,77380587593328776247156777),(1950,436871705521192977),(1951,1139534415212748953),(1952,950360688592978068),(1953,125908511432852),(1956,3579060203603099983897),(1958,490936345016475718),(1959,3320801288470640820242),(1960,1148554810352271544),(1961,1130525566690705558),(1962,1004372544080191591),(1963,572025879535558743),(1964,13745237663752),(1965,4848070369274782622717381442863238),(1968,3468379737510098706453),(1969,1031445275041407124),(1971,8560320698774741164228),(1972,423386197419933721),(1973,1148554810352263394),(1974,136904567087273),(1975,1139547610023387289),(1976,34155954870289455863111705),(1977,138003474841748),(1978,990847447385677865),(1981,1153045214430617760),(1984,139103322169492),(1985,139104932921569),(1986,14429642806),(1987,1080994217999040653),(1988,463926290647785513),(1989,1787970838340345860),(1990,3320765255824928448516),(1992,454892702778163205),(1993,463893304023654407),(1994,1148557009174143198),(1995,463901001544704022),(1997,454892702778335252),(1998,139104932995253),(1999,3800484190580187258921),(2000,140754199961781),(2001,436889298781020182),(2002,3800452665381587591190),(2003,47833453633555),(2004,463918595274121235),(2006,56628540219439),(2007,495452590436966473),(2011,391843405828882440),(2012,8560302670631463428232),(2016,4649011904371877331020),(2017,463918595878494230),(2018,53327991848980),(2019,120960373399686),(2020,47832447107091),(2022,88255274414892394825711620),(2023,53332488618001),(2024,68725986893841),(2025,68726725287996),(2026,9482775003198496850098),(2027,1148555359436914863),(2029,1148557009912447198),(2030,62127776063527),(2033,9372081033455855206584),(2034,122060220211335),(2035,69826371084375),(2038,38386900045993434027507756),(2039,123709689569425),(2040,140204712927415),(2041,124809335308436),(2043,139104932995304),(2044,2190750330704319398414422263578668),(2047,2068941968090061800866585428148228),(2048,463924642588180487),(2051,8892402627796626940069),(2052,21762140573662811898560516),(2053,17531416839961858464342022),(2054,508967237542551600),(2056,572013781216305199),(2059,824258249356419222),(2061,12685050031),(2063,1783478785128718412),(2065,120959769190533),(2067,990907379897245829),(2068,1071983720074371111),(2069,454892702644117512),(2071,572025878663061566),(2072,963883583378350217),(2073,1148550411634647206),(2074,1071984270166999175),(2075,3210062261837581459476),(2077,463904850171043881),(2079,27204041026120537960800260),(2080,463901001410486280),(2081,29017540449518823783596048),(2082,1035949974515990728),(2083,37783101318059662709833774),(2084,463901001746030614),(2085,3800452665381587591193),(2086,896286152419237989),(2087,216195324652494865),(2088,3800277003554703745041),(2090,1071984270166507591),(2091,851250156950921317),(2093,3210048751038498021398),(2094,3726571094802407170065),(2095,549493036447842323),(2096,1062975421308764293),(2097,51682885427219),(2098,819750800968704151),(2099,968375085223272584),(2100,274748717414916102),(2101,100617461989529),(2104,391851654649405465),(2105,139103322169540),(2106,139103322169477),(2107,8191322743814277611670),(2108,10773132750418941878293),(2109,55531914371117),(2111,31131795439656287464644612),(2112,3800452665382795665449),(2113,161082346160172),(2114,17531343052985563626119172),(2116,328789163828871193),(2117,201764276387884),(2118,38085295888475773427105836),(2120,1035941177416278183),(2122,140754199961753),(2123,486445391383273513),(2124,4612194981816908029993),(2125,69827377856572),(2126,38387564200843729929953305),(2129,4685981958111746515017),(2130,1026941675414061256),(2131,941292458992803865),(2132,454917443333464069),(2133,2048766033420227623070914335358982),(2134,4685981958111477964848),(2136,9932873797),(2137,508960090381426713),(2138,1035941177416278159),(2139,1031448572636012581),(2140,17531453733450004876681220),(2141,563003286044237904),(2142,247715573369307155),(2143,68723436593188),(2144,314470621930798349222781698064),(2145,83019436843090),(2146,572024229798355023),(2147,1013430876867526816),(2148,572013783632502857),(2149,33853944789819433645621292),(2150,25993897608793307228454916),(2151,463926292795170823),(2152,436891499951816712),(2154,283753167957860360),(2155,143617668984422448746939432964),(2156,68726725271643),(2157,30830818381368988665061396),(2158,15053106176229332729888),(2159,68726724976693),(2161,15101255830),(2162,15101255863),(2163,27203708975711765798461486),(2165,62129789599789),(2167,391843405828792327),(2168,743162665576996924),(2169,30829748429675369062522886),(2170,563017031214809165),(2172,7268845915344198598789),(2173,574473998380395573308752715798),(2175,67627347927078),(2176,572019281996005414),(2177,508950742586228783),(2179,56631426015279),(2180,108311089848390),(2182,508950742452011053),(2183,508960090515800137),(2184,999908529421893767),(2185,391835709247488007),(2186,319781964573900807),(2188,62128782958640),(2190,123616465476733266517180420),(2191,572025878461669447),(2193,1148550411634614455),(2195,70126220505421030774726681),(2196,105011884302446),(2197,391858250309730311),(2200,815242802086527030),(2201,68726724984891),(2203,1819484489450373164),(2205,8560329705973257527431),(2208,1837538475210555468),(2209,1139543212379906212),(2210,490917101146767368),(2211,9335083949869669654692),(2213,69825297096763),(2214,1148550411634647238),(2215,3763586205431351590988),(2216,1783487578738401321),(2217,75264229494182245739954328),(2219,68726725247027),(2221,123314603001751481291939888),(2222,37480722248671019093499948),(2224,141304223744096),(2227,29140078370836),(2231,391853304319385607),(2232,247727119852232742),(2236,1085497268072390852),(2239,807160482324201356930176049158),(2242,84122774061188),(2243,69827377356839),(2244,237713202851774116047855476780),(2245,3579060193706555678737),(2246,1153061708313157854),(2247,563012082606833700),(2249,563000534983155748),(2250,391858252457369607),(2253,1153061707239112815),(2254,1040457421158785193),(2256,1031427681043259561),(2257,12819292332),(2260,17114587340),(2261,1139547610426384537),(2262,9408884439714383716527),(2263,633902378027517761154866208951),(2264,8818584112558756855958),(2266,114903864606728),(2272,10847144917140509089798),(2273,76473819401112418329657513),(2274,100615448477828),(2275,12282159236),(2276,100615448576132),(2277,572024230469156911),(2279,328776518169952263),(2280,23112570688101369780689708677646502398000314450070),(2281,490925348289396781),(2283,572019282331172911),(2284,2048746225472978488259036617703428),(2285,722987208043732522256977526788),(2288,1747451636101980164),(2289,222660030251014),(2290,9335097462319832473769),(2291,454896551404675113),(2292,10268893316),(2293,8892375605650314879142),(2294,391843406298685460),(2295,123710025187532),(2297,617055276256231441),(2298,490934695480574020),(2300,55528894382085),(2301,623994323909329235073576566948),(2302,29319956398883712532529156),(2304,364833905914200072),(2305,572024230469533743),(2306,391835709717291015),(2307,463924093772226582),(2308,495452590436704303),(2309,508963389318815791),(2310,279805279438555332391464910852),(2311,62129655373872),(2312,62871780490838325389951121),(2313,1085493418036633764),(2315,70126184003803232857030790),(2316,1139537711398584407),(2317,77077839584549018143350918),(2320,136904567095465),(2321,567488191758958631),(2322,38083487882363923601915926),(2323,1085491219885859020),(2324,1040432131183337622),(2325,9408979020254092533908),(2326,9445818456959310471328),(2327,9408915964911775596741),(2328,6789226075724599992467),(2329,17115798362061032546993464388738154519),(2330,31133160660864922755940356),(2331,255033179546521786635035754500),(2332,1071983718196207782),(2333,30225285519868054475153412),(2334,1085494517682479270),(2335,1153061709319823535),(2337,15089828479207433445385),(2338,72846340961463739788607638),(2339,76473745605057998487994392),(2340,495452589698260999),(2342,1139547610426384585),(2344,436889300593090577),(2345,9187527987482803634230),(2346,1153061709319626942),(2349,122610379243724),(2350,139105066926284),(2352,77380587498685011130130452),(2353,1085494518957596873),(2354,139104932995124),(2355,8560320698774204096645),(2356,8560329705973257265287),(2357,3800421132487614603289),(2358,8560329707621518287023),(2359,76775645027646455489609894),(2360,14765744324),(2361,22541666254865),(2364,1121523314298626201),(2366,7674732831760427630725),(2369,1044949476248707141),(2370,1139543212782469326),(2371,810742502202318983),(2373,77380661434356521609183406),(2376,828762947488784520),(2377,1121496923267866760),(2378,1031449124270817376),(2380,564563529583925776382690467982),(2381,77380587633869427754893521),(2382,105016045502636),(2383,270245118056177705),(2384,9445881510652762808527),(2385,328789163828887559),(2386,8560329705973861367943),(2387,689131017068421252),(2390,2292135137996457148764911801876486),(2392,860244157368016937),(2393,1130507972356915350),(2395,8560226109437932413063),(2396,508967235126427693),(2398,9408879922918737887377),(2399,38085258954455229361668140),(2400,238718270792957957),(2401,5903647236803349586053),(2402,1148554809681158351),(2403,139104932995303),(2404,76473745614119079718666312),(2408,1040442028197036164),(2409,51683154124822),(2410,824256599887757462),(2412,69825095983126),(2413,29139474219027),(2417,16980336836),(2418,9335097428777613656104),(2419,626472924070994128539286405288),(2420,109414628007944),(2423,119860593500357),(2424,1040433780786299047),(2425,391843407708028953),(2426,900742467610157076),(2428,120959433744517),(2429,1044961022799741061),(2430,436896996302168089),(2432,71334740861516989100040337),(2433,727939572700690847966047551493),(2434,571987392802971689),(2435,557130448407167381872397394055),(2437,1153061709319905463),(2439,328791912607907865),(2440,54432134520902),(2441,436896996301938708),(2442,137454121869490),(2443,77380587593335930254500013),(2445,140754200436937),(2447,3800421132487614603286),(2448,77380661434356521475211412),(2449,887268506998317097),(2450,77380144848951916751347888),(2452,77380661420846272550281435),(2454,8301967182757513871510),(2456,463922444773285961),(2457,40133852315665),(2458,9445872508951267442836),(2460,3800421130838347161625),(2465,1040455772629491847),(2468,9445746397716005118153),(2469,810731505945059460),(2470,9445746397716005101769),(2472,140754199715894),(2473,14905541203348301398060),(2475,76473745654665219992256567),(2476,633901773084934043534945067157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc43d903710c5 0x53c0ef82070042 0x6aa010c0af0086 0x135407585070ab6) (w 0x3c0d883c709ee 0x44409c813f02b6 0xb7c05c92290742 0x286443d889b00e2)) (q (w 0x171c27d8eeb070a 0x10c10388630aa6 0x53c0ef8021015e 0xbfc830800e8243) (w 0x2b9c9148b5b027e 0x171c3a087391432 0x60e16f80af0086 0x468c0df91c723a1))) (q (q (w 0x8c442481f709f6 0x7140f581ef17e2 0x1c416f8183061a 0x1e1c43d889b1172) (w 0x81c2a988630242 0x2bc021814f03be 0x286462741218042 0xb7c0ac81112452)) (q (w 0x21ec431889b00e2 0x1cd42f3418381de 0xc0c1c88ddf090a 0x87409f832f0666) (w 0x458444d800f05be 0x41408681830f0e 0x171c00f86ff0242 0x53c0ef82070aa6)))) (q (q (q (w 0x22bc01080af0086 0x860f79060803f 0x4a92090c1df029d 0x13840078d21042e) (w 0x171c5d58db709c6 0x60e085861713f6 0x15c06680592369 0x212415d81bf0166)) (q (w 0x28645388c332666 0x91202bc3ab070a 0x96c5b289190536 0xb8c170800f14e2) (w 0x226c08d80568343 0x185c8f28ef10312 0x1bf202bd19d0b8e 0x218c0d0805709da))) (q (q (w 0x46748f289fb2386 0x171c0f2899d0aa6 0x7c09081830c2e 0x8340578043029e) (w 0x154c00f812105da 0x107a00fc043029e 0x4140078f0f07da 0x53c2a98ba325c6)) (q (w 0x184335812103de 0x24dc1de86150bc2 0x2bc02185c7003e 0x10e3c188ba803f) (w 0x23d202bc3511171 0x7c47688871f3e 0x2be7cf88b480c3 0x22bc0308951116e))))) (q (q (q (q (w 0x22dc02b88ae80c3 0x22ec4a080578ac6 0x10e021872912c2 0x27b2030c01f00c2) (w 0x22ea090cf9b20d2 0x7c021806126a2 0x22141a8888a80c3 0x13ec43f888315ca)) (q (w 0x22dc74788b4829f 0x1e0c9a8418390f6 0x18431f863d0306 0x60e52d886280c3) (w 0x60a0c4c56306a1 0x22bc459887b00c2 0x2fdc1cc4061911e 0x23a474d41838f0e))) (q (q (w 0x428c47d41a18aa6 0x77e47681ab9206 0x7c2cf81a10f0a 0x6847c188708343) (w 0x18400f81830c7a 0x7c36588868307 0x3ce447641a18f0e 0x2312103c787003e)) (q (w 0x68410387871e72 0x4b920d0c18300c2 0x428c48142078b26 0x7c93588a91fe2) (w 0x1c0c00f88ed11f6 0x77a103c01f040e 0x18f410387850ef6 0x18400f81830342)))) (q (q (q (w 0x4d5c36592468307 0x23d43c28f830c7a 0x1842c9801f0306 0x2fdc36588648307) (w 0x232c3c28f830c7a 0x60e030801f0306 0x18f49ab8c7310bd 0x21dc3c28dab1f06)) (q (w 0x60c44c88951122 0x22ea030c01f00c2 0x1847ce8183803e 0xe3c75283f68343) (w 0xb720efc63d00c2 0x156c7ed8fc30cf2 0x53c43c811b0a16 0x2934453414f87a6))) (q (q (w 0x77c0a793391142 0x68431e8183071e 0x7c02183d300c2 0x21b457b8e74829f) (w 0x68600f88f51d4a 0x3dc51a811119d9 0x23e42b1815d01de 0x68445283391502)) (q (w 0x1c446f8af70d56 0x7c47a8ea510da 0x39d445241a19106 0x1c40d0863d071e) (w 0x1847528af710da 0x220c46f801f11ea 0x22bc00f8043029e 0x4d6499a8bd48087)))))) (q (q (q (q (q (w 0x10c03081831b56 0x23b40d588f480c3 0x1e143c3877b1196 0x10e00f804300c2) (w 0x18624f81b70b49 0x127456789890b49 0x16920a7c1cd0ac6 0x392c61a41a1836a)) (q (w 0xc3c71f86fb16ce 0x375c59c41ab8216 0x1d0c4a584f90df6 0xd1c08581ab070e) (w 0x53c45a41ab868a 0x253c0d5888f1172 0x60c457887b0e52 0x6ac0d088628357))) (q (q (w 0x22bc45c8563093a 0x6ae0c18729129e 0x77e54089af117d 0x1c40ef8e751135) (w 0x22e4431849d036a 0x60c90c887b115e 0x5a406841df8086 0x2f449908bf31f0e)) (q (w 0x155c61f8e99125a 0x212491f83072352 0x5a638381b1036e 0x22fc0b48d4b060d) (w 0x22d445c849d029e 0x3a94447887b115e 0x10c0c181ab03be 0x10c0c192c71166)))) (q (q (q (w 0x4d648d59218829f 0x10c3c28dab19ce 0x1d72021c183029e 0x1a920a7c7170726) (w 0x1464150860508fa 0x1dc43b986f32566 0x6ae30c8d4882d3 0xcc20efc10d1705)) (q (w 0x22c7614207a122 0x9e435e8672841b 0x2a146a28c3f0bb6 0x1d7a116c38f0746) (w 0xcc483b83910ab6 0x8fe3488bae8477 0x401a14dc0fb0f35 0x95421784b90d52))) (q (q (w 0xc160fc90d685bb 0xc1e3cd85411015 0x16da1a0c18d0e65 0x13c21a2c5750a96) (w 0x16da1acc4f90a8a 0x23321ccc57f1c5a 0xe8647288ef178e 0x4c421d1c4410cad)) (q (w 0xfea1fbcd8b08c6 0xc72241c5150b16 0x3cc07d8305180e 0x80c58c448585aa) (w 0x181c02a821e8a8b 0x2084266459f8c12 0x4a6a266c4310866 0x1c7426684c31c0e))))) (q (q (q (q (w 0x6fc2da84e10a9a 0x22c2266c54d0b72 0x3554208454d803e 0xb5486645d582b6) (w 0x57417a803900ce 0x4440ac45db82ae 0x17ee0df88488bbf 0x8d231fc0550665)) (q (w 0x7340388abf050a 0x199623e86dc8c87 0x19ce2e392f10c1d 0x10d234cc6f70c1d) (w 0x15c426646a588e6 0x1b1e1c08c5e8d7b 0x1b2e2b286810ebd 0x1b8634d83ef0c0d))) (q (q (w 0x1ce60ad801302ad 0xf6e10283db1565 0x1d3c3a6871b0f21 0x171c30986068e7f) (w 0x453402a90328e83 0x34842a884f08e93 0xdf494f474f886a 0x1dee37d8e4a8eab)) (q (w 0x2ada3c8c1b71a71 0x129a3d5c1ef16e2 0x20c432d44a18942 0x125c60844a78fbe) (w 0x1eb630985e48cb7 0x31a43988711208d 0x3bc51a47af8a8e 0x1ece0ad815d0222)))) (q (q (q (w 0x30923dbc0ed10f9 0x1e246a347cf8b12 0x32bc131822e8fa3 0x1ddc94547d38392) (w 0x10ee21f843a9043 0x1cca301c6030ad5 0x4102412c4f90a76 0x120c762485d80b2)) (q (w 0x2092241c4df026e 0x3612412c3ab0b9e 0x392c1e4485f9b16 0x1c6c3bc8b6290c3) (w 0x21e6233899490ef 0x81610283d70bf1 0x6b2445c55b19a5 0x11cc1fd489188fe))) (q (q (w 0x22562a88b3a9127 0x19ec48d8da915f5 0x22661bf8bf4912f 0x3bc0a88b6f19a1) (w 0x232e63f82b6918b 0x17ca476c39319e1 0x3572477c5f51b0e 0xdcc39949098a7a)) (q (w 0x182472a8b22921b 0x16e2491c6131616 0x122486349258896 0x24b62a585b8924f) (w 0x27e24a2c1311375 0xa8435349478a76 0x23ba4a9c60b0c0e 0x187c6b0495b9002))))))) (q (q (q (q (q (q (w 0x25ce0778b4c92df 0x209a4bec62b142d 0x317c4e949878c8e 0x46c1ed8a129313) (w 0x170c2e883b1075a 0x151c85943db8c8e 0xdfc07c8ac28ba3 0x268633d8fae9317)) (q (w 0xde41c092031329 0x26965a385490a82 0x269e26b90d90a09 0x26be24e855d0b39) (w 0x26ce2bf81bd1e35 0x14224ddc5711cb5 0x14dc21a49c38dca 0x271e2e383ef0dfa))) (q (q (w 0x31d42f286111d3d 0x3bc41e381ef0042 0x1cf42f349c98b8e 0x138c1b6473d85fe) (w 0x1c8498a49cf9e1a 0x28167b38a1693f7 0x942114a0b883e 0x178413c844d03e2)) (q (w 0xe043974a13942e 0x13d250dc7df208e 0x31ac4d24a3d8212 0x2696323870f16ea) (w 0x22b2525c0f30f31 0x177427a4a5fa4d6 0x29c618785dd9c96 0x2f52539c9f913d9)))) (q (q (q (w 0x36ec3814a8f9cde 0x13e449486f308a6 0x21845b3492989e6 0x15042a4899490c3) (w 0x13f254fc3790702 0x273227ec06700ba 0x150c2d34aa18222 0x8fa55fc493157b)) (q (w 0xcc0fa4acb87de 0x381a574c4f91d0a 0x7d431583bd1c5e 0xbe2574cae9005e) (w 0x4be257ac0f906fe 0xef47174b3b8066 0x2d425a80c89693 0x2d6632f85e0969b))) (q (q (w 0xdfc8c94b5b8c4a 0x2d265a48e3096c3 0x2cea5b1c5851d81 0x2db60848025172e) (w 0x137c019802f09e9 0x14a423d8d2096df 0x2de626f8d6d0a2a 0x2e0e30384810a21)) (q (w 0x2e3e23e84810a2d 0xa6a5cbc0711a39 0x1c42ea429b81e6 0x2e8e9348d60973b) (w 0x2cea587c3ef161d 0xa3c8464baf9b46 0x2eee2e185f71292 0x17525dfc5512459))))) (q (q (q (q (w 0x2f0e20284031a96 0x325a54ac05d1529 0x62c1a04bd189c6 0xfb403d84228683) (w 0xe0432787328847 0x2f763298c8e97a7 0x340a5efd2250635 0xed25f1c80b060e)) (q (w 0x15c47604be58872 0x12c43c485b497d7 0x1eb62e387ac97df 0x28f25f9c5851a41) (w 0x4142794a3d877e 0x18c47fb4bf789c6 0x98412f82f89803 0x265e0178996980b))) (q (q (w 0x240458cd507fd 0x13d42d990f89823 0x177459c4c159c26 0x5d4007841d01ca) (w 0x2d9c2d9816f1bb2 0x375c6da441d89e6 0x3c5418b391bb2 0x107620e86fb09c6)) (q (w 0x10745b68f411829 0x2ce66d588bc883b 0x14525b6c781196d 0x18ac7554c158256) (w 0x30961e18e52983b 0x16d40b184730a2d 0x167a0b1c5771ef6 0x7146574c2784aa)))) (q (q (q (w 0x30ae3bf92a09853 0x183a616c5510869 0x18ac3814c35a31a 0x350438a8b04989f) (w 0x31463ff88010fb6 0x14524adc95b0fb1 0x39ec4f285851912 0x318e0a184df18b7)) (q (w 0x4402639caa91c25 0x30c46b64c758ac6 0x31ee004810e98f3 0x31f609881430691) (w 0x41d4871934b151d 0x97c6574c7f8f0a 0x383a325c64b1726 0x2dac6f54c8387ea))) (q (q (w 0x322e15a904e96d7 0x1ad264bc2b30d75 0x31444774cb5893a 0x151c0da8ad891df) (w 0x182402a823898a3 0x14c437e4cb78c0e 0x37407085130a63 0x2de407286fc81c3)) (q (w 0x38427984f50a56 0x45e2072c5c709be 0x32ee6908b798cbe 0x3306322870f18c1) (w 0x26ec2798e131405 0x2c3c3a7854b17d6 0x2c0724cc589be 0x2ff40da8bc28017)))))) (q (q (q (q (q (w 0xfea5e1c071149a 0x1462664cd971d42 0x1743cd4ccd8286 0x1d241fc4cd580ce) (w 0x4c47604cdda29a 0x33ae05681a699cf 0x11dc239891d1221 0xef437b897c99db)) (q (w 0x1fdc32c497d9c62 0x10cc2b8904499eb 0x1854150860a99ef 0x1a8c35383e90b8e) (w 0x1a8e2628e568543 0x324267dce7b188d 0x2b2a648c6950b12 0x2f2c3ae4acb8c22))) (q (q (w 0x1d64234840a8ebb 0xdc25e5c5650916 0x1de46b7407780ee 0x104c01e83e099fb) (w 0x1b4c06843e18816 0x148406b8f4e8da7 0x340e1fa851481af 0x3416173813d065d)) (q (w 0x144a5a7c109169d 0x156c5b44d099a96 0x397c50189e49a27 0x345e0a08d029407) (w 0x5ec60c4d1d89be 0x175e13285d69833 0x14e263dc00d18f5 0x2482018c4f10062)))) (q (q (q (w 0x350465e45398372 0x34ce05680cc9a5f 0x334269ac7211ce1 0xa8c5074d45878e) (w 0x353e38d87711e2a 0x137c7098a03133d 0x35ae3bc8d4e9abb 0x1a9a0a0c14107e1)) (q (w 0x327c67243f18546 0x3ec5254d6f877e 0xfde23083f69497 0xa661b0826f0531) (w 0xd8626b84d92559 0x2a7407d80151319 0x1176776845c953b 0x422a6b8c0f910cd))) (q (q (w 0x242c3ae914b0526 0x35ce38785671fce 0x35321d9c0170765 0x44ea6a6c3f908f6) (w 0x498c21a4d7987da 0x13a627489d89af7 0xb7c18483270f4d 0x3616151833293b3)) (q (w 0xfe2594c2191652 0x2c8c09e8435175a 0x182c304833308fa 0x29241b58725001a) (w 0x171c16f84e30dfa 0x2762392c25704b2 0xdb41b28725020a 0xb7c2e384e30dfa))))) (q (q (q (q (w 0x2766082830c8e4b 0x96c0f585e304fa 0x1c9416f85c70432 0x178c33083f0975b) (w 0x1bf412d83030ed6 0x38c5948333065e 0x11f439282df01ba 0x171c5d686090c16)) (q (w 0x178c13e830c9b0f 0x28c492e4d8b83d6 0x363c6b48fc69b1f 0x4f407383f90dfa) (w 0x362c12d91ad1652 0x182c304847d1b0e 0x171c0068725175a 0x2d6421a40e785be))) (q (q (w 0xdac37e84e11a42 0x18141fc80530666 0x341c6f3825b05be 0x3a302c6910b8e) (w 0x2d6610e872583de 0x2d645d6cab7001d 0x18143058b59843a 0x2eb2302c5c701ce)) (q (w 0x18225d6c00f03de 0x2d6607385c716b2 0x7ac6c584ed0bc9 0x2c8c3b5839d0dfa) (w 0x182c0298b290666 0xb7c2e38bad043a 0x3a594cb5901ce 0x2ca43028d7924ce)))) (q (q (q (w 0x181607385c716b2 0x39e2e380e71759 0x39c594c3f52275 0x1c9a073c5c70c0a) (w 0xdac3368669073a 0x139451f46058862 0x102453e85ba947f 0x48c458f4b598912)) (q (w 0x341e16f8bdb066e 0x468c19980532389 0x35e616f81ef03d6 0x361e07386111171) (w 0xed4000801d0415 0x1f6c3eb87cb0fea 0x35e66bc85e68417 0x123410589a70c8a))) (q (q (w 0x29941d58a4f092a 0x22bc45888bd00e2 0x218c45d887b0a9a 0x17ac2e583111b0e) (w 0x185c30986150b8e 0x39c2ff8d070796 0x8429589d48417 0x18146bc49d59a8a)) (q (w 0x3c3419989c70786 0x1bf44ea800f027a 0xfd41f784df1336 0xb7c2e385ff0416) (w 0x1634393420b81ce 0x137c1e184f70aae 0x146429b8d310a6e 0x82c09e8f0d139e)))))))) (q (q (q (q (q (q (q (w 0x171c16f84df0dfa 0x1cec22b8e9e8a6f 0x35140f78021061a 0x12043b483f08bff) (w 0x87428c860f0666 0x4342ff43f1828a 0x3c08285368bff 0x137c37e83f10bfe)) (q (w 0x39c30882df0b8e 0xe1c18643f18416 0x8646c2438783d6 0x82c16f825b0ce6) (w 0x14ec39888bc8433 0xe1c186837317ee 0xb7c4e7821903d6 0x171c573870d020a))) (q (q (w 0x96c5c286728a6f 0x4e429b45ff86ca 0x18163918b0c8a6f 0x1cee39384330d4d) (w 0x183c39d8721245d 0x1cf4010800f043a 0x95c0f5830d04fa 0x184416f85c704aa)) (q (w 0x9f629b820b01ce 0x1c9c21889c92391 0xb7c37e85370432 0x1cf607386130b8e) (w 0xccc4e3c1ef2391 0x1cf41b2836b061a 0x1bf429b820b0c0a 0xc32302c5c705be)))) (q (q (q (w 0x87433983650e4a 0x39c13e86050bfa 0xb7c37e85370416 0x13da13ec3370b8e) (w 0x1a7c69084350aae 0x1c7c1c3867304b6 0x1bf4105827d0e3a 0xc2213ec5c705be)) (q (w 0x1bf413e8a830bfe 0x9f610582df0b8e 0xbfc1c6899d0869 0x155c3a642ff89c2) (w 0xbfc4e3830c86cb 0x86412d8b850d3e 0x82c16f85c70ce6 0x13e213ec27d0a6e))) (q (q (w 0x824007802108ae 0xf0c2e3853705be 0x17f60f58f2285ff 0x17fe353839d0411) (w 0xf0c2fe91a305fd 0x9642ff42ff8b8e 0x4fc10c45ff85be 0x3c10e860f0bfe)) (q (w 0x39c30882ff021a 0x17f421785370416 0x10d210cc5c70786 0x22fc34d876b262a) (w 0x22ec2a688bd176e 0x86416f83910cf2 0x82c2e3821d0c1e 0x824073861307e2))))) (q (q (q (q (w 0x27ec21a420b85be 0x4cc5bd42ff8d36 0x19ac1c2827c8267 0x7bc01089c9061a) (w 0x82c007810d17b6 0x184c16f85c70432 0x451a073c53701ce 0xdfc45e420b83d6)) (q (w 0x19b469085e08433 0x138463d84f484fb 0x14de3bf8fa087e3 0x7c2172c2e51355) (w 0x12e421445fd9822 0x2aba302c3b70bff 0x3d6201dc03d0076 0x10c42c8467381f2))) (q (q (w 0x48143cd4725885e 0x1e24728473d9326 0x267637691948ed7 0x26ae5cd8ed71291) (w 0x271e18d91c10639 0x1e845ba83af23e9 0x1a1c59287dd0876 0x1c4c2f68318875f)) (q (w 0x159c1d784ff05b6 0xf4c4858c1f02aa 0x135c1d745ed96ba 0xe4c3ab9063120e) (w 0xebe1e98b5d0bda 0x10ec5ba843d1e99 0x242c1498b3e8bdb 0x16162c28ce68e27)))) (q (q (q (w 0x211a174c2e91831 0x15449a64847837e 0x273e3c28e6e9393 0x1eaa2ecc7850bb1) (w 0x184411f47ab821a 0x26ee27289ba847f 0x30524eac785151d 0x15f461549fb89ce)) (q (w 0x2abe2c48cec951f 0x8b2586c54f1769 0xfbc5c1422d8eee 0x248e2e389229707) (w 0x4b6a430c10b10c1 0x4fc9834b8581e6 0x2f6e71e8dc0976b 0x128227ec07109f9))) (q (q (w 0xee45bc44a1844a 0x1e04390932896f3 0x292414b86089823 0x12c42434c158de2) (w 0x30ae8a786ee9833 0x20f421685670eb9 0x99c5154ce7a282 0x286a676c37d2136)) (q (w 0x2e0250dc42d0e1e 0x14743984b8184aa 0x329c1174d318e22 0x1ab42328d00994f) (w 0x2cfc2ce8b250526 0xd5418d4d459216 0xfcc11f435786ae 0x3c21a8a17047f)))))) (q (q (q (q (q (w 0x13d45e8845709c2 0x10d26bcc5c709f2 0x8fe2e38b5b047e 0x2d7a5adc5791cb5) (w 0x18947324b5f8f0e 0x361e1a18ea29b0b 0x24962bd89251685 0x39fc28884b707f5)) (q (w 0xfee379842f0b6a 0x27a25a1c467223d 0x2cfa6c7c18b031a 0x17e2232c46508c6) (w 0x103a6c8c28b0526 0x223a5f2c41117ca 0x15d44964d959d4a 0x24b62bd8d5c8aeb))) (q (q (w 0x2dea6cbd0e51155 0x2d493e4b7b827e 0x2c5e3bf8b169b4f 0x28ca6d4c77f0d45) (w 0x7fc4894db58756 0x13842a58e069227 0x158c2f8897a9b6f 0x35826dcc11b042a)) (q (w 0x27ba6ddc6f70c26 0x2e415183f900a6 0x358205ccb2308fa 0x158c7d242a387f2) (w 0x1a3c5b549ef8236 0x161c3b84b6b8efa 0x72c3d24dc18e42 0x2f8437d89329baf)))) (q (q (q (w 0x183402782a697c3 0xffa153c6110436 0xe401d4ddf8c36 0x28ac834898c8077) (w 0x24dc1de8a129bcb 0x407c13b4a138b8e 0x382e3cd87a51bf3 0x2d4443086fb1bb5)) (q (w 0x3a2c01048619656 0x152c4a54ddb83de 0x73c3d0494b89c2 0x41c0808b1e9c37) (w 0xb7c1974e1f85be 0x4ac2738b8c9c43 0x38b662490bc971b 0x30a63238c290615))) (q (q (w 0x149e0ab852702b9 0x15742168c0d1579 0x38aa55ed0dd0ac2 0x41ec84d4c0d8986) (w 0x6144f44e338caa 0x158c29e8a690b42 0x29a62b18712830b 0x104271fc1fb0bed)) (q (w 0x20d43ed8cd52402 0x3872722c68b1066 0xfb42994e538f02 0x380630f8e008a67) (w 0x39ae1d68ca90825 0x13e255dcabb0635 0xb1415f4e6d878a 0x39be0468428857f))))) (q (q (q (q (w 0x27ca6cfc7011b3d 0x38be37b8e2f004a 0x30e273ac6251a91 0x11342fe4e798dd6) (w 0x37c450b8a0b04f2 0x3b6c7f145fd8f5a 0x37ac33c8f569417 0x3a3e66a815a9d17)) (q (w 0xd2748c3911575 0x151c70a4e93877e 0x96c5248a369d2b 0x3a6e38d8792946f) (w 0x1672750c3f70859 0x8d268fc5431a3e 0x325a00bc017003a 0x18545094c978c9e))) (q (q (w 0x36e66dc8ef69427 0x1672755c55f208d 0x473a757c48f0ac2 0x19c7ff4eb1822e) (w 0x104465286ed0076 0x44642848fa7149e 0x34d275cc11b079a 0x98c4654d358866)) (q (w 0x1552131c6b50d72 0x42d22aac1311122 0x7e4653489188fe 0x329e2be8b409197) (w 0x724158809d04d5 0x29aa04ec65520f6 0x434469741c9887e 0xb6c1c9835e84d7)))) (q (q (q (w 0x6c7c642b18e2e 0x171c3088de694d7 0x3b0639087709bcf 0x27324cec99d0891) (w 0x9ac54980f7180e 0x2702135c071036a 0xcdc51a49c18f0e 0x5bc047834a9d87)) (q (w 0x472c67f4ecb82da 0x242c3ad846d132a 0x32ee65d84349d9f 0x39b2769cd03001d) (w 0x4d46814e6d8aa2 0x2f5e5eb888e9a07 0x36fa6edc5c71bb5 0x2434184416182c2))) (q (q (w 0x13d427c86fb0a76 0x22f432391e9020e 0x41c6ed88b51172 0x384c007490da3d2) (w 0x13e427092ee9b7f 0x160c69a4ddb89e6 0x214e8c588529daf 0x245c4c6814d0461)) (q (w 0x41241c98113022e 0xa5248bc1ff141a 0xa3434382031f5a 0x2a746034edd872a) (w 0x3b8662682949dbf 0x142a633c37718cd 0x14ec5394ee39686 0x1cac99184f89dd7))))))) (q (q (q (q (q (q (w 0x5fc3ba472b8a76 0xc74145923682ff 0xa42776c2d51256 0x3bbe08582918aa2) (w 0x107a778c13b1261 0x3c48fe4efb87ce 0x3c2670b89e69e0b 0x2b1c1bf854713f1)) (q (w 0x3c4600f88fc93f3 0x3332789c9f911f9 0x7c7894f158b16 0x3c6616c905e9e27) (w 0x3c6e02a80490841 0xcc2791c37f2135 0x3872796c049008e 0x1fb41cb4e1d8ae2))) (q (q (w 0x3cd613382f88fdb 0x3a79bc37d2136 0x351279ccbf71676 0xde40c28b751a3e) (w 0x151c38789e90702 0x3516011800e830b 0x234279dc01f11a9 0x4940ac4f45803e)) (q (w 0x3d2e03586729e8f 0x242c3f6c7d50fd9 0x171c8fd87ac9e9b 0x3d660f88f4f8c26) (w 0x37c213ec27d0869 0xef493383031af2 0x2d4430985c7126e 0xf1c22b8df09af3)))) (q (q (q (w 0x184c2e392fb144e 0x2c527aec00f144f 0x3d727afc2f501e6 0x3c0a7aec5c715ce) (w 0x139c7084f658cea 0x171c5948ab505ce 0x39455a4f678c26 0xf1c7ab88b11652)) (q (w 0x394435f85e10bc6 0x19e49638cbb117a 0x37ac7b588bf0d22 0x39644d86130b8e) (w 0x2b1a7b5c3270a29 0x37cc029833305a6 0x1d9c3b08f5d043a 0x486444788bd1ca2))) (q (q (w 0x171c6f580e70292 0x1c8413e4f778c26 0x3ddc45f427d9492 0x171c6f586791eae) (w 0x52490c88bd0c26 0x2be44314f7781ce 0x22ba7bbc6131eee 0x3c0c1508645196a)) (q (w 0x171c12a869d0d3e 0x3d7234fc8b90cf2 0x1a7c353827d12be 0x2ca426f8f6d1706) (w 0x226c0738f771162 0x39430985c71bd6 0x1a7e3c286bc81cb 0x1eb413c8b6f03e1))))) (q (q (q (q (w 0x327a5b7c0e71be2 0x1e3a7bbcb6f078e 0xc846908a3f17d6 0x3ddc5b78e5116a2) (w 0x181c1f78a3b0c12 0x2c8a190c5c70c26 0x3d9c12a8c130ec2 0x184c2e385e31e06)) (q (w 0x10d23b0ce5101ce 0x1d842298a3f96c6 0x2dbc7bb8321171e 0x37cc7ae43219136) (w 0x95412b8b230e76 0x171c3c28f650e77 0x1d8672880e70c26 0x2c8e46892190f1d))) (q (q (w 0x3c0a3b0c4530ec1 0x2c8c3c287610e76 0x184c57c8e510b8e 0x1cee72889eb01ce) (w 0x37c413c8a2703e1 0x23423b0c7ad01ce 0x3d724f5d2190f0a 0x10cc7b282570e4e)) (q (w 0x39c2e383f9085e 0x8743b083bd0c26 0x1cec30486071476 0x2be472889eb0ec2) (w 0x1cee07386130b8e 0x1d8670882570e4d 0x1cea4f5c5731d81 0xc8644d80e50642)))) (q (q (q (w 0xc8439dc7d11165 0x39644d8f6d01ca 0xc8644d833d1d45 0x2fec41380ef0e55) (w 0x247c212472b839a 0xfa4753813502ca 0x2fea591c61f19ca 0x42c20e4b6f8a8e)) (q (w 0x37ce44c887a883b 0xc22751c33f10c5 0x3a9e19c82df20ae 0x3a9c0868b7b001d) (w 0x134c29b88b5117e 0xce459582df01ca 0x2fd445a45379136 0x21ec753c37f16f7))) (q (q (w 0x14dc447832101ca 0x3e847b78c7e8a6f 0x49844694ec18f0a 0x3bc4478ec110fa) (w 0x27542a980431f42 0x14dc45e924d0f0a 0x14de190889b01ca 0x22e2760ceeb1ee9)) (q (w 0x327c76945378a6e 0x3bac1738b4a9dd7 0x174445e4b4b993e 0x3d76190887a9e07) (w 0x22f27b3c5271579 0x22c406d8f6d9132 0xcfc45c80e5116a 0x3d7444d8339111e)))))) (q (q (q (q (q (w 0x226a7aec89b1d46 0x339497a4f759d46 0xc8443d80f91f0a 0x3d740da8339111e) (w 0x34227aecf751136 0x22f2550c49d1542 0x8744df4d098a8e 0x2d2a4dfceeb001e)) (q (w 0x346a273c9bf09ce 0x139c26f8e131c7a 0x16343c744e78e12 0x223a4dfc70713ca) (w 0x139c4df4b4b81da 0x3d7429b889b16c6 0x562273c89b0286 0x10c45849bf80e2))) (q (q (w 0x22f43238b6e9a37 0xc8427381cd1a36 0x39445a88b901ca 0x10a5b7cf5d1656) (w 0x3f4a775c87d1656 0x3bac444837f0c8e 0x220445c8f5d09ce 0x222619080e516de)) (q (w 0x2dbe59580431415 0x425450587431e71 0x219c099906b16a6 0x21ec5b782df01da) (w 0x17444574133911e 0x2cac4c18a0b90c6 0x223c0998a81117a 0x3947ae84e71112)))) (q (q (q (w 0x22e429b889b0642 0x4ce1bf8c5881cb 0x39607285371165 0x4a4a190c6f712e9) (w 0x392048c0910376 0x3a47b544e78e76 0x392074c89b09ce 0xe945b545379a8e)) (q (w 0x139c0728619117e 0x2234447473b9136 0x1c4273889b0672 0x223662888b09113) (w 0x22264448edb01c9 0x222443d833d1db5 0x3802444c89b01ca 0x10d4362800f0776))) (q (q (w 0x13946f58b2924c6 0x14dc27386190dee 0x226c1f48b1101ca 0x1c24074860c8777) (w 0x34440078d630d8a 0x18641f48b110776 0x223407285371136 0x22bc3c188bd09ce)) (q (w 0x3a607285371112 0x226c0748ea31db5 0x254a072c73b01ca 0xb8c4ec40b98172) (w 0x13e4086834881d3 0x157496943bba046 0x139e323883889cb 0x272a29bc1311c79))))) (q (q (q (q (w 0x3962362c54b161e 0x29ea39dc3ef0b16 0x288c45e48398c8e 0x22368c2816e9113) (w 0x47e08f83d50a15 0x218a177c2ef084d 0x188631083d595fa 0xd224bac135001d)) (q (w 0x27546d58e511b02 0xc443c2924d0aa6 0x16e24c1c7d101ca 0x6f44a2857b0aaa) (w 0x25049268e511a36 0x226445c45559166 0x22d475287d1111e 0xd1a4a0c87b1ca2))) (q (q (w 0x27664478af1083a 0xe6412a86a70b3d 0x184c51391e91eb2 0xc4444c88b50b8e) (w 0x21ec17681bd01ca 0x309a1ccc7891172 0x171c3098f651eb6 0x26cc1bf8bf5116a)) (q (w 0xe642a58551086a 0x22e443d80e50622 0x2dea1ccc2ed0f12 0x10d41f2837f1426) (w 0x22e443d854b0aa2 0x24dc7534a1385da 0xbb41cc8a1315d2 0x1e2445c887b13b2)))) (q (q (q (w 0x155445e8e4f1282 0x223a1ccc3911166 0xad40378ea52056 0x12dc25f88af1092) (w 0x3a7443d88b50efe 0x22e43bf8e51086a 0x1a6c71344b78356 0x22bc82e8af08aab)) (q (w 0x394445a8e490e0e 0x6ac45c82b50efe 0x21ec25b81c11092 0xe443bf855513d6) (w 0x218c31083991166 0x187c30980428733 0x250683d8ff8896f 0x16fa4ecc16713a9))) (q (q (w 0x2764474c55311d2 0x4b1c6d5924d13b3 0x14941af49eb9ca2 0xd7e2368d01140e) (w 0x149634d84731869 0x3a924bac9751ad9 0x37ca20ec347083a 0x1f4445c4a138c42)) (q (w 0x2832509c8b31426 0x3d6412a892303ee 0x284c45a876b144e 0xbb4394839901ca) (w 0x10721ccc8b30c42 0x22cc1cc888f15e2 0x27aa1ccc62110c6 0x22cc1cc88bd1286))))))))) (q (q (q (q (q (q (q (q (w 0x31f471e439990c6 0x18842a78557086a 0x40c769441d89be 0x10744948e1302be) (w 0x1c1c25b88b109be 0x22f43108ea50e06 0x40c681800e82bf 0x1dae26f899f1c26)) (q (w 0x39416a84d109e5 0x254c23b92b689a3 0x138c6f5800f07da 0x134457849eb8dee) (w 0x12dc595902313d6 0xe643b588b10086 0x1ddc310887b116a 0x4820afc15f117a))) (q (q (w 0x73416a88cb0892 0x223c59188b10243 0x21ec45a92791656 0x223a25bc0e50c42) (w 0x137c29b44d19e12 0x155c02184351162 0x57c25b86210a9e 0x46c405c415f917a)) (q (w 0x127400491e91422 0x158c97388af1eb6 0x164c07283111162 0x184c2e388b90c42) (w 0x1daa05cc3991bea 0xd1c4b080b9083a 0x184c7288b5112be 0x2e637f88bd02be)))) (q (q (q (w 0x57e0e682d513ed 0x3a944478e51116a 0x164c39487510f1e 0xe6405c862110f6) (w 0xd1c2fe441d81ca 0x4b141de85c70c3e 0x187c1a3888f1d4e 0x2e4394862110f6)) (q (w 0x12de20e88bf1172 0x2bc442481bb1b8d 0x139c2fecb57111e 0x10bc96283c9116a) (w 0x1dae1d588af117e 0x172c27385fd0791 0xbaa2fec3ab115e 0xd1c7ac800d04ae))) (q (q (w 0x184c5138e110546 0x13842fe88b50b8e 0x39418884350e42 0x12dc3b588bf0e52) (w 0x21ec45c80b9083a 0x2bc443042578c42 0xf1445a84e7111e 0x188443d82570786)) (q (w 0x95e1d588b90172 0xa8c1a3866d250d 0x4b146f887ad142e 0x39418885c70c26) (w 0x2f2448681708547 0x2bc45b3810b0df6 0xa8c45a8df3111e 0x1ca431084b704ae))))) (q (q (q (q (w 0x107445f88b90172 0x107449788be8173 0x4ac6b640b98172 0x7344fb425792ea) (w 0x22d40af88bc8547 0x3b6c65d92c715e2 0x21ec218842f01ca 0x22d20afc0b90c42)) (q (w 0x3a2c151c5c70546 0x2bc445e88bf05aa 0x39476d92c70356 0x1864310887b0732) (w 0x21ea175c8b10172 0xd1c44782d50546 0x22f407286210c32 0x10d2151c0b9258e))) (q (q (w 0xa8c6f586910b0a 0x2e430c815f05d6 0x12434c40b98732 0xa8e0988c6482bf) (w 0x2e443142eb87de 0xe661f292bc8173 0x191c66d88251459 0x1de0dd8076883b)) (q (w 0x2e2a25bcf0d111d 0x371c44645fd96ca 0x223a310c1bb1ba2 0xc844d4410b8216) (w 0x353a190c0e50622 0x26f44ca46998eee 0x2096024860c8ed7 0x3be435382a50199)))) (q (q (q (w 0xa962bd8c86819b 0x218645c8c571169 0x152c93885c10756 0x35e41f6843512a6) (w 0x493445e8e551302 0x2236447861f0fa2 0x22340078da117ed 0x223644789331302)) (q (w 0x243645c8de91169 0x22f40078bf70a76 0x22fc3e8924d1af2 0x46c24bac61f1caa) (w 0x22c24d4c3110b66 0x3bc0d881530236 0x12044d484f30b6e 0x25d402380490c1a))) (q (q (w 0x12ac1f2842700b2 0x392405c8933111a 0x223c15280e50c3e 0x17f461b8a6c854b) (w 0x223627186f70c3e 0x25bc2a883e50869 0x138478785fd111a 0x39418882a50dee)) (q (w 0xa9630f888f1b0e 0x1d9c3b280bf0359 0x356c3c781c31476 0x51c1f284350aae) (w 0x394188800f12de 0x39246c380b90292 0x137c27086f70c3e 0x2d94212476589c6)))))) (q (q (q (q (q (w 0x2fc1d4476787da 0x52418880870386 0x1a4c00780b901ca 0xc440a3861f1bd6) (w 0x22cc05c814901ca 0x1df42c88d250852 0x1d9c4b7876507ca 0x138426f84e309d6)) (q (w 0x361c07283110dee 0x13d205fc61f1c92 0x3a443ba45919336 0x4440728ab1117e) (w 0x22cc05c8d870f6e 0x14ac29686011e1a 0xb8c21a84e90a52 0xfb42c883b7001e))) (q (q (w 0x24cc1e583e507d2 0x4ec1904591817e 0x361c05c80ed10fa 0x35f4430894c8c03) (w 0x187c0ad8059084e 0x183405c80e50236 0x6ac8d48fd720ca 0xc4430f8ad9117e)) (q (w 0x392405c81b501ca 0xef41db83ab0a76 0x25bc2e086f117a2 0x361c0728311001a) (w 0x22fc3bb8cf28ecb 0x1d943d38535224e 0x39408288b30c02 0x2fc30f8e490172)))) (q (q (q (w 0x298421346018b22 0x1a6c30680490ecb 0x70c02281a68093 0x169c2448533084e) (w 0x392c21a85290a5a 0x449c45f80490292 0x39430f853b0172 0x112c03d84ce8ecf)) (q (w 0x1d923d3c41f084a 0x1e9c2778767008e 0x22fc0d5800f0092 0x14ec05c80e5224e) (w 0x187c2c880bf1266 0x12644782a50c02 0x14a430682ef1c69 0xc846438e69008e))) (q (q (w 0x2e4076887d001e 0xbbe30f89331b0e 0x2e417781b50091 0xa943008591017e) (w 0x12615288b3111e 0x322a05fc3bf0775 0x22e4306884903ee 0x2e42568477095e)) (q (w 0x3b2177c87b0c3e 0xbbc6ed80ef2626 0x361c05c80e510f6 0x21248c588b085df) (w 0x109c023832110f6 0x2e407282ef0a66 0x3c459861f1b0e 0x187c38480bf17ee))))) (q (q (q (q (w 0x4b4407283111b0e 0xa940248bf7017e 0x394188861f0e12 0x230a024c88f1b0e) (w 0x1eda05fc87f14ca 0x37ac6cf88bf14aa 0xeac23d847d017e 0x137c27c8f4107f2)) (q (w 0x43459d86f30dee 0x3941e5800f188a 0xa965fb8d870172 0x1dbc307829d043d) (w 0x46c79742ef8d36 0xeee43d832181da 0x23744708c591179 0x24a417788bf0776))) (q (q (w 0xdcc30c8701086a 0xc347a08d61078a 0x1bdc2708dbb09f2 0x2cec37986fb09aa) (w 0x3941888c45021a 0x3c1528d870172 0x47b43db42a597ee 0x37da177c8b3036a)) (q (w 0x22cc190887d15ca 0x361c05c84d509be 0x6ba190c0e5117e 0x39a4028804d0e4a) (w 0xdb41b586a70c1e 0x10c4228872704b2 0xc041e486fd085e 0xc8469484f105fa)))) (q (q (q (w 0x184c30c82a50012 0x282c45e43218e0e 0x1da4307436b9172 0x1bf41778e591cd2) (w 0x39469480ef05fa 0xa940048d870172 0xc8619087070c26 0x1eda1b6c14906d5)) (q (w 0x22cc021c36d0086 0x2e419084df06db 0xc8630986191b0e 0x18646c380430171) (w 0x1bec6ee43bb8c26 0x40dc46844319a52 0xeec228c87f1186 0x10c407780b901ca))) (q (q (w 0xa9400486130e02 0xa941908d1d1b0e 0x3bc68b82ee8643 0x184c19086f71a52) (w 0x246c380b901ca 0x6ac02142ef854a 0x3943db9127117e 0x22cc0d5c0b91b0e)) (q (w 0xc861528d1d05de 0x178c39a86bf0f1d 0xbf41818fd51c22 0x171c384870309e6) (w 0x1a44690823e8777 0x1bec276817c847f 0x13e418187ac82fb 0xe140be874c88f7))))))) (q (q (q (q (q (q (w 0x362c17f825b0f1e 0x8fc23d84ed0786 0xeec37986fb09c2 0x171c3a08b0b0436) (w 0xbbc38487030642 0x348423d417d854a 0x2a343db421b96a2 0x2e407283ab017e)) (q (w 0x13541fa83cb1b0e 0xdb205fc2a502fa 0xfd46c380b90c32 0x5f41f984e10436) (w 0x6ac228423f854a 0x2fc27c80ef047e 0x2e407284e10436 0x5f41fa83f31b0e))) (q (q (w 0x186402140bf854a 0x2e407284510356 0xa940be83f51b0e 0x10e05f84f301de) (w 0x171c30983bb0c11 0x5f402a80bf0086 0xc0c7a74043854a 0x248c270825509e6)) (q (w 0x2eb41f980551a42 0x11ec3e88bf70b8e 0x2fe3098f8316a2 0xc0c17e87611e9d) (w 0x8d20becb5109e6 0x22e4424884b056a 0x3d3c0e280b110f6 0x1bec2768d8b0596)))) (q (q (q (w 0x10cc9a1847702fa 0x395405f89530e82 0x11ec1e18b651f06 0x171c3098bad16a2) (w 0x1f446c38bf70172 0x248442440b18086 0x22c405fc11b115e 0x16fc68e81b1037e)) (q (w 0x12402180b901ca 0x40c4412417d911e 0x15fc1b88ef90357 0x2fa10dc2cf125a) (w 0x39449688b11a66 0x6aa05fc21b0172 0x24b42bf8371019a 0x2e405f81b31092))) (q (q (w 0x2d5c2fd40bf8b5a 0x16dc43d88af1172 0x1f440be8701017e 0x223c02480431b0e) (w 0x1bdc22a84f0817f 0x1c04730857f086a 0x6fc2df85b7068a 0x103c5ab83cb1092)) (q (w 0x21ec45788b900e2 0x10c6c380b90fa2 0x2fe4478049017e 0x33645790371161) (w 0x13e4077817d90f6 0x2fc1d581ab9c06 0x1246c380b901ca 0x303c0d540bf911e))))) (q (q (q (q (w 0x2c40728009017e 0x223c0248d870172 0x183c5c0821e817f 0x361c188847308ee) (w 0x369a0d5c0e5111e 0x22e45ab8849037e 0x10d40d5887b115e 0x13e4736830d0756)) (q (w 0x2cec37d86f709c2 0x2fc0078c45021a 0x5244c187d117ee 0x1240218d870172) (w 0x2a3c85240bf911e 0x6ae0588043085e 0xb3c10dc2811781 0x1a7425f844f089a))) (q (q (w 0x247421a83030602 0x303c278927109f2 0x1dfc0588d870b6a 0x160402187d10356) (w 0x39b421a423f8086 0x8fc622810d09c2 0x12402180bf0356 0x2cec7a04043911e)) (q (w 0x5f205fcc45021a 0x345c066417d89be 0x361c21880ef02fa 0x3c43d80e50172) (w 0x2fdc0588043017e 0x10e024888f1b0e 0x2c627584ef14e1 0x3940868a030199)))) (q (q (q (w 0x355c27a417d8172 0x16a438080b102fa 0x2c61b98d8710f6 0x2462066c4df0199) (w 0x26a40d5c2d3144a 0xcc08d8147061a 0x13d44e588b10012 0x3340be86c51a52)) (q (w 0x16a42a581490162 0x2e46c3887b09a6 0xce1b980e50622 0x2ad438081ab0619) (w 0x4cb2058c0e51c2e 0x182412c829d0302 0x1bdc5fc87010b3e 0xc4405884f50df6))) (q (q (w 0x134c00784351b0e 0x26a407280b90236 0x2e40a488b1028e 0x3bc1b980e50622) (w 0x154426984350066 0x137c36240b18a96 0x40d45d189a8819b 0x34a41f987010dee)) (q (w 0x2c400484350862 0xc4401980ef019a 0x15442a58d8701ca 0x1dfc45f853b13d2) (w 0x35a2019c553117a 0xb8c2cf8e1104b2 0x394188800f1eb6 0x46c2058c6130b8e)))))) (q (q (q (q (q (w 0x2c481a83f31746 0x285c2758d21161e 0xcc2e38613144e 0x394188877f0b66) (w 0x15442a587d11b0e 0x243445f40338aa6 0x394445e869b0163 0x32413880aa819b)) (q (w 0x2c445e40ab819e 0x1440d340c99ca2 0xda42d8852508f2 0x32442085550176) (w 0x2ee29d80cd07e6 0x1db42ee86f50f39 0x33438188bd151e 0x3944269800f021a))) (q (q (w 0x22f43e880b10fa2 0x14ec05d857f1ca2 0x154c2a8854b0fa2 0x10d40198e5109a6) (w 0x22ca019c5510a96 0x3b2058c14906d6 0x394459807119de 0xcc43d80b9115e)) (q (w 0x223c02480431b0e 0x10e6f488bc8067 0x37a2024c7150c05 0x2ee3878b47153e) (w 0x1d2a064c681208d 0x1c6c3bb8c3f24b6 0x1c0c8a98706819b 0x2e40a480e50622)))) (q (q (q (w 0x2e2076c03305da 0x310c4f84147836a 0x2aa46ae855b188e 0x22c426f88b90e76) (w 0x52417680db028e 0x36e01992c70172 0x1ca406d894301d9 0x3b616a8ac881b7)) (q (w 0x36c05c80e50066 0x2e60fb8efe8067 0x7e43ec8485206d 0x36e16a811b063a) (w 0x1cba072c7d723c1 0x474c397414786fe 0x1d5406d417d86fa 0x12143ec40db85aa))) (q (q (w 0x395431b88ae8357 0x9c61a1888e847f 0xcc140cb69116d 0xa92165c8bd054b) (w 0x8fc45f88bd0ab6 0x18dc38142a59172 0xa961528785115e 0xa943c486330e05)) (q (w 0x22bc31b83d4854b 0xbf63c284cc85df 0xbfe6ae854b1911 0xc861a1810517b1) (w 0x22d211fc23f117d 0xbfa1b4c1470c8e 0xbfe26f8e591302 0x39cc327864d1e01))))) (q (q (q (q (w 0x22e416581470ace 0xbbc44788b11136 0x1ca415282ff1322 0x117c457823f0e1e) (w 0x51e2a8854b086a 0x2ac11182cd0491 0xc8420c8b8104ea 0x266c00784f51c2e)) (q (w 0xcc0a3834317c2 0x12ac39489910c6e 0x10d423f88af07ce 0x22e20a3c5510a96) (w 0x16cc381422386d2 0x51e4578637028e 0x266213ac70f0445 0x9d444783431bc6))) (q (q (w 0x30746b18081001e 0x9d629d8637084e 0x138c2758e6f001d 0x12ac13a83e7028e) (w 0x8fc2a8854b086a 0x88a0a3c8af0c6e 0x2fdc271888f1c0e 0x1c3c0468081001e)) (q (w 0x36dc78784288447 0x151405d4275877a 0x22d4140867b0ad2 0x22dc458889b1172) (w 0x2644019822304ea 0x8fc0a3863705fe 0x226a05dc2a5115e 0x25944478147959a)))) (q (q (q (w 0x264417780bb0f12 0x27241cf40bb915e 0x22f43c2855305fa 0x2ee45782a50176) (w 0x12e41dc80bd2425 0x37a42a188ee817b 0x19ec38785c3218a 0x485c0048b488447)) (q (w 0x18ac019890f068e 0x13ca11fcecd077a 0xc638e854f0062 0x1e6a140c2bf1b25) (w 0xffa152c6ef09b6 0x15cc69a42cba222 0x36f444742cd8066 0xbfe7aa8d5c85fb))) (q (q (w 0x2aa4190cd211c05 0x244423e8a0e8687 0x194c40543478b12 0x3f4795879b162a) (w 0x1ccc372871101ea 0xdfc793873113a6 0x118449c436985aa 0xdae1bf83690e62)) (q (w 0x223a1b6cca52205 0x163c3f9437197f2 0xe7e37984f4870b 0xeee03380fb02b1) (w 0x223a151c3e30545 0x87491c43d592fe 0x286a10ec3ed0412 0x23b487a8569072a)))))))) (q (q (q (q (q (q (q (w 0x1c3c7f38b3f176e 0xfce09d851687db 0x1ae21f1c3e31d69 0x220220cc68318e2) (w 0xef41ac44319072 0x113e3bf8ea486b3 0x2702228c57717dd 0x163469e4479897a)) (q (w 0x12fe614888e88f7 0x223a266c53b1585 0x6ec96144db950e 0x10cc2c18cc889d7) (w 0xb8e171888e89db 0x5f2292c33f1b89 0x198c5af45338dda 0x16461d28dc08b13))) (q (q (w 0x167e3418c6f0d71 0xddc16b8c591ebd 0x8522d8c70f06de 0x99c5c9421587a6) (w 0x72424a84128bf7 0x30ac06c85088c03 0x10243cd8d9106c2 0x194487a8db1080e)) (q (w 0x1a0c63791cb0b3e 0x1a402f84710e1e 0x2dd42a48a1a81b3 0x36623880d9208e) (w 0x94c11e87ef072d 0x141c2038c970fb2 0x159c282890b0e26 0x36603480d909ae)))) (q (q (q (w 0x94e12283030491 0x223a0f4c1e9111d 0xc2c44741dd83ba 0xc26184888e8607) (w 0x223a185c339111d 0xc3c447430d861a 0x43e176810e861f 0x223a080c101111d)) (q (w 0x41c4474105820a 0xc06180888e820f 0x223a086c10d111d 0xcd444741e383c6) (w 0xcde19b888e866b 0xe2216fc2df111d 0xbec447433985da 0xb86170888e85f7))) (q (q (w 0x223a0f2c1e5111d 0x7bc44741eb83d6 0xd8649a888e83df 0xd321a4c2ed0691) (w 0xbb41a5434d85da 0x7c617681f08697 0xe2a0fac2ed03e9 0x29bc447438985da)) (q (w 0x1026542888e8717 0x223a307ca35111d 0xe3c447461394ea 0x1866556888e871f) (w 0x223a30fcb67111d 0x2a0c447465196e6 0xc8e191888e8d4f 0x223a362ca19111d))))) (q (q (q (q (w 0x2cd44474701970e 0x1c965b8888e8e3b 0x223a269c4d3111d 0x326c44747279266) (w 0x1cee5d3888e8e6b 0x223a20bc417111d 0x3cfc44747419d0e 0x1d966ac888e8ec3)) (q (w 0x223a3b3ca2f111d 0x3f1c44747699d76 0x1e9e4cd888e8f3b 0x223a3d6d027111d) (w 0xbb480d47b7a02e 0x1fce898888e8fa3 0x223a412cb21111d 0x36cc447484ba342))) (q (q (w 0x21f6933888e90c3 0x223a446c2ed2539 0x1ecc44740218042 0x1eae3d5888e8f67) (w 0x223a116c22d111d 0xbb490c48ef9f42 0x2446176934a921b 0x223a490cb53111d)) (q (w 0x2f44447492397ee 0x24b64cc888e9253 0x223a499c2ed18fd 0x2eb444740e781ce) (w 0x1176176845c926b 0xfc21c3c387111d 0xbb463d43f185da 0x254e683888e9273)))) (q (q (q (w 0x223a0efc1df111d 0x252c447420b8416 0x2596710888e9297 0x223a4b7c2ed1c5d) (w 0x387c44749759e82 0x260e835888e92ff 0x223a4c8cab9111d 0xbb476549999d86)) (q (w 0x3a6074888e9337 0x2d220b0c161111d 0x3bbc44749a985da 0x27ae6f3888e9383) (w 0x223a310c621111d 0xbb41ac40bf817e 0xd66227888e85db 0x180a129c253111d))) (q (q (w 0x1c3c3ad890b08da 0x11945a18410889f 0x27c66038158911f 0x19ca505c1c705f1) (w 0x363c0ad4a0f80da 0xc7498290b89423 0x3ec9604a1385aa 0x28341c98a129433)) (q (w 0x439a509c1cb038e 0x1adc86c835518de 0x2cfc5db909b18d6 0x1dca512c70f21ea) (w 0xda2513c7751d36 0xdac2ce43698a8e 0xda62a383690ac2 0x24021b5c9d51179)))))) (q (q (q (q (q (w 0x22ea1b5c36b2456 0xa441b5872912fa 0x1c8c17086fc92fb 0x108403d800e8e47) (w 0x28b648e847d1de6 0x226c45a8c9d10f5 0xcc27a891d0cf2 0x10d42be84010176)) (q (w 0x28be3bf8291059a 0x229c42a8bb120a1 0x226a42ac88511e6 0x22dc5d9806b2082) (w 0xeac42a88490862 0x2ec0198da9145e 0x15f49a4853b0802 0xa443bf82cd086a))) (q (q (w 0x29c0fa821a8863 0xe7c3b983bf0d42 0x2ec1678b17074a 0xb3421a857d0802) (w 0x29e3bf88ef0522 0x7d64418dff1101 0x7d60fa84e71169 0x22144758a3311e5)) (q (w 0x28b20fac3ab03ea 0x29c0fa84f509c6 0x12ac21888ef0712 0x2ec16684350afa) (w 0x19c445d80330efe 0x218c200829112fa 0x38c2053c36b0e52 0x12c3d389350dee)))) (q (q (q (w 0x2ee494841f0852 0x2eac06e8e5b001d 0x314c2bc84df20ea 0xc1495187a083eb) (w 0x193c84181da8437 0x137c62041db8c8e 0xd9e0848366859f 0x3a1427189391a89)) (q (w 0x289213ace0704ea 0x137c4c0436b8c8e 0x24c45f584348713 0x36fa1c4c38901ba) (w 0x13cc1c48e8109be 0xdfc561438989be 0x152c77884348863 0x3512255c3890aa2))) (q (q (w 0x139e27784211fca 0x13d41df8e81001d 0x3c3c644857709ce 0x15442a584df086a) (w 0x142a1c4c4ab0712 0x1d5c255cef721f6 0xc62273c11b1e3e 0x7484246719cf2)) (q (w 0x191c5fd883918d2 0x21567808bb68d43 0x1db639085830ed9 0x22064728d9711b1) (w 0x22cc44d90e50a99 0x7c45e48839102 0x220e1ca8883110b 0x41cc71e8beb1a41))))) (q (q (q (q (w 0xe2445948ef89be 0x25f61888f849263 0x226c63c907501d9 0x16da076c9e512fa) (w 0x3b43ce497da14e 0x2c3c2bd8e5b1b46 0xa8466740ed89be 0x26060db8d508543)) (q (w 0x2cb2338c1ff0ce1 0x28b633883912336 0x1782517c1c72289 0x28d61dc865f0c4e) (w 0x17a251dc4450cad 0x10a2530c62f03ca 0x34a2536c6271a4e 0xa6436c4a6f89c6))) (q (q (w 0x1df46ca46d99532 0xa3c1498a0c94e3 0x29ee15686b914eb 0xc223a2c7450ce9) (w 0x73451d4a8185c6 0x28ee12790bf21be 0x2a0e1ba837b2171 0x7b42f3827f0069)) (q (w 0x9fe5b088bc83db 0x7c33a85e7038a 0x189c45d853b1162 0x1bdc0f68e85085e) (w 0x18ac1f389db001e 0x243c1de84210852 0xc32542c4df1d9a 0x2a140f780210e8a)))) (q (q (q (w 0x276c0078e8503da 0x1bdc37d842f07ce 0x243c21486270842 0x8ba010c3bd1d9a) (w 0x7fc59685a70d62 0x22dc45988b91136 0x179c0d881c512d6 0x270429d845702da)) (q (w 0x172c4a987410216 0xf2c31386f70802 0x14c78d84e1086a 0x185426f802107fe) (w 0x243c1de84210852 0x14ec13f41ed9d9a 0x155c22b85e7038a 0x8421a81ed077a))) (q (q (w 0x1cba13fc6f709c2 0xbd445585e78dce 0x59c197821913a6 0x4b541a5421981de) (w 0x19a437d821902e6 0x3a1422e86450cda 0x3c6c02981ed04fe 0x1854010843507fe)) (q (w 0x105421484210c56 0x137c27086f7077a 0x10c2010cecd121e 0x112c2ac41ed8a8e) (w 0x13840108f0f0433 0x2f143758c6c84ff 0xdfc22ed16705ea 0x19a643f88df11c2))))))) (q (q (q (q (q (w 0x185401b88bd03da 0xbb400780ef0c4e 0x3c3c13f90231d0a 0x9fe76684e10042) (w 0x25b4212844d0d49 0x138437b83bd0c5e 0xbb60108ecd121e 0x1bdc2128a310d49)) (q (w 0x137c2a688ba889b 0x215c15a8b888cdb 0x1ac644388fb11ea 0x9fc226862b0cd9) (w 0x1384010890f077a 0x1dd213fc2ed1d9a 0x82c358890312ba 0x862105c4890432))) (q (q (w 0x185410588b1003e 0x12bc2398475084a 0x8fc21a84ad08ee 0x9fc3a0810b0896) (w 0x243c0108f0f05da 0x1bcc37b84e109be 0x34b2010cecd077a 0x82e22584cf0a9a)) (q (w 0x216411fc4a31f9d 0x239213fc1ed11fa 0xf9c554827f0cd2 0xdc29d820b0842) (w 0x3c3c61e8434806f 0x381c1de8db70aa2 0x28f4766800f00fe 0x12bc61e420b8042)))) (q (q (q (w 0x1084027802884ff 0x14b40968cea8053 0x6ec01482190a52 0x3bc01b827f1552) (w 0x185473e402980fe 0x2aa42948218806f 0xfac1f185170842 0xa6014807f026a)) (q (w 0x3160b980c50491 0x31413fc167034d 0x13c26785290a5a 0x112c10c805300aa) (w 0x27c20a84251a5a 0x38c430f80290c5e 0x3c105807f006e 0x847038a3d1d9a))) (q (q (w 0x9fc6e84029877a 0x133c21a85290a5a 0x38c42398053009e 0x28f4766800f0416) (w 0x13e0108e070896 0x13c212862b1175 0x3b34007802900fe 0x13e1de8021147a)) (q (w 0x240404fc0ef03d9 0x18ac1f388e31552 0xa402784290842 0x3b34007807f0416) (w 0x38c451e83bd0c3e 0x10a2014c0211c0e 0x6c4165404f9b96 0x10c41d040c58b4e))))) (q (q (q (w 0x14b42a783eb018a 0x10d401b84250a52 0x3bc20085cb00fe 0x112c244853b1c62) (w 0x189c02784ad1c0e 0x187c0148ecd147a 0x28f400783bd0042 0x21ca010cecd0042)) (q (w 0x21a2014c8590ce6 0x169a01bc84f0ce6 0x844fc804f908a 0xdc02c80210052) (w 0x131c25684350a9e 0x164244844b0986 0x841de8425083e 0x3842014c53b0c4e))) (q (q (w 0x13842958e31132e 0xffc49b8b790ab2 0xa427d801f1a5a 0x4b8c21a40378b26) (w 0x1fe75683bd1cf6 0x21cc105c1b513bd 0x3d0c077809f00fe 0x14ec3138021077a)) (w 0x13f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,3173083187703512612868),(5,1040457422702567571),(11,37936372719621),(15,16979533911),(16,15369576601),(20,8892362089352197095477),(24,1139532766213980294),(25,2040039),(27,4888627757818613004711961532489781),(29,47832446869511),(33,1134976932669857884),(36,38387933104204405648506956),(39,5608458770086533660696),(43,8855473093254566387799),(48,53332622778385),(57,255041945181172799619350069264),(59,936832844864520327),(63,1139543212245573833),(72,1121506820416020625),(78,4612140935868842319889),(79,72846230235980895389229109),(83,77077876451008417751007352),(85,62871669612198455084646532),(87,8412179216206829903913),(88,1135039062526722073),(91,495452587550908438),(92,9408924972660920205351),(93,8560320688878599569460),(94,72846340952468637108084905),(95,120958628175924),(96,77380660758732454326886425),(98,4665503918902459210591946941366352),(100,314474553079813667132507897902),(102,9408979025201760682172),(106,38084963779533401053650969),(107,3505268729207736336405),(108,314474553079705560948094083081),(109,309511306651407560689439809561),(112,8338914727846705537171),(114,3689754181594427990020),(115,127008962437172),(116,103365100068916),(117,14161494171),(118,127008694263833),(127,1842001386330562566),(128,84122639949876),(130,10000425012),(131,84122639835188),(133,10268876852),(134,10000310324),(135,684629066775560245),(143,423386198628032519),(144,454911394811650089),(145,3172948079714691497988),(153,572025879736918069),(160,999917328870793351),(163,100063947169817),(167,69825297080375),(170,3800421132488084480022),(175,8781690626611434561671),(176,6789090952890425581620),(177,77379554481079565893968025),(180,633902377990552206066352316566),(190,563017027187785773),(191,77077802691065268636467366),(193,16980574295),(194,572025878663118935),(196,4685981958111478079561),(200,1008885487810912281),(204,119860794826897),(205,7674638251220450508936),(208,53332622835737),(210,7674566190327676338225),(213,143617669242685874627529613333),(228,68727664648261),(237,309519165997400627436425879556),(238,95119098552372),(239,1031425481684066356),(241,92919806599220),(242,125905424130100),(244,95118829854772),(245,125905692565556),(246,68725986730004),(247,125905155432500),(248,774711505958502453),(250,140204712927447),(258,495452588758982663),(259,569514685130579030131716055190),(260,1040435979809603719),(261,70125114011524982825492500),(262,905324690440110213),(266,4685936913317500477465),(268,1135030266232520913),(269,8214556646256115929675977248096260),(270,8781690621113339928711),(273,314474553079777633937912414280),(275,8486403041664314974233),(277,9371454952833972625481),(278,9408979025199143247924),(283,8560329695528098078856),(284,833265998501306502),(285,64986552030355444596727918),(286,1787976884513071108),(287,62128917282833),(294,34155881069802362142638084),(297,70124191552762044386181172),(299,1040453574142926980),(305,34156213048129349400985616),(309,4685909884021946785817),(310,1062975420302393508),(312,136901614182452),(314,70126147159865127035142197),(315,1837530776884461600),(317,55530236583941),(318,77078282310918634882056366),(320,72845455315073572302602373),(321,1044949476249731207),(326,30239925592079),(328,123708817088660),(332,12819341489),(333,1787958190802116614),(336,76775645023141755612676297),(337,118211393167513),(338,119990389043708725337047044),(339,596759038545247553771170816135),(344,571990141984759834),(351,132503634845841),(358,9445881520549575532763),(359,140202162643145),(360,1080987069898621072),(366,628946386297930151885490462885),(367,12282388532),(368,12550823988),(369,12013690932),(370,860288146155643045),(372,118210050556051),(373,127008023109785),(375,136900539645976),(381,103916265431092),(382,846777895754080308),(383,8117535736179263938663),(384,103916265185332),(385,828760198978109492),(386,17531453724441157293981700),(387,37782363308677425270931460),(388,846777896961998900),(389,136901614297140),(390,846774597487591476),(391,846777896022474804),(393,4685981960860659458085),(400,1031445275578392782),(401,9298019301845458124852),(410,101717107875892),(411,101717107744820),(412,103916332482613),(416,68726724763669),(417,1139536614437609678),(418,123709756670112),(419,9445881522746920943823),(420,833265997897203765),(421,1116994424628641845),(422,1116994424628510773),(424,4685981958111276752969),(427,33539064520726),(428,1148554809277882420),(429,59380405968901),(430,454903699236659205),(431,166076406500958993480489496562583478845484),(432,138002199257140),(434,1139548160517578940),(435,125908846583941),(436,4612122915423690072104),(437,572025879736991845),(438,4169324483266855952406),(439,563017031214342189),(440,846777896961876020),(449,8892267504412428337297),(450,9408771827179080302737),(451,9335083923479846879284),(452,15101255881),(453,846777897297674292),(455,1153058409375260724),(460,1148544912465666193),(462,140200551833772),(463,16845930644),(465,13429734148748914237484),(468,76774980719648480066453646),(471,314474553005990649944881946668),(473,1459208065542299657),(477,328791911534084101),(490,101708315557912),(493,309519165776233372579153764377),(496,98531217821736868141146180),(502,4686036006805437079607),(504,986396080735313973),(505,122060220711059),(507,56630687965263),(509,633901168695811224612172914893),(516,1121499673590530100),(523,1049460773398061108),(524,572019281391910959),(526,666601471911698492),(529,70126220870269782511984775),(534,224306412503116),(536,68725651185684),(541,51132458672198),(545,572019281995980887),(548,391843407506776071),(551,38388006891177951707627582),(552,9187564039927376830671),(557,3800421132488487018521),(558,34155954703637575805075462),(562,69827377635407),(565,38387453479846891496267846),(567,968384434159108228),(568,572019280922140745),(572,1139543211977195725),(573,1153061708514386092),(577,8486470657789723353222),(578,982941922646356913473246666773),(584,1044961022799544429),(588,463922444504342535),(589,51682885181459),(592,74962256284648831390654481),(595,37480722248663321169739820),(597,70126220505419381507285014),(603,84672462872628),(605,1153061707439792191),(607,455615737116792050061920739380),(614,995364241152581652),(616,7932946729590055813172),(617,125357748543540),(621,1121500773102043188),(622,1751949738842415122),(626,53332421566486),(627,70126220505428727356121113),(628,1017935026518900883),(629,689133216293068933),(630,1148544363515273416),(638,31133455808768451700531209),(646,140203706269883),(655,53332421533776),(658,9187302805305969246343),(659,15089828488004130512916),(663,328789163828887577),(664,1017936126030790834),(665,563017029201076269),(666,14698111124),(667,118211594543257),(668,436889297707253777),(674,495452590638030895),(678,16980295801),(682,9445881510652964102334),(695,4649007398023202455628),(698,140752589643936),(706,14698602649),(708,1139543211977056444),(712,140754602909879),(715,2555860939762476901350322098241609),(717,4685981958108659130390),(719,572024230469304367),(725,9335178524913900683425),(728,314474553079579449162203340806),(738,213861857525859),(744,563012082338439193),(746,549710364953505967435875033096),(747,486444289657118765),(748,1139547610292166844),(749,25994598616594405698773012),(750,1049454175321366676),(751,83014805782536),(755,68726724984883),(758,572025877320769606),(765,4685981958108189401125),(766,8560329705973928763527),(767,8892375591354986168456),(768,4612235519709502054408),(769,3542202753600629358668),(770,1085495067304075400),(775,828762946817654836),(777,1121496923536261172),(780,140200014716980),(783,115461875507252),(784,828746454008995892),(799,7342659925882862485639),(801,3726571094802340061209),(805,572019281996062765),(808,118210654576692),(812,11953940563712092479558),(813,508967237811183693),(818,77380144848943670346965168),(824,463909248687333417),(825,29138735996936),(827,77078319244940828349309135),(838,4058747614811174461495),(843,247617327813474940895273492550),(844,1148557009912316124),(847,1139547610023682263),(848,309519165702405844644403707944),(849,1153061707440529553),(850,119860794851527),(851,828760199582089268),(862,1153060607929049303),(866,139100905914420),(867,567522276753776686),(868,69272856854552),(869,572019281593229374),(871,14942191480071398768646),(873,636374026570292702559656312968),(876,633902378470253133023191826621),(880,9408884439714182652111),(896,828762948495392820),(905,69827377741871),(908,8560226109437798195345),(910,6789203547829985910836),(913,1148542163887808564),(914,1022418281489924148),(915,115462210887732),(917,4612172462716575195177),(922,1139542110049198132),(924,17593863946245),(925,1121500773101920308),(926,14647106630235101274130),(927,76473708756679523212951740),(932,1148550411634647175),(935,1031448024357421262),(937,1000293939306824141793743487026),(938,562979093835259945),(942,110621398517234025747955790),(944,1139534415212519476),(946,118210989957172),(947,828762947757178932),(948,120960708714548),(949,314466089307646627740987539500),(950,1153061708313092311),(957,13758783636),(968,68725987065873),(970,213856219611140),(971,53332622934041),(972,216055242866692),(973,218254266122244),(974,120960373014580),(975,213858904293420),(976,222652312633348),(977,1148557009375043636),(978,224851335888900),(979,10000318516),(981,1044961019980455988),(982,990907379896852532),(983,37783101318063511000547374),(984,3186967),(985,6789226006446373806088),(986,3252503),(987,824254949345116212),(988,101715093651496),(989,3350807),(992,3219749),(993,3252517),(995,3350821),(996,3186983),(998,3252519),(999,140202699579596),(1000,12685008949),(1001,463926289976598566),(1002,216057927548972),(1003,213861052039244),(1004,217707194990636),(1005,216060075294796),(1006,222105241501740),(1007,224854020571180),(1012,3350833),(1013,572010484829118496),(1014,283758665985802284),(1016,3350847),(1017,747680009971744820),(1019,3252549),(1020,3318085),(1022,3187015),(1024,3252551),(1025,3318087),(1027,220458121805900),(1028,222657145061452),(1029,217709342736460),(1030,1801492083522560018),(1031,218259904036963),(1032,224307217989731),(1033,33853465129440271045066768),(1035,3318097),(1036,216060880781411),(1037,2662693),(1039,3318111),(1040,77078356174462170967818414),(1041,3285359),(1042,55616048501530842670792756),(1043,486444288650321940),(1044,100615582834820),(1045,1031448572636463213),(1051,8449491581455825870908),(1052,563012082607030340),(1055,30528181174660752589791238),(1056,140202833862860),(1057,8892371098750474723463),(1059,1013423728363749521),(1061,1031427681043161140),(1065,569495943164353741136937164825),(1066,314474552969038610054706028588),(1070,617049777489969193),(1071,463924642991120452),(1072,905324690909896756),(1083,1148557009375502524),(1084,28715308972093318854197292),(1086,8560320698774203703348),(1088,1134975282261442614),(1089,4686031507602916499503),(1090,8322490455),(1092,138544975314976),(1093,8227819876156455706665),(1094,105016045436981),(1095,572025877454987272),(1096,126457260597391),(1097,1035942826683719814),(1098,1153045213423935648),(1099,3732416503301393357200823033716806),(1100,563012082606710825),(1122,66498852539084404294885397),(1125,247725470450524196),(1140,77380587588826834209931424),(1142,69826370822199),(1143,1139536614907371670),(1155,463922444504809545),(1156,68726725288027),(1157,69827377741886),(1158,1139537709519003701),(1160,684630166488514613),(1161,463909248217456662),(1162,463922444504735766),(1163,4685936895723972141081),(1164,1071984270166614182),(1165,572025879736934462),(1166,1153061708313116883),(1167,110514140233862),(1168,846777896962039860),(1169,14765154356),(1170,1153045214095057056),(1171,1013430876867133521),(1172,13154541620),(1173,34088551882774),(1174,103366442246196),(1175,17114521753),(1176,14430052448),(1177,76473745650161622713565237),(1178,8560320698770512724020),(1179,127008962584740),(1180,83572884037685),(1181,136901614051368),(1182,101715094208552),(1183,1148557009912430812),(1184,2190750330704319398414422465003566),(1185,141303955292256),(1186,123709488152729),(1187,121504423968819),(1188,60480052568134),(1189,123709756219444),(1190,141304358969468),(1191,141303955308668),(1192,1153058409375014952),(1194,32988906012697),(1195,1148557009912299708),(1196,1013394038865428616),(1197,2231320101671632306830276930420780),(1198,17114325164),(1199,140204713124072),(1200,141295700902008),(1201,1148519072331514009),(1202,828762947891413044),(1203,1148519072331612310),(1204,128101158518824),(1207,574473397017020715467392753717),(1208,101708449775640),(1209,13154099221),(1210,950360687451996212),(1211,101712878960664),(1212,123709488251030),(1213,572017632124526614),(1214,557140121178697744133256454169),(1215,7342632904283420532788),(1216,68725986926609),(1217,100616321048628),(1218,122060220735623),(1219,4612194980714175078420),(1220,38083487855341226057629716),(1221,68725651185689),(1222,30240126828564),(1223,626473224678613065226743316512),(1224,136904768413748),(1225,22542136057861),(1226,3320765255823988736044),(1228,824242854515867700),(1229,614073271513988318780764332085),(1230,391853303446970375),(1231,14765711508),(1232,4685981958111545188425),(1233,454903698095767557),(1234,69827377897573),(1235,563009333156831302),(1236,70126147051750145118994485),(1237,110621361578704934185582662),(1238,118211594494087),(1239,4169401060405856100425),(1240,100617327526020),(1241,123708950913159),(1242,1148557009912398008),(1243,9335178533710866424028),(1244,1153060607592603709),(1245,123709756727431),(1246,69825498669118),(1247,328785314464317460),(1249,67625804152854),(1250,572019281996005438),(1251,88859811125191751070040070),(1252,1153045214564819145),(1253,119860861976724),(1254,328785314934104086),(1255,1139547610292166804),(1256,68727664812085),(1257,32989040254996),(1258,1139547611030364308),(1259,4169419074803425943564),(1260,5192923331459193766060065518198937),(1261,10268876934),(1262,905307647808536721),(1264,130299712094256),(1265,1044961022799282285),(1266,14899929238),(1267,14430011540),(1268,69827377725500),(1269,1085494519158644788),(1270,454896551270432809),(1271,38387195238940656766623769),(1272,14646962506250126950404),(1273,1044961022799585444),(1274,1017933926738911410),(1275,68723033915428),(1276,68725986730009),(1277,118210788794515),(1278,105007051849766),(1279,572010484829143110),(1280,508960090515644448),(1281,122060220309636),(1282,76171182117838041390915780),(1283,33854018585810625662386222),(1284,238713322386694149),(1285,270245117720600596),(1286,34088551882790),(1287,40135731388433),(1288,4686035958421019336712),(1289,38385424153325907137044505),(1290,2140029502323630850052),(1291,76171182117838041390874820),(1292,238718270792998917),(1293,314474553079719074496963362862),(1294,454892702644117542),(1295,114912320364612),(1296,70126220757660545743331415),(1297,68725986951200),(1298,572025879736991852),(1299,77078171666487937311948990),(1300,563012082606932016),(1301,32989040255012),(1302,77380661294669605875671081),(1303,490921499461754888),(1304,9335097462319832735945),(1305,463926291520200745),(1306,1085493419445952713),(1307,9408857406568660320428),(1308,8560226109437798129797),(1309,110016861775403971802210345),(1311,118211326083222),(1312,508960090381426720),(1313,633898146676441616215547707565),(1314,9445818464106941382829),(1315,1148554806459515033),(1316,140204578291884),(1317,1769943792292634630),(1318,4169401049959085973529),(1319,360328107062009881),(1320,1080973868242026521),(1321,30240126844950),(1322,4685909891719534927897),(1323,594266229667752448791673356313),(1324,563017031214399533),(1325,436889299586457625),(1326,83015275585544),(1327,628928550730809070446285496345),(1328,8707894637619649519668),(1329,184665178586136593),(1330,328801260268757017),(1331,8892402627796626964589),(1332,572025878663061551),(1333,3320765255824928448533),(1334,8892362087702929637512),(1335,1026930676136566916),(1336,1148554810351624244),(1337,4612140932571314167849),(1338,61026586763311),(1339,508960089106333764),(1340,495452588020785190),(1341,4169324478868675223593),(1342,88512363921416),(1343,1157565308677881968),(1344,846777894948724788),(1345,18438148129687273660932100),(1348,62127776047141),(1349,69825297104947),(1350,391858252256043033),(1352,140203706245310),(1353,328785314934104084),(1354,328793011515498503),(1355,88520685461526),(1357,631425893781112969947026628630),(1358,247727118711201797),(1360,532377689667644336195435233305),(1361,14093623317),(1362,139103053660364),(1363,139102315462804),(1364,16980353230),(1365,14161068164),(1367,1153061706769506511),(1369,391851654179504153),(1371,1044961022799282309),(1373,391851654649405462),(1374,15053106176229332672544),(1375,563003284903239712),(1376,66498852845351173483995206),(1377,563000534983155732),(1378,68723033915412),(1379,68723033915417),(1380,138542022279193),(1381,1085494519158989007),(1382,68723168157721),(1383,4685981954812607651913),(1384,121502545084448),(1385,29139205824534),(1386,572010484829044787),(1387,69827377766453),(1389,436900845800595473),(1390,53331481927712),(1391,139646366130229),(1392,10201341985),(1393,3726571094801937383449),(1395,137454121574547),(1397,127005875298344),(1398,127004800630824),(1399,67623992074260),(1400,136901614051380),(1401,136904768167988),(1402,68723033800729),(1403,1035911484024823841),(1404,136904768413849),(1405,495452589698629654),(1407,8892267488468502978696),(1408,55617339782623201728381015),(1409,563017031214735452),(1410,572024230469492830),(1411,8301940165559205372040),(1412,1044962122512515238),(1414,1153060608466002139),(1415,1040455223410835663),(1417,14430027926),(1420,60480052568102),(1421,136904567234744),(1422,6789203529133858168855),(1423,7342632904285098229892),(1426,38387490413869084560539692),(1427,463922444504735782),(1430,495452588557656105),(1431,4685981958109665878057),(1432,828754151395762311),(1433,572019281996062758),(1435,67627347927110),(1436,136904298659964),(1437,14765301893),(1438,633901773896041289189075361833),(1439,69827377872990),(1440,9445818456959444705440),(1441,69827377619015),(1442,9445818456958974943392),(1443,563017031214735420),(1445,436896446344929305),(1446,8892262976621531725960),(1447,120956547833989),(1450,508946894630821896),(1452,5192853998656005970490258956165140),(1453,1148541614467727495),(1454,56630687752199),(1456,68725651185700),(1457,14698602646),(1460,572025879736934494),(1462,77077913376038260135559344),(1466,69827377856604),(1467,1085494519158849702),(1469,8412278309691410784297),(1470,9372026932528314458153),(1471,495452589698654246),(1472,16912982191),(1473,8560329705974398599375),(1474,29139474259987),(1478,1148541614467260563),(1479,131406069620886),(1480,55617339886213690410459230),(1482,1085491219885859022),(1483,3800358072196287201305),(1484,508966136420106257),(1485,56631627399206),(1486,549710364953505967436479070233),(1487,508963389520404559),(1488,8781650092015966797969),(1490,8892371098750474584199),(1492,38387564200843729929953321),(1493,139103322128532),(1495,123708883902597),(1497,131951059410985),(1498,68009087940328049544929415),(1499,69827377872958),(1500,9445881516150320775340),(1501,311994743623349224523654709292),(1502,9445881516150925017260),(1503,1153054010859167904),(1505,64987510945757365258231833),(1506,18135842856281025699545094),(1507,1085493419378811016),(1509,4686022487208381456452),(1510,222105442885678),(1511,77380144857964065217847501),(1513,68727060791341),(1514,9445872508401713160340),(1515,1148555906038005812),(1517,569517405582612531626422485140),(1518,309517956776496167366852493318),(1519,4648854256392002174998),(1521,980486292923918516938743005188),(1522,11953940559863398596612),(1523,9445818456959444811983),(1524,1148550411231920335),(1525,123709756727446),(1526,633901773896658357116427010258),(1527,9187564039927511089359),(1528,508929300297359377),(1529,1031446924644434117),(1530,4612194980714644938793),(1533,563009333827960868),(1534,508960089106317320),(1535,508960090381459488),(1536,139104932995273),(1537,31131979875570177766735876),(1538,29140346839060),(1539,1787959290313760772),(1540,4685981958111746252841),(1541,2250741493062791380996),(1542,1148550411231764633),(1544,1148550411634614491),(1545,138003139313814),(1546,77078282337941882249027756),(1547,495452590638030889),(1548,72846562295392469364818062),(1549,37480722248671019093557292),(1551,47832917008403),(1552,34088551653395),(1553,69825498669088),(1554,125909182554260),(1558,123709890969806),(1559,118207634522244),(1560,14429642884),(1561,13221855373),(1564,463924642386993193),(1565,463926291654434857),(1569,139102315454665),(1571,14967038156),(1572,222652782518278),(1573,572019281996062790),(1574,69822679752751),(1575,140754200338633),(1576,572025878663061529),(1577,17114521750),(1578,17114521783),(1579,563012082607079492),(1580,572025879736918076),(1581,1139528917319229590),(1582,567488191557648428),(1583,567488191758975020),(1584,68727664902241),(1585,139102650966199),(1587,68725651234869),(1588,8389361723),(1590,508963389318750249),(1591,69827176046639),(1593,139102315462789),(1594,4685981958111478079526),(1595,37480832969667857997201452),(1596,127008492937348),(1600,4132331908230449299472),(1601,127008022913159),(1602,69822948237350),(1603,127008492937417),(1604,981902929958609095),(1605,508929300431577105),(1606,2804229396311381688324),(1607,2804229396311583113222),(1608,1148557009375387855),(1609,1153061709319749815),(1610,14899929111),(1611,563012081197359145),(1612,1819484489584590868),(1615,118209782145156),(1616,167681563672652),(1617,80274080784516),(1619,9445881516150522241184),(1620,68726255394893),(1621,14967038078),(1622,56631425687559),(1623,59380540940324),(1624,463924644064911433),(1625,463924644199129120),(1626,508967238280945737),(1627,71939646596776408280121521),(1628,59380540940356),(1630,14610393316863263711264),(1631,55531578957860),(1632,130300651741281),(1633,968378385771675814),(1634,127008962781399),(1635,3320765255821773938694),(1637,141295700902000),(1638,999917328870719671),(1640,120960709066900),(1641,4685981958111276490793),(1642,1787969185918369801),(1643,572024229395554336),(1644,68726255132717),(1645,563009333827764284),(1646,77077913371533560258347208),(1647,22542538678277),(1648,631425591586668718407550746814),(1649,454889953395154949),(1650,127008023060630),(1651,123315119578146137243762764),(1652,62128917159968),(1654,572025875844210733),(1655,436896996301938696),(1656,69826370846779),(1657,1135030266031128724),(1658,14647165198473687015494),(1659,1035951624051941576),(1660,8892262985418631422092),(1661,139103187951817),(1662,140204713058509),(1663,33853944789827131569438764),(1664,33854018585804027250196524),(1665,1040449725516685447),(1666,968375087236694163),(1668,16912228445),(1669,360328106927792153),(1670,252556090025577527100190015492),(1671,1148548762098712766),(1672,968389382095954055),(1673,1004372544281518183),(1674,122060220711062),(1676,56631627382820),(1677,1139536064413237416),(1679,563017030140936269),(1680,125908712800453),(1681,8191322725117680476198),(1684,1026936177184374916),(1685,454893802491289620),(1686,138553499295951),(1687,14610393316862055751712),(1688,68725852823612),(1691,121502545199136),(1692,68725987065888),(1693,77380661366798129219485894),(1695,1824027674583752780),(1696,1783495277937418316),(1697,436900846203641888),(1700,140204444623080),(1701,122602056712224),(1702,77078245336349749439611014),(1703,1153061709319749852),(1704,563003284902903825),(1705,999917328870326343),(1706,999917328869679127),(1710,14899970263),(1711,118211594543305),(1714,1080995317645164735),(1715,83017289097254),(1717,1148557009375445212),(1719,1040449724913066167),(1720,963853888912793621),(1721,2576175538527269983786079416197164),(1722,6493974569610130817159),(1723,896272957474005033),(1725,8892371099301371805897),(1727,563005485335814217),(1729,108308271325257),(1730,136905372770529),(1732,2089231806845254059076751080964100),(1734,32989308690452),(1735,69827377242133),(1736,56629546967087),(1738,140754199715892),(1740,88255311515560969450618884),(1741,68725651431484),(1742,1076486768202145926),(1744,123709890871500),(1745,15101305038),(1746,68725987065881),(1749,139104932864184),(1750,140204444491960),(1751,1035950524204638342),(1752,563012083211083824),(1754,887265758219247657),(1755,125909182669001),(1756,314467903397433403022699077654),(1760,140754602909886),(1761,123709488251033),(1762,6789226075723727536263),(1764,139104932995256),(1766,8486470663288422318214),(1767,1035946125218201747),(1768,101165338599559),(1769,508963389319012425),(1770,7932928701997742358663),(1771,15089675365617135403014),(1772,828750302635262087),(1773,120960105128084),(1775,72846377778403339872559238),(1776,120960977502356),(1778,247727119650816006),(1780,572025879736918108),(1782,1085497268072390820),(1783,1153058409979617464),(1788,123325043930958643830816800),(1789,1842020078028251140),(1790,232759931426677612220204130308),(1791,563012082741321796),(1793,14765711556),(1794,571983915489803958286568579094),(1795,125908847050953),(1796,508946894630887441),(1797,279803768539697356875224891396),(1798,114906549305392),(1799,118210789040263),(1800,1126026915805282482),(1801,14765670533),(1802,53332488618009),(1804,53329870921750),(1805,14942317585809572773894),(1806,77380144799410672321093833),(1809,9445881521099398504670),(1810,48362678163893034976591940),(1812,9445881516150522241214),(1813,1148550411231821977),(1814,14942110415278106107910),(1816,125908175888532),(1817,572025878931587117),(1819,1153061708514320556),(1820,70125593482758460514418760),(1821,1062977070777835684),(1822,118211594543254),(1823,463924642386927657),(1824,140204444623049),(1825,69823804758733514997424190),(1826,20937612838337926415639070233078210578),(1827,1148557009912316094),(1829,14094540948),(1830,1148544913002610895),(1831,15101255833),(1833,9408924968812025708745),(1835,1153061707440586897),(1836,14899929286),(1837,122060220809351),(1838,122060220784775),(1839,14899929223),(1841,1040453574143393927),(1842,136905372795105),(1843,9335137996365948010660),(1845,563005483926495240),(1848,77380661420845722727334094),(1849,391847256133115929),(1850,140204444623077),(1851,8449491560009442959410),(1853,139102650998985),(1855,138003609215111),(1857,68723168157716),(1860,9445881507354093740240),(1862,125907571474579),(1863,14647043574892045975570),(1865,7416329789343385321605),(1866,68725986951193),(1867,9445872502354197823694),(1868,140754468610253),(1871,1135039063399170237),(1872,15053007084392475664460),(1873,136901614297112),(1876,81917643251765),(1877,2576175538829759720132764454305838),(1879,508960090381541455),(1880,328793011045695495),(1881,990902429678772372),(1883,69521425950599287018160262),(1884,2292164853695851285129792976248857),(1886,125908847091913),(1887,824256599484973119),(1888,563005482785480745),(1890,122060220588185),(1891,1139543212245459092),(1892,8892375602350102446216),(1895,21104030036376312445122396702735024172),(1896,1148518522240155798),(1898,1148557009375502556),(1899,9445881515601102069975),(1900,1139547611097530552),(1902,572013781216280623),(1903,14646962521644095184919),(1904,38387453335714109019439118),(1905,4686035996358533046294),(1906,1013411083510292628),(1907,887310291930628229),(1908,1121522214787014809),(1910,255033179546553311831286497284),(1913,936859236700397701),(1914,6826115028381251993623),(1917,8560226112736668975239),(1918,1837528577726980174),(1919,9408924972660920205478),(1920,38386715538020300621275180),(1921,1134969235014492185),(1922,240189082819655376915776192516),(1923,118478530806414892184436742),(1925,4612235519709502054470),(1927,123709689569481),(1928,1080932088410931287),(1929,72540013793400078612209689),(1930,968389382498730167),(1931,2535603286540910613948541442342918),(1932,549493036447866899),(1933,936859236566360199),(1934,563017029805056045),(1935,70126220505415531538866201),(1936,999917328065290393),(1937,69827377856565),(1938,16617114660564635238629881849370001412),(1939,563000534513369133),(1940,631424986754742959874925396121),(1942,855785096552194183),(1944,121504558719036),(1945,563012082607030308),(1946,490925348289355796),(1947,572025875709927444),(1949,1139537163924217958),(1950,436871705521192977),(1953,125908511432852),(1954,1139533865389334624),(1955,688320655740154108318809391110),(1956,3579060203603099983897),(1957,29139809804305),(1958,38388006882153158119112748),(1960,1148554810352271544),(1961,1130525566690705558),(1963,572025879535558743),(1967,247606143699950350403966803974),(1968,3468379737510098706453),(1969,1031445275041407124),(1971,309519165554809368008336810004),(1972,423386197419933721),(1974,1134969235282763817),(1975,1139547610023387289),(1976,34155954870289455863111705),(1977,138003474841748),(1981,1153045214430617760),(1984,139103322169492),(1986,14429642806),(1988,463926290647785513),(1989,1787970838340345860),(1990,3320765255824928448516),(1992,454892702778163205),(1993,463893304023654407),(1994,1148557009174143198),(1995,463901001544704022),(1997,454892702778335252),(1999,3800484190580187258921),(2001,436889298781020182),(2003,47833453633555),(2004,463918595274121235),(2006,56628540219439),(2007,495452590436966473),(2011,391843405828882440),(2012,8560302670631463428232),(2016,4649011904371877331020),(2017,463918595878494230),(2018,53327991848980),(2020,47832447107091),(2022,88255274414892394825711620),(2024,68725986893841),(2025,68726725287996),(2027,1148555359436914863),(2029,1148557009912447198),(2030,62127776063527),(2034,122060220211335),(2038,38386900045993434027507756),(2039,123709689569425),(2041,124809335308436),(2043,139104932995304),(2048,463924642588180487),(2052,21762140573662811898560516),(2053,17531416839961858464342022),(2054,508967237542551600),(2056,572013781216305199),(2063,1783478785128718412),(2065,120959769190533),(2068,1071983720074371111),(2069,454892702644117512),(2071,572025878663061566),(2072,963883583378350217),(2073,1148550411634647206),(2075,3210062261837581459476),(2077,463904850171043881),(2079,27204041026120537960800260),(2080,463901001410486280),(2081,29017540449518823783596048),(2082,1035949974515990728),(2083,37783101318059662709833774),(2084,463901001746030614),(2085,3800452665381587591193),(2086,896286152419237989),(2087,216195324652494865),(2090,1071984270166507591),(2093,3210048751038498021398),(2097,51682885427219),(2099,968375085223272584),(2100,274748717414916102),(2104,391851654649405465),(2105,139103322169540),(2106,139103322169477),(2108,10773132750418941878293),(2109,55531914371117),(2111,31131795439656287464644612),(2112,3800452665382795665449),(2116,328789163828871193),(2122,140754199961753),(2123,486445391383273513),(2124,4612194981816908029993),(2125,69827377856572),(2126,38387564200843729929953305),(2129,4685981958111746515017),(2132,454917443333464069),(2133,2048766033420227623070914335358982),(2134,4685981958111477964848),(2136,9932873797),(2137,508960090381426713),(2139,1031448572636012581),(2141,563003286044237904),(2143,68723436593188),(2144,314470621930798349222781698064),(2145,83019436843090),(2146,572024229798355023),(2147,1013430876867526816),(2148,572013783632502857),(2149,33853944789819433645621292),(2151,463926292795170823),(2152,436891499951816712),(2154,283753167957860360),(2156,68726725271643),(2157,30830818381368988665061396),(2159,68726724976693),(2162,15101255863),(2165,62129789599789),(2167,391843405828792327),(2168,743162665576996924),(2169,30829748429675369062522886),(2170,563017031214809165),(2175,67627347927078),(2179,56631426015279),(2180,108311089848390),(2182,508950742452011053),(2183,508960090515800137),(2185,391835709247488007),(2186,319781964573900807),(2188,62128782958640),(2190,123616465476733266517180420),(2193,1148550411634614455),(2196,105011884302446),(2197,391858250309730311),(2201,68726724984891),(2203,1819484489450373164),(2209,1139543212379906212),(2214,1148550411634647238),(2216,1783487578738401321),(2219,68726725247027),(2221,123314603001751481291939888),(2222,37480722248671019093499948),(2227,29140078370836),(2231,391853304319385607),(2232,247727119852232742),(2236,1085497268072390852),(2239,807160482324201356930176049158),(2243,69827377356839),(2244,237713202851774116047855476780),(2247,563012082606833700),(2257,12819292332),(2262,9408884439714383716527),(2263,633902378027517761154866208951),(2274,100615448477828),(2275,12282159236),(2277,572024230469156911),(2283,572019282331172911),(2284,2048746225472978488259036617703428),(2285,722987208043732522256977526788),(2289,222660030251014),(2291,454896551404675113),(2292,10268893316),(2293,8892375605650314879142),(2294,391843406298685460),(2295,123710025187532),(2297,617055276256231441),(2300,55528894382085),(2302,29319956398883712532529156),(2306,391835709717291015),(2307,463924093772226582),(2308,495452590436704303),(2309,508963389318815791),(2310,279805279438555332391464910852),(2311,62129655373872),(2312,62871780490838325389951121),(2313,1085493418036633764),(2315,70126184003803232857030790),(2317,77077839584549018143350918),(2320,136904567095465),(2321,567488191758958631),(2323,1085491219885859020),(2329,17115798362061032546993464388738154519),(2330,31133160660864922755940356),(2333,30225285519868054475153412),(2334,1085494517682479270),(2337,15089828479207433445385),(2338,72846340961463739788607638),(2340,495452589698260999),(2344,436889300593090577),(2345,9187527987482803634230),(2346,1153061709319626942),(2352,77380587498685011130130452),(2354,139104932995124),(2357,3800421132487614603289),(2358,8560329707621518287023),(2359,76775645027646455489609894),(2361,22541666254865),(2369,1044949476248707141),(2370,1139543212782469326),(2373,77380661434356521609183406),(2376,828762947488784520),(2377,1121496923267866760),(2378,1031449124270817376),(2380,564563529583925776382690467982),(2385,328789163828887559),(2387,689131017068421252),(2392,860244157368016937),(2393,1130507972356915350),(2396,508967235126427693),(2399,38085258954455229361668140),(2404,76473745614119079718666312),(2412,69825095983126),(2417,16980336836),(2420,109414628007944),(2423,119860593500357),(2425,391843407708028953),(2429,1044961022799741061),(2430,436896996302168089),(2432,71334740861516989100040337),(2433,727939572700690847966047551493),(2434,571987392802971689),(2437,1153061709319905463),(2439,328791912607907865),(2441,436896996301938708),(2443,77380587593335930254500013),(2445,140754200436937),(2447,3800421132487614603286),(2450,77380144848951916751347888),(2456,463922444773285961),(2457,40133852315665),(2468,9445746397716005118153),(2472,140754199715894),(2473,14905541203348301398060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c6b8820b10cd 0x189c01083bd006e 0x154c7a240378a76 0x82e0e28af4813f) (w 0x21a469683ff126e 0x27c014802111ca 0x16cc0d3409f806e 0xb2e2e38d7a84ff)) (q (w 0x130c13f8a7d0b79 0x37c06e80ef00b2 0x11fc6d7800f1d1a 0x36dc2a882cb07fe) (w 0x37e014809f178e 0x234011896f1c61 0x37c431427f877a 0x8404f8bc704fe))) (q (q (w 0x82c909409f8c4e 0x279406fc5290ab2 0x3d0c313827f1222 0x84434807f11ca) (w 0x82e01b809f0712 0x3767a180dd13c9 0x1b343b68f2311cd 0xbc2f486450d82)) (q (w 0x86429480dd001e 0x1fc472820b0852 0xdc04f8f430712 0x240a01bc627077a) (w 0x1c0c3b689011e46 0x17a432286c10d9a 0x8c0178a6d0852 0x8e7a18627077a)))) (q (q (q (w 0x8401189110a25 0x37a011c4df1e86 0x7c2017c38900fe 0x390438482dd017a) (w 0x240204fd2130c4e 0x9404f8871005e 0x156410c92130852 0xfa403f80230a52)) (q (w 0x189c01083bd0712 0x22ea011c0370052 0x1e2498d402f806e 0x19743c186d6806f) (w 0x106c23e80371a5a 0xbc019921707fe 0x189c1de80290046 0x28d45e385588047))) (q (q (w 0x3b1c4d486f70102 0x2449c83f11c62 0x189c01083bd0046 0x138c97d810e8047) (w 0x8c27884f90dee 0x8e3138021077a 0xa621a84ad1df5 0x8c017c929001d)) (q (w 0x12e4141407f877a 0x1bdc39340298052 0xa403f409f90fa 0x189c011809f077a) (w 0x13e02788688053 0x1fe427927310fd 0x84244804f018a 0x38c40778db70866))))) (q (q (q (q (w 0xa0c263852d0a76 0x27c0078e5b0b8e 0x13c429489290c4e 0xa427083bd0046) (w 0x29843688252817b 0xa0c0258055017a 0x38c4494809f001e 0x189c011802909c2)) (q (w 0x6c40d34055877a 0x114244804f02ba 0x1542128059008e 0x38c40778db70042) (w 0x13c429685290a76 0x3c14184c709c2 0x8c494809f0052 0x1fa022c3bd0c4e))) (q (q (w 0x27cc0f2804f1c2a 0xa0c24484c7008a 0x38c427880ef0a76 0xa46db84e1001e) (w 0xef40118929013e 0x218a011c6270042 0x14c31f402995ea 0x19840f585e8808b)) (q (w 0x15635f8774809f 0x22f203fc02110c5 0x19ec4bd409f93f2 0x31608d8152817b) (w 0x3d0c3b28105001d 0x1cf4078852681bb 0x149c90280fe81bf 0x158c05e4153957a)))) (q (q (q (w 0x82e6fd8276817b 0x612116c30b0459 0x1e0471441858ac6 0x9fe2c08e5284a7) (w 0xe5a141c3730839 0x135c3f885070236 0x1e92165ca0719ce 0x29d43ad42ed807a)) (q (w 0x2b6c2ad85d48743 0xd0e1a3834287c7 0x1b1412d81eb0811 0xf820f5c30b0e02) (w 0x3f7487f43e78ffe 0x1a921f4c67b0b3e 0x1bcc28885b507f6 0x31bc14290fe87e3))) (q (q (w 0xfee0198cf6850b 0xffe506803f1255 0xf9a204c6e71e4d 0x9a42eb43e78fb6) (w 0x1d7c291856a882b 0x86c3ee441b8eb6 0x2f5454b88e88437 0x1c0c4bb8ef50c66)) (q (w 0x22ec45887851b56 0x153418882250802 0x107c2008d1a883f 0x10ce1e98a2c883f) (w 0x42c59d88291331 0x1f443a5444b9306 0xe82226c71b2516 0x204c67a43a1872a)))))) (q (q (q (q (q (w 0x15a423544759016 0x10b2235c4650d0a 0x308c56e8d3f1a86 0x1cc223bc7dd0fbe) (w 0x212c43d447f9546 0x11746019000895b 0x1bac16b82d90396 0x144a22ec2f505f2)) (q (w 0x36b42bc8325123a 0x2e3c6b244af8efe 0xcc6d684af064a 0x102c00982ec864b) (w 0x143c19942ed8826 0x44c08b87948827 0xe546769352895f 0x182490d860a8973))) (q (q (w 0x19c6038d2e899f 0x13860ae815715ba 0x95412c83390199 0x208492a8e47019b) (w 0x136a12ac7770066 0x1ad219cc73b238a 0x92c43d44f98b9e 0x7960f2887a8497)) (q (w 0xc0a184c6fb0611 0x2a02287c10105c6 0x4dc3db45278202 0x12c18485148a53) (w 0x21ea184c13502e2 0x94007452ba442 0x1eba2accdd902ea 0x175e2a387331d5e)))) (q (q (q (w 0x373a03ec07d10f5 0x2c9a095c0330256 0x1d1a31fc1ff0ac6 0x11fc4e9466997da) (w 0xbbc5fa887a88ff 0x19b61bf8fd285df 0x416a123c24710f5 0x181c30483cb03ee)) (q (w 0xf2c05c46078236 0xe44838831f0173 0x1a3c08d86071a1e 0xd561aa8cf08d4b) (w 0x137c73d80311911 0x11b4680403187d6 0x1afe44191ca8d63 0x2e82360c30b1b59))) (q (q (w 0x32e2366c3e50d22 0x1e6a368c6530392 0x10b2380cce30936 0x19c2393d01f01be) (w 0x1e0474447418796 0x18d631a887a8e8b 0xb323a3c033116d 0x162c72e42cd8efe)) (q (w 0x1db601990448e97 0x5823dbc0331041 0xcc738416182ca 0x1fc619b897e82cb) (w 0x3382153c693054d 0x6fc5da46938066 0x151634385449043 0xa12070c0e301c1))))) (q (q (q (q (w 0xcc51340e38512 0x32634180c8850b 0x29a422c9d91b55 0x1de436c40a78dfe) (w 0xf661ec846a8db3 0x3b02235c42b1ae5 0x18cc43d472b8e56 0xb06160887a8c67)) (q (w 0x21ea161c2c310f5 0x18b443d41dd83ba 0x18de31b887a8c5b 0x21ea314c62910f5) (w 0x18bc43d46178c2e 0x187630e887a8c5f 0x21ea311c62310f5 0xb1c43d433d867a))) (q (q (w 0xaf615e887a858f 0x21ea15dc2bb10f5 0x24c43d408f811e 0x25604a887a8127) (w 0x21ea044c08910f5 0x1e443d4085810a 0x206040887a80f3 0x21ea0f1c1e310f5)) (q (w 0xcd443d433b8676 0x83e107887a866b 0x21ea108c21110f5 0x78443d4217842e) (w 0x79e0f3887a83c3 0x21ea046c08d10f5 0x9c443d42138426 0x90e121887a84e3)))) (q (q (q (w 0x21ea120c24110f5 0x91443d42498492 0x87e112821e848b 0x7ca110c2250441) (w 0x8940f841f3844a 0xb2611282c883e3 0x19021a7c225069d 0x89431e4641844a)) (q (w 0x18ee112863a8c7b 0xd2204bc225012d 0x8941a54349844a 0xd2e35584a0844b) (w 0x12861be8a2f2135 0x7c2425c1e50bc9 0x9e62f085e504f2 0x9e442bc93b0e11))) (q (q (w 0x84457427995e6 0x3a438c8b510b3 0x482243dc89b0426 0x317c78b487d94ea) (w 0x1b8c7e48a750ac2 0x2cb4840903b0eaa 0x2d741e98c3903fe 0xa7410f487f85aa)) (q (w 0xb7c19b8920910f 0x23d6314884a91d3 0x44aa266c37f0999 0x2406179883f0dda) (w 0x15ba487cf370fd9 0x20f248ec90916ea 0x165c4d584d7223a 0x4cca41ecfa907a6))))))) (q (q (q (q (q (q (w 0x254e409842d1bf6 0xb2a4b5d0c92155 0x295468f814f08d2 0x158c8178a691eae) (w 0x15245ba42cb8e1e 0xbda4b6c65308d3 0x25be07d8159002a 0x25ee575861d0489)) (q (w 0x19846f6497f858e 0xe9c34e82848cc3 0x265e31486da8d3b 0x22e445e8c01115d) (w 0x16542cf89949353 0x165638785430aca 0x26ae16182bd04b5 0x5bc0b682250129))) (q (q (w 0x109e31a84269383 0xf0e32f83c30bd1 0x2f924ecc0ad0441 0x25d427b49df8ff6) (w 0x2a342f78a5293e7 0x21ca2f7c6e90236 0x1be47214a27803e 0x444198832f0722)) (q (w 0x762517caeb1c0a 0xb5c85f82f50032 0x28d63e087d506ee 0x137c5898e3d040d) (w 0x28f607688b6840f 0xb6483f803f1a19 0x7347cd89a302b2 0x3232530cae300e2)))) (q (q (q (w 0x562536d08919c6 0xba540c03d0082 0x14c4644402f8eca 0x3c58985c905ce) (w 0xedc64f8d6f0a26 0x144e26f8d11077e 0x81a298c62d10ad 0x14940074207826e)) (q (w 0x952292c6fb09c6 0x137c1a14255a562 0x2e04110832a8687 0xb7c4748dc50646) (w 0x1dd242bc10b066e 0x30e433c86eb13fa 0x42a474c1ff165a 0x10745a380ef15de))) (q (q (w 0x274c077841c93fb 0x171c0f38ab6950b 0x11c58941e78c2e 0x344c72f4a8787d6) (w 0x2a5e1e389e6951f 0x348a017c513005d 0x2e4411d855b03ee 0x22440d6423b8cf6)) (q (w 0xb740f845138a2e 0xee431385fe85bb 0x2a661e386508bff 0x25463c1863312a1) (w 0x2a7e08381e3061d 0x42c4c185250bb9 0x383c00745259322 0x413458945dd963e))))) (q (q (q (q (w 0x2ab631b87089547 0x137c68880dd005d 0x2ac619e8aac805f 0x2c4a55ac4df1b99) (w 0xcc26f8dcd0096 0xb8c0f28302956f 0x88255cc7b909a6 0x4f4682832d053a)) (q (w 0x1e3c627432d85ce 0xcbc1728248957b 0xb0c12542e58662 0xcc60f287668587) (w 0xab46d8828f1439 0x7400d898c8ecf 0x2b6e1bb8d8c95b3 0x2b9628484670a0d))) (q (q (w 0x193485f8dd70859 0x4afc35a4ae9a08e 0x1fdc1da4aef992e 0x2ba4405800122de) (w 0x1dba57ec6470c9a 0x3f02361c6c30daa 0x185c58446d59b06 0x18cc76c476f95d6)) (q (w 0x2c4603c8d749617 0x3d42172c2e5048d 0xa641214b158c66 0x441c43c4b178656) (w 0x2c943ad8949167e 0x174a43cc70f0b86 0x12622e9c65503a6 0x11cc33244998ac6)))) (q (q (q (w 0x2c7e99285188ccb 0x4202590c023115d 0x2c8e1e98a2d0ab6 0x47aa332c665163d) (w 0x29e258fc61d0422 0x15dc5f34a7983fe 0x4c5c16486dc964f 0x149c00742c98d52)) (q (w 0x17a2293c7b9153e 0x3ada594c62903ca 0x21ea595c57916b6 0xfdc41e4b3585ce) (w 0x13f46bf835d0822 0x2f3a5a4c5c307a6 0x291460a4b518c22 0x2caa522c68f16da))) (q (q (w 0x137c72c877308fa 0x392c6d04b538af2 0x16ea5abc7a709e6 0x1b722b9c54b0ae6) (w 0x10d22ddc4bd0cce 0x199e4928575168a 0x37f2059c0b313b1 0x241c37684d71432)) (q (w 0x24962ba91ee8dbb 0x3c3a330c1e10cc1 0x152e2de85b90a96 0x178a4ecc8951082) (w 0x3a0f0c66b03c2 0xb9c335c07d0112 0x4a4080860e968b 0x84c0a289648203)))))) (q (q (q (q (q (w 0x50c0b44145866a 0x44320b4c58d074a 0x79431c4b5f84c2 0x144231cc2410492) (w 0x1dcc3798e7f1b3a 0x257402a4b658ee2 0x2ca402786f108f6 0x13e314858d1096)) (q (w 0x10d202ac1f716fd 0x11ee3c082531b82 0x26325b3c28f2015 0x2b645fe80150026) (w 0x2db60d9815a96d7 0x15b25b7cedf02ad 0x141e388850715ca 0x278a161c1dd0585))) (q (q (w 0x15247c6456d8b82 0xca414c824093c7 0x2dc613287328653 0x2dce0ab924302b9) (w 0x263456d837d2475 0x6d46744b7993a6 0x28dc37d8412970f 0x46b42e381e1073a)) (q (w 0x78657586171612 0x2e52209c0ed10c5 0x388c3788a450dc2 0x1b8660887810af2) (w 0x28de5b5849d2419 0x187415e82110491 0x1f34002879a9713 0x12c02982e49717)))) (q (q (q (w 0x171c30b8b09099e 0x26ac5214b0995d6 0x16042868bbd1a76 0x1e04608861d0d1e) (w 0x2e462298e9e9487 0x4441e58f530ee1 0x40ec8248a2d0722 0x2e4e31d8428945b)) (q (w 0x10425d1c29f0441 0x17e246805f07a2 0x317a1e8c2291319 0x1e4c0b44ba796be) (w 0x1c8e391825a82d3 0x422410d81db16e1 0x86e17089f483b7 0x37924fac54317fd))) (q (q (w 0x3f32465c2d51196 0x337c257814d0f7e 0xc7416d8c5c895f 0x1345d14b71863e) (w 0x6b479492b3009b 0x20742834ba3825e 0x1cf6078873c8a0f 0x48a252cca90949)) (q (w 0x22aa091c039029a 0x1d24443481d874a 0xb543aa4887a066 0x1cc4134872c975b) (w 0x1dc4390843484d3 0x1cb62bc878104a6 0x24023b8c9f10fb1 0x2d4421a4901839a))))) (q (q (q (q (w 0x27c634787811822 0x42c3a1830909a1 0xdcc1b243098ed2 0x13c4077845313a6) (w 0x26221b2c5571c96 0x403487580f91f5a 0x1d441c887750cf2 0x1e8464c44d1893a)) (q (w 0x2834610814d1fba 0x2a542ea84d11256 0x22bc5b5849d09be 0x1c6c45c88b3116e) (w 0x226c4598863036a 0x13463a88cab125e 0x18e42e082fb0df9 0x1cfc2b787351ba6))) (q (q (w 0x1ad41548645088a 0x127437f8679201a 0x345217dc51d0a76 0x155e1e5840714ba) (w 0x263c3f28fad056d 0x3084362825d19aa 0x1dd41c883a712ba 0x175402c806d05f6)) (q (w 0x1d445008a410ab6 0x134438d84df09f6 0x22dc37f87931136 0x22cc45c88af093a) (w 0x218c0da892f10c6 0x3a17dc92f1166 0x342203cc079010a 0x29042ad853b1a9e)))) (q (q (q (w 0x22bc45c82fb1402 0x22cc43181b51166 0xc428842fb925e 0xe9e26f8e7b0f9e) (w 0x11bc00780810841 0x1d9427889290432 0x86621a83b709be 0x22cc268c9f910c5)) (q (w 0x1e4c76b8219117a 0x24bc17d82cf074e 0xcec10342198dfe 0x1454833846e859f) (w 0xcec09b8095041a 0x315410c42fb89be 0x32445528d6a8433 0x24bc431451599fa))) (q (q (w 0xf1c6ff88b48c73 0xe443ba839f0756 0x276c007889b1256 0x22f44318483171a) (w 0x4445ad88b9116e 0x2cac23e8f9518a6 0x22d21cfce5909be 0x20e45c6800f1532)) (q (w 0x14ec1d588b910c6 0x22f43d384f313ce 0x396423e8f95073e 0x137c10c8b2b16b6) (w 0xdbc911847e873f 0x294c1c887750e1a 0x4443a8889b1256 0x11f47ca88bd18a6)))))))) (q (q (q (q (q (q (q (w 0x86426f8b2b1cb2 0x120e10c90e51172 0xf1c42881bf2531 0x22f441c813b001e) (w 0x14ec4f383ab1c12 0x22e445784df09e6 0x11f47ca84830f4e 0x3964217889108e6)) (q (w 0x8646298b2b16b6 0x2b021cfc39f09be 0x862241c3cb0f4e 0x31ca10cc39f0712) (w 0x95e26f82571c9a 0x28dc88c91711799 0x44c4e9856f0d9e 0x147470c80f919d2))) (q (q (w 0x1d445208a01152a 0x226c45788b9036a 0x95c43185eb09f6 0x95e4598219190e) (w 0x308450683ff146d 0x22d430b827c873f 0x19e434d86b50c8e 0xe4434982850de2)) (q (w 0x127445e869d073e 0x22bc10c88b90bd6 0x86464388631136 0x95e4598257125e) (w 0x294c1c881f702fd 0xfbc28c81111256 0x18e20bfc4df0d36 0x95e12b821901da)))) (q (q (q (w 0x146419983f51361 0x218a13ecaeb193e 0x9f21fac2571d8a 0x2e1213ec4df074a) (w 0x15bc003846d09f2 0x44428c83cb0816 0x17540ab853f00ba 0x3e46748a411402)) (q (w 0x127413e8011036a 0x137c3a888af116a 0xfd427d8311190e 0x4610c825703c2) (w 0x22ca0f0ccd5081d 0x95c37f81690022 0x4612b90e51172 0xba407481dd04b5))) (q (q (w 0x66c4244169820a 0x9c29c82a90996 0x1aec3d683c5005a 0x1464322800f0222) (w 0x1b14241873f02d2 0x22cc24e869d1cc6 0x1bfc55488af1172 0x4410c8c8709be)) (q (w 0x86464380b10c72 0xb04063402d8c72 0x3c16880850142 0x68c4ae813b090e) (w 0x146434d8141033a 0xb434d828507de 0xb610c8c8709be 0x137c5ad8b0f16ad))))) (q (q (q (q (w 0x4610c8011005a 0x1454459809f0c71 0x145445e402d8022 0x27e6038a52810b) (w 0x1e7417184e919e5 0x14442e4846f0f4e 0x137c01187651cb6 0x1a5469040b18a2a)) (q (w 0x2eec45a804f132e 0x1c4486c82690c8a 0x155c163856f0a36 0x31a442484890916) (w 0x3f4456e8e951b4a 0x22f445781b50a8e 0x13ec4598639116e 0x2c428a86ab0ea2))) (q (q (w 0x1b3a016c02d0022 0x299c48e404f9c5a 0x3a546d284890916 0x22bc0da854715ba) (w 0x321c27d88bd0c72 0x1874347850d1356 0xb60088515005a 0x22ca058ca95009d)) (q (w 0x844391402d805a 0x31e81985c713d6 0x5a61278cff21bd 0x1b820cdc19d16a5) (w 0x314c333819b0c3a 0x4401687810712 0x41246aa88e88023 0x137c38d889b116e)))) (q (q (q (w 0x22da016c8bd0022 0x1e4c008889b145a 0xb601687290dfe 0x66e4508acd10d1) (w 0xf2c46285df0a31 0x18e45268071173a 0x5fc55484df093a 0x22f4457802d0022)) (q (w 0x22e40168c871136 0x24bc268802d9166 0x1f7402f87a082ff 0x19b463487af01ea) (w 0x17e1bf854703da 0x66a0d1c9f910dd 0x3154497802d02fe 0x27e431c402d810a))) (q (q (w 0x2d2a016c8b3005a 0xb431c801109f6 0x3bc4f3402d9166 0x299403883ab02b2) (w 0x314c08880110c72 0x231a042ce590796 0x13cc6d18b0f1226 0x21944668acd0f4e)) (q (w 0x44042889d125e 0x44426f8b5b0712 0x7d472c83cb18a6 0x163401690e5005a) (w 0x137c0858e4a8023 0x18d404a8604805b 0x5fe69f8a00810b 0x66e1ca8a750ebd)))))) (q (q (q (q (q (w 0x23b41c9867b073d 0x8460e28b8483eb 0x8661698ebf1515 0x2cda0f8c25d03e1) (w 0x95e8628685079e 0x33fc3fc83b51795 0x42fc4f6882f0396 0xb5c86f83771476)) (q (w 0x14f42a1870f049e 0x35ac67e87ce849f 0xa16319870284fb 0x19744cb42a98f06) (w 0x1a642c192848583 0x2232168cc91127e 0x1ddc3e7844d0cde 0xcc49f869912ae))) (q (q (w 0x172407042d185a2 0x39ec75e80e1886a 0x24e40878ab51c7a 0x3a3a174c4df1222) (w 0x185c2f143f5980e 0x120e316870488df 0x380a265c58b17e5 0x132c70144d19b6a)) (q (w 0x38741fd44f99aba 0x592288cb950f12 0x15e42da8aaf07e2 0xcb20b2c77f059a) (w 0x592006c033001a 0xedc07041658066 0x43c55a8e3d1d7a 0x267c70989391222)))) (q (q (q (w 0x38601984df1c06 0x96c35482bf0b75 0x26dc3e882c90e3e 0x10d433184bd0b12) (w 0x1e14168803308a2 0x2fbc288410f8d3e 0x1dfc2bc81650b6a 0xb2629d80e082cb)) (q (w 0x380c1c48d211089 0x36ac3c281630d3e 0x16b43358dd482c7 0x384c3838103001e) (w 0x24ec26f8d5d133e 0x1af4593843485a3 0x13b2196c78708f2 0x130c25e84351822))) (q (q (w 0x479a1f8c74517d2 0xbfa228d0971372 0xdf450542ff8e1e 0xabe15786b888f3) (w 0x13c47098d6f05d1 0xed225ec4df133e 0xb2445d4511803a 0x15c42bb83208593)) (q (w 0x59417f88be8643 0x17a20b2c033116e 0xf04214802513c2 0xaa217fc62b1c1a) (w 0x4c45514515821e 0x1c1c4a889611172 0x24ec4598547117a 0x22ec3a38531116a))))) (q (q (q (q (w 0x132c31e45318592 0x357401987091b92 0x4d458983eb1c06 0x40c26f8e13001e) (w 0x132c45a453f933e 0x14ec6ae8e0309a2 0x134629888bb0e8e 0xb42228c4511169)) (q (w 0x14ec0b245318a76 0x5940b188bc82cb 0x4d420b1c53b1172 0x22d445e837f23ce) (w 0x58c6c28789021e 0x22ec26885310a76 0x3f74770410f8592 0x256a0b1c395051a))) (q (q (w 0xdf43ec4165a416 0x2aa413e42c986ee 0x134199427d9922 0x1364488ccd0df6) (w 0xcb2199c5af0851 0x6b2214c5530642 0xd1c55444d1809a 0x40c33543478cd2)) (q (w 0x4260848a968207 0x17fc909808b05b9 0xad4856408b8c4e 0x13460a184d085bb) (w 0x14c60fd80e30465 0x42ca2abc62d0e05 0x15be43188b9021e 0xd1e38d84df068d)))) (q (q (q (w 0x22ba1a1c7770685 0xd0c31e456f8ade 0x22ca1a1c4ed12be 0x13b62b788bb1266) (w 0x2a5c2b8c37f1d51 0x226c26f89791862 0x14ac2ab833d0f1e 0x22d46f488be8b07)) (q (w 0x160e45c88bd0b06 0x384696858d0ed9 0xcf444d45899176 0x22f456685891b5a) (w 0x22ec08784ed0b06 0xcf429544ed90c6 0x154c1908a028b07 0x137c4598bab20ea))) (q (q (w 0x15dc61683208b1b 0x16344c588bc8aef 0x250a2d6c56f021e 0x238447388dd1bd2) (w 0x16bc87283488b5f 0x16b431e87090e06 0xcc276856f021e 0xdfc4f445ad9176)) (q (w 0x15dc6ae8553117a 0x24cc02145af90d2 0x21d41fd85af10d6 0x43c2d6886f10d2) (w 0x144a021c8bb0ade 0xcc1a143fb8722 0x22ec27680430b12 0x1c1c19283488687))))))) (q (q (q (q (q (q (w 0xcc2bc877f16ca 0x22ec27680430686 0x5cc0d885a28087 0x127409889e50ab6) (w 0x4ac335810f1172 0x22cc45d80431276 0xd0e4ed8174864b 0xb442d485b31cbe)) (q (w 0x4ac335893b0e0e 0x22bc02188bb064a 0x6ec445851285a3 0xb741c888490262) (w 0x22dc19f889b2076 0x4d471e42dd8066 0x4245548135801e 0x1c243c7863d0a7e))) (q (q (w 0x4ac01984df0e0e 0x393c45988bf05ba 0x22e445d804305a2 0x10e4578043125e) (w 0x42631b878f0e05 0x382111c2231145 0x38626f8d5f1552 0x10c08488bb0086)) (q (w 0x24c7dc41099176 0x10c1c4810885a3 0x1c2456489768213 0x10c31b810912be) (w 0x226a084c2d51176 0x22ec02181091562 0x41242ad8c948213 0xcc47b82dd99a6)))) (q (q (q (w 0x22ec45c80e1120a 0x23e2192c1090086 0xb7445f44ed95ae 0xf72276c03309da) (w 0x13b445c453f822e 0xc9619281091176 0xe2446f82dd11cd 0x22ec19288b90066)) (q (w 0x22f216ec0430212 0x164c55e40e181c2 0x13a464443258e52 0x327c0078b1305ce) (w 0x279c4cf8e4b077e 0x88c688843101de 0x13ec01983250b92 0x137c20088b90e8e))) (q (q (w 0x38649880e1117e 0xbfc5d984c51471 0x382111c62b0782 0x10c45d810f05ba) (w 0x2c6c62a834881c3 0xb7684c88b4821f 0xe9c0878f6d1169 0x10c08480e11172)) (q (w 0x24ec55640e19176 0x28c42e085f48213 0x1bdc13c410f8cf6 0x43c3c782231b86) (w 0xa8c2c284350772 0x313c315889b03fe 0x22e445f867b1dd2 0x302445c410f8e8e))))) (q (q (q (q (w 0x4dc11d88b88447 0x22d4111889b067e 0x4243a388bf021e 0x25341a388bc821f) (w 0x43c01088b52132 0x38408488b90e8e 0x22f2021c8bb0086 0x10c56f80e18552)) (q (w 0x3994459410f9176 0x22ec021810f0c66 0x43c3198d48821f 0x4c3a087c0431176) (w 0x296c087422395ee 0x145211dc8af10c6 0xa445e42798aa6 0x361445a81cd04f2))) (q (q (w 0x10c45d823b1166 0x2b5c4d44029821e 0x10c3558401117e 0xa449880291176) (w 0x22ec01486311a92 0x18cc38440298086 0x1894228410f9276 0x22dc3c18ff71552)) (q (w 0x2b1445e423b8066 0x81a11dc2d50476 0x226c19f9293033e 0x311c72580ef0476) (w 0x137c4f28ab71c7a 0x43e0988033021e 0x3e2445a41098212 0xa8c2c284350116)))) (q (q (q (w 0x43c01988b70212 0x4263188af88117 0x43c084808b1135 0xa408786311a92) (w 0x225a014c8bb0086 0x10e1e9867b00aa 0x2bd416c851103c1 0x152440587f7158e)) (q (w 0xc9c05981ac80ab 0x2ce07c89be8117 0x2cc6fd81cb15e9 0x15042a4842d0167) (w 0x1a042b48b3e821f 0x274c56d8396835b 0x1c4c4858dfd01f6 0x1fb20f0c8070fde))) (q (q (w 0x81e2b3890b0e26 0x191411dc5c708dd 0x2bac30b860884f3 0x3c646c442a98b8e) (w 0xbfe3bc930a85cf 0x246402286f11a99 0x2bac1d28eff0c12 0xc9e5759244864b)) (q (w 0x1a5a055c0b50155 0x156c887433f8a06 0x2d1417243479e52 0xcec30e8aeb065e) (w 0x29605280d085cb 0xd0a1cbc4b52421 0x377c38c43439ba2 0x408c1df8ef31a5a)))))) (q (q (q (q (q (w 0x15d491343a7898e 0x6f43c08e2b177e 0x3b9408192908773 0x19aa1e0c33b037a) (w 0x20ac5ba41298252 0x82641082088863 0x1146179906905ed 0x2282237c057117d)) (q (w 0x22ca263c8df213a 0xcc01488b108de 0x15c45944ed9176 0x1274568869880af) (w 0x229a28ac49d1a96 0x22c428a886f25e6 0x2aa228ac0291176 0x11361d2844d24aa))) (q (q (w 0x13b43bb80330a2a 0x227228acae11176 0x145443292fd089a 0x22c427687770066) (w 0x24f2226c8bb0052 0x22dc44d870704aa 0x113427687770066 0x1ddc22690951176)) (q (w 0x95645988bb09da 0x2222226c0291161 0x24ec1a14515893a 0x19343364343811e) (w 0xd0c8f38f97067e 0x21241bf8547221e 0x6dc3a38863117a 0x127428a81b1036a)))) (q (q (q (w 0xb5445d8255089a 0x21ca19fc89b1172 0x2b8424e8f031446 0x15bc0d188fc8adf) (w 0x95428a41a384aa 0x151c37a83468a2b 0x14540d888bd148e 0x68c19f84ed0066)) (q (w 0x22bc45c82551176 0x158c45f41a39166 0x55c504820a84ab 0x4bf444d420b81f2) (w 0xd1e3a388ba867f 0x2f463a83171389 0x18dc4bb870b129e 0x22fa05ec3471176))) (q (q (w 0x9541a380bd19a6 0x68c226833f1136 0xd0c42440bd9172 0x18dc59e88b484ab) (w 0x22f4627871b12be 0x226c45d8747129a 0x82a05ec1a3017a 0x22e455888bf0ac6)) (q (w 0x2ac445d420b9176 0x37ec3cd8df88687 0xd1e6748119022a 0x3e6c276c6e71609) (w 0x73427682f28a2b 0xdec6018b1889db 0x3d407e84ed06ea 0x22d433d85630a2a))))) (q (q (q (q (w 0x3a8c45c88bf1636 0x22ec1058ab10e8e 0x1edc92a80cc8417 0x22f44a683a51926) (w 0x2122066c20b1176 0x6d40db88630122 0x68c45d80bd019a 0x25dc5564091889a)) (q (w 0x2f403f8b7a817b 0xdfc45d88b9067e 0x1fe22680910346 0x3a8c05e8b1b05b9) (w 0x22ec4fc88b90e8e 0x22cc03f80910346 0x226c2ab841e80ff 0x22f40148943115e))) (q (q (w 0xd2445d807f0b26 0x1fc45e8dab0292 0x3dea048c1471176 0x1c45868e9714fa) (w 0x1c0c457833d0c7a 0x22f44a185531b56 0x25a205ec5930066 0xcf43848dad0456)) (q (w 0x22bc45d8033116e 0x14ec4be40cd889a 0xf4c1a88ac30ab6 0x395a0a3c37f01f2) (w 0x22fc3bf82cd1fde 0x283c42481bf028e 0xcc06688af116e 0x22ec07c844d017a)))) (q (q (q (w 0x24603f80911172 0x210445f8cd31171 0x16e42df855b1d32 0x25dc44d886302ce) (w 0x250c2a98dab13aa 0x22ec3a38593117a 0x5bc04491e8817b 0x3bc0de80cd82ea)) (q (w 0x218c1bf897713a6 0x40ec25d8b2c828f 0x51c5d488bf0efe 0xa445888af07a6) (w 0x1fc45d80910e8e 0x1fc04880bd1136 0x276c8948f2c817b 0x22f40de8ee52526))) (q (q (w 0x36b445f867b1ede 0x218c75188b90e8e 0x24445c80bd1176 0x498445a409180fe) (w 0x1c0c077862b0c6e 0x22f43c2855313aa 0x2f6048807f1176 0x2b3443182ef10e1)) (q (w 0x22e445d889b06fe 0x226443841478802 0x133413a416790c6 0xb7407c81490c56) (w 0x10040b38033116e 0x22e40a383431176 0x1fe05e807f0122 0x29544b784e52469))))))))) (q (q (q (q (q (q (q (q (w 0x158c24d82d50236 0x234040800e8123 0x2fec17887328103 0x2f619e8704811b) (w 0x11320a3c7831179 0x2f4459889b25fa 0x59e2b18db8817b 0x38403f41a3917e)) (q (w 0x18cc05e40e19176 0x22fa05ec8bb00fe 0x1df4459844d18a2 0x38403f88bb017a) (w 0x22ec03f86331cca 0x353c34a8aa4817b 0x10d2070ccfd1fb6 0x2efc2ba89251682))) (q (q (w 0x2372115c1b10417 0x8c47842758046 0x52411142dd919e 0xbbe0e68af48447) (w 0x4c3a178ca5b0179 0xbc445987890456 0x8ae45d80bd00fe 0x300445a82ef1179)) (q (w 0x8ac05e88af0046 0x277a05ec8bb00fe 0xa3c2fb422b9bf6 0x94c34a91ae851f) (w 0x1e440d8825485e3 0x22ec0a388631a72 0x2f4458856300fe 0x25dc45f870b0052)))) (q (q (q (w 0x2f445d807f0c66 0x22ec840874684ab 0xcf601488b10ac6 0x27da19fc0bd10c5) (w 0x226c84a814715aa 0xf4c03f81cd067a 0x22ec01488b10e8e 0x2be4840889a828f)) (q (w 0xcfc0a388b50c4a 0x22fc2b1874700fe 0x95401488b11176 0x1fc4bb8b14828f) (w 0xcf60a380bd1176 0x425473a80af1135 0xa44588747067e 0x22ec0a3807f0efa))) (q (q (w 0x29bc0074029867a 0x15742b08596815f 0x18cc6a48254828f 0x21c212ac07f1176) (w 0x22ec19f87471f12 0x218c084889a867b 0x1fc45d833d115e 0xa612a80bd0052)) (q (w 0x2f410581bd10c5 0x22cc03f88bb0f12 0x2e0c55340298052 0x21ac43986170b8e) (w 0x35c426f80f910da 0x1fe16a82f501de 0x48ea05ec2792135 0x2f44354109872a))))) (q (q (q (q (w 0x2b3405ec86d10ea 0x1fe03f8a2b038a 0x289a105c2d512a9 0x28ac0e2807f017a) (w 0x294a03fc20b0052 0x29dc01e8a370246 0x1f9a01ec0f517fa 0x8fc88782b71a7e)) (q (w 0x32d435d853b0d06 0xeac1d685cf09ee 0x12740778019007a 0x289c43384df03a6) (w 0x21a443a807f18b2 0x28ac17a820b10de 0x42201ec02905aa 0x22e41cf8b6b03ea))) (q (q (w 0x2f60da84e080ff 0xb5417b826500fd 0x1fe45988bf01f2 0x2f204fd0f3013d) (w 0xa1c806410981f2 0x12741cf8ba714ea 0x1f62091c10911fe 0x1924301409f813e)) (q (w 0x3134291911923ae 0xdd404f86bf0336 0x27a0cdc2650052 0x66c38783770742) (w 0x3ac417b8f9104ca 0x239c07c82d521b6 0x1fe03f812311c2 0x1a041648a2707c1)))) (q (q (q (w 0xeac3fe8cb50d06 0x17943df87c30c8a 0x2d7c0e281d90bc6 0x171c30b8029093a) (w 0x169a04fc86d10d6 0x2634091c1950316 0x2dac24e8875013e 0x5fa04fc86910de)) (q (w 0x275c69f417f95ba 0x5fc0c9818f221e 0xb5453a8162831f 0x63e0c78bcc82c7) (w 0x21d424e809f02c6 0xf403f886f10d2 0x29d47d6900c807b 0xffc6108c0a80ff))) (q (q (w 0x1fc1058b5f18be 0x42447f849d16d6 0x36241338312813f 0x28ac17a801901e6) (w 0x1c54152416385aa 0x129c4ca8f910b86 0xadc24684950d6e 0x1f641028a0f04c6)) (q (w 0xb5476e879f0fc2 0xa6c566867b11da 0x81416a8edd0fb2 0x4ae20cdc67b11da) (w 0x58c0cd81d384c2 0x239c33d8edd11da 0xf416a809f11c2 0xb5407a82f4813f)))))) (q (q (q (q (q (w 0xbdc0c781d882c7 0x1f643e18b6b05aa 0x127487581630246 0x23b43ec879b11da) (w 0x19ec03f90eb040a 0x21d403fc49d16d6 0xf404f886f10d2 0x10445408124807b)) (q (w 0x2a2c66a856302b2 0x1ed424e82f505b2 0x6e415b915a813f 0x3cc66a90d117fa) (w 0x26f43658809013e 0x1f7c3cf87ed0fc2 0x1aea04fc7d90fba 0x1c2e78539056e))) (q (q (w 0x1ffc3f1849d07c2 0x221401441238f32 0x640918f5e82c7 0x48e17a80f305e6) (w 0x1714377851f09b9 0x32820c7c1d90f7e 0x1aec37782b70a3e 0x14e41d685cf0b9a)) (q (w 0x1745fe84110082 0x64079818f0246 0x1c5c16b82f305ea 0x1d62020c49d013e) (w 0x782091c6810aca 0x2b3c0b190bb0a86 0x1c5c09180410ac6 0x10b2020c49d013e)))) (q (q (q (w 0x643d28f5f0cb6 0x6617a80f305e6 0x1745fe85cf22b9 0x1b9c38782f30032) (w 0x167c65a855f0aca 0x127402086830832 0x2a2407c82f88083 0x5fa020c49d0082)) (q (w 0x2ff20bfc7dd036a 0x5fa0c7c067003a 0x12740208b5f06ea 0x1ff41f041e18d06) (w 0x306c0ec84410f7e 0x196c2e783e683eb 0x1b9c17b818f03ea 0x10642cf855f0aca))) (q (q (w 0x12745af816302fe 0x1fb20c7c355196a 0x63c3878bb70b3e 0x1045af81e106aa) (w 0xf445c80f9093a 0x1742084041917e 0x157c00c418f87ae 0x1c5c16b8b05218a)) (q (w 0x19ec87583e9013e 0x5fa00cc49d031e 0xfa4875801906aa 0x22fc45c849d0cf6) (w 0x218c459803d0082 0x472a00cc8b314b6 0x218a01ec2ad21aa 0x442a640198032))))) (q (q (q (q (w 0xbb440240418052 0x19c1a3409f87c2 0x6d407c8e1902ba 0x64008804111b2) (w 0x235a0bfc9f90052 0x64008817f1e26 0x3cec47b40198052 0x2b6c4b98c6682ff)) (q (w 0x7862b08e44831f 0x22ca0fac4d71f81 0x123452740198032 0x43c4c5423f879a) (w 0x262c2a08054821f 0x6600c886280ab 0x325c5b58a7b00bd 0x14f44d7405f893a))) (q (q (w 0x99e51e801884ab 0x22c213cc413116d 0xf2c589426784ce 0xeac0ac8a650222) (w 0x1c47c0907301de 0x31bc88c8602850f 0x113c06487ed167e 0x262c56d864d0a82)) (q (w 0xa6e38780f91e46 0x1dc2152ca3d1161 0x1244e242ed95b6 0x220c35f848d092a) (w 0x17ec17c404987d2 0x19ec0e980f9180a 0x154c83a82e883a7 0x164c26f88811756)))) (q (q (q (w 0x74c2f5819b05d3 0x22fc13380191162 0xdbc0cd829a83a7 0x164c0e988bf0e1e) (w 0x22c20cdc2670032 0x74e48b85eb05d2 0x22fa174cf811161 0x66c133801903a6)) (q (w 0x11e41bf845c8033 0x99c0cd801901f2 0x66e00888b08033 0x221400cc0190052) (w 0x4c0c3cd41d38052 0x7c48242678f9a 0x43e11f810e85e7 0x246c79b8d910fd9))) (q (q (w 0x8ec45a431395b6 0x2d1c3978645116e 0xbd417c86e7038a 0x179c17a433d86fe) (w 0x1adc24481a4867f 0xcf40e941a58d6a 0x74c00c810f01f2 0x5360a6822a821f)) (q (w 0x1bac3238dd300a9 0xf4c07c8ac7067e 0x43c0e9801906fe 0x156731800e8033) (w 0x1fb448586b1176d 0x6600c88b8821f 0x3fc63388311475 0x36e81b899d01b6))))))) (q (q (q (q (q (q (w 0x2c944ca8d91176d 0xf6486485ed1e6e 0x3e40e9cadb07a6 0x271c280840e8457) (w 0x456c80150dde 0x263416a8b79101e 0xd0e4e982c90f9a 0x8f412687570635)) (q (w 0xe8416483431346 0x1c3c16a83ed13a6 0x6600c8862868f 0xd2683a8c9f11dd) (w 0x180401e8fed1e99 0x366387836f01b2 0x2bec6c880d315f9 0x74c33d891b144a))) (q (q (w 0x74e1e984712192 0xf8a1aac10911bd 0xe7e26f81b9093e 0x1640ae81b51165) (w 0x283c42482c70496 0xf3630e898d038a 0x1b4459839f1161 0xd3407c83cc873f)) (q (w 0xa400c86ff06aa 0x28f446a434d9136 0xd36152834c86ab 0xf3647c801111a9) (w 0xa41f0c011117d 0x4445643e39162 0xd341f143e7913e 0x1c108897e869b)))) (q (q (q (w 0x9ec0ae803900b2 0x6d445a80f91c32 0x3e1442483270cc2 0x187418888b3073e) (w 0x22c41a68019116e 0x2214458834d21ca 0x88e11182118052 0x88e111835511bd)) (q (w 0x29940fb83cb16ed 0x45e40e283ab0462 0x9ee038865d2286 0x52c1ab82611429) (w 0x40ac0fe8b8501f6 0x734695864323ce 0x4c3c46e88a115c6 0x7f6108807114b6))) (q (q (w 0x237407c916714c1 0x9ec0fe831114b6 0x7f611182110032 0x8440fe82871161) (w 0x7f60148885117a 0x7f2108c4650eb9 0x195484d4223959a 0x35043ae426186fa)) (q (w 0x88c44d4287906a 0x7f456b88b28447 0x31bc8c38232864f 0x93c633434d8e1e) (w 0xc9e1528326849f 0xd5679b8adb021d 0x22cc576861d1441 0x641938311116e))))) (q (q (q (q (w 0x268c8ec43578446 0x25ec67f881300b2 0xb640e28549058e 0x2bd44f4909b1092) (w 0x1aac1bf8a0f158e 0x3cdc1888adb040e 0xc441aa87130ad2 0x3e435588b70b26)) (q (w 0xc9c0fe822306ae 0x3e41aa42238032 0x88c06d8071069a 0x64355832703fa) (w 0x66e0cd88be8447 0x239a193c0290446 0x237a1a6c8d10022 0x1bdc4e5435793f2))) (q (q (w 0x181c077858f0b0e 0x1a3c30e90db0d4a 0xe7c192889a873f 0x10041ab861d0d1e) (w 0xc9c27d81fd0032 0xc9452188b6864b 0xc961118019117e 0xd5e1928a5b1165)) (q (w 0x22dc45f91231135 0x6435580db06ae 0xc9c192822303fa 0x42608488b281b7) (w 0x32cc2028c771971 0x32f20fec5c31292 0x7643e287c31a7e 0x1c5928b8503fa)))) (q (q (q (w 0x174033837b06ea 0x2b74611815d0bb6 0x1aac0da80f91c32 0x22cc08480db0032) (w 0x15ec2a9832c8213 0x42445881fd917a 0x426014819b0032 0x22c2111c3770415)) (q (w 0x22cc566889b21ca 0x2392084c10913f2 0x8ac0b14325803e 0xc9e2a688bc8457) (w 0x1745f2432d8052 0x1efc3e287950ff2 0x3f0c01f8b6680bb 0x1bac3768faf0bee))) (q (q (w 0xfe1e981d905ee 0x274c1dd82651dd9 0x2b6c7d4811b131a 0x3ebc5b385f686af) (w 0xbe417b837d0dd6 0x4033840f003a 0xcfa1bdcadb07a6 0xfc1cfc37d1e6a)) (q (w 0xd5c5a4837b00ba 0x58c7d483d315b6 0x391201fc22b0d56 0x2bec6c884d71962) (w 0x39cc2f78a8d122a 0x1767d483d30236 0x135c236828f1c89 0x24547e18afb0dd2)))))) (q (q (q (q (q (w 0x3c1a147cfa907a6 0xa3c08c814d1496 0x8ac01f80fb00ba 0x6408483d30d56) (w 0x3014844403f81b6 0x1c542b5405d838e 0x8cc2f8841a8213 0x2f3464087ed103e)) (q (w 0xf3c52d8a0f06ea 0x14c402e83d7178a 0x32b2115c91700e2 0x8ce5e282f50dd6) (w 0x32043fc85112111 0x8cc5078375179a 0x10e4038815900ba 0x14c45308a65149e))) (q (q (w 0x8ac038805d122e 0x6401486ab0336 0x1bba115c03f01b6 0x3e41154233901a) (w 0x158c33988128457 0x1b7403886ab2192 0x293c1fb845b0872 0x207423d435787a6)) (q (w 0xbcc5ac801f0aa2 0xbce35583251996 0x269c1d180b31061 0x17401486ab05e6) (w 0x1742cc8a611f82 0x1b742ad926b1526 0x293c1fb845b0872 0x53202ec35707a6)))) (q (q (q (w 0xa3c02e80fb107a 0x293c1fb843906ae 0xfc11583d308b6 0x6600c86ab01b6) (w 0x308c69f8d431011 0x9944c6403f95ba 0x64431405d93a6 0x15a42b191888033)) (q (w 0xec08f83ff1cd6 0x7543ec846b1716 0x263456d89d30686 0x1032059c70f0742) (w 0x271c28084ff0422 0x456c80150dde 0x2b6c3ec8f25101e 0x1441982d5131a))) (q (q (w 0x1c3c1d08a350f96 0x2b64009840c81b7 0x1f6411e8b4308ca 0xe840a784ab0eba) (w 0x170c2e940138e1e 0xf641d78854823f 0x75686483d30bda 0x241a108c67916fd)) (q (w 0x1b941838faf08da 0x5f40e8843b0dc6 0x2d74515811d1e4e 0x7461be83d305aa) (w 0x150c20584410e65 0x14cc4ff422b8926 0x270c0be42658e1e 0x5f61e982d503a2))))) (q (q (q (q (w 0x1c3c63791871439 0x2d0c232840a83a3 0x15048bc8cff0756 0x3c8c4f48645088a) (w 0x221a147c6ab06fe 0x1844258855505e2 0x1f72178c78119ba 0x2652127ca69049e)) (q (w 0x11d40b4806f0a62 0x42fc43c41698bda 0x20241278169039a 0xf4c86483d90bda) (w 0x19644d38ea082d3 0x1f7c3fd83d32196 0x93c1bf822a849f 0x1bc23a424f87a6))) (q (q (w 0x5a408f84a104ca 0xf4c86483d90bda 0x400a8f46823f 0xbe417a81d905b2) (w 0x2064119416981f2 0xb6400a80068467 0x496092896e802b 0x38648fc8a8313a5)) (q (w 0xbd2132c2d501f2 0x9da179c2d706ea 0xbcc3ef87dd1a7e 0x9de07c81b5170e) (w 0x3e4569803902b9 0xabe25182ae85eb 0xc1e478801111a5 0x321a001c0030249)))) (q (q (q (w 0x4447f412599f6 0xe24464432591ae 0xd5e00c88ae8687 0x22c21bad1a31985) (w 0x22da0bfc17f121a 0x306a092c357024a 0x1c24782d91f36 0xab434191d70d72)) (q (w 0x33a417a8c231412 0x1e70c81b504ee 0xe240888e1911c9 0x49446688f719ca) (w 0x5fc01441258032 0xf447db4125824a 0x22f20bfc11b14a6 0x19fc1574125824a))) (q (q (w 0x44c54e90090fb2 0xbcc02e815d16de 0x3e470c81b505ea 0x44c54e8a1484ef) (w 0x6d4179805d022e 0xb5476e80f91c32 0x170c43e826480bb 0x9dc45c805d05ba)) (q (w 0x226a02ec0290022 0x49402e88af18c6 0x38f4554405d8032 0x386425e8111022f) (w 0x22c2132c3e709be 0x176014801f00ba 0x162c5c78ba110b5 0x153c5548f3d1912)))))))) (q (q (q (q (q (q (q (w 0x39ec7a18ebd01de 0x245c46788db060e 0x7c8248f890222 0x459c00342778052) (w 0x174020827701f2 0xa400f8019024a 0x38c16b8c80800f 0x29b483d8f3d1f36)) (q (w 0x32bc220883f191e 0x28cc2e18f93170a 0x22bc01188b5039a 0x49402e80071172) (w 0x99446740078032 0x9dc014801f000e 0x64092805d0082 0x1e014801f1162))) (q (q (w 0x4b8c0cc819115a5 0x20400783bf0842 0x261428b81110276 0xe2473d8c470062) (w 0x106014854d115e 0xe2448b8c631141 0xa4020854d115e 0xa42a684fb0336)) (q (w 0x22f40928019000e 0x7ec87f8758800f 0x225449240418d0e 0x16545ba405d8a96) (w 0x2edc48589bd0192 0x38e56d890e8193 0x158c5a18f610fd5 0x230400888ce824b)))) (q (q (q (w 0x7ee4fc80068323 0x27a2132c62f1c75 0x1e6c21682c90a7a 0x24407180fb01fe) (w 0x158c24d890b1a3e 0x1c3c24c90c514d2 0x9de2048f1c8123 0x2bd2157cacd0535)) (q (w 0xe45668ac7002a 0x56003815702ba 0xa40cd839f055d 0x5a201cc00703f6) (w 0x20b441887b10f8e 0x130c2db41698cae 0x2cfc2ad88af1166 0x14ec2a0844f0526))) (q (q (w 0x426c4f48355088a 0x22e40cd837f159a 0x540d880390052 0x3e400c81fb000e) (w 0x17e45a183dc802b 0x44b78803062e 0xb5476e8b790972 0x1eec00181d88003)) (q (w 0x1ffc40282f70f82 0x2a0488383dd0dd6 0x418980e31686 0x2894323891b073e) (w 0x6014819b0cf6 0x15042a4887902d1 0xdfc74189e92136 0x66c0008adb073e))))) (q (q (q (q (w 0x6400a80f90052 0x2dcc77e4001800e 0xdfc42489e92136 0x368c2db81b1037e) (w 0x130c45b8aed247a 0x156c2b488b3115e 0x22e486d83550e26 0x290c45f4003867a)) (q (w 0xc45988b7002b 0x407c833d1172 0xe00c800703f6 0x33b41c9896f05cd) (w 0x39cc08d85ef2022 0x476a01cc70f05aa 0x441c28186eb12de 0x1f0c07f87df0626))) (q (q (w 0x191c405842d0b62 0xdbc51290f52492 0x246c221867b16d2 0x3fe01c83d90e1e) (w 0x22e401188791169 0x1b4445a4169915e 0x81c457802302d2 0xe4387839f15b6)) (q (w 0xe607c80ff1172 0x191c45782651169 0x2bd419f81c50c8a 0x9fc45f40ff86fe) (w 0xdfc561853b1166 0xe407f88b9115e 0x64000800301f2 0xf7a000c1fb000e)))) (q (q (q (w 0x135c96c85050232 0x2272001c42b0ace 0x368a01cd0e513a6 0x18d40118e530cee) (w 0x7661c488b081ff 0x230407c837f0071 0xe600c800703b2 0x284a0ecc4850591)) (q (w 0x23720fdc2ed0452 0x22e401189f905de 0x8a44fc829a8453 0x1fb40644229873e) (w 0x8a607c82288193 0x766105822303b1 0x33b498281fb1319 0x4c140ec82d51432))) (q (q (w 0x411481d999da 0x230a0fdc0070072 0xe40fd820b93f2 0x21e20fdc0070032) (w 0x42fc08782070ca6 0x7340e882610e56 0x22e401188b48447 0x19413342238446)) (q (w 0x246c4088f190f42 0x38c3ee87df0fb2 0x1c3c1b7911315b6 0x1ac87a90428453) (w 0xf4341859f0ad2 0x2b6c10382290e26 0x3e4114c70f06de 0x88e2c982231132)))))) (q (q (q (q (q (w 0x4c1467683930355 0x6ae1118e7302fe 0x22ba111c9870451 0x1c00081fb0356) (w 0x5fc11141ab8032 0x194c43c810e8447 0x2b6c1cf81d1104e 0x29a404883548453)) (q (w 0x81c45c822904ea 0x5fe0bf839f15b6 0x43c3ec90cf0f35 0x7340e88261217e) (w 0x3ec470802311ba 0x200400140f381e6 0x49468f8287140e 0x29a47ab85630122))) (q (q (w 0x2b3407940038e1e 0x88a001c17f0006 0x4452048c00301f2 0x13942858ae90d5e) (w 0x126c0a5815121be 0x76481780e30192 0x54c5348f570ac6 0x6b4387836f0122)) (q (w 0x7ec0d5820b0006 0xe00080070032 0xe944e482530869 0x2463c085810b22) (w 0x23407d843f1f15 0x191c4c3918f0592 0x2365fa81cd0ece 0x3263aa86e706dd)))) (q (q (q (w 0xa401c89f90699 0x214201cc003000e 0x23ac3c086a31e96 0x8c45c40e391e2) (w 0x6445782ef01c6 0xe0018001000e 0x14ec322826d1c0d 0x2bd44c5833f038a)) (q (w 0x226445a83bd01f2 0xc000800706fe 0xbe485b833e8007 0x6400188ae81c7) (w 0x29cc65f89008007 0xbbc00340f3839a 0x27e446e40fb8002 0x1c45c802301f6))) (q (q (w 0x1c00c820b0006 0x31b494a40fb8006 0x444c5e280e30dd6 0xef406480f9158e) (w 0x2344fc88dd06fe 0x401c800301f6 0xc1058019000e 0x3a000c019000e)) (q (w 0x32242c5874b07e6 0x13d42a78aa9077e 0x218a001c4df133e 0x2e9448f40018002) (w 0x1e31a80811d92 0x388a001ce7b0005 0x393c0004019948a 0x23645988b10073))))) (q (q (q (q (w 0x22cc064c3c10001 0x3e609988b481c7 0x6207dc1310001 0x2c2200cc4b10afa) (w 0x20a4172410f8676 0xdfc79841258002 0x2241238b3b0267 0x2bac1728829117a)) (q (w 0xa400f814912e2 0x22e444d861d0002 0x49c4e04089811a 0x6f401486ff000e) (w 0x442189db0002 0xec28189c6800f 0x4c7f68e6b0bda 0xb543ea87cb1066))) (q (q (w 0x33b4059870f0742 0xac40c38c668027 0x22bc059801306ee 0x2240468ced116a) (w 0x22cc30e88bd000e 0x23400f80890622 0x226a003c8b90052 0x22f2009c8b30192)) (q (w 0x234014801f01f2 0xefc1994007800e 0xdfc5424089a046 0x5445c88b5117a) (w 0x22cc003801f0026 0x492003c029011a 0x49b4124401583ce 0x1dbc937847d2062)))) (q (q (q (w 0x185c19d8aeb0552 0xeac5aa40b38b8e 0x3e61bf847e8193 0x3bc0b6866b09c6) (w 0x33b40de91e901b6 0x226c45e88af0e1e 0x7c2e586ab002a 0x1c0f380210052)) (q (w 0x56000808d1166 0x285c02c80c91091 0x3bc612816d1336 0x185c37f88af068e) (w 0x22e48f481bd0b8e 0x13ec3a880b30026 0x23400f88b3002a 0x1c0f380290042))) (q (q (w 0xa400f88bd0002 0x644f84015811a 0x43c05940198f02 0x185c00c88be8167) (w 0x5bc08181728193 0x14c30540db8002 0x2cc44d4053842e 0x8445980150192)) (q (w 0x404684fb000e 0x43e0de80008207 0x266c0b691f31091 0x49601480010dfe) (w 0x14c52981f7099d 0x285c1d581250222 0x22bc45c8571184a 0x171c30b88bf117a))))))) (q (q (w 0x401080c90166 0x7c00a8103021e 0xa404688b309f6 0xf8a003c8b7000e) (w 0x1a00ac029110a 0x542f583e306d2 0x2bb44b1889a802b 0x52400a8971117e)) (w 0x158002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,139102650966164),(2,10847144930335655264275),(3,56081535901736),(5,1040457422702567571),(6,9187446923794593243177),(8,17114521721),(9,52780182446120),(10,127002049159208),(11,37936372719621),(12,9408924972660920459489),(15,16979533911),(16,15369576601),(17,16175112393),(20,983093),(22,118211258556468),(23,118210990366772),(24,1139532765945471175),(25,2040039),(27,136905372737737),(28,15101255733),(29,47832446869511),(30,4686022496002326732808),(31,1824027674583572512),(32,572013783833501737),(33,455617247499303317252587839561),(34,896320791733747847),(36,2576173065367680389576210738913327),(38,4665503919204469264050269549879337),(39,14942191492716252307462),(42,8523395679382683140228),(43,8855473106453605113943),(46,140752589496480),(47,37783101264007119789006889),(48,53332622778385),(57,255041945181172799619350069264),(59,936832844864520327),(60,80274080735272),(62,84121834545192),(63,314470925933356871582451408936),(64,110510717607976),(66,1085480223628271656),(68,77682044212910553052545157),(69,4665503911648129457602633107906601),(71,84122371432488),(72,1148550411231764663),(73,110510650499112),(74,110511187370024),(75,7379382251952721133609),(78,4612140935868842319889),(79,252565762871169663307878670354),(82,62871706577759590912499848),(83,77078208559968936361394324),(85,62871780490829527484792964),(87,1026930676136460420),(88,1823997984950714393),(91,495452587550908438),(92,9408924972660919164967),(93,8560320688878599569460),(94,4685909884021946654740),(95,120958628175924),(96,77380660758732454326886425),(98,3209981184398831288328),(99,77077913371533559988650024),(102,828750302635261992),(106,38084963779533401053650969),(107,3505268729207736336405),(108,2576175538828947955286787601375273),(109,828750302433157160),(110,1031442525657808948),(111,15091224629177986842649),(112,9445881522749202899166),(113,100611756826664),(114,3689754181594427990020),(115,127008962437172),(116,103365100068916),(117,14161494171),(118,127008694263833),(121,37782658497112805065793577),(124,945824649412272181),(125,14429642805),(127,77078319244936979655761960),(128,828762947018973236),(130,10000425012),(131,84122639835188),(132,105785695243270312113651790),(133,10268876852),(134,10000310324),(139,1139532216189730966),(143,314474553042884138092301033513),(144,454911394811650089),(145,572024230469443663),(148,824242854582886440),(149,1121514518138265747),(153,121504558719029),(154,7933045821426577326212),(160,999917328870793351),(162,968374534258720808),(163,2555860939762476932879918140325961),(166,247614304687192573645324197892),(167,69825297080375),(170,3800421132488084480022),(175,8781690626611434561671),(176,689133765310586932),(177,8322211893),(178,18777576760563608337073105003390361644),(179,38387195238940656766492694),(180,2576175538527306872764579491299372),(190,37782732284089649324269613),(193,16980574295),(194,69827377766487),(196,4685981958111478079561),(199,107760528613429),(200,900789202827526216),(204,119860794826897),(205,8456708182),(208,53332622835737),(209,76770590011705133063413782),(210,48362382979952464219717740),(214,572025879736803407),(228,68727664648261),(233,314474553079777626239720136745),(234,38388006922701498959192108),(237,11419241658987437437556622569465494526362212515844),(238,95118829191208),(239,1031425481684066356),(240,1405099412452815908831455296798273523318726674),(241,90718635196456),(242,125905154768936),(243,127008962027560),(244,95118829854772),(245,76473745600600584188248116),(246,68725986730004),(247,125905155432500),(248,743166509840703529),(249,1026915284114505769),(250,38084705520612770163834956),(254,132506252402812),(258,495452588758982663),(259,38388006868658302424105004),(260,8523409176435857956999),(262,905324690440110213),(263,96218475716648),(264,1076416941629448230),(265,100616522227752),(266,4685936913317500477465),(267,127004801294376),(268,6752256010987735072819),(269,1017933926738911284),(270,8781690621113339928711),(271,819750800901324841),(272,1035923583015108649),(274,1116994424627699753),(275,8486403041664314974233),(277,4612122909927340032060),(278,1148557009911996468),(281,8113936899207547562924393114255378),(283,8560329695528098078856),(284,833265998501306502),(285,1062976521021718568),(286,1787976884513071108),(287,4169356017261548478489),(288,6789194543930004275240),(289,8560118009300832780328),(290,8560081975006121230376),(291,8560118003803140194344),(292,8560118009300832550952),(293,8560118009300698333224),(294,34155881069802362142638084),(295,170159794741746027057548274654519878860844),(298,4612194978517702336585),(299,572013784035090505),(305,34156213048129349400985616),(306,1062975419631042600),(308,68727664771117),(309,4685909884021946785817),(312,136901613223976),(315,68725651185709),(316,123709487775846),(317,76473450461726236207292441),(318,140204713058519),(320,72845455315073572302602373),(321,851261701823012965),(322,140754200436776),(326,30239925592079),(327,4888632711993891626795467335442476),(328,123708817088660),(332,12819341489),(336,76775645023141755612676297),(337,118211393167513),(338,123701903933465),(339,72846304058972241673969799),(344,571990141984759834),(349,97318524297256),(350,132503030849576),(351,132503634845841),(352,76473450493251442659688488),(353,72846340749789057327202344),(355,132503030603816),(357,314474553042879639991171342361),(358,1148554810285105371),(359,69521167628617264013713448),(360,8560302670631463428136),(367,12282388532),(368,12550823988),(369,12013690932),(372,139103321620566),(373,127008023109785),(376,631422266339602931684231151657),(377,3959857172),(381,968384433085423656),(382,846777895754080308),(383,140204713058487),(384,103916265185332),(385,828760198978109492),(386,17531453724441157293981700),(388,9482765982802283536436),(389,136901614297140),(390,846774597487591476),(391,846777896022474804),(400,1031448024693047511),(401,9298019301845458124852),(402,1080933187922559062),(403,14362312825),(404,472950223541218124266982146088),(406,14362312757),(408,8449437548705657290792),(410,101717106917416),(411,101717107744820),(412,1121500773101895732),(413,101717107744808),(416,68726724763669),(417,1080987620056367176),(418,123709756670112),(420,1139536614907371703),(421,9150616447001911697425),(422,1008875593884500054),(423,1116994424628510761),(424,4685981958111276752969),(428,1148554809277882420),(429,59380405968901),(430,454903699236659205),(431,166076406500958993480489496562583478845484),(432,138002199257140),(434,9335178516666354425909),(435,125908846583941),(436,4612122915423690072104),(437,572025879736991845),(438,4169324483266855952406),(440,846777896961876020),(442,968374537145385126),(449,8892267504412428337297),(450,9408771827179080302737),(451,9335083923479846879284),(452,15101255881),(453,846777897297674292),(455,1153058409375260724),(459,72845418502659016081277073),(460,1148544912465666193),(462,140200551833772),(467,5111763974926898510317637646467205),(468,76774980719648480066453646),(471,314474553005990649944881946668),(473,1459208065542299657),(476,140203907621017),(481,1085495068914720932),(486,1035897191648772182),(490,101708315557912),(492,572025879065714767),(493,309519165776233372579153764377),(496,14429438073),(497,8456421429),(500,572019281995890735),(502,4686036006805437079607),(504,1148550411231920343),(506,119988581069102280553414660),(509,69521425950593786372603967),(522,55529901105197),(523,1049460773398061108),(526,666601471911698492),(529,70126220870269782511984775),(531,8892267502764704202792),(532,1139543212245655767),(534,224306412503116),(536,69219341984054532411203676),(537,633902377325933420680554405929),(545,572019281995980887),(548,391843407506776071),(549,120958561230900),(551,38388006891177951707627582),(552,238718271128633350),(557,3800421132488487018521),(564,69827377856589),(565,314474553042879636692636508204),(567,9372026979812280901719),(570,2271877492634384599543997157392400),(571,38386973769909437672554528),(573,1148550411231789246),(577,1153058409173942312),(584,1044961022799544429),(594,831933489058313194882934046736),(598,1031427681042202664),(599,247604632505741808273891450901),(603,84672462872628),(607,455615737116792050061920739380),(611,4665508860988294822290912568746009),(613,125909048418501),(616,569519521387264314459261501481),(617,125357748543540),(621,1121500773102043188),(624,38386973769907787465433108),(626,53332421566486),(627,70126220505428727356121113),(628,1017935026518900883),(629,689133216293068933),(636,15369732311),(638,31133455808768451700531209),(643,970583076575296010303868387350),(646,140203706269883),(647,828752501658509364),(649,69521425950593788385951894),(658,9187379369248413483060),(659,846760851578191912),(660,968374536943902772),(661,136904567095336),(663,328789163828887577),(664,572013780679335944),(666,14698111124),(667,118211594543257),(671,807162900397206027469699883031),(674,572013784303329327),(678,16980295801),(682,9445881510652964102334),(683,140754200338472),(684,6789145001034830217362),(694,1044961018638082147),(696,81922005327925),(697,9445881507354026573984),(699,1031448024693031127),(705,136904567087144),(710,139103590604896),(715,2555860939762476901350322098241609),(717,4685981958108659130390),(725,9335178524913900683425),(744,563012082338439193),(747,4612194978517433679918),(748,1139547610292166844),(750,7932928714643803881604),(758,572025877320769606),(766,8560329705973928763527),(768,4612235519709502054408),(769,3542202753600629358668),(775,828762946817654836),(777,1121496923536261172),(779,128108608659496),(780,140200014716980),(782,132506789404712),(783,115461875507252),(784,828746454008995892),(785,128108608430120),(788,132506789388328),(790,136904835899432),(791,128108474212392),(793,136905372803112),(794,132506789158952),(797,9150666052579048063017),(798,8855486620552901754921),(799,38387195238940657974698025),(800,9150666052579047833641),(805,572019281996062765),(808,118210654576692),(816,1085494519158644776),(818,5192893616968319584908098972024982),(819,1153054010859249824),(822,68726725287989),(824,463909248687333417),(838,4058747614811174461495),(841,77078319285472674971369662),(843,247617327813474940895273492550),(848,309519165702405844644403707944),(850,631422266376505425373113540633),(851,828760199582089268),(864,1148554809278128180),(865,9408965510005503017137),(866,139100905914420),(867,567522276753776686),(868,69272856854552),(870,8892371097101610328209),(872,563017030543646797),(873,636374026570292702559656312968),(874,59544245627924858731593801),(876,77078356138432274840223933),(896,982954920037916933072573636614),(905,69827377741871),(910,6789203547829985910836),(914,1022418281489924148),(915,1967628967365717279495651229696025),(918,9408924968811555815614),(924,17593863946245),(925,1121500773101920308),(926,14647106630235101274133),(928,896272954856759337),(931,2039910),(932,1148550411634647175),(933,14430101639),(935,1031448024357421262),(937,1000293939306824141793743487026),(942,110621398517234025747955790),(944,1139534415212519476),(946,118210989957172),(948,120960708714548),(949,314466089307646627740987539500),(950,1121518367436030152),(957,13758783636),(970,213856219611140),(971,53332622934041),(972,216055242866692),(973,218254266122244),(974,120960373014580),(975,213858904293420),(976,222652312633348),(977,1148557009375043636),(979,10000318516),(981,1044961019980455988),(985,6789226006446373806088),(988,101715093651496),(993,3252517),(996,3186983),(999,140202699579596),(1001,463926289976598566),(1002,216057927548972),(1003,213861052039244),(1005,216060075294796),(1006,222105241501740),(1007,224854020571180),(1012,3350833),(1014,283758665985802284),(1016,896316941429547060),(1017,747680009971744820),(1020,3318085),(1024,3252551),(1027,220458121805900),(1028,222657145061452),(1029,217709342736460),(1031,218259904036963),(1035,3318097),(1037,2662693),(1039,3318111),(1041,3285359),(1042,55616048501530842670792756),(1051,8449491581455825870908),(1052,563012082607030340),(1056,140202833862860),(1057,8892371098750474723463),(1059,1013423728363749521),(1061,8560320698773867495464),(1065,569495943164353741136937164825),(1067,9298194941679491252265),(1068,15369183304),(1070,617049777489969193),(1071,463924642991120452),(1072,905324690909896756),(1080,10268475464),(1083,1148557009375502524),(1084,314474552710833739215743172652),(1085,752181410978512936),(1087,2555893126203350733766382791860265),(1090,8322490455),(1091,77077913371533558714646569),(1095,572025877454987272),(1096,126457260597391),(1097,1035942826683719814),(1100,563012082606710825),(1125,247727119315271686),(1142,69826370822199),(1146,8892362092100639424552),(1155,463922444504809545),(1156,68726725288027),(1157,69827377741886),(1162,463922444504735766),(1165,572025879736934462),(1168,846777896962039860),(1169,14765154356),(1171,1013430876867133521),(1172,13154541620),(1174,103366442246196),(1176,14430052448),(1178,8560320698770512724020),(1179,127008962584740),(1184,2190750330704319398414422465003566),(1186,123709488152729),(1187,121504423968819),(1189,123709756219444),(1191,141303955308668),(1193,18611139275166276977682927944663769092),(1196,1013394038865428616),(1198,17114325164),(1199,140204713124072),(1200,141295700902008),(1201,1148519072331514009),(1202,828762947891413044),(1203,1148519072331612310),(1205,172880558255048502744791195451181815185414),(1206,69827377799245),(1208,101708449775640),(1210,950360687451996212),(1216,68725986926609),(1217,100616321048628),(1218,122060220735623),(1224,136904768413748),(1225,22542136057861),(1226,3320765255823988736044),(1228,824242854515867700),(1230,391853303446970375),(1231,14765711508),(1232,4685981958111545188425),(1234,69827377897573),(1237,132503634845736),(1238,118211594494087),(1241,123708950913159),(1242,1148557009912398008),(1245,123709756727431),(1248,614079014723319754359357734965),(1249,67625804152854),(1250,572019281996005438),(1254,328785314934104086),(1255,1139547610292166804),(1256,68727664812085),(1260,1153061707440529568),(1261,10268876934),(1262,905307647808536721),(1265,37782363362721723935399940),(1266,14899929238),(1267,14430011540),(1268,69827377725500),(1269,1085494519158644788),(1271,38387195238940656766623769),(1273,8117450199125244149812),(1274,563012082338471968),(1277,118210788794515),(1278,689119470048550972),(1280,508960090515644448),(1282,76171182117838041390915780),(1288,4686035958421019336712),(1291,76171182117838041390874820),(1293,314474553079719074496963362862),(1295,114912320364612),(1298,572025879736991852),(1300,563012082606932016),(1303,69822255308792517060386856),(1310,123709487366169),(1311,118211326083222),(1316,140204578291884),(1318,4169401049959085973529),(1319,360328107062009881),(1320,1080973868242026521),(1323,594266229667752448791673356313),(1324,563017031214399533),(1327,628928550730809070446285496345),(1329,184665178586136593),(1330,328801260268757017),(1333,3320765255824928448533),(1336,1148554810351624244),(1337,4612140932571314167849),(1338,61026586763311),(1340,495452588020785193),(1343,1157565308677881968),(1346,4612194980714644955189),(1347,118210989990023),(1350,391858252256043033),(1351,7932708007472180109415),(1352,140203706245310),(1353,328785314934104084),(1354,328793011515498503),(1355,125908510998661),(1356,1031442522436575284),(1357,631425893781112969947026628630),(1359,6936804518167793008680),(1360,532377689667644336195435233305),(1364,16980353230),(1365,14161068164),(1366,136902688047144),(1369,391851654179504153),(1370,1035946125218201734),(1372,7379386761600534216744),(1373,391851654649405462),(1375,563003284903239712),(1381,1085494519158989007),(1384,121502545084448),(1387,69827377766453),(1388,37936842579973),(1390,53331481927712),(1394,47834259382294),(1395,137454121574547),(1397,127005875298344),(1398,127004800630824),(1399,20937876514619975096159613612529664041),(1400,136901614051380),(1401,136904768167988),(1403,1035911484024823841),(1406,170159961016915195970510112135938981568530),(1407,8892267488468502978696),(1408,55617339782623201728381015),(1409,563017031214735452),(1411,8301940165559205372040),(1413,1139547611097137192),(1415,1040455223410835663),(1416,6493974569610130808872),(1417,14430027926),(1418,1148554810351878184),(1419,574461306762619314506298589224),(1420,60480052568102),(1421,136904567234744),(1422,6789203529133858168855),(1423,1085494518957334568),(1424,16175112264),(1425,77380660758732454326886441),(1428,8892393618947298459688),(1430,495452588557656105),(1431,4685981958109665878057),(1432,828754151395762311),(1433,572019281996062758),(1434,6752314567129074941992),(1436,136904298659964),(1439,69827377872990),(1441,69827377619015),(1444,2555893128923655251886275522117657),(1445,436896446344929305),(1446,8892262976621531725960),(1447,120956547833989),(1454,56630687752199),(1456,68725651185700),(1457,14698602646),(1460,572025879736934494),(1462,13745371881480),(1464,4648827229846032924694),(1466,69827377856604),(1470,9372026932528314458153),(1471,495452589698654246),(1472,16912982191),(1475,62128917159961),(1476,8892371076208741384232),(1477,119989651124386389173518340),(1480,1135039063399112893),(1481,5030631862446118527668895565807657),(1483,3800358072196287201305),(1484,508966136420106257),(1485,56631627399206),(1486,549710364953505967436479070233),(1487,508963389520404559),(1489,5172608729671458778632950497091625),(1494,562980193548214313),(1495,123708883902597),(1497,131951059410985),(1499,69827377872958),(1500,9445881516150320775340),(1503,1153054010859167904),(1505,64987510945757365258231833),(1513,68727060791341),(1515,1148555906038005812),(1517,569517405582612531626422485140),(1518,309517956776496167366852493318),(1519,4648854256392002174998),(1521,980486292923918516938743005188),(1522,11953940559863398596612),(1525,123709756727446),(1528,508929300297359377),(1533,563009333827960868),(1536,139104932995273),(1539,1787959290313760772),(1540,4685981958111746252841),(1542,1148550411231764633),(1545,138003139313814),(1546,77078282337941882249027756),(1547,495452590638030889),(1548,72846562295392469364818062),(1551,47832917008403),(1552,34088551653395),(1553,69825498669088),(1554,125909182554260),(1559,118207634522244),(1560,14429642884),(1561,13221855373),(1564,463924642386993193),(1565,463926291654434857),(1569,139102315454665),(1571,14967038156),(1572,222652782518278),(1573,572019281996062790),(1575,140754200338633),(1576,572025878663061529),(1577,17114521750),(1579,563012082607079492),(1581,1139528917319229590),(1582,567488191557648428),(1584,68727664902241),(1587,68725651234869),(1588,8389361723),(1591,69827176046639),(1596,127008492937348),(1601,127008022913159),(1602,69822948237350),(1605,508929300431577105),(1615,118209782145156),(1617,80274080784516),(1619,9445881516150522241184),(1620,68726255394893),(1621,14967038078),(1623,59380540940324),(1627,71939646596776408280121521),(1628,59380540940356),(1632,130300651741281),(1634,127008962781399),(1635,3320765255821773938694),(1638,999917328870719671),(1640,120960709066900),(1642,1787969185918369801),(1643,572024229395554336),(1644,68726255132717),(1645,563009333827764284),(1646,77077913371533560258347208),(1650,127008023060630),(1655,436896996301938696),(1657,1135030266031128724),(1660,8892262985418631422092),(1662,140204713058509),(1663,33853944789827131569438764),(1664,33854018585804027250196524),(1665,1040449725516685447),(1669,360328106927792153),(1671,1148548762098712766),(1676,56631627382820),(1680,125908712800453),(1684,1026936177184374916),(1686,138553499295951),(1687,14610393316862055751712),(1688,68725852823612),(1691,121502545199136),(1692,68725987065888),(1702,77078245336349749439611014),(1704,563003284902903825),(1705,999917328870326343),(1710,14899970263),(1715,83017289097254),(1717,1148557009375445212),(1723,896272957474005033),(1727,563005485335814217),(1730,136905372770529),(1735,69827377242133),(1736,56629546967087),(1738,140754199715892),(1740,88255311515560969450618884),(1741,68725651431484),(1745,15101305038),(1746,68725987065881),(1749,139104932864184),(1750,140204444491960),(1752,563012083211083824),(1755,125909182669001),(1766,8486470663288422318214),(1772,828750302635262087),(1773,120960105128084),(1776,120960977502356),(1782,1085497268072390820),(1783,1153058409979617464),(1791,563012082741321796),(1796,508946894630887441),(1797,279803768539697356875224891396),(1799,118210789040263),(1800,1126026915805282482),(1805,14942317585809572773894),(1809,9445881521099398504670),(1810,48362678163893034976591940),(1817,572025878931587117),(1819,1153061708514320556),(1820,70125593482758460514418760),(1822,118211594543254),(1823,463924642386927657),(1824,140204444623049),(1829,14094540948),(1831,15101255833),(1839,14899929223),(1841,1040453574143393927),(1843,9335137996365948010660),(1845,563005483926495240),(1850,140204444623077),(1851,8449491560009442959410),(1853,139102650998985),(1865,7416329789343385321605),(1866,68725986951193),(1877,2576175538829759720132764454305838),(1879,508960090381541455),(1881,990902429678772372),(1884,2292164853695851285129792976248857),(1886,125908847091913),(1888,563005482785480745),(1890,122060220588185),(1895,21104030036376312445122396702735024172),(1896,1148518522240155798),(1898,1148557009375502556),(1905,4686035996358533046294),(1907,887310291930628229),(1920,38386715538020300621275180),(1922,240189082819655376915776192516),(1925,4612235519709502054470),(1927,123709689569481),(1928,1080932088410931287),(1930,968389382498730167),(1932,549493036447866899),(1933,936859236566360199),(1935,70126220505415531538866201),(1936,999917328065290393),(1937,69827377856565),(1942,855785096552194183),(1945,563012082607030308),(1956,3579060203603099983897),(1969,1031445275041407124),(1971,309519165554809368008336810004),(1972,423386197419933721),(1976,34155954870289455863111705),(1977,138003474841748),(1988,463926290647785513),(1990,3320765255824928448516),(1999,3800484190580187258921),(2001,436889298781020182),(2003,47833453633555),(2004,463918595274121235),(2006,56628540219439),(2011,391843405828882440),(2016,4649011904371877331020),(2017,463918595878494230),(2018,53327991848980),(2020,47832447107091),(2022,88255274414892394825711620),(2024,68725986893841),(2027,1148555359436914863),(2030,62127776063527),(2034,122060220211335),(2038,38386900045993434027507756),(2039,123709689569425),(2041,124809335308436),(2052,21762140573662811898560516),(2063,1783478785128718412),(2068,1071983720074371111),(2073,1148550411634647206),(2075,3210062261837581459476),(2077,463904850171043881),(2079,27204041026120537960800260),(2080,463901001410486280),(2083,37783101318059662709833774),(2085,3800452665381587591193),(2087,216195324652494865),(2090,1071984270166507591),(2097,51682885427219),(2104,391851654649405465),(2105,139103322169540),(2108,10773132750418941878293),(2112,3800452665382795665449),(2125,69827377856572),(2129,4685981958111746515017),(2132,454917443333464069),(2136,9932873797),(2144,314470621930798349222781698064),(2145,83019436843090),(2146,572024229798355023),(2147,1013430876867526816),(2148,572013783632502857),(2151,463926292795170823),(2156,68726725271643),(2162,15101255863),(2165,62129789599789),(2167,391843405828792327),(2168,743162665576996924),(2169,30829748429675369062522886),(2170,563017031214809165),(2179,56631426015279),(2180,108311089848390),(2183,508960090515800137),(2193,1148550411634614455),(2201,68726724984891),(2203,1819484489450373164),(2214,1148550411634647238),(2216,1783487578738401321),(2219,68726725247027),(2227,29140078370836),(2239,807160482324201356930176049158),(2257,12819292332),(2275,12282159236),(2289,222660030251014),(2292,10268893316),(2294,391843406298685460),(2302,29319956398883712532529156),(2306,391835709717291015),(2307,463924093772226582),(2309,508963389318815791),(2311,62129655373872),(2329,17115798362061032546993464388738154519),(2334,1085494517682479270),(2344,436889300593090577),(2345,9187527987482803634230),(2354,139104932995124),(2357,3800421132487614603289),(2369,1044949476248707141),(2376,828762947488784520),(2385,328789163828887559),(2387,689131017068421252),(2399,38085258954455229361668140),(2404,76473745614119079718666312),(2412,69825095983126),(2417,16980336836),(2420,109414628007944),(2423,119860593500357),(2432,71334740861516989100040337),(2434,571987392802971689),(2441,436896996301938708),(2447,3800421132487614603286),(2456,463922444773285961),(2457,40133852315665),(2468,9445746397716005118153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742961 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e00f83691179 0x2362f58029000e 0x17ac0038ad70029 0x2cc51788aa8167) (w 0x7c2b1808d12e2 0x17ac00380010292 0x2aa200ac029002a 0x340c4ed84f30a6e)) (q (w 0x445e88b109be 0x28fa00ac0b3002a 0xa2046c1310546 0x364414a405380a6) (w 0x80c1468fad14ea 0x2b6471240b385aa 0xc6c60f87a10222 0xb540008c5d0fba))) (q (q (w 0x34c422286d48193 0xddc8998c67031e 0x15c400081bd0192 0xf4c059817d16ba) (w 0x5b4884818e8207 0x245408881bd0192 0x5f41e980b30206 0x42b888af16ba)) (q (w 0xa400f88bd000e 0x14e45880531166 0x30341bf8a851171 0x42008871117e) (w 0x22f402983691166 0x14e4588029003e 0x241c7e186e32465 0x151c1158d9b0e62)))) (q (q (q (w 0x5445b83d306fe 0x4a4409480da8167 0x2cc00940c98002 0x7c45e8053115e) (w 0x83459a40138052 0x25c4097896312ce 0x14c45f889b0292 0x4e45880010026)) (q (w 0x5f40ea405395ae 0x14c003889b115e 0xa400f88bd0026 0x1e2c31a8088800f) (w 0x15c44e0805d23d2 0x7c3a886ff037a 0x22cc0148001012a 0x226c009800715ae))) (q (q (w 0x158c69c400782c6 0x419d80c90362 0x22f4003801301c6 0xfa003c029003e) (w 0x43ac3ee8263036e 0x1c458401391da 0xfe01483e1000f 0x4c44f2405395ae)) (q (w 0x115458840898002 0x13c44ed82c70376 0x1845548e4b1092 0x2242ad858b188e) (w 0x22dc26f807f1172 0x400388bd002a 0x311c018851680c3 0x18462d88ae8063))))) (q (q (q (q (w 0x1c26f80010262 0xfc44d8053117a 0x137c38780f880a7 0x6f450f90c680c3) (w 0x154c83983ab128a 0xe244578061117a 0x14c000889b1166 0xc201fc03f000e)) (q (w 0xc626f8c430262 0x1c01f82fb0001 0xb3c0cf8ec480a7 0x4dc19d801501b6) (w 0x14c0038001007e 0x2b5c01888bc800f 0xa427d819b0002 0x4c1423b40159166))) (q (q (w 0x459c179889b115e 0x5cc0b881b101de 0xa437f82250002 0xd946234031800e) (w 0x2b5c28b8c13117a 0x1f743fc8be50796 0x8c41c981c70396 0x14c40ff903b1f12)) (q (w 0x16445b889b115e 0x1c07d84df0062 0x1684858840e8063 0x156c1e580590362) (w 0x2794589817102de 0x426f8d0313b6 0x89400088af0262 0xc401480070dfe)))) (q (q (q (w 0xa427d819b002a 0x67c02240159166 0x2c4c7628bdb0ef6 0x38f45b18435156a) (w 0x1142018c13709be 0x1040fb82010432 0x21c445b81cd1736 0x156c003840119ca)) (q (w 0x4dc58983cb1d8a 0x1daa01fc001002a 0x3bc8b382f30fda 0x95c6238031086e) (w 0x1c18888b70082 0x540008ec50ab6 0x311a018c03f115e 0xc464189db1c96))) (q (q (w 0x400a84df1d8a 0xa427d819b1166 0xc619680158072 0x37b445c403995ae) (w 0x71443f805f116e 0x232c45a88710c8a 0xf8c22481210cda 0x1c00082d50072)) (q (w 0x22c201cc89b0062 0x4cc5a7403f802a 0x6f40b7817523d2 0x20dc45a40418002) (w 0x22645ef8025004e 0x5d445c811123d2 0x22fc0de83b902de 0xb545d685710082)))))) (q (q (q (q (q (w 0xc400386ff044a 0x401c88b30052 0xdfc2eb40279136 0x1063cd8be28073) (w 0x10d2029c069111d 0x1e046538bbf0ae6 0xdfc079887080bf 0xfc00380010062)) (q (w 0xf4c71f824e80c3 0x18445c8ded116e 0x19b43228c6704ee 0x2d840e289d10dc6) (w 0x22cc2a38a73116a 0x7c45e800706fe 0x102034c029007e 0x19347ee82ad2546))) (q (q (w 0x1a424e80391d5e 0x7b433680fd01ea 0x1c45e837f0a8e 0xa401f88b3003e) (w 0x37b447c403980c2 0x132402f404191e2 0x7c46f6405f8382 0x14ec1b388b7051e)) (q (w 0x3c8c08f89e90c8a 0xdfc0008ec100c2 0x1a601f80070062 0x103c37683ab1ced) (w 0xfc03083d3120e 0x1a445f407f86fe 0xc41bf8ec1116a 0x251c2da4069800e)))) (q (q (q (w 0xeac244855b1cee 0x1bc207841100fe 0x1c45b884907a6 0xdfc01f80610072) (w 0x1e0402f88b505e2 0x184200801500d2 0xdfc00080391d82 0x10d200ac0070062)) (q (w 0x8244ed8c250a6a 0xe142c08ba30352 0x17e0e0812f074a 0x2bf200ac0151171) (w 0x36440782511e32 0x74c32685411016 0x1c3c79189e9035a 0x5403080270622))) (q (q (w 0x1c018837f1d82 0x17c424403f807e 0x9c37f834b117e 0x1840008039000e) (w 0xfc00a86ab0052 0xc41bf8ec1116a 0x1c947334001800e 0x40f286290f72)) (q (w 0x2d41c183a8800f 0x4c425a84cb0376 0x1c45792511092 0x2aa401680210216) (w 0x19441d588bd0ed2 0x4d2003c0010022 0x137c010810b1572 0x22ca00ac0011532))))) (q (q (q (q (w 0x445e8761000e 0xfbc4fd800e800f 0x6c41fd40279a06 0x169c0888a790ab6) (w 0x12742cd867b0b3a 0x22bc45c88bf116e 0x443b4853b1136 0x8400388b30002)) (q (w 0x2aa401380150ec2 0x137c54c88bd0ed2 0x4dc4cc40078002 0x40858007002b) (w 0x36545788308800f 0x1c45d80298002 0xc61938007917a 0xe600087831b29))) (q (q (w 0x22e44598189129d 0x49944e78d950e8e 0xc445888bb115e 0x42c45e8021000e) (w 0x410d40078002 0x2c7c47a8d2104b6 0x42e389eb1596 0x79c55580c68063)) (q (w 0x2ea01fc0010e92 0x171c1de8615140a 0x6c0a6405f8002 0x116c54983d302b6) (w 0x26b406e401b80e2 0xa82030c00109be 0x1a61c48ebd1a5a 0x127433d83e90025)))) (q (q (q (w 0x1be00388628027 0xcd40a287a70661 0x226277830c80ff 0x1d32059c061115d) (w 0x2f92044c0010112 0x202c1e587f519aa 0x3dc07885190fae 0x30c442f8c2315ba)) (q (w 0x22cc0da80bd0996 0x10a426f85cb116e 0xf1c1d585c10062 0x197459486291cce) (w 0xb02063c00103ca 0x102c2f984890cf2 0x132c61885190796 0x1b1415e80c70082))) (q (q (w 0x17041d583c70112 0x399c59486f10df2 0x7942e5865d0c52 0x106000801109be) (w 0x3c42b280e5013d 0x4c6118a0101ee 0x12740da8b87017a 0x4e2e5801f1172)) (q (w 0x1240df892704c5 0x19ec70488ed1092 0x41cc51e88b90756 0x7c00988b30aa6) (w 0x1bc05988bd0082 0x4e45e801f0336 0x226c020c00100fd 0x4e45e854d0026))))))) (q (q (q (q (q (q (w 0xb7c0f2862f162d 0x12600084ad066a 0x3af406e874b1551 0x132c02a407f8002) (w 0x22ba02ac4df078e 0x70a03fc8bd00fe 0x88414b8c330196 0x1340228893012e)) (q (w 0xf1c2658ccd09a2 0xdd48d1814309be 0x2b9a022c00105be 0x17040c086650e6e) (w 0x17dc0d78259052e 0x12241e588910442 0x169c78a858b0282 0x334429d854f1552))) (q (q (w 0x468c1ba81f7008a 0x197416f84df070e 0x2732022c0010286 0x6d40008a93095e) (w 0x9ac47c804d83fe 0x3bc02240898b96 0x226c45b81b51526 0x9ec04485930802)) (q (w 0x4c03780070022 0x22e2022c8bd00fe 0x1bc02284df1786 0x22ca022c01300fe) (w 0x22645e80450852 0x2b468586b30349 0xeac33d9041037e 0x2124190879d1fca)))) (q (q (q (w 0xd2c2a99073147a 0x137c37f88b91166 0x354a04bc00100e2 0x132c02a8a650276) (w 0x22f202ac4df0756 0x4c03f806f012e 0x22ca009c089008a 0x114009889b0692)) (q (w 0x22f400f819b117a 0x9c42954013864e 0x2a1c21240458002 0xef406e83eb0c56) (w 0x342ee407f8002 0x2260868a96801b 0x25e00980451175 0x22ba009c0131175))) (q (q (w 0x45c4cf409f80fe 0x5744e680ef0222 0x137c0da809f00e2 0x22f403780130b1a) (w 0x1641234097812e 0x27e559841103ee 0x413887831bdd 0x36ac18085d8818f)) (q (w 0x2aa2064c001139e 0x3b5407086d90902 0x1ddc32e862510ee 0x41388aac8197) (w 0x1b1414e8b1681b3 0x79416f84ad0672 0x36e000862d04e2 0x158c1a883d314ad))))) (q (q (q (q (w 0x37450088f281bb 0x238206ec563036a 0x36c45780dd098e 0x18b406387ab01b2) (w 0x22c4037803304e2 0x22f400980c9012e 0x493240dd8002 0x2ec24481a081c3)) (q (w 0x38e000889d077a 0x38a072cb011191 0x44f785631322 0x18ac18580e481c7) (w 0x172c4f780e324a6 0x214a071c0010ac6 0x264497188a50332 0x231c1de862b0176))) (q (q (w 0x38e000803301c6 0x6640ff8c8b109d 0x2ec4c892e31142 0x230c46f83bd0c56) (w 0x32401980e311c2 0x6d43d940e38002 0xd4493588a70616 0x396000856300e2)) (q (w 0x23cc24e8af70b49 0x396019856301ca 0x471c26d839b03d5 0x228416f830b03be) (w 0x38c07288df24d6 0xcc00380dd01c2 0x32404b88b100de 0x37600088bd0026)))) (q (q (q (w 0x233c1c78a5f11f1 0x1e0c31280c70196 0x31e00080330046 0x9c431680d92591) (w 0x413c42d40cb8002 0x4b8c4af819916fa 0x41de862b0176 0x32c06381ff115e)) (q (w 0x26444af88ac8197 0x2272071c0010c56 0x407188cf045a 0x23e43bb8c4e81c7) (w 0xcc07180cb118e 0x27e24e809e8197 0x9c431689b511fe 0xf4c063926b03ca))) (q (q (w 0x36c45640e38002 0x9c431687ab136a 0x293447f40db8002 0x8b47b888a681cb) (w 0x31c07180db01ca 0x1bc06e80cb07a6 0x4c04b88b1117a 0x9c424140c78002)) (q (w 0x1ddc11688a124d6 0x32c06480c711ce 0x22c445e806f01ba 0x31e0008013012e) (w 0x2bdc08d89cd0aad 0x237c3bb822d114a 0x37406580c711f2 0x22c445e80c900de)))))) (q (q (q (q (q (w 0x1c04b80130066 0x1440b840078002 0x9bc007807d0482 0x187c170838d078e) (w 0xc3c4ba83030a1e 0x1c394810b0f72 0x218c009c00103ca 0x36dc78780ba80a3)) (q (w 0x41de862f00df 0x25e1c8874080fb 0x31e42898517116e 0x4c44248c470376) (w 0xb454c83ab24a2 0x172c43888b10ca2 0x31e000802100a2 0x3c00580271a41))) (q (q (w 0x2a6432884df1a06 0x25c289400b8002 0x22dc0988517037a 0x22cc005894b0aee) (w 0x8402880c71162 0x614003400b8002 0xf4c1d78b2c804f 0x17b411c9054812f)) (q (w 0x1a443088cff0db6 0xbf404b88b708d6 0x9a44d9864506e6 0x16dc29d8b7513d2) (w 0x1c3c18886ab0962 0x15fc0de800708be 0x252c21a85cb10e2 0x25e000810b184a)))) (q (q (q (w 0x16f41a584b31091 0x15fc04b878b1172 0x309421a8871037a 0x2c01388b31296) (w 0x1c39485cb0216 0x218c00080510ea2 0x8ec5c885e48017 0x79400387290c2e)) (q (w 0x1b1c11540278002 0x364434588330fb6 0x2dfc2b0855d0ce2 0x25e0ff908107a6) (w 0x305436d864518c1 0x1a3c2398d4d0e1a 0x33748a68749110e 0x25c45b89eb0c22))) (q (q (w 0x8418886ab117e 0x4003819b09f6 0x1aec1568aee812f 0x140c1b6831e818f) (w 0x1934823869703f2 0x31a4757910f018e 0x2c8c24e82550a8e 0x25c3c988bf1172)) (q (w 0x1ca42e5859310b2 0x2c009819b000e 0x1e0421988b6812f 0x8445f857d05e2) (w 0x42c612843509f6 0xc7a063c0011296 0x121a064cabb2052 0x22dc1fe81ff0422))))) (q (q (q (q (w 0xb8c70840cb89f6 0x69c007876301d6 0x2d408584eb070a 0x36e000869b0a1a) (w 0x14241e384d50c3d 0xf2c06d811123d2 0x26cc065869b090e 0x7047f785bd016a)) (q (w 0x22e42be834b1092 0x10d442c80c7117e 0x25c459894b184a 0x84085800b0336) (w 0x218c45d80010026 0xc6c0fc91368017 0x1844644013863e 0x3aaa010cb2111ae))) (q (q (w 0x1c3c4618a250246 0x9943228a2480c3 0x2da41c9839500c2 0x794003891b0cf6) (w 0x18bc71c40618002 0x172c03080b31182 0x66c000802103ca 0x2a5466384e08043)) (q (w 0x1c0da8c23157e 0xc0a030c00b0042 0x18204bc2e3020a 0x22cc003870f218a) (w 0x18457b8cd68167 0x1c3c00581490062 0x18645c80b3000e 0x18446f803111c1)))) (q (q (q (w 0x330411d40318166 0x2cc01888d111aa 0x66c000800703ca 0x22cc2e880068063) (w 0x8600580310042 0x22cc08d81670595 0x2c8445c4031800e 0x1a346c881e080c3)) (q (w 0xf4c7d48155122a 0x22fc45c803f116e 0x184018811b09ca 0x237a059c00b0042) (w 0x8c461803f01aa 0xc405988e711c2 0x382a018c0210016 0x3dc0ad80f121de))) (q (q (w 0x46c0da8b872626 0xc40058021007f 0xd0c46b40219166 0x17b423a40319642) (w 0x145c97489e68167 0x4ccc0ae811101de 0x30c41d4406d80da 0x33e405a83970142)) (q (w 0x6fc1c18345086a 0x31e62382c70992 0x31c42481b300d9 0x1d4431483c3188e) (w 0xc440cd88b11172 0x2c010803103ca 0x404440318002 0x2c8403e88c880db)))))))) (q (q (q (q (q (q (q (w 0x26ac153825a8113 0x3bc0c991ec8197 0x3c06582e1061a 0x2dd484d837301d2) (w 0x198478f86450722 0x85445b823b03ce 0x431481e5000e 0x1e0406088b68197)) (q (w 0x18a406588bf0032 0x2c01888b90112 0x1f445740198042 0x144c0d8804e8063) (w 0x1b43278c310fba 0x156c00388b1144a 0xe441c98395040a 0x17ac48d867b16d2))) (q (q (w 0xa94018807d000e 0x185c27340898336 0xc410a83ed116e 0x2122018c0070112) (w 0x9cc10b824500f2 0xeac33a89351c12 0x9c425845301d2 0x1ca42e386170476)) (q (w 0x435581e5000e 0x135c33e8fc0804f 0x3f0c34689c31e16 0x46c1e9891502aa) (w 0xc44578027116e 0x164c00c807d0112 0x6600580070042 0x22ea010c001012d)))) (q (q (q (w 0x2b948bf40198032 0x1e6c26c8fc91f4e 0x8ca013c11b1002 0x242c34488331046) (w 0xc6387888f176e 0xc540ff81f9079a 0x56c06984af062e 0x1e600080711526)) (q (w 0x4104298825f2181 0x1f603881ff172e 0x7247e6881b0769 0x1f40618d0b003a) (w 0x1c40ff8b972082 0x66a044c0010e1e 0x1e40d988b700fa 0x25e03080070b96))) (q (q (w 0xc548198031117d 0x12bc0fb81f9062e 0x172c549815b01a6 0x17ac0308071000e) (w 0x22ca018c001012e 0xc40da88b101da 0x22403c4031812e 0x238203cc32511e6)) (q (w 0x235c03c826b198a 0x172c0308031064a 0x9a44ca4031800e 0x17e487a84670abe) (w 0x22cc29d8393072a 0x7fc48d867b16d2 0x22bc45b83891d7a 0x3b3a03cc0070e1e))))) (q (q (q (q (w 0xc2044cc691e02 0x1ffc29f407980f2 0x2d0c37587d5063a 0x28942fc85f50c9e) (w 0x246c33d8393072a 0xc403c88d503fe 0x22203cc19b000e 0x151c6118b7517a6)) (q (w 0x1c3c2e58cd713ea 0x3a044c0070062 0x368c3a789231376 0x2244618b0f00da) (w 0x1c39484df00d2 0x1d4403c80310d56 0x17c46040898002 0x1c01886ab0e52))) (q (q (w 0x25e005801900f2 0x230a061c1b50015 0x1a404480c3198a 0x1c3948751012e) (w 0x6403c80310d56 0x4147b140698016 0x2134211893509c6 0x28145f8801108ae)) (q (w 0x71445f8a170bc2 0x6441de89370c2a 0x1ca403c85c700d2 0x1c00580310d56) (w 0x1d4a034c0010032 0x242c06b8079809e 0x12bc18b8315176e 0x223c54a8a9302b6)))) (q (q (q (w 0x4038870f0c02 0x156c08885128113 0x246c5b4859b0722 0x15b42fa4097916e) (w 0x2e5c33d81c5144a 0x6c404b40c383fe 0xc420085cb0112 0x190406188d5000e)) (q (w 0x1a400384010d56 0x22600580190062 0x180c5ce86ad21b1 0xc5c5db890b0ab6) (w 0x223c549815b095e 0x4038870f0c02 0x27945f58576812f 0x1acc00b81da8187))) (q (q (w 0x334429d8b7518d2 0xf2c3d38a65149e 0x1c3c01e85191cc6 0x32e00084df00e2) (w 0x14bc2a086af16e9 0x2cfc0a783171436 0x154065855b1216 0x363c0ac81110226)) (q (w 0x172c26f8bc3012e 0x1c3c300803d111e 0x156003803100e2 0x242c227852100f1) (w 0x12bc18b8315176e 0x180454a8a9302b6 0x1e600080710e1e 0x1abc0ed80171a15)))))) (q (q (q (q (q (w 0x436428e83790d5a 0x2edc485844f1a62 0x1c43878601007a 0x348421840178002) (w 0x8c428d8541038a 0xe4c18b88471436 0x44408980170722 0x234403c8d8f02b2)) (q (w 0x171c02a884d04d6 0x223c01e86010112 0xd2c03885cb0e1e 0x640188069000e) (w 0x3eda00bc19b0016 0x342a018c11b1422 0x9a467f843d0392 0xc201ec70f16ea))) (q (q (w 0x1c030805580e2 0x1e6326846880d3 0x16c03280271016 0x6b408d92d90062) (w 0x6402a800700d2 0x156003800b002e 0x46c00c8fa300c1 0x141a034c00b002e)) (q (w 0x62c3cc87311b36 0x1a407880f7031a 0x1c44ce903702b6 0x5c08d801900c2) (w 0x18602a80070016 0x1b9c3638a5916e1 0x2dc18f831d0cfe 0x22ba034c11b03fe)))) (q (q (q (w 0x1ca403488b700be 0x154003800b002e 0x15600c80610d56 0x31a43e283051f99) (w 0x3dc0c68c4917a6 0x267481b815b01e2 0x46c030805500e2 0x2c00385cb002e)) (q (w 0x132005c0010032 0x2c45d40178b96 0x4e12e80128017 0x56000810b0029) (w 0x218a00cc00b1135 0x1ca442b405590b2 0x39c431805f8002 0x402880070032))) (q (q (w 0x1e5c2af803c80c3 0x3d9a01ec071111e 0x2e1c4c992051e0a 0x2ca044c1b51b4a) (w 0x6c1e990c90366 0x124204bc071111e 0x19041d58a250b82 0x17ac22d867b1342)) (q (w 0x1cf454940b38802 0x31a413487ec816f 0x91c14c8f2c8197 0x410983350486) (w 0x10602088b081a7 0x356000813f0fe5 0x10445c88b70086 0x39c1098049115e))))) (q (q (q (q (w 0x3c0698629000e 0xb7c19a81df0042 0x8600081e5095a 0x22c4020c389115d) (w 0x17a420b88b08093 0x1fb4145822f038a 0x191435686b3176e 0x151c5e98c6916ea)) (q (w 0x66c00083bd000e 0x36942ad8e950042 0x2c8445c88af000e 0xbe000802e81a7) (w 0xbe017804911a1 0x34c01780491185 0x151c01e819a805f 0x1b464f403d8b96))) (q (q (w 0x12645888b30186 0xbc02485d10079 0x18400c8021000e 0x224010402f8016) (w 0xf659088b9000e 0x18400c802f1166 0x6c406f40498016 0x110c02e880b085a)) (q (w 0x1ca43a888b70f16 0x6b401080e700f2 0x2c00c8b211172 0x124030802f000e) (w 0x352024c8af0002 0xdcc41b405d9e36 0x3c08681ef061a 0x36dc4948f0f00ba)))) (q (q (q (w 0x1c16f83bd1166 0xf402488af0002 0xbc030800b0032 0x2dc56e901e807b) (w 0xf4024cda5036a 0x18400c8021005e 0x22da02ec0070016 0x197c9804079812e)) (q (w 0x21242448bb90aa2 0x1e042c083a508f6 0x22fc0d98a4f0756 0x1e400d83d308b6) (w 0x1c2e580e7116e 0x6e45c80011166 0x22da03cc05d1165 0x17400d86ab0166))) (q (q (w 0x84017803d01ce 0x1c03080190016 0x7d47e140978002 0x22c3f940b3922a) (w 0x10e40598111163a 0x6fc2c083a5149e 0x212445f83d308b6 0x25c00082df116e)) (q (w 0x6c1a5823f00f2 0x39c017803d00ba 0x2c03080190042 0x397a005c8bb0002) (w 0x4ac016800f0f9e 0x2bcc43140198002 0x373200dc0010c4a 0xcc010ca8f185e))))))) (q (q (q (q (q (q (w 0x218a017c74709be 0xbc45f40198032 0x1c00d88b90032 0x22c4005807f00da) (w 0x6e022800a8033 0x226c457804d116d 0xcc2e58d851166 0x6c00580230032)) (q (w 0x1fc00b88ae805f 0x8447040178016 0x1fc03684df002e 0x5e003800b0066) (w 0x23cc46f8af71541 0xcc26f8149002e 0x5e005807f115e 0x5c010cc310185))) (q (q (w 0x32ac3b6401780da 0x1ca42c984f91a5a 0x5c003800b00fe 0x860368020802f) (w 0x6401080171165 0x22c444d801b005e 0xef4315806e802f 0x22fa00cc0010016)) (q (w 0x13c2010c00b1cea 0x122450286f715a2 0x1ca41de862b0176 0xbe000800b000e) (w 0x22bc028863f0041 0x2c3a380170046 0x5c45d9885c8043 0x218c0858af10c42)))) (q (q (q (w 0x4c7c08880010e8e 0x1d1c010805100aa 0x22da010c00b002e 0xcc1388b150346) (w 0x2c00b80210236 0x49ac45b403d8002 0x8c113803c808b 0x5c010800b0066)) (q (w 0x2c06c88ae807b 0xf4c04f88b8809b 0xf400b8021009a 0x2c0f2862d04e2) (w 0x13600587470002 0x49ac45781b5005d 0x13401e80170042 0xbe58d800a8043))) (q (q (w 0x2c0198021116d 0x1e246ca88628043 0x114000800b1166 0xcc01188af0036) (w 0x2cbc45f40238016 0x22e44318af11b5a 0x2c02a874707a6 0x8c459801b0002)) (q (w 0x22bc00c88b28047 0x5c011926b0033 0xcc45b80210036 0x1c2200bc89b0016) (w 0x2c00b830b0c4a 0x342c1401b8002 0xc2c16f81df1162 0x8639d800e801b))))) (q (q (q (q (w 0x4005800d002d 0x259c09c8020801b 0x418582df074a 0x34019846f0043) (w 0xb7c0ef801b005e 0x400b800b0616 0x6402188be8047 0x22e40068747000e)) (q (w 0x5c011830b0036 0x77c01080010016 0x2c00b82df0616 0x21c00740078002) (w 0x16a436f400b80f6 0x87c14f82971832 0x12c442183e5247a 0x40f4400d8d22))) (q (q (w 0x660008302802f 0xc3a00dc0010619 0x408240218002 0xbe00081068047) (w 0xb8a01ec0010219 0x40eb40438002 0x14600082de809b 0xd8202ac00105c1)) (q (w 0x41ea405d8002 0x1b6000838a80c3 0x184a037c0010c1d 0x430c40798002) (w 0x1fe000861e80f7 0x1a9a045c0010ca1 0x419140978002 0x2ce00086c4813f)))) (q (q (q (w 0x2f5a05bc0010e39 0x43d140bb8002 0x34e00084d28187 0x1cea06ac0011695) (w 0x41b840d78002 0x37600084b681b7 0x1da2071c0010ec9 0x43f940e58002)) (q (w 0x3a6000882481cf 0x2182075c0010d91 0x411640ed8002 0x3d6000892081e7) (w 0x24b207cc0011245 0x46cc40fb8002 0x40e000896481fb 0x1fc2082c001097d))) (q (q (w 0x44c141078002 0x43e0008160821b 0x252a089c0010ec1 0x408541178002) (w 0x47e0008d948217 0xc2a090c001066d 0x41ac41238002 0x49e0008af0824b)) (q (w 0x1a8205fc001017d 0x413841298002 0x4be00087b88257 0x1b02099c00103c5) (w 0x422541358002 0x50600083348277 0x14920a1c00103b9 0x4538414b8002)))))) (q (q (q (q (q (w 0x5460008528829b 0x4020a9c001153d 0x416141018002 0x576000852682ab) (w 0x41e20b0c00113e5 0x40a241638002 0x6000802c828b 0x1f7200dc1c50035)) (q (w 0x238a016c2b3055a 0x66c45d4167869a 0x5ce5c0822082db 0x3a040c0810491) (w 0x34a2071c0e3130a 0x40988ee7011a 0x1c26f810b0116 0x2a40998e92811b))) (q (q (w 0x5c40aa81bb23d2 0x25431a808501da 0x311c4f240858216 0x22c443180010262) (w 0x8c62380e28003 0x34ba001c0031cf6 0x2f456e80f707ea 0x22bc05e80f1012b)) (q (w 0x18d436b40a98006 0x2edc04a8679115e 0x19143298f011842 0x3a541348b750912) (w 0x1c3c66b85471846 0x22d4054878d117a 0x3540da80070ea2 0x444d88b11172)))) (q (q (q (w 0x36c00740959166 0xf400740bd81f6 0x4cc00c40db8046 0x4f403740e3807a) (w 0x514071800f0046 0x218a07bc0510282 0x5407b813181aa 0x25604a88b31162)) (q (w 0xbac0978c09116d 0x20e445e8aa9011a 0xeac072853b116a 0x226c00388630116) (w 0xc4d288bc8117 0x22ca001c007116a 0x2a2072c8af0ba2 0xc07288bd036a))) (q (q (w 0x226c45988b10116 0x4c44594003812a 0x22c4001801501ee 0xf409980208007) (w 0x340200ac0fb001e 0xf64858b3f072a 0x202c1bc81770561 0x4ccc0278c070fba)) (q (w 0x1a1c6bf90a90366 0x305c3e985c300fa 0x1c444789a503fe 0x13e2e18c3907ae) (w 0x1f61c083790fbd 0x22e319812b0e11 0x4ac38340958006 0xc3a880950f1e))))) (q (q (q (q (w 0x35743a18014812b 0x5609587071cbe 0x218a054c0071169 0x2ab400a855b14a2) (w 0x2544588b0b0052 0x5645980030256 0x4c2014c1270261 0xc00a8029011a)) (q (w 0x5609b806e8007 0x22d2001c0031165 0x22c2014c0071812 0x22f40c180038006) (w 0x1bc0c2800280df 0x22f407088b880df 0x1e3c08f408d80de 0x1bc3a8808b10de))) (q (q (w 0xc628808d0e52 0x60c45e408b811a 0x6e169801a812b 0x2192070c09703e5) (w 0x1c2201cc8c90072 0x34dc05f40e5824e 0x14403c809703e6 0x39203cc0070246)) (q (w 0x6c405b40bf8c62 0x226c028814b00f2 0x42c05f88af1f3e 0xcc45b8563024e) (w 0x218a03cc007116a 0x23445c807918a2 0x1e6037808b0006 0x34a2045cf1111f5)))) (q (q (q (w 0x2694054408d8df6 0xa601488b6816f 0x1aac00180d900ad 0x15e037803300f2) (w 0x1bc019802900f1 0x48c580402980ae 0xcc45b85631136 0x1bc03c80030052)) (q (w 0xa615d82488007 0x25aa001c0031165 0x15e86785c31f52 0x1c1a037c3890005) (w 0x393c45840798246 0xa05fc8630006 0xe4c43c40e583fa 0x1b440018593089e))) (q (q (w 0x3de2e18e330e1e 0x31c2648551218d 0x1d440d881b31092 0x150463440c78006) (w 0x31c05880f70fba 0xa942e185451c66 0xa92063c3110006 0x1bc45780c7009e)) (q (w 0x39405480bf0006 0xc872889a809f 0x13e45c88b1009e 0x1e2037c7890509) (w 0x44c43140798f12 0x33205fc003117a 0xc063c1bd0216 0x43ca066c06110c6))))))))) (q (q (q (q (q (q (q (w 0x1d5c18e8e330d1a 0xe541c986ed0dd2 0x2a48388a8d0a16 0x109a072c04f0236) (w 0x152422340f78986 0x34440580990ca6 0x2e2c26482c7037e 0x19c20284071092)) (q (w 0x3dc45782152666 0xec07283cb1686 0x46c96c803100b2 0xc44d809500b3) (w 0x3340a080a9009e 0x13c02c800280cf 0x21ec04040598152 0x31a44d5853b01f2))) (q (q (w 0x226c02880e306a6 0x81c0b440818c6a 0x20602788af0102 0x4324208835d12a5) (w 0x38cc04084fd07a6 0x164c2e186d107b2 0x16438780a9009e 0x4fc06d40818006)) (q (w 0x2bb4195832f013e 0x226c0288081116e 0x19c04a872900b2 0x2ba02cc0cd009e) (w 0x3764076816f021e 0x1c08581bd02ea 0x20604a804e80cf 0x73c11883b31a31)))) (q (q (q (w 0x1f7c3ee87fb0f42 0x7fc7198fc9190a 0x3e7c86785450da2 0x1c3c02780a90b86) (w 0x3acc00684348133 0x22bc45b82910c36 0x360858117037a 0x418c01e80530f41)) (q (w 0xf602787dd1fda 0x53c476837906bd 0x1c3c01e839305b6 0x256201ec0a912da) (w 0x73c81f40538216 0xc7c11785690ace 0xe540fc8c6f0e26 0x264387899d007a))) (q (q (w 0xf6054804f12da 0x426a006c00d10c5 0x3401e86550702 0x164001889b0132) (w 0x21e2006c0810152 0x19a01ec5c31c66 0xc00688630242 0x202c2b48ee2801b)) (q (w 0x1c402d8065004e 0x46c96c803112da 0x2a2013c04f0152 0x293a018c04f00ae) (w 0x363c25481590a06 0x37c40a875d0366 0x202440587db1076 0x1c3c0018593085a))))) (q (q (q (q (w 0x1c4735888f0062 0x32a018c04f0152 0x159c2a0890b0e26 0x226a018c03100af) (w 0x156c3804027804e 0x6c40d985b70572 0x31a43f480df0a76 0xf4216880b04a2)) (q (w 0xf64867896d0006 0x2a402785c31c66 0x15046348206807b 0x2a42e18e33007a) (w 0x1b346d1403d809e 0x6cc2ad88490b6e 0x20ec06f875d0362 0x13c21688091016))) (q (q (w 0x16e45b80030986 0x36c1c886790439 0x368c6ed890b167e 0x196001845f0ad2) (w 0x22dc032805700b5 0x22bc261896d007a 0x13c38780a90006 0xc4401880270622)) (q (w 0x34027870f004e 0x62006c0590102 0x3200cc00701c2 0x218a013c00300de) (w 0x340018789023e 0xc01b800c8063 0x226c0198044806f 0x340278037115e)))) (q (q (q (w 0x3403c8031004e 0x4bc063400d8006 0xcac0b980bc804f 0x48c028803301ae) (w 0x3600688b88063 0x3c8460985ab1661 0x2cc0178107001e 0x54400a81010206)) (q (w 0x218c0908003026e 0x1d6c2338108802b 0x19ec0018593138a 0x6cc058402f801a) (w 0x1f8c3ee82b70082 0x58c0ac40378faa 0x59420184071a32 0x2fc01b86b908c2))) (q (q (w 0x1efc625867b1162 0x192c2e1920b0f3e 0xc5c00180a9001a 0x23b43ee881f005e) (w 0x312c32585c32416 0x3433d80a91632 0xa9405f402f9136 0xbc00188b1006f)) (q (w 0x40c0718c9e805f 0x3201ec14100a2 0xf40fb82791666 0x2fc0a480a9005e) (w 0x226a017c0031162 0x2a4006802f1812 0xbe00188b1006e 0x36a00ac0151179)))))) (q (q (q (q (q (w 0x22f445882e91c1e 0x170c2f980030796 0x2a4006802f0cf6 0xbc00a814904f2) (w 0x22d200ac0031162 0xbe006867b06d6 0x3201bcc090019 0x5600a803d816e)) (q (w 0xf645d803d110a 0x22d400690a30029 0x36401e400d800e 0xcc45b800d115e) (w 0xdc45b400d807a 0xf4019800d116a 0xa006c89b000e 0x3401e81231672))) (q (q (w 0xcc45b8007005e 0x9f44814003807a 0x3600188b111f6 0x4bc07a81530119) (w 0x161c6b54015800e 0x30c71b8aa9086a 0x3fa017ccfd0ef2 0x10c27440378b02)) (q (w 0x36c00784f319e6 0x165c0a39330807b 0x3c05d8ae68083 0xca4036404f81b6) (w 0xcac023839d0286 0x38c0278213065e 0x4bba023c14100a2 0x2e4285404f868a)))) (q (q (q (w 0x1874352855b1ed2 0x43647e040578236 0x2bac1d2832a80b3 0x3c107802880b7) (w 0x10c0a1813304b6 0xc45f402980aa 0x29ac3e180fc8087 0x481c8f687391016)) (q (w 0x170c08d81b91aa2 0x3c465491fc80ab 0x3f1474a8da50e72 0x15c45b8b5d036a) (w 0x1c45a80610236 0x19e04288ae80cb 0x32bc68c8fc917b9 0x9240e281f71f8a))) (q (q (w 0x212404982c70496 0x22dc2728b5d00aa 0x19c431811b00ae 0x254457863500ca) (w 0x1c021889b116a 0x22e402180111162 0xfc03040559176 0x3a2032c0111162)) (q (w 0x1c45a810b0a8e 0x19c01f886280cf 0x22c444d809500ca 0x22ec021801100aa) (w 0x22dc2498146807f 0x15602b8e951b4a 0xc45a88b900c2 0x122c0204065800e))))) (q (q (q (q (w 0xc2e180731afe 0x3742ad90c28083 0xdcc1b187751b36 0xa40ae800f013e) (w 0x92c12d82170266 0x187434781550492 0x2ec02088b71712 0x7c431810b011e)) (q (w 0x151c45a80111162 0x1c45c8849058e 0x2547e8806500aa 0x22c445c889b116a) (w 0x1c00180430022 0x151c09440299176 0x28a435a828919b2 0x22c445a80950c8e))) (q (q (w 0x4401f8029093a 0xa645d80070086 0x22e44598037115d 0x44458801f0052) (w 0x15c45b40378086 0x9c44d88630182 0x22c445988b90f02 0xa401b80430022)) (q (w 0x2f4c09440279176 0xdc2a089e2806f 0x37fc9058caf003a 0x7632385c3173e) (w 0x6543df804d17f5 0xec20e87950702 0x56c39c80ef01e2 0x18408d864723da)))) (q (q (q (w 0xb4411b804e806f 0x6cc4248093098a 0x22dc31180370362 0x22bc45a8061003a) (w 0x7140104037800e 0x1074657802186e6 0x65420e403f8c8e 0x12020c0ef01d2)) (q (w 0x1d480487a90f92 0x3edc0d9803b06b6 0x218c00e804123da 0x2543238037018e) (w 0x22cc458889b116a 0x10c00880270052 0x2544584005800e 0x10543758bde803b))) (q (q (w 0xc3238cdb18ae 0xee2468eb8806f 0x93401d83ad00b1 0x46c1ed80370762) (w 0x42c14180148077 0x5401d8862802b 0x226c45a80950c8e 0x10c00880291162)) (q (w 0xc01380050802 0xde48994005800e 0x6548788160802b 0x1cca013c0ef0a76) (w 0x191c0138bfb0042 0x1445d402181de 0x504028805a800b 0x9c2e48046804f))))))) (q (q (q (q (q (q (w 0x160038043000a 0x253c383402781b2 0xa600180050256 0x42c03f86fb0209) (w 0x22e401988b7116a 0x1409588bf162a 0x218a01dc0070006 0x315c1d5803b0ba2)) (q (w 0x22dc45a85c30052 0x22e401388af0066 0x1409588bf162a 0x36b400380031166) (w 0xc002812b117e 0x13ec008800c800b 0x9e01788d6801b 0x34013802f0115))) (q (q (w 0x21ba006c043117a 0x29fc01c8c01023e 0x36021800d117a 0x7fc18f910716e1) (w 0x5b2013c0050006 0x4b41d340298006 0x2742818026805f 0x9e00285c31876)) (q (w 0x8d40cb82ab00f9 0x5e40e780630136 0xe6002811d047a 0x141c8801312b9) (w 0x1742fe803c8027 0x4c3498d0f0de6 0x22dc347861b0072 0x10b440487bd004e)))) (q (q (q (w 0x15742b08489100e 0x16842d3901f0ab6 0x31a439481b71302 0xbc8f440138a8e) (w 0x1ca4009884913ba 0x22bc45c810b09f6 0xa402188b30152 0x3644d800d10c6)) (q (w 0x4e432814d1191 0x340098e411171 0x218c021807b0086 0x3460688b8801b) (w 0xee446440138086 0x36021800d0026 0x218a009c5b30aa9 0x1574393400d801a))) (q (q (w 0x3a546d28ca908c6 0x3540024027836a 0xe672088ba805f 0x1bfc04a80271169) (w 0x1c002800d01aa 0xe9401840279166 0x9c01c88b88063 0xc2013c8af0086)) (q (w 0x1ac062403981e6 0x212408d8a628077 0x27640d881bf1136 0x22e445880050f02) (w 0x9c1c48043001a 0xf66d18dda801b 0x10c00680911171 0x57a006c8af004e))))) (q (q (q (q (w 0x1c0578d290096 0x3fcc3618cb6804f 0x2b422a80cf1ee6 0x1304347810b00ee) (w 0xafc22a80d0808f 0x138c06e817b09ee 0x47a40b58047001e 0x372023c4c10216)) (q (w 0x34400782bf02f6 0x1304023845900ee 0x47a43478a91086a 0xb1426080a4808f) (w 0x37465181a68097 0x10d42c38de10a5a 0x11c4ae804b0792 0x11e00391e90216))) (q (q (w 0x11c21784b50155 0x9e347810b004e 0xd61e280a30069 0x87c05086d30c19) (w 0x3f5c711895d057e 0x161c3908a910a1a 0x2434783f9086a 0x14341404047800a)) (q (w 0x11c25a858f016a 0x42c0138083006a 0x1b0c30640358d1e 0x2bfc068821f1492) (w 0x1a3c1fc80470982 0x2d34002895d0012 0x9c012802b002e 0x22dc42481bb006a)))) (q (q (q (w 0x22f47cf8fd110c6 0x4445988b1003e 0x1445a889b0802 0x5344314009800e) (w 0x10c00680091176 0x147a488aa8013 0x22cc002801f0092 0x22a200bc0111162)) (q (w 0x226a012c02f19de 0xcc013c005008a 0x5c038802f004a 0x3400488b3000a) (w 0xc4407540098086 0x25200bc0030012 0x4445886ff0092 0x12012c8b3000a))) (q (q (w 0x9417f88bb0062 0x340218009002e 0x13ac95340099172 0x674396401780a6) (w 0x961f886670aa2 0x1dcc37883910191 0x10a015c68f1c46 0xc600488630772)) (q (w 0x963c0802518a5 0x160444d811b0055 0x944588781004e 0xc4004800d0086) (w 0x2545a488b6804b 0x448c0038003116a 0x4d418880111162 0x9402181351176)))))) (q (q (q (q (q (w 0x26004800d0062 0xcc3bf863d0e05 0x4a006c005000e 0x4ec2ac8baf073a) (w 0x40402f80970032 0x144085810d0242 0x2445c4013800a 0x6606a81668013)) (q (w 0x28a2012c0050006 0x2f7c24b823d22a2 0x1ccc8ab81cf1f1a 0x3ccc757883917a6) (w 0x191c4848547002a 0x226c00180050012 0x22c400f88bd116a 0x22cc45d80430022))) (q (q (w 0x4344314027800e 0x9c2a38bfb038a 0x22cc00f88bd0c8e 0x4445888b50012) (w 0x9e00388bb0086 0x2c0c75786e31281 0xab42a380150bae 0x2424013849d1452)) (q (w 0x7c45e86471166 0x22ec02180111162 0x1c00288b50012 0x30ec31d9282804f) (w 0x1435585eb1972 0x129435a402b800e 0xad401692bf102e 0x140018647055a)))) (q (q (q (w 0x8bc00d83188063 0x36c495f81f90526 0xe0422f802b0062 0x27f401e8f0f06e6) (w 0x542c9810b022e 0x243238027115e 0x22c400f88bd116a 0x1445d80430022)) (q (w 0x6e43180070006 0x5c60f91e323d1 0xab40168bb318ba 0xc08580090d56) (w 0x359c00b402b800a 0x4afc42481f90526 0xac6d8920f1732 0x42c4fe80d30702))) (q (q (w 0x191c00a899d0802 0xc00280091f3e 0x22f400d8863000e 0x444588027003e) (w 0x1c45a88bb0086 0x226c0098862802f 0x7c45e8027002e 0x10c45d80111162)) (q (w 0x4404a80248023 0xc00c80108027 0x1ac5b64017800a 0x2240024019800a) (w 0x2404480108037 0x5c00988b3000a 0xc04a819a8027 0x7e6d185b6802f))))) (q (q (q (q (w 0xe642c081b1098a 0x6445b81571092 0xd3c08d80690082 0x52445f88af1136) (w 0x5c00480110026 0x1400180a90052 0xdc1d58020804b 0x226c1a7811b206e)) (q (w 0x9400b80090292 0x1405480110052 0x1314423801e802f 0x7dc6458849037e) (w 0x14400880091da2 0x22fc1d280130b02 0x2e4a00fc003000a 0xefc04384c50732))) (q (q (w 0x36c0078849007a 0x44409f81390032 0x1aac45f88af003e 0x4c00b80090022) (w 0x3e0018007000a 0x14bc1188e1b0059 0x45408c80e703ee 0x5403883110222)) (q (w 0x4400788b50c8e 0xa427d801d0012 0x1c0018005002e 0x56c1a081588027) (w 0x1c445a86470026 0x740048011001e 0x14003802909f6 0x24c4006400f9176)))) (q (q (q (w 0x22fc458802f1166 0x400780090d56 0xfc4b040018006 0x1bfc0858127023e) (w 0xcc45b8009116a 0x460038003001e 0x22f2009d04b0009 0x4c2ad8a9b0036)) (q (w 0x226c00888630236 0x22cc01988b7117e 0x14000800f0012 0xe400740118006) (w 0xc00288bf0022 0x401d88488023 0x35dc5834001800a 0x2c01988b7116a))) (q (q (w 0x27640d880ef0002 0x4d444d88630efe 0x49400680a70046 0x1aac00888bf001e) (w 0xc00380050012 0x10d442093488003 0x29c00083b709de 0x4943bf82cd001a)) (w 0x2435588bf0022 0x3001e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,Z1818,Z2632⟩,⟨⟨Z177,Z4026,Z177,Z177⟩,Z1128,(R u101 Z1998 101),Z2814⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,Z1326,Z2185,Z3096⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1520 14),(R u79 Z2418 79),Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u81 81),(R Z1866 u108 108),Z2682⟩,⟨⟨Z285,Z4056,Z285,Z285⟩,(R u85 Z1168 85),Z2030,Z2852⟩,⟨(R Z533 u15 15),Z1369,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨(R u79 Z761 79),(R u79 Z1596 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,(R u37 Z1911 37),Z2698⟩,⟨⟨Z370,Z4104,Z370,Z370⟩,Z1220,Z2053,Z2888⟩,⟨(R u79 Z556 79),Z1434,(R u14 Z2339 14),Z3199⟩,⟨Z821,Z1754,Z2488,Z3489⟩⟩,⟨⟨⟨Z152,Z3924,Z152,Z152⟩,(R u21 Z1078 21),(R u37 Z1959 37),Z2792⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),Z2911⟩,⟨Z596,(R u85 Z1475 85),Z2387,Z3239⟩,⟨Z922,(R Z1791 u33 33),(R Z2588 u122 122),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u17 17),Z1831,(R Z2642 u123 123)⟩,⟨⟨Z181,Z4032,Z181,Z181⟩,(R u21 Z1133 21),Z2011,(R Z2829 u53 53)⟩,⟨(R u106 Z500 106),(R Z1337 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u14 Z682 14),(R (R Z1547 u78 78) u96 96),Z2425,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,(R Z1870 u108 108),Z2686⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4062,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1182,Z2035,(R Z2858 u117 117)⟩,⟨Z541,Z1384,(R u101 Z2304 101),Z3158⟩,⟨(R u79 Z773 79),(R Z1601 u96 96),Z2464,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3903 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z1932 101),Z2765⟩,⟨⟨Z401,Z4110,Z401,Z401⟩,(R Z1229 u96 96),Z2057,Z2896⟩,⟨Z565,(R Z1441 u96 96),(R u14 Z2349 14),(R Z3206 u122 122)⟩,⟨Z896,(R Z1761 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3498⟩⟩,⟨⟨⟨Z157,Z3931,Z157,Z157⟩,(R u21 Z1085 21),(R u37 Z1970 37),Z2796⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨Z605,(R u85 Z1487 85),Z2399,Z3251⟩,⟨Z926,Z1799,(R Z2593 u122 122),Z3551⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2674⟩,⟨⟨Z185,Z4038,Z185,Z185⟩,(R u21 Z1143 21),Z2020,Z2838⟩,⟨Z512,Z1341,(R (R Z2217 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨(R u14 Z686 14),Z1553,Z2429,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2690⟩,⟨⟨Z333,(R (R Z4069 u32 32) u96 96),Z333,Z333⟩,Z1194,Z2045,Z2869⟩,⟨(R u79 Z545 79),(R Z1392 u123 123),(R u101 Z2316 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1728,Z2476,Z3422⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u101 Z1936 101),Z2769⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R Z1234 u96 96),Z2062,Z2901⟩,⟨Z576,(R Z1446 u96 96),(R u106 Z2366 106),Z3211⟩,⟨Z900,Z1772,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,(R u85 Z1105 85),(R Z1983 u167 167),(R Z2800 u117 117)⟩,⟨⟨(R u14 Z460 14),Z4147,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1305,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2939 121)⟩,⟨(R Z615 u108 108),Z1496,Z2409,(R Z3260 u123 123)⟩,⟨(R Z930 u81 81),Z1809,Z2613,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3697,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z1848,Z2678⟩,⟨⟨Z247,Z4047,Z247,Z247⟩,(R u85 Z1157 85),Z2026,Z2842⟩,⟨Z521,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2222 u123 123),(R u57 Z3124 57)⟩,⟨(R (R u14 Z696 14) u142 142),(R (R Z1577 u15 15) u32 32),Z2444,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u37 Z1906 37),Z2694⟩,⟨⟨(R u79 Z343 79),(R (R Z4075 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1206 u32 32),Z2049,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z550 79),Z1424,Z2325,Z3188⟩,⟨Z795,Z1750,(R Z2484 u108 108),Z3428⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R u85 Z1066 85),(R u101 Z1940 101),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),(R u57 Z2080 57),Z2907⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R Z2379 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z906 u17 17),Z1782,Z2579,Z3521⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z2806⟩,⟨⟨(R u14 Z471 14),Z4153,(R u14 Z471 14),(R u14 Z471 14)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1510 14),Z2414,Z3292⟩,⟨Z941,(R Z1813 u97 97),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,Z1819,Z2636⟩,⟨⟨Z178,Z4027,Z178,Z178⟩,Z1129,(R u101 Z1999 101),Z2815⟩,⟨⟨(R u106 Z489 106),Z4166,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1328,Z2188,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u14 Z672 14),(R Z1522 u32 32),Z2420,Z3301⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),Z1867,Z2683⟩,⟨⟨Z286,Z4057,Z286,Z286⟩,(R u85 Z1170 85),Z2031,(R Z2853 u117 117)⟩,⟨(R Z534 u15 15),Z1372,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨(R u79 Z767 79),Z1597,(R (R Z2459 u64 64) u176 176),Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u37 Z1912 37),Z2699⟩,⟨⟨Z373,Z4105,Z373,Z373⟩,Z1221,Z2054,Z2892⟩,⟨(R u79 Z557 79),Z1435,Z2343,Z3200⟩,⟨(R (R Z829 u78 78) u96 96),(R u106 Z1755 106),(R u57 Z2490 57),Z3491⟩⟩,⟨⟨⟨Z153,(R (R Z3925 u32 32) u96 96),Z153,Z153⟩,(R u21 Z1080 21),(R u37 Z1960 37),Z2793⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z2923 57)⟩,⟨Z597,(R u85 Z1481 85),Z2388,Z3241⟩,⟨Z923,Z1796,(R Z2589 u122 122),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z962 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2644 u123 123)⟩,⟨⟨Z182,Z4033,Z182,Z182⟩,(R u21 Z1140 21),Z2016,(R Z2830 u53 53)⟩,⟨(R u106 Z501 106),(R Z1338 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u14 Z683 14),(R (R Z1549 u78 78) u96 96),(R u79 Z2426 79),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u37 Z1879 37),Z2687⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4063,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1188,Z2042,Z2859⟩,⟨Z542,(R Z1389 u123 123),(R u101 Z2310 101),Z3178⟩,⟨(R u79 Z774 79),Z1712,Z2465,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,(R u101 Z1933 101),Z2766⟩,⟨⟨Z402,Z4111,Z402,Z402⟩,(R Z1230 u96 96),Z2058,Z2897⟩,⟨Z566,(R Z1442 u96 96),(R u106 Z2356 106),(R Z3207 u122 122)⟩,⟨Z897,Z1765,Z2541,Z3500⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,(R Z1102 u150 150),(R u37 Z1971 37),Z2797⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u81 81),(R u106 Z2148 106),(R u57 Z2927 57)⟩,⟨Z612,(R u85 Z1488 85),(R Z2404 u15 15),Z3252⟩,⟨Z927,Z1800,Z2594,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨Z186,Z4041,Z186,Z186⟩,(R u21 Z1144 21),Z2022,Z2839⟩,⟨Z515,Z1352,(R (R Z2219 u108 108) u123 123),(R u57 Z3112 57)⟩,⟨(R u14 Z687 14),Z1566,Z2435,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2691⟩,⟨⟨(R u79 Z334 79),(R (R Z4070 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1195,Z2046,Z2875⟩,⟨Z546,(R Z1393 u123 123),(R u101 Z2317 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z788 14),(R (R Z1734 u33 33) u42 42),Z2477,Z3424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),Z2770⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2063,Z2902⟩,⟨(R (R Z586 u28 28) u140 140),Z1447,(R u106 Z2367 106),Z3225⟩,⟨Z901,Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨Z162,Z3938,Z162,Z162⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R Z2802 u117 117)⟩,⟨⟨Z462,Z4150,Z462,Z462⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨(R Z616 u108 108),Z1500,Z2411,(R Z3262 u123 123)⟩,⟨(R Z932 u81 81),Z1810,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,Z1851,Z2679⟩,⟨⟨(R u14 Z258 14),(R (R Z4050 u32 32) u96 96),(R u14 Z258 14),(R u14 Z258 14)⟩,(R u85 Z1159 85),Z2027,Z2849⟩,⟨Z522,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,(R u121 Z3132 121)⟩,⟨(R u79 Z755 79),(R u79 Z1591 79),Z2450,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u37 Z1907 37),Z2695⟩,⟨⟨(R u79 Z344 79),(R (R Z4076 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,Z2050,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z551 79),Z1428,Z2329,Z3192⟩,⟨(R u79 Z808 79),Z1751,Z2485,Z3430⟩⟩,⟨⟨⟨Z149,Z3917,Z149,Z149⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),(R Z2778 u53 53)⟩,⟨⟨(R Z429 u137 137),Z4132,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1248 57),(R u57 Z2083 57),Z2908⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z908 u17 17),Z1785,Z2580,Z3522⟩⟩,⟨⟨⟨Z174,(R (R Z4019 u32 32) u96 96),Z174,Z174⟩,(R u85 Z1110 85),(R u101 Z1995 101),Z2811⟩,⟨⟨Z473,Z4162,Z473,Z473⟩,Z1315,Z2170,(R u121 Z2944 121)⟩,⟨(R u79 Z656 79),(R u14 Z1517 14),(R u79 Z2415 79),Z3293⟩,⟨Z943,(R Z1814 u97 97),Z2626,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,Z1822,Z2639⟩,⟨⟨Z179,Z4030,Z179,Z179⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z2823⟩,⟨⟨(R u106 Z495 106),Z4167,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u14 Z674 14),Z1533,(R u79 Z2421 79),Z3302⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R Z1868 u108 108),Z2684⟩,⟨⟨Z289,Z4058,Z289,Z289⟩,(R u85 Z1171 85),Z2033,(R Z2855 u117 117)⟩,⟨(R Z538 u15 15),Z1373,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨(R u79 Z771 79),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u37 Z1913 37),Z2753⟩,⟨⟨Z399,Z4106,Z399,Z399⟩,Z1224,Z2055,Z2893⟩,⟨Z558,Z1436,(R u14 Z2344 14),Z3204⟩,⟨Z883,(R u106 Z1756 106),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3495⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,(R u21 Z1081 21),(R u37 Z1961 37),Z2794⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨Z599,(R u85 Z1482 85),Z2390,Z3245⟩,⟨Z924,Z1797,(R Z2591 u122 122),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R (R Z1840 u44 44) u164 164),(R Z2645 u123 123)⟩,⟨⟨Z183,Z4034,Z183,Z183⟩,(R u21 Z1141 21),Z2017,(R Z2832 u53 53)⟩,⟨(R u106 Z505 106),(R Z1339 u122 122),Z2207,Z3105⟩,⟨(R u14 Z684 14),(R (R Z1550 u78 78) u96 96),(R u79 Z2427 79),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2688⟩,⟨⟨(R u79 Z331 79),Z4064,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1189,Z2043,Z2862⟩,⟨(R u79 Z543 79),(R Z1390 u123 123),(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z775 79),Z1724,Z2471,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1044 21),(R u101 Z1934 101),Z2767⟩,⟨⟨Z403,Z4112,Z403,Z403⟩,(R Z1232 u96 96),Z2060,Z2899⟩,⟨Z567,(R Z1443 u96 96),Z2358,(R Z3209 u122 122)⟩,⟨Z898,Z1770,Z2551,Z3501⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,(R u85 Z1103 85),(R u37 Z1972 37),Z2798⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1288,(R u106 Z2152 106),(R u57 Z2928 57)⟩,⟨(R Z613 u108 108),(R u85 Z1490 85),(R Z2406 u15 15),(R Z3258 u123 123)⟩,⟨Z928,Z1801,Z2607,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z1845,Z2676⟩,⟨⟨Z187,Z4043,Z187,Z187⟩,(R Z1154 u151 151),Z2023,Z2840⟩,⟨Z516,Z1355,(R (R Z2220 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨(R u14 Z690 14),Z1571,Z2437,Z3317⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2692⟩,⟨⟨(R u79 Z335 79),(R (R Z4071 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1201,Z2047,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z547,Z1422,(R u101 Z2320 101),Z3186⟩,⟨(R u14 Z790 14),(R (R Z1737 u33 33) u42 42),(R Z2482 u108 108),Z3425⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z2771⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),Z2064,Z2903⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1449 21),Z2369,Z3227⟩,⟨Z903,Z1774,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨Z164,Z3939,Z164,Z164⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R Z2803 u117 117)⟩,⟨⟨(R u14 Z465 14),Z4151,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2941 121)⟩,⟨(R Z617 u108 108),(R u14 Z1506 14),(R u79 Z2412 79),(R Z3263 u123 123)⟩,⟨(R Z933 u81 81),Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,Z1860,Z2680⟩,⟨⟨(R u14 Z261 14),Z4053,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u85 Z1166 85),Z2028,Z2850⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u79 Z756 79),Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1033,(R u37 Z1908 37),Z2696⟩,⟨⟨(R u79 Z346 79),(R (R Z4077 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,Z2051,Z2886⟩,⟨Z554,Z1429,Z2332,Z3193⟩,⟨(R u79 Z810 79),(R u106 Z1752 106),(R Z2486 u108 108),Z3446⟩⟩,⟨⟨⟨Z150,Z3922,Z150,Z150⟩,Z1076,Z1957,Z2790⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R Z2086 u33 33) u42 42),Z2909⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z920,(R Z1787 u33 33),Z2583,Z3524⟩⟩,⟨⟨⟨Z175,Z4024,Z175,Z175⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2812⟩,⟨⟨(R u14 Z476 14),Z4163,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1317,Z2181,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z657 79),Z1518,Z2416,Z3295⟩,⟨Z944,(R Z1815 u97 97),Z2627,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3661,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z957 u17 17),Z1825,(R Z2641 u123 123)⟩,⟨⟨Z180,Z4031,Z180,Z180⟩,(R u21 Z1131 21),Z2009,Z2824⟩,⟨Z499,(R Z1336 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u14 Z678 14),Z1544,(R u79 Z2424 79),Z3304⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R Z1869 u108 108),Z2685⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4061,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1180,Z2034,(R Z2856 u117 117)⟩,⟨(R u79 Z539 79),Z1375,(R Z2299 u173 173),(R Z3155 u117 117)⟩,⟨(R u79 Z772 79),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R Z1931 u166 166),Z2764⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,Z1227,Z2056,Z2895⟩,⟨Z562,Z1440,(R u14 Z2345 14),(R Z3205 u122 122)⟩,⟨Z894,(R u106 Z1758 106),(R u121 Z2516 121),Z3496⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,(R u21 Z1083 21),(R u37 Z1969 37),Z2795⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨Z603,(R u85 Z1484 85),Z2394,Z3246⟩,⟨Z925,Z1798,(R Z2592 u122 122),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3668,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2646 u123 123)⟩,⟨⟨Z184,(R (R Z4035 u32 32) u96 96),Z184,Z184⟩,(R u21 Z1142 21),Z2019,Z2837⟩,⟨(R Z506 u78 78),(R Z1340 u122 122),Z2211,(R u57 Z3106 57)⟩,⟨(R u14 Z685 14),(R (R Z1552 u78 78) u96 96),(R u79 Z2428 79),(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2689⟩,⟨⟨Z332,(R (R Z4067 u32 32) u96 96),Z332,Z332⟩,Z1192,Z2044,Z2863⟩,⟨(R u79 Z544 79),(R Z1391 u123 123),(R u101 Z2313 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z776 79),Z1725,Z2475,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),Z2768⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,(R Z1233 u96 96),Z2061,Z2900⟩,⟨Z570,(R Z1445 u96 96),(R u106 Z2361 106),(R Z3210 u122 122)⟩,⟨Z899,Z1771,Z2560,Z3503⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,(R u85 Z1104 85),(R u37 Z1974 37),Z2799⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,Z1293,(R u106 Z2161 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z614 u108 108),(R u85 Z1493 85),(R Z2408 u15 15),(R Z3259 u123 123)⟩,⟨Z929,Z1808,Z2610,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1847,Z2677⟩,⟨⟨Z191,Z4046,Z191,Z191⟩,(R u85 Z1156 85),Z2025,Z2841⟩,⟨Z520,Z1358,(R (R Z2221 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1574 u15 15) u32 32),Z2439,Z3318⟩⟩,⟨⟨⟨Z88,Z3822,Z88,Z88⟩,Z1016,Z1905,Z2693⟩,⟨⟨Z336,(R (R Z4072 u32 32) u96 96),Z336,Z336⟩,(R Z1203 u32 32),Z2048,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z548,Z1423,(R u101 Z2322 101),Z3187⟩,⟨(R u14 Z792 14),(R u106 Z1749 106),(R Z2483 u108 108),Z3427⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z415 1),Z4129,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1242 57),(R u57 Z2076 57),Z2906⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),(R u106 Z2372 106),Z3231⟩,⟨(R Z904 u17 17),Z1775,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R Z2804 u117 117)⟩,⟨⟨(R u14 Z470 14),Z4152,(R u14 Z470 14),(R u14 Z470 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R u106 Z2168 106) u122 122),(R u121 Z2942 121)⟩,⟨(R u14 Z628 14),Z1507,Z2413,Z3291⟩,⟨Z936,(R Z1812 u97 97),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3635⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3755,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z983 u81 81),(R Z1865 u108 108),Z2681⟩,⟨⟨(R Z270 u5 5),Z4055,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),Z2029,Z2851⟩,⟨Z532,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨(R u79 Z760 79),(R u79 Z1595 79),(R (R Z2457 u44 44) u176 176),Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1035,(R u37 Z1910 37),Z2697⟩,⟨⟨(R Z349 u69 69),(R (R Z4078 u32 32) u96 96),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,Z2052,Z2887⟩,⟨(R u79 Z555 79),Z1430,(R u14 Z2333 14),Z3198⟩,⟨(R u79 Z812 79),(R u106 Z1753 106),(R Z2487 u108 108),Z3488⟩⟩,⟨⟨⟨Z151,Z3923,Z151,Z151⟩,(R u21 Z1077 21),Z1958,Z2791⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),Z2910⟩,⟨Z594,(R Z1470 u157 157),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z921,(R Z1788 u33 33),Z2586,Z3525⟩⟩,⟨⟨⟨Z176,Z4025,Z176,Z176⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2813⟩,⟨⟨(R Z483 u42 42),Z4164,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1325,Z2183,Z3052⟩,⟨(R u79 Z660 79),(R u14 Z1519 14),(R u79 Z2417 79),Z3296⟩,⟨Z945,(R Z1817 u97 97),Z2630,Z3644⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

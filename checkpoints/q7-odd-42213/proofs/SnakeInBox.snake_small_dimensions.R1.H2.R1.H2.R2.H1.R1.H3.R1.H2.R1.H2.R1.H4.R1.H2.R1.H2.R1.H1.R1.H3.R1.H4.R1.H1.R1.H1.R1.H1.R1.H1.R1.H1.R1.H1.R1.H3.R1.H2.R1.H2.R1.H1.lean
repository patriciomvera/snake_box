import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 7315529805) (lf 15638257833)) (node (node (lf 756688309476966532) (lf 139650191573046) (lf 756688309476966532) (lf 756688309476966532)) (lf 11215841098488869093392) (lf 6241820755) (lf 16712130791)) (node (lf 118209782145159) (lf 16845856923) (lf 53332555767837) (lf 3219847)) (node (lf 88521223381137) (lf 35738154827808) (lf 123710025179297) (lf 3277107))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 5436465223) (lf 16980484269)) (node (node (lf 113261375774854) (lf 123159664394326) (lf 113261375774854) (lf 113261375774854)) (lf 12953460881) (lf 122610110881943) (lf 8523849851)) (node (lf 118757994471574) (lf 139101174472891) (lf 139103053766813) (lf 3195157)) (node (lf 1315075283132653572) (lf 55531042086981) (lf 59930162520133) (lf 3342661))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 13893165199) (lf 140203773452495)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 12617924772) (lf 136903762026649) (lf 68726792364093)) (node (lf 4093878299) (lf 35738356244535) (lf 1826911) (lf 3178785)) (node (lf 30239321546759) (lf 56630687948871) (lf 1892455) (lf 3342675))) (node (node (node (lf 1677795333) (lf 105564391079976) (lf 1677795333) (lf 1677795333)) (lf 11879702671) (lf 15101206673) (lf 811091)) (node (lf 30238247673875) (lf 1107989974220062870) (lf 14967087323) (lf 69827176546398)) (node (lf 1318945) (lf 140200686117047) (lf 140202699612375) (lf 3309863)) (node (lf 127005875298439) (lf 5436383241) (lf 9076870068535266164902) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 6241755149) (lf 136904835899561)) (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 990910679573217476) (lf 17114783959)) (node (lf 1253401) (lf 68723839311931) (lf 68725718556749) (lf 3293443)) (node (lf 123705863938193) (lf 106115624304816) (lf 123709622460577) (lf 3277117))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 7449731143) (lf 1135037413527748780)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3959840787) (lf 9076798002144061571222) (lf 8523833403)) (node (lf 1269787) (lf 12953559213) (lf 139103322218701) (lf 3326229)) (node (lf 11342749829) (lf 117111747289221) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 10134610055) (lf 1376296) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 6510223439) (lf 16040927409)) (node (node (lf 14161207443) (lf 139654889193596) (lf 14161207443) (lf 14161207443)) (lf 34638307680279) (lf 1117012018962530456) (lf 563017030879117372)) (node (lf 6241624093) (lf 69823350956079) (lf 69825498701911) (lf 3293473)) (node (lf 56628540137479) (lf 118211393151111) (lf 61029808136231) (lf 3293533))) (node (node (node (lf 2751602697) (lf 126455112319016) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 6107603027) (lf 2056439)) (node (lf 47832447000599) (lf 4094124083) (lf 14967070875) (lf 572024230268092478)) (node (lf 35736342732817) (lf 864796144299327662) (lf 1144037465621446862) (lf 3244331)) (node (lf 1384489) (lf 57179973910536) (lf 7047274597) (lf 3162479)))) (node (node (node (node (lf 1089541) (lf 126453501706256) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 14832738501) (lf 68726792429645)) (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 120960776315076) (lf 16577650871)) (node (lf 2214797321) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 123708011454617) (lf 106115489988768) (lf 1013431976446263456) (lf 3211583))) (node (node (node (lf 1543577607) (lf 1277980) (lf 1543577607) (lf 1543577607)) (lf 3020201997) (lf 7449731087) (lf 1648378493358686254)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466515) (lf 123709622509781) (lf 16980599003)) (node (lf 102814874558611) (lf 139101174472877) (lf 121510330736797) (lf 3277079)) (node (lf 15369347237) (lf 125358017388676) (lf 130307766132901) (lf 3260747))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 6510223377) (lf 130857723297968)) (node (lf 5704491027) (lf 34088551858198) (lf 6376104027) (lf 139105000063164)) (node (lf 103914654638221) (lf 96114251527134608856891438) (lf 12913153249393756520526) (lf 3227941)) (node (lf 100617059377319) (lf 126457663250566) (lf 495453140528185382) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 105565330604086) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 12470404365078758055954) (lf 2056419)) (node (lf 10256777027746147745798) (lf 3959840795) (lf 53332555817045) (lf 1148555360443678910)) (node (lf 53328528744465) (lf 35738356260913) (lf 53332689952801) (lf 3178801)) (node (lf 26940786647049) (lf 181425459019852) (lf 7047274537) (lf 3285391)))) (node (node (node (node (lf 106501) (lf 1245208) (lf 106501) (lf 106501)) (lf 483375) (lf 14832738445) (lf 16980484325)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 11879686289) (lf 51682885648454) (lf 16712122584)) (node (lf 119307280507017) (lf 11658900734477227884572) (lf 139103322218715) (lf 3260685)) (node (lf 1008911880453062800) (lf 5167947781) (lf 194620404039779) (lf 3326271))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 16040730831) (lf 16040911023)) (node (node (lf 1204243) (lf 136354743648356) (lf 1204243) (lf 1204243)) (lf 12685041829) (lf 123709622509721) (lf 16846119099)) (node (lf 119859250954395) (lf 16980091037) (lf 9298167940976811344028) (lf 3195163)) (node (lf 1368103) (lf 6912860231) (lf 1062977070778040484) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 2031736) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 14027448465) (lf 129757943038128)) (node (lf 5704491013) (lf 855784546461073558) (lf 8255168603) (lf 2089087)) (node (lf 990895282853224602) (lf 11732696719070832541742) (lf 140202833862875) (lf 3162407)) (node (lf 127005875314855) (lf 4765294601) (lf 9076870068535266394310) (lf 3228003))) (node (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 14698602707) (lf 1859763)) (node (lf 100615582834823) (lf 12685107379) (lf 51133398294557) (lf 9408965512754617893054)) (node (lf 10625756950164750401552) (lf 292768064666468384) (lf 53332622835744) (lf 3326257)) (node (lf 468400752277372936) (lf 14631420108) (lf 8121032745) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 1179664) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 6241755205) (lf 136904835915945)) (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215908654132681342992) (lf 6241820741) (lf 16712130775)) (node (lf 819738705199775878) (lf 9224227824150620029082) (lf 68725987057741) (lf 3227907)) (node (lf 106113677893785) (lf 106115691421857) (lf 123709890961617) (lf 3309875))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 12483674284) (lf 6376005711) (lf 15906480301)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 119311441649815) (lf 8389615707)) (node (lf 118757524684936) (lf 12685107357) (lf 123709890928845) (lf 3227925)) (node (lf 1315106069726666756) (lf 55531042021381) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 16040845519) (lf 140203773452463)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 1540260) (lf 136904298930329) (lf 68727664902236)) (node (lf 4093911069) (lf 69823350956091) (lf 53332690034775) (lf 3211553)) (node (lf 56628540153895) (lf 56630687883271) (lf 57731273252903) (lf 3178845))) (node (node (node (lf 2751537157) (lf 117659019165736) (lf 2751537157) (lf 2751537157)) (lf 16040468655) (lf 1008921229322190992) (lf 811059)) (node (lf 47830433718291) (lf 9076653868811560468630) (lf 16846135515) (lf 69827176546366)) (node (lf 18143888220177) (lf 140200686117039) (lf 140202699579599) (lf 3326247)) (node (lf 819750800968704134) (lf 57179973926980) (lf 9076870067985174806694) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 14027432133) (lf 16712016041)) (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 120960776315090) (lf 17114783927)) (node (lf 2214797335) (lf 68723570860061) (lf 51132995575837) (lf 3318163)) (node (lf 123708011454621) (lf 106115624304800) (lf 1013431976714764496) (lf 3309885))) (node (node (node (lf 13221798021) (lf 136349643374616) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 5302181903) (lf 1957999)) (node (node (lf 114910844559501) (lf 139652339056726) (lf 114910844559501) (lf 114910844559501)) (lf 1378133375436873746) (lf 9076770979996205891734) (lf 8255135803)) (node (lf 50031738724379) (lf 12953559197) (lf 123709890863261) (lf 3162391)) (node (lf 15369314469) (lf 125907840311429) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 11208351879) (lf 1490998) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 53331750412305) (lf 15906709713)) (node (lf 945853788618670227) (lf 30239992635415) (lf 1117015867454570648) (lf 68726725247036)) (node (lf 3394471143134332141580) (lf 69823216705591) (lf 69825498701903) (lf 3326241)) (node (lf 10846928735012546469894) (lf 127008023044231) (lf 495453140528414790) (lf 3211615))) (node (node (node (lf 2751668233) (lf 136350717116456) (lf 2751668233) (lf 2751668233)) (lf 12819226767) (lf 5704933395) (lf 2023651)) (node (lf 47832446984211) (lf 8254890043) (lf 16846119067) (lf 140204578693311)) (node (lf 53328528777233) (lf 1144019871287689390) (lf 1843297) (lf 3260715)) (node (lf 26940786663461) (lf 647245) (lf 57731273498665) (lf 3211631)))) (node (node (node (node (lf 73733) (lf 136349106503696) (lf 73733) (lf 73733)) (lf 1044931881915941000) (lf 15906480325) (lf 68726792429613)) (node (node (lf 918828892453732493) (lf 117661971955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686313) (lf 1761367) (lf 2039929)) (node (lf 17593863946248) (lf 68723570745373) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 123708011454609) (lf 1613893) (lf 1013430876934635680) (lf 3244351))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 4058707078566841466894) (lf 1648386740299874350)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 136903762043093) (lf 16980598971)) (node (lf 120407060603027) (lf 139101174472861) (lf 139103053717661) (lf 3293463)) (node (lf 125905692565637) (lf 125358554259588) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (lf 1946361861) (lf 30239925518358) (lf 6241869907) (lf 139104999932092)) (node (lf 121508719763613) (lf 11732696719620923932726) (lf 12913288357932669026382) (lf 3260709)) (node (lf 96218610196615) (lf 126458200121478) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 92919001325703) (lf 116560447045686) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 14430150867) (lf 2056403)) (node (lf 10256777044238822162438) (lf 8254873627) (lf 68725987057755) (lf 1148555360443547838)) (node (lf 53330676293657) (lf 35738356260897) (lf 53332555735073) (lf 3211569)) (node (lf 468400752277372964) (lf 1695949) (lf 8121032805) (lf 3309935)))) (node (node (node (node (lf 303109) (lf 92369177608216) (lf 303109) (lf 303109)) (lf 163831125229612) (lf 15906480269) (lf 15906676941)) (node (node (lf 113811198713999) (lf 136353669906516) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 51682885648406) (lf 136905708339416)) (node (lf 119307817394313) (lf 11658900736126696652828) (lf 123709890977949) (lf 3211535)) (node (lf 1351717) (lf 6778691653) (lf 15504023779) (lf 3350935))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14027448463) (lf 17114718415)) (node (node (lf 188435) (lf 138553766936676) (lf 188435) (lf 188435)) (lf 12617924772) (lf 136903762043033) (lf 2072701)) (node (lf 119859250946194) (lf 139100905906333) (lf 9298167940976811278492) (lf 3244315)) (node (lf 30239724216359) (lf 6912925767) (lf 1044961022799544484) (lf 3342673))) (node (node (node (lf 1677795335) (lf 2064508) (lf 1677795335) (lf 1677795335)) (lf 7449600047) (lf 15101206733) (lf 1007715)) (node (lf 1243008891927805956) (lf 1107989974220161190) (lf 6376087579) (lf 69827243663455)) (node (lf 8117414157133615939724) (lf 106115691405495) (lf 123710025162959) (lf 3211559)) (node (lf 127004935774343) (lf 7047094343) (lf 9076870068535266394278) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 14430134419) (lf 1728691)) (node (lf 118207768879239) (lf 12685107355) (lf 68725718605853) (lf 3162371)) (node (lf 10625756967207516209176) (lf 35738289143856) (lf 53332488618016) (lf 3162419)) (node (lf 468400752277356552) (lf 1679437) (lf 15638257893) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 100065222246416) (lf 155655) (lf 155655)) (lf 128104447385737) (lf 7315497029) (lf 16712016101)) (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 50583239802948) (lf 16712130743)) (node (lf 963853893275631750) (lf 1548349) (lf 53332555702301) (lf 3252619)) (node (lf 123705863938201) (lf 106115557105825) (lf 123709890961569) (lf 3178813))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 7449747535) (lf 139104127590573)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 3959873587) (lf 9076798002144061571270) (lf 8389615675)) (node (lf 972865490711134344) (lf 16980091067) (lf 139103322218709) (lf 3277077)) (node (lf 11611218085) (lf 11953940565911115702276) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 8781650092566125265038) (lf 16040960177)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 1117015867454570708) (lf 68727664902204)) (node (lf 6241394717) (lf 35738356211759) (lf 69825498701915) (lf 3244321)) (node (lf 56627600613383) (lf 12027736550504854511622) (lf 61029808365607) (lf 3195229))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 1728595) (lf 679987)) (node (lf 30238247673863) (lf 1531963) (lf 14832853147) (lf 69827176415294)) (node (lf 35736342732825) (lf 140200551866551) (lf 1008928926708973774) (lf 3162411)) (node (lf 1035923583082487942) (lf 57179302821896) (lf 1908841) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 14832771277) (lf 1117020816129425576)) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 12953460911) (lf 118761551708356) (lf 16577781975)) (node (lf 1677910025) (lf 35738221912093) (lf 68725718556701) (lf 3326211)) (node (lf 106113677861009) (lf 869299194305052832) (lf 1013431976714764448) (lf 3326269))) (node (node (node (lf 882795696314450053) (lf 138548666662936) (lf 882795696314450053) (lf 882795696314450053)) (lf 7315267629) (lf 7449862223) (lf 69826438291535)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499315) (lf 9076798002144061472918) (lf 13946306041455445753914)) (node (lf 1270064574820999186) (lf 16980123837) (lf 139103322218653) (lf 3211543)) (node (lf 125905424130181) (lf 125908377182341) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 13355835527) (lf 1572928) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 6510223437) (lf 15906513073)) (node (lf 1946361875) (lf 34638307581975) (lf 1117015867454554264) (lf 139104127525053)) (node (lf 103914654638235) (lf 69823216672815) (lf 69825364451415) (lf 3178789)) (node (lf 10847144907794660253702) (lf 126458200178887) (lf 495453140528414758) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 6107619411) (lf 2023635)) (node (lf 47832446984199) (lf 4228341811) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 53330676293661) (lf 1144019321196298414) (lf 53332690051153) (lf 3309867)) (node (lf 22542605918217) (lf 745549) (lf 8121032807) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 13758931085) (lf 1639370194458083372)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 52232641470487) (lf 136905708339416)) (node (lf 88520954929289) (lf 11658630518499585654812) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 864779649611399312) (lf 5704884293) (lf 1859683) (lf 3277119))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 14027448519) (lf 17114718439)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 119311441764505) (lf 17114816731)) (node (lf 102265051635858) (lf 12684992669) (lf 139103053652125) (lf 3326231)) (node (lf 15369281669) (lf 1630279) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 1867876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 15101206735) (lf 130857723101360)) (node (lf 5704491033) (lf 34088551759894) (lf 6241869851) (lf 1139548160517701820)) (node (lf 846764701413228684) (lf 11732696719620923932718) (lf 12913288357382577635406) (lf 3309861)) (node (lf 127005338443943) (lf 5436399685) (lf 131407277777063) (lf 3162467))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 14698586323) (lf 2056371)) (node (lf 100615582834835) (lf 4501284810151336230938) (lf 53332555816989) (lf 1148555359906676926)) (node (lf 53330676293649) (lf 35738356162593) (lf 53332622934096) (lf 3244337)) (node (lf 3837138962656239321096) (lf 1794253) (lf 66527500738601) (lf 3342703)))) (node (node (node (node (lf 565253) (lf 100065759117336) (lf 565253) (lf 565253)) (lf 1433773) (lf 8707854109071898083468) (lf 15906676909)) (node (node (lf 113811198697607) (lf 138552693194836) (lf 113811198697607) (lf 113811198697607)) (lf 12953460905) (lf 47834259308566) (lf 16712007896)) (node (lf 87971199107208) (lf 12953559227) (lf 139103053766869) (lf 3244303)) (node (lf 55528357437477) (lf 5704818693) (lf 15436906723) (lf 3178821))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 14966972615) (lf 17114718383)) (node (node (lf 417811) (lf 139653278580836) (lf 417811) (lf 417811)) (lf 1540274) (lf 136904298930389) (lf 68727732019293)) (node (lf 1286173) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3277083)) (node (lf 25841275035655) (lf 5839052807) (lf 1062975421309026468) (lf 3162451))) (node (node (node (lf 2751537159) (lf 2080894) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 123709085556881) (lf 1007699)) (node (lf 1243039678521819140) (lf 1107989974220161174) (lf 8255135771) (lf 69827243532351)) (node (lf 990895282651873420) (lf 140200686117051) (lf 140202833862871) (lf 3227943)) (node (lf 127005875364007) (lf 5436399625) (lf 8781695141208057757862) (lf 3342691))) (node (node (node (lf 684626317392527492) (lf 136351656640566) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737416605713) (lf 14698569875) (lf 1126035161941164210)) (node (lf 118209782161559) (lf 16845873339) (lf 53332555767885) (lf 3187075)) (node (lf 10625756967207516209168) (lf 35738289143840) (lf 123710025212121) (lf 3195187)) (node (lf 97318121824421) (lf 5436448837) (lf 128108608659625) (lf 3309947))))) (node (node (node (node (node (lf 141838207991812) (lf 105562780467216) (lf 141838207991812) (lf 141838207991812)) (lf 128104984289417) (lf 7315628109) (lf 15638241449)) (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 121510599237829) (lf 17114783975)) (node (lf 963870385950048390) (lf 35738222026781) (lf 68725987057693) (lf 3260675)) (node (lf 106113677893777) (lf 869299194305052832) (lf 123709890896033) (lf 3244349))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 6375989319) (lf 130307497500845)) (node (node (lf 2951623176328392572936) (lf 136353804124246) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3691405331) (lf 8191327264458147414166) (lf 8523833435)) (node (lf 118757994471560) (lf 139100906021021) (lf 123709890928797) (lf 3293461)) (node (lf 125905692598437) (lf 125908377247941) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 1712209) (lf 16040927441)) (node (node (lf 12013723795) (lf 139654620758136) (lf 12013723795) (lf 12013723795)) (lf 34638307680295) (lf 1008925627905638552) (lf 68727664771132)) (node (lf 6241361933) (lf 69823350956087) (lf 53332690001999) (lf 3277089)) (node (lf 56628540203047) (lf 127008023109831) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 1677860873) (lf 125355600674856) (lf 1677860873) (lf 1677860873)) (lf 11745419407) (lf 5839167571) (lf 67076786634802)) (node (lf 47830433718279) (lf 4228358203) (lf 14967070931) (lf 69826371108926)) (node (lf 53328528777241) (lf 140200551833775) (lf 1144037465621479638) (lf 3195179)) (node (lf 1035927981531652230) (lf 57179973926920) (lf 66527500755045) (lf 3342701)))) (node (node (node (node (lf 9798992004) (lf 125353990062096) (lf 9798992004) (lf 9798992004)) (lf 1044928033423917192) (lf 15906513101) (lf 1941613)) (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (lf 11879702673) (lf 120960574963908) (lf 16577781943)) (node (lf 18143619768329) (lf 68723839311917) (lf 68725718491165) (lf 3350935)) (node (lf 123705863905425) (lf 106115624206496) (lf 1013431976714698912) (lf 3162431))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 6375989263) (lf 69826438291503)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532083) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 1270064576834265106) (lf 106115557073053) (lf 139103053717709) (lf 3227927)) (node (lf 11611185285) (lf 116561924366468) (lf 486445941139210276) (lf 3244363))) (node (node (node (lf 11208417415) (lf 1736788) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 53331750395921) (lf 130857723298000)) (node (lf 5704458259) (lf 34088551858214) (lf 1794139) (lf 139105000063196)) (node (lf 121508719730843) (lf 11732417495893935570990) (lf 69825364418639) (lf 3195173)) (node (lf 10847144912193109417990) (lf 117661570228358) (lf 468430992672604198) (lf 3293535))) (node (node (node (lf 84122371432583) (lf 139649252048936) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 5839151123) (lf 2023603)) (node (lf 10256632912558071889926) (lf 8254906427) (lf 1810525) (lf 1148555360443678942)) (node (lf 35736342700049) (lf 1581121) (lf 53332690051105) (lf 3326251)) (node (lf 26940786663433) (lf 745551) (lf 66527500754985) (lf 3260783)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 15906611405) (lf 1639378441399271468)) (node (node (lf 1216014783430647814) (lf 125358553464916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12953460909) (lf 52232641372183) (lf 16712122600)) (node (lf 119307817394327) (lf 11658900736126696767516) (lf 123709890978005) (lf 3244301)) (node (lf 1008894837687255184) (lf 6778626117) (lf 6913040483) (lf 3309887))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 3984766962290204639244) (lf 14966989007) (lf 16040911055)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 136904298930391) (lf 17114816699)) (node (lf 119857237680274) (lf 16980091053) (lf 8265136760400524181660) (lf 3162395)) (node (lf 1026915284316102788) (lf 5839118407) (lf 1062977070778040516) (lf 3211601))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 123709085573265) (lf 130857454665904)) (node (lf 5704458245) (lf 105015642742935) (lf 6376087635) (lf 139104060407996)) (node (lf 990879889489084556) (lf 11732696719620923899950) (lf 123710025195735) (lf 3326245)) (node (lf 100616656707719) (lf 7047012421) (lf 128108608413863) (lf 3195235))) (node (node (node (lf 92918464454789) (lf 123157516910646) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 14295916691) (lf 1859795)) (node (lf 118207768879251) (lf 12819341499) (lf 68725718605909) (lf 1148553160883421374)) (node (lf 10625612834976674545680) (lf 35738221944865) (lf 53332622934048) (lf 3260721)) (node (lf 468396903785332744) (lf 1794255) (lf 7047258153) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1695823) (lf 16980484301)) (node (node (lf 95667176464518) (lf 139652204838996) (lf 95667176464518) (lf 95667176464518)) (lf 11879653521) (lf 51682885550102) (lf 2056315)) (node (lf 972865490711134344) (lf 106115557187741) (lf 121510733455517) (lf 3178773)) (node (lf 55528088969221) (lf 6778560517) (lf 1876069) (lf 3293509))) (node (node (node (lf 2582715319200744800263) (lf 125354795368476) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15906250925) (lf 16040714439) (lf 16040714415)) (node (node (lf 679955) (lf 136354877866086) (lf 679955) (lf 679955)) (lf 1458340) (lf 123709622493337) (lf 68727731888189)) (node (lf 33537319477275) (lf 1564735) (lf 9298167940976408625308) (lf 3326235)) (node (lf 56628003282983) (lf 6912794631) (lf 1062977070777794724) (lf 3277139))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 14027432081) (lf 1007667)) (node (lf 1237015) (lf 1107986125593821334) (lf 4501428942933745877018) (lf 69826438225983)) (node (lf 990895282853224588) (lf 106115691372719) (lf 140202833862863) (lf 3260711)) (node (lf 127005338427527) (lf 7047094341) (lf 9076843046387410583718) (lf 3178861))) (node (node (node (lf 756683911430455428) (lf 138550679928886) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416572945) (lf 1744981) (lf 17114800375)) (node (lf 118209782145171) (lf 12819325083) (lf 68725987057749) (lf 3195139)) (node (lf 10625756967207516176400) (lf 35738289045536) (lf 123710025212065) (lf 3227955)) (node (lf 92919941079177) (lf 6241787981) (lf 16712016103) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1262465c3bb0931 0xb82466c3c10a8e 0xb0a16cc2d90cde 0xb72170c1af066a) (w 0x6a416148cf855a 0x234e35086e491a3 0x55246ac4670935 0x121246bc2410486)) (q (w 0x88a46cc6c30cba 0x1b921aec35d06c6 0xcac15e48db8cba 0x1a242b184a491bb) (w 0x173c33182d291bf 0x238e1dd849e91c3 0x239633786790bb5 0xfe404a80990161))) (q (q (w 0x19b433986ee91cf 0x23ae23a848a91d3 0x55c0af82fb0275 0x23be32f82d091db) (w 0x122a478c6650935 0x1b3a479c6cf0ce6 0x1a2425448f58d5e 0x129c33684ac91ef)) (q (w 0x12b63f8875e894f 0x172a3afc6690d9d 0x1abc36948f98b2e 0x23f630c88f491f7) (w 0x23fe44788911112 0x21bc43688fd10cd 0x240e3fd87ac9203 0x23ea482c19110a5)))) (q (q (q (w 0xcdc3694907865a 0x19842d649098d5e 0x1374179812e9217 0xbce32e86e0825f) (w 0x1abc36844dd8932 0x243e1a386e4921b 0x1ce2488c5e71159 0x60c41847398ff6)) (q (w 0x245639680ee9227 0x3c248bc1a50445 0xa4411149198e5a 0x247614e83909237) (w 0x1cca48fc6190dad 0x19d4368470b8e16 0x1db43e887b28e67 0x88a490c21b07e2))) (q (q (w 0x1a0c34c49238c7a 0x249e0eb82de924b 0xaf2494c6850d31 0x10c426e492b8562) (w 0xa741c4442b8856 0x24b60d282c289bb 0x1dba497c32d0da5 0x122a3b7c21b0e1e)) (q (w 0x1a2c16e493188e6 0x24d646d84989267 0xcb40d2835d0711 0x24e619c86d2926f) (w 0xdfa49dc6b30445 0x1fdc397493d867e 0x24fe299848a8e5f 0x250628f853107f1))))) (q (q (q (q (w 0x88a39ac70f0e69 0x187c36b42398472 0x24e24a2c5351287 0x252629989478d5e) (w 0xb624a5c3390579 0xd94111494d83a2 0x254633f8696929f 0x84a4a9c4ff1059)) (q (w 0x60c4434955853a 0x6144294957830a 0x256e35386e492b3 0x162a4aec6b109d9) (w 0x1a2c16f495f8a52 0x258e29083f892c3 0x1a623b6c76d0435 0x14b449c49658cfe))) (q (q (w 0x25a620883f892cf 0x11f623e813309d9 0x25ae07d80f7001d 0xb7a4b6c183024d) (w 0xab44a5496f8d22 0x25ce07a800e92e3 0x15242bc497581f2 0x25e64ba888092ef)) (q (w 0x25ee13981610701 0x1b1a4bec4ef0d8d 0xd1c1bf497f8d42 0x260e1a382ce9303) (w 0x2616132825d070d 0x1faa35cc6b90cf9 0x18c44c3c3f11206 0x243e32f890e9313)))) (q (q (q (w 0x1bba4c5c5491306 0x1a43ff498d8d5e 0x26463fb8702931f 0x264e19283370445) (w 0xfc400389910f5d 0x1bfc38089149323 0x196c2d54701800e 0x265615682be922b)) (q (w 0x19f24cbc5490931 0x2ba4ccc2b70d66 0xcec111499b811a 0x14d44b14327864e) (w 0x1c36387870c8a6b 0x1eaa387c2b10195 0x2141f887150ff2 0x121433085a892c7))) (q (q (w 0x267e31886e2933b 0x268624283930b6d 0x12624d1c2b30445 0x1ac433e49a588ce) (w 0x26a630f83f8934f 0xd6c1c549ab8d62 0x26be3408696935b 0xe6c44445d78bae)) (q (w 0x10d431183f89363 0x193a4d9c6570ca2 0x1a524dac657047e 0x26d431449b78966) (w 0x26cc11149b98c9e 0x26f635b82229377 0x26fe2a480e9093d 0xe024e0c4350cad)))))) (q (q (q (q (q (w 0x44a4e1c65704e6 0xe6c24249c581be 0x2726223857a938f 0x1b0a4e5c6a10d85) (w 0x1da410d49cd8c1e 0x1c38187050ed3 0x1c0e3818006939f 0x131c34e47058e0a)) (q (w 0x99412e8388898f 0x274e14b822293a3 0x194432b840f0c51 0x1ac2fb83e493ab) (w 0x183c1c988d893af 0xf924ecc5b90b76 0x1ac2fb89db8736 0x277e233899693bb))) (q (q (w 0x44a4f0c3050d8d 0x102c1d749e380ca 0x1ae623c86b893cb 0x21e24f3c76f0fe9) (w 0x101436149e98736 0x27b6223865293d7 0xaea4f7c02b0765 0x1ac0fc49f1855a)) (q (w 0x3a4fac5f713e7 0x75411149f78562 0x27ee19a832313f3 0x27c24fec33f0dc5) (w 0x104c1d749ff8362 0x280e34f86c29403 0xb3a502c4510af5 0x196c2d44a078cc6)))) (q (q (q (w 0x282e03583e49413 0x88a506c7af07e1 0xc8c1114a0f863a 0x284e41b8a11866a) (w 0x1b1a50ac4511029 0x28662428a178cba 0x16e250dc21f06d1 0x90415e4a1d8c32)) (q (w 0x288615182c0943f 0x20da511c6250b71 0x1b92512c17302ce 0x28a64c18a278cbe) (w 0x1bee37e86fb000d 0x14042bb46fd81ca 0x28b60b385769457 0x127a517c0e90939))) (q (q (w 0x15042bb4a3181be 0x28d607281129467 0x20d251bc6af0de1 0xd0c4f34a398a02) (w 0x1b84372825b0c62 0x28f623b800e9477 0x28fe24e866505a5 0x1272520c3ad0b75)) (q (w 0x1ac0894a438cca 0x1cde3fc8736948b 0x2ca51fc0e9147d 0x1ac4244a478532) (w 0x218c2a4886e9493 0x11dc15a867c90c7 0x38c07387029497 0xfc43d781130fee))))) (q (q (q (q (w 0x1ebe2a485768e07 0x2ba526c7df0c2d 0x4c41b54a4f80ea 0x294e260869494a3) (w 0x18c252ac97f10b9 0x109412d8a5793ce 0x296e23984a894b3 0x240e1f889030f95)) (q (w 0x99c05645558aaa 0x293e0438a4e94bb 0x283a52fc27f0701 0x90419e4a0f8652) (w 0x298e261869c94c3 0x299627781610b1d 0x1232533c55d10a5 0x14343634a6988e6))) (q (q (w 0x195c207865094d7 0x127433085ca881f 0xe2c1458a0e94db 0x35441a4a6f871e) (w 0x29ce302869694e3 0xe2c1c8829506b9 0x249253bc32b14eb 0xa341c74925896e)) (q (w 0x29ee25e869894f3 0x1a0453ec5ff0d2d 0xd6c1af822294ff 0x2c00481049503) (w 0x2a0e2ad84a4820b 0x3a542c2ad0579 0x15743794a8781fe 0x12aa544c69106c2)))) (q (q (q (w 0x88a545c4af0b02 0xe4218fc31f065e 0x62c1c84a8d852e 0x14402982de951f) (w 0x18b431789209523 0x2a5633085ce9527 0x176a54bc5ff0d39 0x1140924a998b36)) (q (w 0x49c01182be9537 0xe441af831e953b 0xc7c4d64a9f871e 0x2a7c14b828d0446) (w 0x2a7e1468a0e935b 0x1b42546c3291519 0x156c2c84aa18c1e 0x3e40f24aa388aa))) (q (q (w 0x2a9616d82dd04ba 0x18ac553c3b50bc5 0x2aae19f88d29553 0xd8437885d505b5) (w 0x6e406f82de8bab 0xaf417b8a60955b 0x9741c74a61857e 0x2ac633a82bc955f)) (q (w 0x12142778ab38da6 0x19d455085ae956b 0x2a8616182bd0336 0x274e1ad835f13a5) (w 0xb6a55bc38b0722 0x2a5424e4ab983ba 0x2af6286897e9577 0xb6a55fc3b50b9d))))))) (q (q (q (q (q (q (w 0x296a560c68b06c2 0x8c1614ac38962 0xb5c02781e2958b 0x18643684ac784ca) (w 0x2b2e1dd849c9593 0xabc11cc25f0471 0xe4415e82c3159b 0x2b461ae8a78959f)) (q (w 0x178a569c6790575 0x18d43774ad58c6a 0x2b6633c82be95af 0x1a56dc2630de1) (w 0x1a342ef470d8e1a 0xfa256ec59b0bf6 0x2abc16d4adf80d2 0x78416f4ae186be))) (q (q (w 0xe3c1af8a0e95c7 0xeec2e84ae58722 0x2ba617b836a95cf 0xcf24a7c367129d) (w 0x6d415f4aeb8442 0x2bbe13482da95db 0x1a2c35783670de2 0x233c13282de95e3)) (q (w 0x1acc1118af3855a 0x165c2e64af58cd2 0x2ae63478ab895ef 0x2ba257cc68f119d) (w 0xafa574c8cf15e6 0x157447b4a1f943e 0x2c004810691ef 0x2bf64a788ce95f7)))) (q (q (q (w 0x173a57fc02702bd 0x2c0e1dd8b018b2e 0xaf2582c69f0da9 0x2bf2574c2ad15d2) (w 0x91436b4afd8d16 0xd8434588ce960f 0xab457889929613 0x2c2e4de86f095e3)) (q (w 0x122a586c04f05b5 0xd7c53c4b0f8a4a 0x29e619883210446 0x2c4619883210445) (w 0x1762589c6750de1 0x942464b158b36 0x2c6635086e2962f 0x2c6e43f83111069))) (q (q (w 0x1bdc379863d1379 0x23041888840963b 0x2b9454f8ab6963f 0x2b9633885bc953f) (w 0xcb4567cacf0715 0x1bd433486f69643 0x1bde1cd88ba8deb 0x2c8e15682b1020d)) (q (w 0x2c960138243036d 0x26da593c685119d 0x1a1434b49b78d06 0x2cae25a8a689653) (w 0x293a596c66f0579 0x17a45814a4f8302 0x10ae2a7842a9607 0x1a2eac68b0ba9))))) (q (q (q (q (w 0x1bfc00347098e12 0x1e38380068dff 0x86a383c7650435 0x1dac10d47658ece) (w 0x1d9e3bf82aa8437 0xaaa3b5c7810555 0x1e0c155477d8efa 0xaae3bd82aa8eff)) (q (w 0xfc23bdc7ab07e1 0x1ec41f847818f5a 0x1eae3d983f08f07 0x11c21f8c7b507e1) (w 0x1f0423847ad8f7e 0x11c63de84708f63 0x16623d9c7d90b31 0x1f5c2cc47b58fba))) (q (q (w 0x1efe3ed85988f7b 0x1ab22ccc7d50b31 0x1fe43c746ad8ffa 0x1cae3fc872a8f1f) (w 0x1e8a3acc7f90eb1 0x1fe43f447a38ff2 0x1c1e3fc87068f83 0x1dea155c7f90555)) (q (w 0x1fe4238477b8ff2 0x16663fc859888e3 0x1d3a390c7fb0e41 0x1fec3e2474f8ff6) (w 0x1f563fd87e08f8b 0x1d9237fc7fb0dfd 0x1fec3be47658ff6 0x1e063fd87808efb)))) (q (q (q (w 0x1c8a3dec7fb0f79 0x1fdc3a847238fee 0x1d763fb875c8ea3 0x1eca3b3c7f70ecd) (w 0x1fc43a947b38fee 0x1f5e3f887ee8ea7 0x1dda38cc7f10e31 0x1fc400347778fe2)) (q (w 0x86e3f8821a800f 0x1c9a3c1c7f10f05 0x1f443a447278fa2 0x1e7e3e8879e8e93) (w 0x1ee23d3c7d10f4d 0x1f443e447b98fa2 0x1f3e3e887ce8f93 0x1eaa384c7d10e11))) (q (q (w 0x1e6c3cc47ab8fa2 0x1d5e3cd87568f33 0x1d8a39fc79b0e7d 0x1e6c39447638f36) (w 0x1e363cd878c8e53 0x1de23a5c79b0e95 0x2447347798f36 0x1f4631d83f88f37)) (q (w 0x183c2de47d991d2 0x157c1fc47db8d96 0x11d430f87d90fbb 0x1f66292848b11e6) (w 0xafc50f8023036d 0x1fa634785de8fc3 0x187419e47ef83b2 0xb0c15f85b9055e)))))) (q (q (q (q (q (w 0x1fc630381ab15b2 0x1fde30d845b0c9d 0xaf23eec5590fb9 0x19d435b8a1f067a) (w 0x1fee15882be8ff3 0x253c49947fd8356 0x8b4202892091cf 0xda2499c5ab0b5a)) (q (w 0x1abc4c686f304da 0x2cc61de8704965f 0x2cce24d849f08de 0x3a59ac39b1179) (w 0x6a415f4b3781f2 0x22f259dc2ad1673 0x17cc42a4b3d8be6 0x2d062f98878967f))) (q (q (w 0x157c5a1c4550b15 0x2d1e1b1838e968b 0x2b25a4c393091d 0x57a5a5c25f04d6) (w 0x1b0a5a6c2c3164a 0x26425a7c5ab0cb6 0x16b25a8c46b08d2 0x121433082c30336)) (q (w 0x2d562a084ae96a7 0x1b5c369823f1275 0x1a0c2598698847f 0x6fc0e289ce9277) (w 0x2d6635786f296af 0x88a5adc2af0579 0x1c12145c2950516 0xcfc1c3429581c2)))) (q (q (q (w 0x256e2a2895a96bb 0x12aa060c0c10259 0x70c57b4b5f8ce6 0x44c16681f896c3) (w 0x2d96070899096c7 0x1b94277869f0da5 0xa944e74b678aea 0x7dc167819f16d3)) (q (w 0x2db6003873096d7 0x2dc601c8b6f81e6 0x1c325b9c10b05a1 0x35c0678b7581ca) (w 0x1643864b778226 0x33c5bb8b7980be 0xa9407082d096f7 0x7040dd876f0e1a))) (q (q (w 0x7ec0fc819f033a 0x2dfe15382d096fb 0x2de45be4b8181c2 0x13c42424b799702) (w 0x2e0e0b0838a96fb 0x13c45c2c5450aed 0x2e260e781f2970f 0xd5a5c5c68916b1)) (q (w 0x199a1a9c3530432 0xd8442e43578b4a 0x15841fc4b8d9096 0x2e4633282d0971f) (w 0x1e225c9c6b30da5 0x1c925cac3190436 0x13d45c24b97800e 0x3340698b70970b))))) (q (q (q (q (w 0xec25b8c11303f2 0x104c1608b998056 0x1b4c36b848f0cea 0x2e625cdc4730a66) (w 0x70c2e74b9d8826 0x2e8628e83f8973f 0xb3a5d1c0cd0e11 0xe6c1f44ba58cbe)) (q (w 0x2da25d4c06b174f 0xb5416880d70382 0x59c4184b699702 0x20c44b8884a9757) (w 0x2ebe0c38802975b 0xb4c14ac0e50529 0x2ec415380dc9763 0x2ec639181f7033e))) (q (q (w 0x2dd25d9c101001d 0x2dd6066811301a6 0xc525dac4ff0af5 0x2ee63838bb78f0a) (w 0x33c3824bbb85d6 0xb4c3b481c101ae 0x2ee25dec65f0d4a 0x2da45de86c705ce)) (q (w 0x7ac5d88768977b 0x196c35285ab03e2 0x2f0610d8794977f 0x2f161738bc386aa) (w 0x2eee3658bbb0d85 0x123c20a80290761 0xb9c3714bc782be 0x2f263d585550eda)))) (q (q (q (w 0xc2c5e5c6a50d8d 0x68c3848754979b 0x2f4634486f8979f 0x1d92543c101150d) (w 0xa0c5b487730696 0x9543714b69845a 0xcfc5c14bd384a6 0x94c12a86e69707)) (q (w 0x2f5e486885c97ab 0x24325ecc65f16e5 0x18ac32a4bdb8c42 0x2dec1f84bdd8dc6) (w 0x18841ae8b8a97bf 0x1e043db4be1921a 0x44c01c81f697c7 0x18841ae4be580b2))) (q (q (w 0x2fa606a883097cf 0xa0c30b87d50ee5 0x2fb6116840117d7 0xb525f7c39b1339) (w 0x94c1288bf18216 0x2ea45d68bef17da 0x216c0b8817302ce 0x29363bd8a4c975b)) (q (w 0x271a5f9c22d0802 0x108c5f98bf588d2 0x2eb45f7857b0aee 0xcb45cd884e975b) (w 0x20c25fbcbab17df 0xce45e34bef97de 0x220c51284730a66 0x2fde0b9816117ee)))))))) (q (q (q (q (q (q (q (w 0x2f4a5fcc22d1499 0x2e961298251174a 0x7dc2cb803d0789 0xa0c10b82271266) (w 0x1e043b987a5174a 0x1b825fdc4270a8a 0x196c2cb8bfd8c62 0xa0c10b82271266)) (q (w 0x2ffe3c087730fd6 0xa0c600c7070ee1 0x301600e85ae9807 0x2fde5d68bf710b5) (w 0xb3a603c34b059d 0x16a42d7866303d6 0x302e11686169813 0x1e82603c2a5180d))) (q (q (w 0x7bc1694c0d8e1a 0xe7c4eb4c0f8226 0x3941f88bfb0e1a 0x108c03581130176) (w 0x212c2268bfb8a8a 0x11441968a8506de 0x2f865f088809823 0x304e1968541150a)) (q (w 0x1f9c0fb819f0e19 0x8b45f6861704a2 0x66c5104c1586de 0x30662d58667182f) (w 0xa0c11582290295 0x3742d281f704a2 0x1bfc00387730e4a 0x1c343d44c1b873e)))) (q (q (q (w 0x16bc4eb819f078a 0x136460c85971836 0x30542aa84d709b6 0x1ac08980bb01ca) (w 0x1134196836f0846 0x15ec60884511826 0x1cd41f84c118aee 0x1dba609cbe501e6)) (q (w 0x9d41be83f10686 0x1dc41278282982b 0x264a60cc77b0446 0x305460c4c1b83ba) (w 0xb0c1828337064a 0x2ec609819b044e 0x108c035844d0226 0xe7c4c84c158a8a))) (q (q (w 0x3945fd83471812 0x11340898bf30176 0x15142118c1500d6 0x19f431a859c97f7) (w 0x1abc344898d055a 0x169c4eb4c0988e6 0x1cac0798be50076 0x2ec11686170fbe)) (q (w 0x224260ac06b0226 0x302644188711812 0x16bc079839f16d9 0x1ac08980bb17ca) (w 0xbb43b3876896db 0x306e60d88c29833 0x275a60ec2691325 0x30645b7803b06ae))))) (q (q (q (q (w 0x67c161830506fa 0x135c26c8b6d0336 0x302413a82790aaa 0x113408980bb182a) (w 0x2fec211854100d6 0x284c486435788a2 0x2fb44488b75049e 0xe7c37d4a138c1e)) (q (w 0x18cc5b083c513ae 0x1e8c3e08a1304ea 0x8b430b87df0fce 0x44c07280bb0846) (w 0x2d844454a1380d6 0x1a244c6862b0c6a 0xc1c06e4b759122 0x1c38487250eda))) (q (q (w 0x16bc166839f06fa 0x1db2604c0bb03ee 0x67c5b587090682 0x9d413c8c0903d6) (w 0x2ec0728a1316ea 0xd5c035844d0226 0x2eb4608845117f6 0x2fdc2bd85770a82)) (q (w 0xe241948b1c86af 0x198c2e74a1386c2 0xd5e1ab885a96d7 0x1844141877907e1) (w 0x152c3618bd30452 0x2dd6350897f0a8a 0x2eb65c6832b070d 0x5cc0b08bab109a)))) (q (q (q (w 0x94c12882d497ef 0x8b40858bbd17f7 0x2f641298bba977b 0x2ef436586c30452) (w 0x59c1398b7517ee 0x2dca5dec17102e6 0x8b45e28c0305d2 0x302612982ce97b3)) (q (w 0x8a432f8bbf03d6 0x2d3e36586c3169e 0x300c3528bd90d8d 0x1e1a5ecc22d177f) (w 0x1b1c0cf83150e0a 0x43c072865f03ee 0x9445c082d5059e 0x2f64608c21904a6))) (q (q (w 0x2dd45fb8b4f045a 0x59c0b98171177a 0xc244904b4f84e6 0x25fc1148bd316ea) (w 0x18442a2857b0846 0x18c25dec6a10d86 0xec5e485a30b9e 0x33c0798be50072)) (q (w 0x2f4c5de80650226 0x1e0c398897f0452 0x18442a287ab0fe6 0x15ec21186a10d86) (w 0x15ec21183f116f6 0x1a8436186110a8a 0x248418580dc97b3 0x1c7c39880f30002)))))) (q (q (q (q (q (w 0x44c05d877b0f06 0x15ec2118bbd00ca 0x25fc1148bd30a8a 0x2f6435086c30c22) (w 0x9cc1b88bdc977b 0x165c3334c158d42 0x2f241528c1f8c62 0x1eb43d587f31242)) (q (w 0x19408980bb0f06 0x2f645de8c1516ea 0x2f4c114860f0c22 0x1a844bf85450d86) (w 0x2dd62bd8423088e 0x184c5dec2290d95 0x108c5fa85549793 0xe844ce4bd98af6))) (q (q (w 0x2f665ec8bf58c22 0xf125e5c3091795 0xe7c07989d716c2 0x2ec60ac0dd0002) (w 0x1f04319806b0226 0x2f34390872b0f46 0xa0c60187730ee2 0x30862bd84231792)) (q (w 0x169c5b7803b13ad 0x44c0fb80bb033e 0x30961e289d69847 0x2d843868c278f52) (w 0x3840cf85a701ca 0x1ac08981f71846 0x108c2aa86a30d86 0x28243614c238af6)))) (q (q (q (w 0x308a614c61107fa 0x30a4610825504a2 0x3052610cb4f0af6 0x2ec35186c70622) (w 0x18cc03581131242 0x1c9c38587a70fea 0x30a4211876d0ede 0x308413a8bcb0af6)) (q (w 0x199a60acb4f1792 0x2e5c06e4c218b46 0x2f642288c14972f 0xd5c5a7857b16ea) (w 0x2f541738c02969f 0xb0a5bac97f11a6 0x2f246084bd98336 0x30445df8bba9823))) (q (q (w 0x5c40b981671792 0x5cc0b88b7517ee 0xd5c5e48b4f0aee 0xec2e7435784e6) (w 0x9541288af6969f 0x1bd431a88c096eb 0x2f262cb85aa977f 0x172a608ca0f0585)) (q (w 0x308e2138c15885a 0x67c08980bb0e19 0xcac4224c2b83e2 0xcb45424c2d865a) (w 0x2d3e01c8b4e985f 0x216a618c7050ee9 0x2fb42d54bef97de 0x303c5fd81f10cc6))))) (q (q (q (q (w 0xcfc1674c338226 0x30de1778354986b 0x16a261cc6350cad 0x1ac0fb4c3b8b2e) (w 0x301261fc1cf187b 0x264c1604c05833e 0x31061568c11111e 0x27c2621c4491419)) (q (w 0x158c1fc4c45865a 0x24345f084e1082e 0x21c4440832d11f6 0x141406e4be190fe) (w 0x1dcc390878109fa 0x44c12780bb0506 0x89c0f8819f1882 0x101c2d74c418336))) (q (q (w 0x33428a4c478806 0x1e0c38287c7019e 0xd3c3714c49941a 0x2f4c1418631042e) (w 0x196c3ca87790fe6 0x16ac3c183f10f56 0x31046238bf91792 0x31062a584d10ade)) (q (w 0x29c204814712c5 0x2ec0cf8b6f006e 0x258c6238c1292c7 0x19413d81130176) (w 0x15b4268854b1882 0x2fc23849638ade 0x1bea238c48109a6 0x10a428a803f019e)))) (q (q (q (w 0x18c41f583ef0862 0x1f0423886670b2e 0xfc06f88ce807f 0x1b94370833f05da) (w 0x1dcc3b886a90f8a 0x7ac0cf82831806 0x2f54348822703e2 0x10c61168bea807f)) (q (w 0x1206156869105b5 0xcfc24081b91879 0x10c42d5865b0dca 0x59c0b8803f188e) (w 0x109460f403f97aa 0x11c437286e11832 0x1dc435480bb0f82 0x7c41418c030226))) (q (q (w 0x30fa269cbd5044e 0x109431887f50ec6 0x2f242d5865b0dc2 0x2f545f684d317ca) (w 0x38437f44d38af2 0x44c3b987c581ca 0x89c0f8819f0506 0x745b28c0e97ab)) (q (w 0x2fe42d585af0cc6 0x2125b2cbe5188e 0x25c0538409028e 0x1bfc37d871b0e2a) (w 0x2f5408980e501c2 0x2d9411381f1033e 0x15bc2b684d10a96 0x120c5b485a8828f))))))) (q (q (q (q (q (q (w 0x7c41698bb10cc6 0x89c141877503d6 0x67c14187730f8a 0xf141f34715844e) (w 0x1e9e31887f30f4e 0x7043d3842907cd 0x7da3d3c2d303de 0x1b843d3810f059a)) (q (w 0x16ac331865b0dca 0x1c5462384311792 0x2e940b381710ae6 0x1fb42128630821f) (w 0x196c00e87050dc2 0x16ac2d78be501c2 0x2fb45ea8c331792 0x2e0c5b34431974a))) (q (q (w 0xfc43f8871065a 0xd5c2b78573021e 0x43e4b1884a807f 0x43e0878ba5028d) (w 0x51e2bc843109a5 0x10c616086750da5 0x11440a344d3865a 0xfc1ab810f0af2)) (q (w 0x43e2038bf8807f 0x13f4282872501b9 0xdf41a189210436 0x44c05d82c3060a) (w 0x5cc0cd81f1033e 0x152c268827904ea 0xd0c3f5899e828f 0x2f2432d89210f02)))) (q (q (q (w 0x51c38acc470b56 0xd5c268854b021e 0x51e01f827904ea 0x1e9e605876f0fcd) (w 0x258e27884f501b9 0x258c5b2c4491241 0xdf41a1821b0e4a 0x44c05d82c3060a)) (q (w 0x9d40cd81f1033e 0x5cc2bc83ff04f2 0x43c1a1895a92c7 0x196c51d410f8f4e) (w 0x43e08785ab1792 0xd0c32d87a70b55 0x43c21286e70dc2 0x51c2bc896307fe))) (q (q (w 0x9e413a817306ae 0x1aa4372403f807e 0x1f14169410f8686 0x300c14182a50ee6) (w 0x1f1661682c2828f 0x1bd24b1c4070b51 0x23ec42e4b678c6a 0x2134277885b065a)) (q (w 0x2d3a5b4c357007e 0x11cc2474b838b2e 0x306c60e8a369763 0xc141be833f05c6) (w 0x1a4442d82ad0862 0x37c5b78b831096 0x66c01f835709de 0x7c408980bb033e))))) (q (q (q (q (w 0x73a01fcb6902e6 0x1f9c3ad8c0b1792 0x7dc05d870d0dfe 0x2fae182837c97ab) (w 0x311c5f2806b17a9 0x2f560b98275148a 0x165c3ef8759039d 0x7dc2d785ad1816)) (q (w 0x311c5ea805f003a 0x5cc1ab803f17ca 0x1da201fcb6904ea 0xb0c182837d0682) (w 0x44c07080e50e0a 0x9d40cd81f1033e 0x120c5cb4bd584f2 0x1db41a0837d060e))) (q (q (w 0x1c243f38c0b0b5e 0x311c13c82750e1a 0x14541f78c2497db 0x1f7c3f287a30f92) (w 0x16bc0e180d31816 0x17c06b801d03ee 0x311c52280e117da 0xd5c01f8bd517ca)) (q (w 0x199a01fcb6902e6 0xb9c36285a308e2 0x234c3b88c0305da 0x2f4c0b8856f0506) (w 0x2ff228ac2270d42 0xa0c053856d0896 0x1f0438c8777010a 0xdc5c1871f0e4a)))) (q (q (q (w 0x44c05d8b9701ba 0x89c0f8819f0a2a 0x2f4c283850309fe 0x1ac1f340378d42) (w 0x1b845ff84290a2b 0x140c0b885730ade 0x168e3508bd309e6 0x73c3b0870b01e5)) (q (w 0x743d1c5ad0b2e 0x44c3e4c0bb172e 0x2f943508bd303ee 0x2f5630985ae96d3) (w 0x152c2bc84250dc1 0x184c11486c497db 0x70c166899e97fb 0x1940fb811316d2))) (q (q (w 0x1e043b887eb0506 0xdc2d18bed0ef6 0x141c279850309fe 0xde3508bfd17a6) (w 0x3742d1c77b0e3d 0x7c40cf81130176 0x2ffe1a1837c96d3 0x2da438a89210d82)) (q (w 0x13fc01b817317da 0x2f4c28384f30a06 0xfa201bc6a117fa 0x1e2418a86c50b4e) (w 0xb3c07280070cbe 0x8641298bfb1702 0x5c42b98bf7028e 0x89c283803704e6)))))) (q (q (q (q (q (w 0x1e0cf81eb03e2 0x1b120a3c6bd1841 0x11241f347159412 0x2e5c38f803b0ef6) (w 0x1e2608980bb01ba 0x141c2798503000e 0x1e0cf81f109fe 0x67c00381730f11)) (q (w 0x141c279850303e2 0x2ec5cb400789fe 0x2826015800e8f13 0x7da5b4c6c10b5d) (w 0xc02f801d0f46 0x2f9427f85070f12 0x1e8e0b98a4502e6 0xdf2607c0e1172d))) (q (q (w 0x7dc2d782cd0d82 0x2914607805f003a 0x5cc13a8be50f46 0xfc00384ff0a0e) (w 0x1d743ba47a386ae 0x165c11681cf0506 0x7dc2d685af04a2 0x1dd63c4805f003a)) (q (w 0x19413b87c903ed 0x2fdc5f28a450eea 0x1ce4096477584e6 0x300c14182f50ee6) (w 0xb3432d822d0d82 0x16b42d782510596 0x1e2402f801d03ee 0x11441f4477381c2)))) (q (q (q (w 0x1943c4801d0f93 0x13cc5f28a450ee6 0x2ff2032c4ff0a0e 0xfa23b9c613122a) (w 0x2f1433386c50b42 0x1dc416884710222 0x300c14186a5054a 0x15cc3b9810b17f6)) (q (w 0x1e8c3ba806502e2 0x13fc2838037000e 0x28d2003c357007e 0x1a7c5f6403780b2) (w 0x1e0038854807f 0x20fa032c01b03ed 0x8b45de411181aa 0x1e445f6835886af))) (q (q (w 0xdfc17389210eca 0x18d437c44718702 0x1dd612b89f28ee7 0xe04187837f08e2) (w 0xe0428184f30d7e 0xc640358b7088e3 0xe0417387070f0a 0x8d45b6478586fe)) (q (w 0x1e161c08785033a 0x17e0cf805f03f5 0x11c43c2877506fd 0x11c40358b6288e3) (w 0x1e22238c00706fe 0x1ac0fc81130072 0x1e16283877580be 0x7e23d1c691119d))))) (q (q (q (q (w 0x271415682e30372 0x66c0fd49158d22 0xce45b6c2c316c7 0x2a125b8c88f106e) (w 0x2dc60358b71185a 0x21cc43f8c2d1735 0x2dc65b88871106a 0x2ec4224839307d1)) (q (w 0x13bc08980391892 0x220c035805f03f2 0x283c5424b9b8f0a 0x1ac48a835f177b) (w 0x13d4282884b1736 0x11c4003878516e2 0x2dc62a088d2922b 0x23ec369803f113d))) (q (q (w 0xfe44e8a0d065a 0xfa41f284490789 0x7e40e18bb10726 0x1bfc3d2803f00d6) (w 0x1414066884d0e0a 0x17c3c2877509ea 0x13bc0038915006e 0x2d8c3e2403f88e2)) (q (w 0x11c4003884d00d6 0xfe01f850109fe 0x4ea238c4490af1 0x2c940db815d0016) (w 0x1e16146822282bb 0xfa41c98bb1109d 0xfc277857300d6 0x2d8e0b9884c922b)))) (q (q (q (w 0xe345cdc33f0dc9 0x1e145f2cc2d10ba 0x24e4310869f0d66 0x2fde0b08c2d0dae) (w 0xa84369869f17c9 0x216c47d8bf71002 0x5840b88167185a 0x15bc48a84ff16c6)) (q (w 0x1dd201fc4ef007e 0x20c0a54775800e 0x1c341f8871709b6 0x113422484510e0a) (w 0x15dc01c80bb033a 0x17c0fd81f90af6 0x2db4182806b0226 0xfc003877500d6))) (q (q (w 0x136e0cd85ae8107 0x1c5e1fe84011339 0x7e4242803916a1 0xfa438b84490226) (w 0x20c035839b01ae 0x1b1a041c03f000e 0x1d945bc86ab178a 0xf143d287a90f02)) (q (w 0x18441f283e90892 0x6ec0e08bbb0b4e 0x7e40b981670386 0x1dd603581fb033a) (w 0x2e3424082a11009 0x5843ba8bab175a 0x1ac0fc81b902e2 0x18c417389e68903))))))))) (q (q (q (q (q (q (q (q (w 0x1b84372825b0b92 0xf941f485710892 0x25fc35086c30b4e 0x7ec0ce81f90902) (w 0x1fb4318448180d6 0x112401e89908eeb 0xf94234846b0e2e 0x1ac0fc84851752)) (q (w 0x152c37247a58736 0x2eee35486e2922b 0x14ea5f2c5331061 0x26325fbc48d0822) (w 0xcdc5ed4bfd8c76 0x303e147822297b7 0x27f2609cb630105 0x12045f749fd8c56))) (q (q (w 0x59c609805f0f4a 0x2154003803f0106 0xff420088d8800f 0x1eac3f28614807f) (w 0x20a240c2350107 0x1fd431847a58802 0x304e2fa885497df 0x248260dc30f139d)) (q (w 0x304c0034c1d8802 0x2ffe1848bfe800f 0x304e13a82790ed9 0x176a60fc34906fd) (w 0x2142610c63903ba 0xa5c58e4007800e 0x284e34583611426 0x2162612c35f0711)))) (q (q (q (w 0x1e541ac4007800e 0x30ce182897e8f2b 0xdfa61ec4cd0951 0x19c437c4c3f868a) (w 0x312e4a786f29883 0x12ba626c6af17b6 0xc343b64c4f88e6 0x314e1a1834918a3)) (q (w 0x248262ac03b16dd 0x50426f4c57821e 0x316623484848283 0xb4262dc6b30da9) (w 0xd7458e490f921e 0xa341ae8b0a98bb 0xe7c1f24b0b852e 0x31862cb85ac98bf))) (q (q (w 0x7da631c32b1509 0xa941684c658386 0x31a608184ae98cf 0x37c635c3b5094d) (w 0x1764134822298db 0x188433886b30bbe 0xfe2637c6d70da6 0x7a45244c718c6e)) (q (w 0x123420883b09493 0x31d60058c738916 0x40a63bc6b30da1 0x12a4252805118ea) (w 0x1a0c23984b318f3 0x31f61a388d298f7 0x178263fc9c5119d 0x2fac5424c818c72))))) (q (q (q (q (w 0x1a0c19f8c7e97d7 0x18843684beb97d6 0x40a63fc2231326 0x320e25484a500a2) (w 0x1c5248beb1095 0x32161c983e497d7 0x7e25eac19d17a9 0x2fac4264c87837a)) (q (w 0x3226277857697d7 0x25a42464c8b8912 0xb1463d49698916 0x19c42ed4c7b8212) (w 0x32362ff86350dde 0x175c37786710bb1 0x175e2ff8c8d0c6a 0x323628383110d8d))) (q (q (w 0x323e2a585450f55 0x2de401b8c2b03ed 0x30ae13a8c3e96f3 0x30fe2a585451419) (w 0x15142a58b7907e1 0x324614a811296f3 0x9cc32b862b0dcd 0x31ec4274c9386fe)) (q (w 0x1db263dcbeb000e 0x33c06b870917aa 0x2bda64ac39b0bee 0x2e2c37a88c10c56) (w 0x325442e86830bae 0xd041a3833f0bee 0x11a45be4c97868a 0x325e01b8c9696fb)))) (q (q (q (w 0x30ac27f8bcb1929 0x326615282ce992b 0x31840cf8c910ed2 0x215a64dc39b0bee) (w 0x21742ebc6830bae 0x30ac1bf82791936 0x31840ce8c9a993b 0x7e264dc39b0bee)) (q (w 0x326e2fb8c9b04ea 0x327e27e844d0af5 0x2de62fb86e516f2 0x2de4650c65f1305) (w 0x10c25bccc97193a 0xb340894c978672 0x11242268bde993b 0x17dc1cd895b07d2))) (q (q (w 0x328e35883f897bf 0x25146378939078e 0x2d442424c6f8672 0xfa4224844d01ae) (w 0x230c2ff8c6f09de 0x175c5ef88c9108e 0x70c06a8683192a 0xe6c5bc8c9d0382)) (q (w 0x213400388550bee 0x175e5f58a4918f6 0x2d4623984b31915 0x11cc2b0856312d1) (w 0x2de6427885d0966 0x28a45bc4bdf868e 0x28a6003854117be 0x275c1da89c50955)))))) (q (q (q (q (q (w 0x11cc2598b510726 0x2d462a080070d06 0x17fc2bc84471925 0x2f7c5bc8b511132) (w 0x15040038a290386 0x2fac524884d10aa 0x304c4fa4a298bae 0xdc06780d70e12)) (q (w 0x2ddc1cd8c2693eb 0xd0416a80e516a3 0x32443b449f593ea 0x2de41a08c9a96f3) (w 0x27d4630819f033a 0x17dc2bc8c2b0892 0x2d424fac5410736 0x7040e185790892))) (q (q (w 0x27d642a89f50a82 0x21325a8c3391289 0x2fac2eb8a2913ea 0x10fc37c45d79492) (w 0x28a627f857693eb 0x15da227c44f0af5 0xa5c3c24a498a0e 0x215c5ec8c608f0b)) (q (w 0x213c42a839b16f3 0x2f7e228880897b3 0x35461684ff12fd 0x2f665ec884f060a) (w 0xafa5f5cbdb06b9 0x1bc40cd8c278cea 0x88c1ae8c610c7a 0xc7419488471082)))) (q (q (q (w 0xe6c06a8b790656 0x179449d884f10aa 0x1a0c2eb86970bfe 0x17942ff8bd9000e) (w 0x175c341893b0d2e 0xed42574007800e 0x21fa49dc0df0baf 0xc1450c4b7989fe)) (q (w 0x29dc4014bd996a6 0xe4253bc85d1062 0x20c4401832b0542 0x2d8c0b8816702c2) (w 0x2c940aa4007800e 0xa3c0594c6f8582 0x322e35186c298f7 0x7ca487c347121d))) (q (q (w 0x11ec0074c938386 0x326e35086e0992b 0x23d24dcc63b1371 0x214264ec61f0a5e) (w 0x2bc45424007800e 0x329e50882bc994b 0xf12324c6491615 0x19c3e443c58f52)) (q (w 0xf8c21385788f53 0x1a7c4f047c98892 0x32a61ee811293c3 0x16a2655cb7506fd) (w 0xec2656c3970c22 0x308c2bc4caf8826 0x18441d088d89847 0x32ce0e482d29963))))) (q (q (q (q (w 0x32d621284210b95 0x1fac3194c239846 0x32e60cd82be996f 0x32ee05a80210165) (w 0xe0265ec6350ca5 0x74416d427d84fa 0x330630786ca997f 0x1292661c5e710ad)) (q (w 0x8cc0d04cc58ac2 0x1be431585cc998f 0x3326363869f0cb6 0xfe2665c43f07a1) (w 0x4ea666c5230a2e 0x12ec34c4ccf818a 0xfd429c4cd18d06 0x1f7c30a45398a7e))) (q (q (w 0x11442bc453f8e0e 0x25266ac17119a7 0x8605980b50042 0xdf204ac16d1455) (w 0x37c16c4cd7868e 0x2a341ae4cd98372 0x33763458a3699b7 0x24a266fc5410931)) (q (w 0x14942484ce18986 0x339630c86ce99c7 0x2b8a53cca79156d 0x18d45854ab78d1e) (w 0xc144be4ae38d0e 0x339e1dd89da92fb 0x2592674c45b07f1 0x1140914ceb8986)))) (q (q (q (w 0x183c2d44ced85be 0x33c607e84a899df 0x2c441c486451219 0x49a679ca370c7a) (w 0x10f41e84cf580ea 0x11ec2558cf78952 0x181434e4cf98d06 0x33f61ae838a99f7)) (q (w 0x17b44344cff951a 0xac2d981b69a03 0x48402181269a07 0x341e56c85ba9a0b) (w 0x232a684ca1f036d 0xb640dc8a95952a 0x342e471833f01be 0x34361dd85ed11a6))) (q (q (w 0x343e30e81b10b71 0x168a688c59b0b71 0x119c46545a38892 0x2bbe1368aee9a27) (w 0x2c9a68ac4730955 0x2c361568685161a 0x2b0268bcbeb19e5 0x34660ee86431626)) (q (w 0x29ca68dc04f03c9 0x14cc47d4d1d8cfe 0x2932690c3331a3f 0x39c3864a4d8466) (w 0xfc45998d2381c6 0x10ac2194d25941a 0x18643af8a728857 0x61c14583908867))))))) (q (q (q (q (q (q (w 0x6dc56280b08ebf 0x2bbc4de4d2784d6 0x34a64a786f50de6 0x16b2695ca1f1a05) (w 0x12c44984d2d8736 0x34c612e81e49a5f 0x1b5a699c605036d 0xcd44ff4d358a4a)) (q (w 0x34e60808d149a6f 0x34ee27985430aed 0x34f618783570701 0xe441c582ff0471) (w 0x35062cd867c9a7f 0x28226a1c1910b19 0x351616182bd0562 0x1bd204ac5490129))) (q (q (w 0x12fc2454d478c7a 0x352e230858e9a93 0xb0a3b9c6870ee5 0x1a1c56b4d4d8356) (w 0x23e04788ec95af 0x1bd26a7c45507f1 0x354e31d8d518abe 0xb0a6aac68d0955)) (q (w 0x14cc36a4d3f9a7e 0x1abc19886d09aaf 0x1abc4b346258c4a 0x12a421e84aa9ab3) (w 0x122c208848c9ab7 0x2fde5fb848a9abb 0xdfa6afc3c711bd 0xbfc3794d6184fe)))) (q (q (q (w 0xc444bf43018602 0x359629184909ac7 0x359e25280510951 0x1a526b4c3c9094d) (w 0x12dc34a4d6b8d06 0x116c2c944b78d06 0x35b603381128d2b 0x31f24c5c1c31315)) (q (w 0x1cc1084d6f8a92 0x11cc25a893e9ae3 0x13bc0b085769ae7 0x35de33986d29aeb) (w 0x35e633486731acd 0x35326bdc16506f9 0xa7432c4d7d8656 0x3606196891c9aff))) (q (q (w 0x360e158847b0195 0x15742c54d8581ee 0x362623b848a9b0f 0xa241058265071d) (w 0x31de30c8c769b17 0x35a26c6c25f0ca9 0x363e2ad8d6981f6 0x25726c8c59b0b75)) (q (w 0x15c08f495d8aae 0xd1c1bd4d9381be 0x156435a84ec9b2b 0x10dc21c86f49b2f) (w 0x366e305869c9b33 0x199a6cec34705a1 0x11e46b34d9f8d42 0x117c04680b69b43))))) (q (q (q (q (w 0x369619c891e9b47 0x369e35783391591 0x5526d4c7230f0d 0x18fc3284dab810e) (w 0x36be0f4860c9b5b 0x195a6d8c16d06f9 0xf442524db38c76 0x14ec1fb84e11b6b)) (q (w 0x60c0ac4db79aba 0x36ee27f84849b73 0x12a26dec4b51261 0x3e46764dbf88f2) (w 0x37060c2812099db 0x1a626e1c2590c65 0x149447a4dc58982 0x37260ec82de9b8f))) (q (q (w 0x194a52dc69114b5 0x157c5fe4dcb8816 0x37363ae81ce97fb 0x373e22987b90ec1) (w 0x26e26e8c1ab1329 0xb4a4dcc3f308aa 0xf2c64a4dd391e2 0x325634684a70952)) (q (w 0x3756295808d02ad 0xaea6ebc4bb0d35 0x376e0d58dd9855e 0x84248dc2851235) (w 0xb6a6eec1d50512 0x119c24e4ddf8d1e 0x378e34385d89bc3 0x379620384d107e1)))) (q (q (q (w 0x379e31a86870bc1 0x37a61a5834d1241 0x72a6f5c339106d 0x72e2e585cf04b2) (w 0x200a6f6c59b0fdd 0x5cc40c4def82ea 0x88c1938c5a9be3 0x37d627f8a189be7)) (q (w 0x2572387c4770e1d 0x33724aec51908f2 0x23c41684cdd929e 0x88a6fbc0e911e3) (w 0x1b4c367824905ee 0x1a2423c8cc49bf3 0x13162628120998b 0x37ee07e84b9094d))) (q (q (w 0x37b26fec6270b79 0x8cc3654ded8bfa 0xb4c01e849c9bff 0x119c5654e0181da) (w 0x38161af8cbe9c07 0x25fa703c4c10919 0xc142478e0989de 0x4044934e0b857a)) (q (w 0x383650f8afc924f 0xdf2707c55d1bf5 0x384e0b28e118622 0x385637c85410935) (w 0x126a54cc1dd1531 0x187c48642f385e6 0x38662928dbc9c2f 0x28da70dc67b057d)))))) (q (q (q (q (q (w 0xf8a70ec6350d0e 0x6941054e1f880a 0x388e00483b09c43 0x12ba712c60b0d2d) (w 0xd72713c6f90ce6 0x19bc15f4e298652 0x1b82716ca531c57 0x1b12717c6a10a92)) (q (w 0x17cc5ec4e318c2a 0x7546404bd98736 0x38ce18e8dda9903 0x28ca71ac3d50ae9) (w 0x2b445074a3382c2 0x18ca546ccff151a 0x1cc08e4ad1930e 0x18041084e3781f2))) (q (q (w 0x61c1c64e39853a 0x14946bb8b0e830f 0x10dc2c94d77897e 0x38f635386669c77) (w 0x2fb4210865d132d 0x2a663478a989c7f 0xeba720c079024d 0x116c32c4e438056)) (q (w 0x11842c84e458c3e 0x12c45874e47831e 0x1a7c3794e4988e6 0x29f63438a7c9c97) (w 0x2bda726c5e71601 0x179c5c14e4f8bce 0x34e63488d389707 0x3772493c691124d)))) (q (q (q (w 0xcac6dc4ddd8c02 0x37560c48dd49b73 0x23aa640c6011901 0x1abc3fc48eb8a3a) (w 0x39462f38bc88ff3 0x33e2658c5091961 0x17dc5d44cf9801a 0x31363458c4c9753)) (q (w 0x3462729c45519d1 0x5bc6b04d198d1e 0x34a63458d289cab 0x159e2b383f70ad1) (w 0x15a62ee866b0bc1 0x31d22eec5eb16c1 0x14245fa45e188ee 0x1c5e1ff871696c3))) (q (q (w 0x30a25fac3671a31 0x142401f4c2987fe 0x31d63428ae8807f 0x34662f785f5116d) (w 0x203e40785e71021 0xfc272bc1a51889 0x2e8a72cc4f109fa 0x14b46d24ba381a6)) (q (w 0xce455889389b4b 0x17e46804e5b8a66 0x263e035898e9a03 0x14fa72ecb7503e5) (w 0x1ed43334e5f869a 0x3ac164870d1cc3 0x126c46983bd0776 0x119c1cd839d0932))))) (q (q (q (q (w 0x7da164c467090a 0x2352731c1c500b2 0x148449c4e6581d2 0x119c4e34e678d62) (w 0x39ae20986d69cd3 0x19bc2468d2b057d 0x34ae26086990cda 0x390a5d0c52f1741)) (q (w 0x16dc2dc8e6d8822 0x1272737c6190866 0x39c61dd846f01c6 0x1632739c60b1651) (w 0x30c414044c98992 0xb9c17482ce9ceb 0x281e50385cc9cef 0xec273cc25504a6))) (q (q (w 0x12346ae802b0b66 0x39f6039800e9cf7 0x165c73fc3bb0b95 0xf8c2328b489d03) (w 0x1a2c33e4e838932 0x1b5a743c6af1d0b 0xfe2744c621066e 0x3a3628c8e8b8a52)) (q (w 0x3a3e2ae84b91c8d 0x2642748c0e30935 0x235424c80e30782 0x1e043e585529d27) (w 0x1a2423c84ae9d2b 0x3ac15382d29d2f 0x14244f584849d33 0x1b1c00e8c1a9d37)))) (q (q (q (w 0x1c7c06d4c1b890a 0x108c1f34e9d8df6 0x68a4d2c3b7134a 0x9ec2294e9f844e) (w 0x3a8e3a681a29d43 0x89c06b80cf179d 0x2f3e03581f903ee 0x374a752c0f70241)) (q (w 0x342415f4ea781d2 0x12fc0c881269a13 0x283c0ea8db69d53 0x48c1c28afb0412) (w 0x1e400481270916 0xcac19682ad0cde 0x2ce433d81a90586 0xb420c80929b6f))) (q (q (w 0xeec1f1402d890e 0x1954223885110ae 0x283c2f281d504d2 0xe4c1d683a90c52) (w 0x824109802d091e 0xca403c818d070a 0x6a4161832b065a 0xb625a8b390cf6)) (q (w 0x141c228816b0af5 0x2ce41568afa8127 0x36dc25a802d023a 0x14ec247402d80f2) (w 0x106614e82088753 0x217259cc3b1091d 0x3aae4288db78a92 0x20c42838a8d14a9)))))))) (q (q (q (q (q (q (q (w 0xcb442d832b060a 0x74c5074ead822e 0x1cc08e83850412 0xb43fe81ab001e) (w 0x141c4184eaf9d5a 0xcac759c5771d63 0x3ad6755832d10b6 0x10fc1e64eb78de2)) (q (w 0x3adc13780550ba6 0x19cc00781d31ae2 0xf3402a45d38cda 0x2ce2137c26f0c7e) (w 0x3ade2b283f509c2 0x27475b86f51d69 0x37740e9826f04e2 0x283c25a85d3001e))) (q (q (w 0x3abc18e802d1236 0x3ab408e838302c2 0xfd42728b38813b 0x9be23b870f0272) (w 0xcac18e802d013a 0xea204eceaf1d5a 0x9bc00743a98762 0x3ab4757809d00e6)) (q (w 0x276016831d0656 0xea2137c8d310b5 0x1541e683f307ee 0x3aac2bb4055801e) (w 0x377402a892f09de 0x45c08d835d04d6 0xe244e881610306 0x69414e8223123a)))) (q (q (q (w 0x19d433d82b1055e 0x2746a682bd0586 0x82202ac4b5005a 0x154429409d83a6) (w 0xb46b8800e80ab 0xe1410181268753 0x6ac2f083a8870b 0x27521c2c055070a)) (q (w 0x88a1d4c22304d2 0x3c039891b013a 0xafc194831d0562 0xea204ec02d0586) (w 0x6940d5832d063a 0x7f604e820103fa 0xaf46a28b2b1645 0x7fc091804f03fa))) (q (q (w 0x31ca0fec09d00aa 0xb415e82018cf6 0xea604e81ab00aa 0x19b42a086f31d55) (w 0x292445443cd8ce6 0x11941e6849b1076 0xcac42980fb1cf6 0x49c1c18161065a)) (q (w 0xe14102812301be 0x15404e81fd0752 0xe162f0800e83fb 0x15404e81ab03fa) (w 0x5ac418402d805a 0x38ec2c640559006 0x3ac0768e9c813b 0x157425741fd81d2))))) (q (q (q (q (w 0x14ac2c743a98d12 0x135c3d643cd88b6 0x1eb618786c68ba7 0xb44167803901e1) (w 0x13c02984a69c77 0x10c02384a69d5b 0x3ad647786e29d5f 0x3ade2a6854f1241)) (q (w 0x123a75cc5f307c5 0xffc2bb4ebb8cee 0x12d44534ebd8af2 0x13044114ebf9056) (w 0x21ea75fcebf0966 0x1d840e64ec18d02 0x179c43d4ec38e12 0x1e0c3e34ec590f2))) (q (q (w 0x1f1e594881c8f07 0x166c0ec85fd0bb5 0x27b613989ec9d8f 0x34b2764c5490dcd) (w 0x10844c84d2d8b2e 0xe041a08c129d97 0x5b45244ecd86fa 0xaec56289f69493)) (q (w 0x2a3e18f8a8e9d9f 0x2c0a768c4dd1035 0x20744118ed38386 0x20a468b868b0d12) (w 0xcb45f58e1d1da2 0xcb43578ac9104e 0xb4c33185cc97d7 0x39ae2088e6a9da3)))) (q (q (q (w 0x1b4436b86b10a6d 0x3b5e4fc85689dab 0x47e07d8eaf023d 0x144252dc0fd14b5) (w 0x1262288c77b0f86 0x1e5276cc54f076e 0x2ec74e47958436 0x151c2a18a0c9db7)) (q (w 0x3b7e12a86309dbb 0xb6447381d11345 0x3b864a786f89347 0x3722771c3951321) (w 0x6e45534dc98d1e 0x3b1e3478ec6954f 0xf3a772ceab11a5 0x17ec2ed4ee7808e))) (q (q (w 0x176c02985d89dd3 0x3bb62e282ce9dd7 0xb2635085490591 0xb72777c1c303f1) (w 0xb5268dc2db1a36 0x1a1c3784ef18dbe 0x3bd61da85689de7 0x28c617183b51461)) (q (w 0x28ba77bc68f0bc6 0x199a77cc2d30cca 0x3ac24d4efb8f66 0x3bfe277857a9dfb) (w 0x243a54dc04f1535 0x3422780c54901d2 0x142c5064d09855a 0x3c0e3828e9d09f2)))))) (q (q (q (q (q (w 0x28ba782ca27059d 0x1212783c0e91722 0xab416d4f0989de 0x3c3624b82d49e17) (w 0x6c0d04f0f9c9a 0x8bc11a85aa8343 0x3c4e46d88ca9e23 0x260a78ac17306fd)) (q (w 0x248278bc1c316d6 0x1bfc48c4f19861e 0x2a5278dc2a71233 0x3b455d4a958776) (w 0x13dc3614abb8786 0x2dac1674f1d8d46 0x15047824b6b8386 0x3c860e182d49e3f))) (q (q (w 0x3c12791c06b03f5 0x70c1a38f171e1a 0x3c9602983d09e1b 0x1d82793c6a10d89) (w 0x3cae0e58f298e12 0xf42796c4f31525 0x13fc5ec4f2f809a 0x34362a48d0c9e63)) (q (w 0x1b82603cc071805 0xe92799c54b0c5a 0x316279ac70d0f42 0x3ce61cd8f3789ee) (w 0xeec236854d0931 0x67413c81fa9e77 0x2f8e5f184529e7b 0x2e0c24b80e90395)))) (q (q (q (w 0xe8c2d64f3f8b2e 0xf0c7264f41833e 0x100c2bd4f43838a 0x15ea7a2c44d07d2) (w 0x3d1e226839712c6 0xa04030805b1861 0x3d261a18bba9863 0xfa27a5c2590edd)) (q (w 0x7043824f4d80d6 0x13443614f4f8ed2 0xcfc37a4f518d46 0x3d5602883ce9ea7) (w 0xbd2516c5071459 0xe5c1f14f57825a 0xd40198ef89eb3 0x1d943ad4f5b81d2))) (q (q (w 0xd0c3b64f5d839a 0x261c76f4f5f8692 0x3d8e2338e9a9ec3 0xb527b2c68d1585) (w 0x118432a4f678372 0x3dae32d85cc9ed3 0x2a527b6c1c31d31 0x150c4904f6f8386)) (q (w 0x113e281844e9ee3 0x2aea7b9c0ed0e09 0x96c2e64f758392 0x60c09045cd84ae) (w 0x242e1cd890a9eef 0x35827bcc67b095d 0xf40fc4d6182ea 0x314e62983809ef7))))) (q (q (q (q (w 0x12647bec03b1db5 0x7ea7bfc46711aa 0xdea7c0c013033e 0x12727c1c37f0286) (w 0x70437f4f85884e 0xb9c117876c9f0f 0x7e40fd870904ae 0x434073837f0702)) (q (w 0xf0c24e4f898216 0x37827c5cd230e1a 0x7141e181f90062 0xbb4174837a8787) (w 0x37942d44f8d8efe 0x136450683a1090a 0x3e2446a849d084e 0x199c06780d708ce))) (q (q (w 0x3e2c38487051f1a 0xf0c06780d708ce 0xbc426f4de58b2e 0xe844b1848485e3) (w 0x3934214863292c7 0x302c72881eb15ee 0x2dd65ba87e70fea 0x3e361f8854d021d)) (q (w 0x7ac57b862d0eda 0x1f9c5ba8c0b1ca2 0x9d413c8f8b0e12 0x258c06780d71e86) (w 0x2bda5bac4670b2e 0x283474981eb085a 0x2f2c24184f70b5a 0x9d413c84670eda)))) (q (q (q (w 0x35c38287090b2e 0x3d0c4b18b75019e 0x325a5bac4670b2e 0x1e0c2894c978a5a) (w 0x3a4c1e08c148f07 0x30562338f8b07e2 0x2632749c4291935 0x1dea7c7c6350d0e)) (q (w 0x1ac6734f91884e 0x2dd65ba8de499cf 0x1c3424e80591ef5 0xc641bc4de59a46) (w 0x7e40e7821904ae 0x2354085810d1e7a 0x1e1c3ad84f709a2 0xedc38286ff07e2))) (q (q (w 0x271c38b89d7077a 0x119c6f28ba90736 0x3dee06780d701aa 0x153c7c9cedf1775) (w 0x3e5e3b48f959ebe 0x3e4e3f68f930ed1 0x3b7c4b1865b0dc5 0x1e027ccc7f507e2)) (q (w 0xbd43f5866312c6 0x4b45dd86a90c62 0x4b67cc873f0ede 0x13dc7ccc6a30d8d) (w 0x4b60968e949f37 0xedc38687bb08a5 0xe6c38b89d7077a 0x9fc06780d71752))))))) (q (q (q (q (q (q (w 0x134462447bb9ef6 0x2ea44e383bd0e2e 0x312621380d708ce 0x28323ddcb750f75) (w 0x3af42bb842109e2 0x2dd623385790932 0x3b7472c87170af5 0x348c3828b750a8e)) (q (w 0x5cc522817301ce 0x1eee06780d70f76 0x21225bacf3907e1 0x1c345ba47bb8f76) (w 0x3e7630986c49ef7 0x2ea462487171ef5 0x312606780d7084e 0x16416a837503f1))) (q (q (w 0x28bc62480370382 0x212407488d508ce 0xcb46f547bb8f76 0x197c178877e9bd7) (w 0x20d4584883685e3 0x30bc4254f9f908e 0x199a7d1c84d1f43 0x216c27b86a305e2)) (q (w 0x258c3848c151f46 0x1eec23385971e82 0xbc646a80e701c6 0x230a176c2ed0efd) (w 0x212c58488cf0d1e 0x326c4268b8d182b 0x7ec12881ce9f4b 0x37ac1614fa783ee)))) (q (q (q (w 0x3e9c0cd80d50f76 0x38c06b86ff0eb6 0x235407382f1021a 0x3eae29583f89f53) (w 0x10a47d24fad8a36 0x3ea442d8b611ef6 0x38c07382f101ae 0x119c46a849901be)) (q (w 0x356443b42f18f76 0x37ac54288351102 0x211c1958b2c9f4b 0x30527d4cac105b6) (w 0x305624e8b8d01be 0x3e962a1854d1f49 0x12747d7c03d03ed 0x3e9a7d8c0e700b2))) (q (q (w 0x1bfc24e875b021a 0x35c2338fb11892 0xaac5db4fb3819e 0x1694364866705d2) (w 0x134426c84850b4e 0xb9c0a386c48b4b 0x1db43188bbb05da 0xbb60ce86a117a6)) (q (w 0x144a5dbc7bb1099 0x37943e187eb05da 0xfc43bd87810f56 0x354233854d0a9e) (w 0xbb67d980cf01ae 0xbb424285a71395 0xbb65b08fb308ce 0xbb474a84271829))))) (q (q (q (q (w 0x66c3e285a516c2 0x3540678fb3033a 0x1a9418a42ed88ce 0x169c3c686cb0d86) (w 0x13fc2a3848507e2 0x1f145b085a505da 0x3ecc0cd819d176e 0xbc467380d5019e)) (q (w 0xd52176c7bb08ce 0x258c3b28eb70f22 0xa940fc819d04a6 0x1647d882d50cc6) (w 0x28bc62481c11c02 0xbb407488d508ce 0x2aca176c8490f76 0x14b426442f1865a))) (q (q (w 0x1f0c28944c98316 0x22f46d288b48b4b 0x20d46d388808f77 0x1a9471847c590f2) (w 0x1dec49087df12c7 0x1a943624bb789ee 0x7e410a81ce982b 0x31267d38e9f0346)) (q (w 0x854117835906f1 0xd6674f81a3042e 0x3e7a1bcc32d0721 0x1d8c7d34bad975a) (w 0x339e2e4842907e2 0x1d6c3aa83bb1891 0x35c08686ff0e12 0x126407480e301ce)))) (q (q (q (w 0x369e176846711aa 0x348c28a842307e1 0x17143334e31892e 0x16922e2c2e91776) (w 0xbd22d2c77b176e 0x352c4034bb78182 0x2eb61b78bac9f67 0x258a7dac37910b5)) (q (w 0x304c13c89638612 0x3b74289884d1f12 0x1f0c3f2870501aa 0x35c06787090df6) (w 0xdf2289c4d101ce 0x7dc1a186a90b8a 0x21347c48e9f1826 0xfac27e85c58aa6))) (q (q (w 0x42c6d384d10a26 0x1d5462484670f96 0x33c37f875b0e12 0x3a407380d7021a) (w 0x9fc229451385da 0x1454426835903f6 0x38c476e83ef0a9a 0x1edc3c88705092e)) (q (w 0x39c37f87090eaa 0x42c2e2435981d2 0x1c243aa8c490f96 0x39c08686ff0eb6) (w 0xfb41fe857b01d2 0x144c242835907d6 0x35c6d382ed08ce 0xd66086810b019e)))))) (q (q (q (q (q (w 0x2db2289c18b10a5 0xcac2898bad04e6 0x13441f8854f1f3e 0x8bc36445c586de) (w 0x9cc0fd81a30466 0x3e7c42d8513175a 0x38c426c854d1f4a 0x3a406f8edd0b8a)) (q (w 0x3e8442d45c586de 0x272c20284848f87 0x119c2a987c30a12 0x15ea1f6c3ed07d6) (w 0x396424287c387fa 0xd642e283eb07da 0x1c3438287cb0eaa 0xbb423386ff0e12))) (q (q (w 0x33c06b80d51b4e 0x43408580e701d2 0x1c3474f8fb086b3 0x3d321f5c7571bca) (w 0xfac1f6c3f107fe 0x109c17680d7019e 0x13442338359093a 0x1b8a2e2c4831b4e)) (q (w 0x1abc4234b6d868e 0x2eb648f8ce50672 0x3122356c6ad0ccd 0x1bfc384875b0eaa) (w 0x1ac1dd83bd1bcb 0x3e261ca83f09c63 0x3e9624e84270a9a 0x35c0678e310939)))) (q (q (q (w 0x119c7d24e3188ce 0x304c65c81fa9f4b 0x1c2433382a3054a 0x1ac1dd83bd0f6a) (w 0x38c47d2855309b2 0x369c24e8427109a 0x33c1ac83eb0fa6 0x171424282ed01ae)) (q (w 0x109c7c44e3188ce 0x33c1ac83eb093a 0x171424282ed01ae 0x38c46d3854308ce) (w 0x120c26883ec8b8b 0x33c1f5849d084e 0xfc21f6c46701ae 0x8c40544e318a9a))) (q (q (w 0xa943b6827b03f6 0x38c42a984d90cce 0x5f462481bb012e 0x1c6c3a1875b0eaa) (w 0x1ed437f8709179e 0xe541ea83bd0226 0xfb4242806b0776 0x1f4c24e842701aa)) (q (w 0x119c06b80cf07d6 0x3a7c0fc417d86de 0x3e2424243ed83ee 0x5f42a18e590e37) (w 0x127421383eb0b8a 0x369c06b80cf06b2 0x5f642482ed08ce 0x1e2c18a821506a9))))) (q (q (q (q (w 0xbb637f87090f22 0x304c1accc5306fd 0xb9c12d834e87d7 0x17164bf8c9b11a6) (w 0xfc23bfc7090efd 0x15342a786a11ec6 0x2f3e0b9857a8fa7 0x20b2629c30f1f39)) (q (w 0x209441788171ab2 0x369e0be88189ab3 0x20d27cec9931565 0xcd45a64fb195fa) (w 0x3ede2ac83f8969b 0x1ed43a687631891 0x1c2c0774fb98b32 0x38327dec7611f77))) (q (q (w 0x38364488871055a 0x13dc49083090b49 0x30561848c148b4b 0x1f563ea89630ec9) (w 0x258e1ce83b71321 0x22d27dac1911f69 0x3ed67da88b3120e 0x255c6dc832b1a7d)) (q (w 0xe3a4abc36f1f3e 0x24e269fc3911c52 0x6fc4904db989de 0x37343b44fbf8782) (w 0x211c4b888809b9b 0x2f6c49c8fb09f83 0xbac3334fb19f82 0x20b45f5882e9f87)))) (q (q (q (w 0x3f1654082dc97d7 0x1b5c218860f09b5 0x13e4285899089b7 0x4c03244f981b2) (w 0x264606c870080cb 0x3f1e009801b03f5 0x3f1c13c89e71dbd 0x10a412c84f91efe)) (q (w 0x3c341a386e71e0a 0x119c24c803b0176 0x304a7e4c10f11aa 0xec05d8fc71f76) (w 0x21340878fc90e02 0x126401d80bb02fa 0x20d27ddc8d508ce 0x3f26357887712ce))) (q (q (w 0x3f247e5c2ad12c1 0x3f2c4644fc99f82 0x2f8c1f44fcd90fe 0x3f3e28484f7076e) (w 0x9fc0dc8fc91f9a 0x4c00d8fc703ee 0x235406f84831efe 0x2ec4c884670932)) (q (w 0x235423384990076 0x1eec19c84da9f93 0x251c41847bb908e 0x216a3ddc7bb1fa3) (w 0x3f1c13f87bb1f9e 0x120c2778f7f0026 0x200a3ddc4670932 0x5147664fcf831e)))))))))) (q (q (q (q (q (w 0x2ec06c87090292 0x235423384990076 0x3eec4268fc90f76 0x37c7d847bb82fa) (w 0x37c7e68fc10d5e 0x119c1968ab49f63 0x30b4542887e9f77 0x13dc6738c9a9f93)) (q (w 0x7dc01d8fc90a12 0x12647bf80130036 0x339e0be88d508ce 0x3eec67382cd04dd) (w 0x3dfc009801b03ee 0x1eec46a848302fa 0x9bc1db84f884df 0x235405d84990076))) (q (q (w 0xec380426f88ce 0x18c43744ce78932 0x3e0a374c3ef0d4e 0x213408783471826) (w 0x3b6c05d870919ce 0xec1378485003a 0x5f446a84670932 0xc4c12d87689f77)) (q (w 0x2af464d88d3179a 0x23542338ce69f93 0x3f4e0c88b2099cf 0xde213bc2770ed1) (w 0xabc3c288530322 0x3eec1968da7057a 0x3f567e4882c86f3 0x1ba27e4cfc91165)))) (q (q (q (w 0xfb44b181bb059a 0x1fd41cd83950776 0xec38487550e1a 0x1ba646a84670932) (w 0x37c0c8811d00ae 0x3f24233848511aa 0x3eec1bc8fd519ce 0x7401d8edb0e0a)) (q (w 0x235405d84850932 0x9be137817d08ce 0x37921bcc6a707e1 0x1ba2673c01d0736) (w 0x1ba6233849907b2 0x20724c8c0bb1321 0x23347d34de5985e 0x1cb43988781095a))) (q (q (w 0x12145be84fd01de 0x3dfc009801d0036 0x119c24c803b1322 0x1212466c8d50176) (w 0xec76d85010dd2 0x235405d84670932 0x10a47b046e9919a 0xb340e184fd0dce)) (q (w 0x3f1c0fb848516fa 0x1ba4009801d0036 0x126446a817d119a 0x378a137c26f08ce) (w 0x1ba62fd86350b36 0xedc1dd87ab0f7d 0x23343d586ac919b 0x1a2c1714991876e))))) (q (q (w 0x142427b8a0c9ec3 0x9de13d82769f77 0x9ee456852d107d 0x339e1dd83d919cd) (w 0x3f26352830b0d91 0x373a7eac0a70505 0xfa47d3827f07fe 0x3dfc009801b1f8e)) (q (w 0xeec673848509f2 0xdf26e7c467076e 0x2ec3804fd7860e 0x119c24c803b1fb3) (w 0xfdb91aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026874047126118425),(16,515044718053547161499015979150),(22,1008923427472744601),(27,247720521641435143),(31,68725181653069),(42,85771571437601),(47,3837377657284981891077),(50,57177356419077),(65,4021840617514677665836),(71,66498963782546637051805829),(73,68725986533393),(74,4685909891720541642781),(78,1013430876934627488),(96,1270064574820999191),(130,117657945956485),(135,69825297129531),(136,1026906483659022361),(143,8191327264454791602311),(150,42788241224567475544499296963469074238724731139003534442770956306),(151,155039394127890),(160,36875705900513246224818205),(163,37782953708079925550268453),(174,4624934149143260406514033687306397),(190,6198651001501764984857),(195,7121298999746992775313),(208,160531650773029),(229,727940178971584252433408524294),(254,391843406030233604),(256,1026939476591927428),(269,220455974060076),(284,105015844151461),(287,1139531664621707438),(311,415986241059241028724246356009),(315,1783457341564592145),(317,9335079443514820132892),(318,292766964148076561),(325,106115355779217),(330,1787959290313760772),(341,1751932144508624914),(356,38388006895682650913808439),(364,104465886920854),(368,11611119749),(374,2555742085427971425024115575144452),(376,16980345025),(377,572017632124526614),(384,1148553159809392795),(399,106115557081245),(403,139100905914525),(425,1432213955031851062),(427,68725651152941),(428,14905541204447343149085),(430,140200686117036),(444,1837538475210555468),(450,1026939476591558788),(468,9408852905719624155286),(481,31435871731119442756968455),(482,15053002578593220976646),(486,1013431975707672733),(501,122106193546838133239447581),(502,88255422205017766615908356),(504,224306412503116),(519,130857454641328),(524,869287647956467848),(533,38387453479846891496267846),(536,139102986404004),(537,139104932896988),(551,563003284902903825),(568,53332622827552),(574,9224371956933029240979),(576,4021840617514677665853),(595,999917878962077846),(598,3285287),(603,136904768757975),(610,74961665921338909939409046),(611,9187523506980572004504),(612,5132063715993626837453504102244504),(617,139102986444964),(621,9335043396576127787076),(622,106115624304809),(636,3431477246561202880518),(648,29017651170518961356374044),(649,106113677893728),(650,468418346409599001),(666,139103053660317),(668,1135030266232471708),(671,4021840609816753848364),(682,4649007398023202455628),(691,139653010940118),(692,1071984270166769830),(716,213861857525859),(721,1247550429136035916),(722,170157800757758147670517743929882518585372),(738,96114288695359378257608758),(742,468430992672546863),(745,14757823148216879308818),(746,77078245421935184387170482),(747,9076798001593969721415),(750,495452590638030889),(752,125358822826131),(786,1148557008569901229),(804,1148553160547639473),(842,1013430876934611104),(854,1000293637481139055464473378866),(860,9076816018191838306482),(884,140203236565190),(890,140203706269886),(891,1135032458745126981),(893,213856219611140),(894,14351814601070975533060),(895,216055242866692),(896,1992356458997280194564),(897,222855504085979434330626260996),(898,218254266122244),(899,213858904293420),(900,222652312633348),(901,3318039),(902,224851335888900),(903,117108324352147),(906,4612172464368527114300),(907,468429892288651341),(908,3285261),(909,15052957544796440379470),(912,3219733),(913,3252501),(915,3318037),(916,3350805),(917,3186967),(919,3252503),(921,139104060145843),(922,3350807),(923,3186971),(924,3219739),(927,3350811),(932,3318049),(933,3350817),(935,3219749),(936,3252517),(937,3285285),(939,3350821),(940,3186983),(942,3252519),(943,869298094659051665),(945,3350823),(946,216057927548972),(947,1787960941527588882),(948,217707194990636),(949,1801471740409700370),(950,222105241501740),(951,224854020571180),(953,1148555359436914878),(954,1783486482179801134),(955,3285297),(956,3350833),(957,213861052039244),(958,1769946543018106898),(959,2140065534968940511236),(960,216060075294796),(961,37480242601799905253621788),(962,12953534641),(964,378317763405463556),(966,3350845),(967,3187007),(970,4648863265240792809516),(972,3350847),(973,4422080338314117699579800034803847),(975,3318085),(977,118210252169366),(978,4021840617514879008812),(979,37480722140567033904218156),(980,468427692124086289),(981,222657145061452),(982,563017029805154349),(983,572010485164728352),(984,15052948535398095282194),(985,218259904036963),(986,224307217989731),(988,3318097),(989,31904879643264319550892851119411339305),(990,216060880781411),(991,222108194734179),(992,3187055),(993,436899746557763616),(994,9334872225705158426652),(995,1121523860765065240),(996,468427692862636064),(999,3318111),(1000,140203773345996),(1001,15053115190025522962517),(1002,118781573913557492344143916),(1003,3285359),(1004,1148557008301654229),(1005,69219341984054532276715580),(1006,140202833862860),(1008,125356272320649),(1012,8560329705973257527462),(1015,8560329705973257527465),(1016,1135033013065031836),(1019,1071984270032773325),(1020,140204578439324),(1021,1343635),(1022,15369314451),(1031,8486529173794392449040),(1073,9371909852130196578344),(1125,56631157776466),(1126,3689794720588882346055),(1127,135252682399894),(1128,12617851013),(1129,69827377741886),(1130,51682885672982),(1131,779213455983091866),(1132,563009333223923780),(1133,69825297276990),(1134,12953469085),(1135,9408812373322977894598),(1136,3837386676579804168214),(1137,56631157776406),(1138,1071984270166614182),(1139,1148518522240204950),(1140,140203706269907),(1141,139102919524565),(1142,8117549265122436989068),(1143,67624126308374),(1144,423386197889835030),(1145,1139540462862532821),(1146,140204713017564),(1147,9408852906269715611798),(1148,495453140528439366),(1149,140204712886460),(1150,140204712960220),(1151,8117432152838212714560),(1152,8117324066447155822632),(1153,192970331111500),(1154,106113677860960),(1155,140204712886465),(1156,140204712886445),(1157,468429892288667684),(1158,140204713017532),(1159,572008834085085206),(1160,8412724170455587283040),(1161,106113677860892),(1162,572024229395554366),(1163,102266259710117),(1164,3172948079714691497988),(1165,106115355779241),(1166,106115489931424),(1167,139103590645948),(1168,3320765255823988736044),(1169,140203773083820),(1170,16711950551),(1171,968374537145360519),(1172,16711876791),(1173,1540243),(1174,12617883817),(1175,139104999932097),(1176,120960776331477),(1177,2109620692289712716710386317246500),(1178,572008835561603134),(1179,9408978994412280684709),(1180,139104999932061),(1181,9076798001593969074199),(1182,105007722922016),(1183,1139529467276443805),(1184,121510330744989),(1185,139102986543292),(1186,139101979771037),(1187,140204712886429),(1188,140204712829085),(1189,16980000925),(1190,855784546259771542),(1191,140200551833772),(1192,17114800360),(1193,9297843613625530097688),(1194,1044941227764777096),(1195,544751953601743022588198043676),(1196,88521223381088),(1197,69825498669118),(1198,1139534415481462938),(1199,9335065933273479381197),(1200,1148518522240155798),(1201,222855504344233872805989597190),(1202,17114800344),(1203,139104999973021),(1204,981903480318476494),(1205,118207768879236),(1206,972883632921452680),(1207,968374537145335958),(1208,16980041885),(1209,824242854582861956),(1210,100615582834820),(1211,572010484829126688),(1212,9371635123209427206198),(1213,97317584117820),(1214,121508719468666),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,869298093920936096),(1219,201766424133708),(1220,4095636601008770613294),(1221,38387195238940657437827113),(1222,1148557009711120606),(1223,83572547723273),(1224,20937856200018489703487720575944048690),(1225,16980091054),(1226,1499300),(1227,572010484829143110),(1228,9335160511064274591891),(1229,62871706505693199774892168),(1230,3984965149814021595204),(1231,110621398517228526578941998),(1232,71335183677961888196108370),(1233,9408695262137929769110),(1234,468422195707240456),(1235,9335160511064878760114),(1236,139104127500494),(1237,139105067180238),(1238,106115154313373),(1239,16712007911),(1240,1026926273861558336),(1241,8781695134059420057773),(1242,130857454665901),(1243,136904768676053),(1244,9408974512256620175567),(1245,71939646538214769784389806),(1246,140204578291884),(1247,4685909891719534927897),(1248,1071984268556165296),(1249,8781695128552868380704),(1250,83015275585544),(1251,55531511914578),(1252,114905475416096),(1253,69827377856604),(1254,130300517498972),(1255,2140029502323630850052),(1256,106115489980583),(1257,106115691372721),(1258,9298230997419579277484),(1259,454902049835130905),(1260,70126147164337935236169813),(1261,468429892288561160),(1262,454910296306556953),(1263,572010484829167686),(1264,138001393885276),(1265,184665178586136593),(1266,116562259910788),(1267,201764276387884),(1268,1026920776303419446),(1269,563017029805252677),(1270,1071986469256175665),(1271,125358554259621),(1272,12617965732),(1273,468400752277372953),(1274,77078245480477032680317118),(1275,12013584516),(1276,1040433780048076967),(1277,1040435429114175645),(1278,131404458352762),(1279,125906699346093),(1280,130306356584580),(1281,137997098778716),(1282,53332488224785),(1283,4058752127206357917734),(1284,108312969494662),(1285,468412848717242393),(1286,217709342736460),(1287,12953559214),(1288,12685000861),(1289,140202632290487),(1290,1143993478645817425),(1291,68725651431484),(1292,563000536661000252),(1293,864796144030826669),(1294,1139538264443338916),(1295,1458349),(1296,12617809971),(1297,9335097462319832473764),(1298,864776896871931929),(1299,69825297104947),(1300,563003286044188704),(1301,436900846605959197),(1302,563003286043729945),(1303,391858252256043033),(1304,609126650398519927660924878935),(1305,122606351818844),(1306,247715573369208839),(1307,1148557009711120574),(1308,6715317457704702353462),(1309,38387896237737305700835372),(1310,117112149426308),(1311,391851654179504153),(1312,8560320698775009263749),(1313,47833453846550),(1314,22542136057878),(1315,7674624745369370738828),(1316,563003286044024861),(1317,9224480046622218576019),(1318,4575283472122610548773),(1319,7674552683927042113669),(1320,76773873955536453938405523),(1321,1121531562716471449),(1322,139646366089276),(1323,4095636594410358423596),(1324,4095636596059961507884),(1325,8191327264458348617881),(1326,53199193175658590463164552),(1327,292766963879641105),(1328,1135012672032882844),(1329,136904768757913),(1330,1013431975908450337),(1331,140202699579488),(1332,118761685950660),(1333,563017029335351325),(1334,4058752127208035762198),(1335,106115624075409),(1336,819740899793092633),(1337,16712122597),(1338,1148524020469334161),(1339,869282697468674064),(1340,139101174423712),(1341,136905708282069),(1342,17114800359),(1343,2040039),(1344,106115691372716),(1345,74357239914028594649227462),(1346,1540279),(1347,118209782145156),(1348,9408965501208202059959),(1349,74357239909522245437104278),(1350,17114341536),(1351,1013416030843027613),(1352,1107994922022486151),(1353,38387490413869084560539692),(1354,468430992404308006),(1355,16711999704),(1356,8781695141208258961583),(1357,972869339471618183),(1358,972875386785570949),(1359,12953510048),(1360,1139514066797895748),(1361,1013428677844263072),(1362,609136019573621941037767655577),(1363,9076870067985173766183),(1364,9076838540034976899143),(1365,105011884302430),(1366,1107986125592780823),(1367,869299193432563872),(1368,2056380),(1369,16980345020),(1370,1139514065522671684),(1371,1040432131183132807),(1372,1040435979809603759),(1373,3837386685925653004295),(1374,572025877857533981),(1375,896273507364388902),(1376,1148524020133937318),(1377,9076811516241478590614),(1378,12617588869),(1379,105014636109975),(1380,139105000005820),(1381,56630687973398),(1382,105015374389413),(1383,12953551008),(1384,4649079455616703496238),(1385,15235252388),(1386,9408947490108965699750),(1387,140204511650014),(1388,1859748),(1389,9408965512751396298927),(1390,1040457422433992870),(1391,468418346275381265),(1392,9076667379610442653856),(1393,140203236270257),(1394,1130533264211607716),(1395,495453140528324646),(1396,1144049558168723606),(1397,9298023808193663434908),(1398,15369388165),(1399,1108016912255041711),(1400,140204712632503),(1401,135252212572310),(1402,1139548706716352662),(1403,495453140528439334),(1404,127006345191574),(1405,117659959222405),(1406,140200014872726),(1407,8117414159882596360325),(1408,468430992873930790),(1409,56631627538470),(1410,1139540462862303355),(1411,1139531664621674661),(1412,140200686051478),(1413,1148553160883183793),(1414,136901949841543),(1415,1139534415280120018),(1416,139101174472878),(1417,1148553160883159219),(1418,9076870068535266418886),(1419,972894631594369157),(1420,69827377872958),(1421,9297978754048064987190),(1422,1148553159809417388),(1423,9298194926832661831741),(1424,16980123808),(1425,117659757895814),(1426,125355601207437),(1427,136901949841558),(1428,16712007863),(1429,118211795779737),(1430,2023612),(1431,77078356160941473930887350),(1432,1787976885586771972),(1433,1787980734951243780),(1434,1144039658134085701),(1435,824242854582960260),(1436,8412706206641659936900),(1437,12282306693),(1438,1144039658134380649),(1439,15301812329),(1440,1026920778719633462),(1441,1013431976714764495),(1442,1148541614803321039),(1443,1148524019664150688),(1444,120960574963781),(1445,7047444454062500708488),(1446,8412706184648608448669),(1447,468430992672219143),(1448,16980222109),(1449,6936444201607549853764),(1450,9076766473646993752159),(1451,31131979875570177766735876),(1452,1148557009710989502),(1453,1540283),(1454,869298093987987519),(1455,9261373529272213880982),(1456,563007134804648013),(1457,105559626096665),(1458,29319771904421380357472300),(1459,140203236507838),(1460,37782769240639187515318308),(1461,3837386676580274069545),(1462,572024230267854903),(1463,3173083187703512612868),(1464,122604070346814),(1465,279253416822448153),(1466,15053106169631457525836),(1467,15089819488501457166344),(1468,9297978721614351212598),(1469,15089819488502061203481),(1470,53332421550148),(1471,34088551628819),(1472,34088551653395),(1473,544992186538844167),(1474,572010485097168925),(1475,572010485097603104),(1476,5963285945831363328468749115490310),(1477,1148557008100319422),(1478,106115690905654),(1479,1148540514956067020),(1480,45633893752854),(1481,139102986404027),(1482,4575067281746162974748),(1483,378317763069919236),(1484,125358017388709),(1485,105011884277854),(1486,130307430326437),(1487,3837386691973973729321),(1488,139103053717710),(1489,222653050986502),(1490,69822679752751),(1491,468429892288643080),(1492,454910296977645593),(1493,85768416796697),(1494,1139536614571098140),(1495,106113677893648),(1496,120960709206212),(1497,968374535333232772),(1498,563003285440167968),(1499,5719941592802475300182913255178263),(1500,2361457992901016780828),(1501,69826370846779),(1502,12953510062),(1503,9408974506756511072358),(1504,175375997321260),(1505,4648867771589467684908),(1506,4648867771589669011500),(1507,68916889244808477129572509),(1508,486445941273698340),(1509,68725651284027),(1510,68725651234845),(1511,436899746759057433),(1512,9408965508355497582782),(1513,69827176046639),(1514,4612154448318535409705),(1515,139104060145790),(1516,563016480653541461),(1517,17114833069),(1518,8707800048278948495422),(1519,954842292349993041),(1520,7932919676104843198518),(1521,3542180230654153293840),(1522,139103053717532),(1523,1148557009106772159),(1524,10469679129),(1525,869278299422949400),(1526,572024229395554336),(1527,1837529677708247086),(1528,279253416017141785),(1529,4575283472122811891761),(1530,1148544911525994671),(1531,76170591758970140204089500),(1532,4575283472122610548785),(1533,30239858483222),(1534,1148557009711014095),(1535,572025876515348512),(1536,167679415926828),(1537,2361444477154332344336),(1538,486445941138989061),(1539,314456114820962973672685223952),(1540,247725470584791078),(1541,1639378441399271473),(1542,178671847522308),(1543,102266461061265),(1544,12953436324),(1545,1819489987478298665),(1546,68726725025851),(1547,12616884261),(1548,2324532975707915386898),(1549,20771662115917615945649282286008549382),(1550,32946549363266367393218604),(1551,571992890025566240),(1552,9076843046387410460847),(1553,3837386691975785865248),(1554,869298094457880751),(1555,2056356),(1556,563007134804615245),(1557,292764215503298592),(1558,106115556671516),(1559,16980123831),(1560,121332028120386471392262094857),(1561,103912372674652),(1562,105007051849766),(1563,11732696752056584101934),(1564,1148545463832150192),(1565,486445941273698372),(1566,5030646715912979893412611723821206),(1567,1783495277937418316),(1568,9408947493957323702462),(1569,1783478784793124940),(1570,139101174423716),(1571,468429892825489444),(1572,48855051566222284086330003947964645380),(1573,9408965512753543831724),(1574,140204712902839),(1575,9076798001594171441302),(1576,14905261979072094126109),(1577,563017030409134125),(1578,3173159765939943784452),(1579,314465183056012789434441646124),(1580,50583642480708),(1581,1139540462862303419),(1582,1148553159809441964),(1583,468429891281420293),(1584,468430992873914404),(1585,12953510045),(1586,3837386668332527419400),(1587,34088820334614),(1588,4990022472863264961743147158880390),(1589,999917878961684551),(1590,999917878961037335),(1591,68915708495538681137045658),(1592,131407143452876),(1593,1026939476592181380),(1594,1144051207436165270),(1595,139103590383803),(1596,4990037330259578008139171506864280),(1597,7674633752568625479820),(1598,572025878461554743),(1599,139104999653550),(1600,1108012515215138985),(1601,609133602681357536392912240786),(1602,108308875231240),(1603,3837138965954975301639),(1604,121502545199136),(1605,68726725247067),(1606,563017030140698653),(1607,1824027674583752780),(1608,14646962510098753191940),(1609,3837386668332997222436),(1610,8523395679932774531204),(1611,139103321751709),(1612,34088820334630),(1613,69827377872990),(1614,140204712829133),(1615,53332018831392),(1616,572024777003687974),(1617,139105066926284),(1618,17114833079),(1619,11946803357),(1620,364830604627484694),(1621,31435871794158843363450912),(1622,563007134804754509),(1623,130307430326404),(1624,68726255427661),(1625,463901001544548359),(1626,468430992672694351),(1627,1765480330611507246),(1628,1458213),(1629,7674638256168252850309),(1630,9408902454662783434928),(1631,9076653868811560542377),(1632,130300517253180),(1633,126451958227045),(1634,1148538315999994054),(1635,1315111017260556292),(1636,42374132388109497791028127430919815206),(1637,131407076188294),(1638,123709890928846),(1639,119859250946199),(1640,16711868569),(1641,53332622442513),(1642,53332622385169),(1643,571992890830938144),(1644,104465885880343),(1645,140200686117024),(1646,1148557009173799084),(1647,122601385640006),(1648,136904298651801),(1649,1139534415280120004),(1650,139105000005852),(1651,2109586026038902795505747154321414),(1652,123709689569486),(1653,140204444491929),(1654,9076770962401871995015),(1655,1067410293070250052),(1656,74357129233564152391721113),(1657,1148557009710751934),(1658,972865490711093381),(1659,609136020532996765652402487430),(1660,9187514495383337353363),(1661,16711983320),(1662,1148524020469432480),(1663,140200686092448),(1664,126455112474729),(1665,1049447026616762533),(1666,118757994471559),(1667,127558718357668),(1668,125356607864964),(1669,55312193634059060834254911),(1670,55313042283380487756718167),(1671,127558718603437),(1672,1062977070912282788),(1673,56631157776469),(1674,9076770979996407218326),(1675,140204713099457),(1676,1035953266741813289),(1677,74357424264358147099312296),(1678,17114800357),(1679,1148557007496118429),(1680,1148557007496159389),(1681,1842020078028251140),(1682,28413077566733106960080900),(1683,310372082434192039442726693099614952890508),(1684,1148539963052540076),(1685,1121524414615453849),(1686,468430992874053668),(1687,123709823836373),(1688,1035925232349929606),(1689,9187527981989809660036),(1690,1139540463198052540),(1691,125906363719837),(1692,7969961830873688367239),(1693,563003285842878496),(1694,563000535318634528),(1695,140200685994144),(1696,9224480049372071608498),(1697,8302034753247350628505),(1698,13221986438),(1699,140202632265903),(1700,1013430876733325465),(1701,1013431976714305681),(1702,15369470121),(1703,123709689569484),(1704,1148548761964372158),(1705,140202833731774),(1706,8523368657784919343254),(1707,9335178530960543547549),(1708,5608377720136915976216),(1709,9076770979996205965462),(1710,118761551708365),(1711,9408879927867479834831),(1712,436884902143926289),(1713,572025878327336989),(1714,1013428677710028996),(1715,9076798002144061571207),(1716,8191327264457945718919),(1717,136904768684247),(1718,17593863946257),(1719,4686035998007800373303),(1720,8560081976655523029127),(1721,1139528917520195737),(1722,121506840191070),(1723,1139534415078588569),(1724,1130525566757953671),(1725,292768064666312729),(1726,125907034775709),(1727,1062977069368484009),(1728,139101174309024),(1729,118207835979923),(1730,118207836004499),(1731,9408852908468806017232),(1732,120960776315027),(1733,8560158541147924627616),(1734,1071986467646464175),(1735,8302007728900203028615),(1736,1044962122512498852),(1737,972865490710093833),(1738,571992890830938160),(1739,9408852908469007302810),(1740,140201759989950),(1741,16711876777),(1742,571992890495352854),(1743,572025878730129458),(1744,9076798003793396162695),(1745,7563957791726800871560),(1746,139103590686877),(1747,6198790622437203173461),(1748,2597141),(1749,6936696433977169420421),(1750,1062977069301235887),(1751,1117020816129425449),(1752,436884902144081949),(1753,1148545462288638128),(1754,609136020754362200886062203014),(1755,139644487065687),(1756,139104999415901),(1757,563003285440184388),(1758,120960709206169),(1759,9076798003793396162710),(1760,1013428673951506582),(1761,1648386740299874343),(1762,136905708183705),(1763,1148557009039925461),(1764,1040432131183288470),(1765,8781713156154913759408),(1766,30829748465705265861550086),(1767,1159769434372683774309373998106337870881112070),(1768,15369429161),(1769,423386197419933718),(1770,1013422626637562001),(1771,1121531562716487833),(1772,12617998500),(1773,125906699378857),(1774,127005338443912),(1775,1040435979809603750),(1776,47834460635158),(1777,9408911461862038323398),(1778,1139516818797805592),(1779,1148545463832068262),(1780,38386715538020300621275180),(1781,139100905013276),(1782,1040457421293019305),(1783,79171347292193),(1784,83569393803297),(1785,9335115471767049961629),(1786,563003285440069692),(1787,423386197889835033),(1788,1139548159443722414),(1789,8302034750497363517593),(1790,8449626711987856973988),(1791,563000534983090213),(1792,391858251249369095),(1793,56630687997974),(1794,9076667379610442653865),(1795,1121513419298078873),(1796,121504558719036),(1797,7859258839086102732925),(1798,864773600283459638),(1799,9408852905718818726041),(1800,562985691710226461),(1801,562985691710201881),(1802,631424986976139899957829845014),(1803,140204712763580),(1804,1139534415213011097),(1805,1728676),(1806,140204712976574),(1807,490949539357368390),(1808,1044931882184417446),(1809,125358017388679),(1810,16712122537),(1811,631423777755100336306609701014),(1812,140200686117053),(1813,2023588),(1814,1121523864859607193),(1815,572025879535558743),(1816,15053115173532311601228),(1817,125907034923177),(1818,436900847076040773),(1819,824251651280019591),(1820,1040437628137422984),(1821,84023517582450822507331602),(1822,572011034853392434),(1823,4685909891720273322016),(1824,972870438983245957),(1825,116561924366501),(1826,1139538264174731440),(1827,1013431976445812881),(1828,139103322169557),(1829,1148553159809417339),(1830,544992186539229222),(1831,544996034964398118),(1832,544994935452770340),(1833,15101280465),(1834,292768063391211537),(1835,1139516820879155369),(1836,1837521980522930254),(1837,16980287645),(1838,31435871794148946349441060),(1839,314469716896762211421487816748),(1840,15053092659383337893938),(1841,3837386660635610390535),(1842,423386199433338905),(1843,16980336797),(1844,55531511930965),(1845,139101979844796),(1846,121510263562405),(1847,9335174025162966974676),(1848,56630687506451),(1849,16711606441),(1850,121332028120386467543837097988),(1851,33539064520742),(1852,3837386668333064380454),(1853,1049457474729033893),(1854,761192459464155268),(1855,495453140528414807),(1856,495453140528439383),(1857,66498778860206049009991750),(1858,9408965501757622247602),(1859,9408979012556504359090),(1860,16980345005),(1861,1139534415615705294),(1862,139103322218702),(1863,1148541614467260561),(1864,423386199231766547),(1865,572025878461669447),(1866,4649011904371877331020),(1867,9408839397120100843670),(1868,47832447107091),(1869,563017029335531597),(1870,126113984913915908),(1871,1315106070062211076),(1872,831924723608170158329017245737),(1873,1747451633954234372),(1874,972895727750684819),(1875,423386197419933721),(1876,1013427027099984008),(1877,139652338819167),(1878,999917878961823879),(1879,999917878961578119),(1880,85770296369245),(1881,702630267856863264),(1882,572017629976780822),(1883,38386900045993434027507756),(1884,544991085618315332),(1885,124809335447748),(1886,53332622811168),(1887,977398225181523992),(1888,1121532109115932726),(1889,30829305680793252013326340),(1890,8486529194685113376822),(1891,1071983720276615337),(1892,572017632325853246),(1893,27203819656181702929203204),(1894,14905261978522136944672),(1895,103365099987078),(1896,4058752127205888016406),(1897,463926292795285545),(1898,76473265962750964663812252),(1899,71939646596761015184359593),(1900,69824827506767),(1901,126113985249460228),(1902,1783478785128718412),(1903,1648378493358686257),(1904,77078245480485829779841196),(1905,27203967239140392348729348),(1906,9371909829592087273534),(1907,117661570228361),(1908,9076870067985376362662),(1909,9076870068535266394247),(1910,4095641109555126394930),(1911,3837386668332997222408),(1912,4685972946511357853718),(1913,1148555359906750654),(1914,1071984270166507591),(1915,4827785482278566801817606686490711),(1916,3210048751038498021398),(1917,14647264289761727758386),(1918,423386199232012307),(1919,121502545084448),(1920,4685909891719199383577),(1921,28110661603826625218134020),(1922,572008833883758630),(1923,391851654649405465),(1924,121501739794500),(1925,135252682399910),(1926,38387232159450402621153321),(1927,299612623073587295913683378214),(1928,468429893160902701),(1929,572013783833829438),(1930,436884902143983641),(1931,38387232159441056772317225),(1932,309512213530320782689804173358),(1933,25993934493259411985842180),(1934,68726725238869),(1935,1004372540053184550),(1936,463904850170945558),(1937,468400752277356569),(1938,126457663250599),(1939,69827377856572),(1940,162179173105668),(1941,2109625644049131880372248789434372),(1942,2576175538225075449395465706487852),(1943,126457663250575),(1944,563016480653582421),(1945,572024229798355023),(1946,30226244885681618611650564),(1947,68725584339012),(1948,68726255476821),(1949,69825901322327),(1950,3837377666631099293704),(1951,48851583274180361919220573648344784919),(1952,3837377684775725506565),(1953,4464575992130506661895),(1954,468427692728123400),(1955,3837377684776531107872),(1956,69826370871355),(1957,1842033274382549031),(1958,468418346275381273),(1959,143617668984422448746939432964),(1960,68726725271643),(1961,140203706269759),(1962,117661570228375),(1963,5719941592802475300182913255178258),(1964,468429891953074246),(1965,391843405828792327),(1966,30829748429675369062522886),(1967,1819524072808636460),(1968,9408695262138332397718),(1969,563017029469773901),(1970,8523409194030192042134),(1971,91813382119446),(1972,1071986468787191953),(1973,554003234286264358),(1974,463918594066292755),(1975,3837386689776091324457),(1976,240189082819664412155060797484),(1977,14647106637931078631428),(1978,468430991934283783),(1979,972883632921452694),(1980,9076798001593164652694),(1981,309515538334588153195650924548),(1982,319770968316895236),(1983,3468379745756100362244),(1984,468429889805295621),(1985,35738289045533),(1986,427889798859579414),(1987,14499388562457818710020),(1988,1837518131695304773),(1989,123616465476733266517180420),(1990,123315119465542951681663035),(1991,140204712976606),(1992,1751952487889862727),(1993,980486898272281048092235907116),(1994,67133437463520789185177407016944410668),(1995,549962109153704292830125639209693422665772),(1996,68725651497020),(1997,68725584339004),(1998,16980345006),(1999,5756059760215013638172),(2000,16980123702),(2001,16979066934),(2002,123315119501576697106964502),(2003,727940178934492589958258294790),(2004,58337681383410466793963548),(2005,1013431426824650909),(2006,123709890871453),(2007,3837242545447534395399),(2008,66497044965358802573688855),(2009,68010268698589099993858064),(2010,66498041314734712009228384),(2011,1148541615004565708),(2012,2109623168774586130575837817257988),(2013,1783494178157273166),(2014,10883822211064196644870),(2015,2089311044680134223620899460161575),(2016,1144053402029178908),(2017,441397847553171506),(2018,9076667379610442629270),(2019,57177826205701),(2020,563009333223710749),(2021,140200014823574),(2022,9297906693159586332726),(2023,123705863905296),(2024,140204712886300),(2025,139103321989273),(2026,50512286591066231371096169223242743816),(2027,292768064599228445),(2028,243207575561093124),(2029,3468379745757845192708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec05d817d1b9d 0x373e46a84670932 0x73a7eec1f11fa9 0xedc1dd83f10ec6) (w 0x21344ab88189fbf 0x36400e848509de 0x37c137817d1fb6 0x255e6e788d508ce)) (q (w 0x1b2a6e7c6cd0b79 0x166c42b4fdb880a 0x12126e7cac91b9e 0x3f860fd83d909f2) (w 0x1eea7f1c4f9138d 0xbbc3334fe586de 0x3f9e482811c85df 0x199c0bf812f0295))) (q (q (w 0x2a416682cb06f6 0x12141ec83d507da 0x8c410a809709f2 0x1c747f081a3045e) (w 0x1d5438287450e76 0x1aac4b140978e12 0xfb416586671826 0x1eec24283d9072a)) (q (w 0x1efc04b875506de 0x3dfc1db87090776 0x235407580ed0932 0x2a6233817d12ae) (w 0x8a4115817f0295 0x4bc355876904ee 0xfb40dd82cb0cce 0x12141ec839512c6)))) (q (q (q (w 0x1efc04b80a909f2 0x12647bf83b70776 0x1c143a2873b08ce 0x5f407587090eaa) (w 0x25e4ab88d501da 0x119c7cd86a30281 0xedc7f140a98a1a 0x197c361412f88ce)) (q (w 0x3dfc09780968283 0x126407680eb02fa 0x25e4ab88d508ce 0x25c00e8fe50909) (w 0x3ed4426414b88ce 0x3640be8d590296 0x12142778fc704e6 0x119c1378097003a))) (q (q (w 0x1a94750876e8297 0xfc43c086670f6e 0x52c7dd84f70f66 0x3f1c1db83e907fe) (w 0x70c0dd801d090a 0x6c00981f70596 0x255c46a8499012e 0x9fc18d414b88ce)) (q (w 0x1e343dc82f508a6 0x2fcc3f387e509aa 0x5fe11686170f4e 0x1b04490873f176d) (w 0xfa40bf8f3916ea 0x8b42338485076e 0x3d046028c470cb6 0x6ec16682cb0296))))) (q (q (q (q (w 0x3f1c06c81f7090a 0x25c009801d0036 0x119c4ab88d50932 0x199c1758ecc812f) (w 0x264446687ab0ae6 0x3ec416583b707d2 0x6c0fb84990372 0x119c46a8f7f0026)) (q (w 0x13c4277826f02fa 0x25c28084ff09fa 0x60c422414b8906 0x30b45f58391156a) (w 0x7ec1398467109a 0x5f47bf80130036 0x140427f814b0906 0x23fa0a5c26f012e))) (q (q (w 0x38d424c417f925e 0x25c115c467090a 0x747be414b8296 0x119c46a84850932) (w 0x9be27f89c68463 0xbd418d83770af1 0x1e340e782cd0182 0x1f7c3f387370eb2)) (q (w 0x2fe460587a70842 0x165c11682510076 0x30140fb86630cb6 0x4c00d8f811e82) (w 0x13c427e85011efe 0x23540a5809702fa 0x52c4e384670932 0x2a476541cf88ce)))) (q (q (q (w 0x121411885750746 0xec0e784ff1962 0x119c46a80bb0932 0x25e0a5809702fa) (w 0x216c054c8fd10a9 0xe541de89628297 0x3eba13bc49d039f 0xc40fb431b806a)) (q (w 0xc6e18d849d0072 0x1272229ca510195 0x153c7c444d581d6 0x1b7473044f18a9a) (w 0x15ce16982d10386 0x121230bc6351de5 0x14b445746ab872a 0x1bcc34386d31082))) (q (q (w 0x304c643471d8d5e 0x1cee3d5892100ba 0x7e43ef82750e0d 0x127401880390c2a) (w 0xf9a39dc73b084e 0x108c24e87598062 0x101430a47b7884e 0x136433347b98d96)) (q (w 0x166c31a8ee88f77 0xd8437948ff8d0e 0x101439d49578d16 0x119c5e58f9b0d96) (w 0x109c077849c8e77 0xef402e83e494a3 0x18543d987e296eb 0x3d5a5dbc6670d8a)))))) (q (q (q (q (q (w 0x70c2e84bf386a6 0x2b2c1ec8c4897f3 0x12b47d34c49893a 0x9fc0b48358990f) (w 0x35663cf875486b3 0x1741f680390939 0x1eac3aa83bd1c6b 0x2172730c0010f6e)) (q (w 0x13bc42a8ea191fa 0x287c4ba8afc9d97 0x21fc46482ad15da 0xfe2774c82d1176) (w 0x3dfe28c852917fa 0x2ec3aa87611891 0x1c04673849c9893 0x212a673c01d08ce))) (q (q (w 0x21747748f89989a 0x31246734faf8a82 0x741ca8e610f56 0x19c42db4c4988ce) (w 0x15342a78c489f63 0x3f8606884f89f6b 0xafc0cd831b1062 0x1214156846712e2)) (q (w 0x153c7da884b08ce 0x32e418d4faf9f5e 0x5f47d7885a9973 0x1b743334faf812e) (w 0x3ed62fd85b68dbb 0x22f4461859b0c32 0x10b45fc80a91fc7 0x3ac5bf4fe5884e)))) (q (q (q (w 0x1b7615386dd16ff 0x1c3400f801703ed 0x4c1f44fe99d32 0x22d47e988909fd7) (w 0x33fa7f7c82f1fdb 0x19bc5ac4cff8322 0x1894196835d057a 0x33fa7f8c8ad110e)) (q (w 0x23fc4604ff3865a 0xfb27fac1b90386 0x3b40e0849d006a 0x373a3a7c74f0dfe) (w 0x304c0fd88550336 0x1c243da8667054a 0x1abc00e83930e1a 0x3fde06888309b9f))) (q (q (w 0x1abc4b380a91b9e 0xf642338acb077a 0x125c5658fe310a6 0x373e26c839308ce) (w 0x18ac3318c350de9 0x3f8e0e18bf90b9e 0x21542de866b165d 0x66c16083250d9a)) (q (w 0xa941658c1303e6 0x1ed405486670546 0xe4c1b782c51fc6 0x7405d87090e1a) (w 0x127407680970a82 0x13646e7885d08ce 0xe5474a40a9812e 0x214a054c0970152))))) (q (q (q (q (w 0x2a420f8fe51d1a 0x2a604b8faf0726 0x119c0548ecb0909 0xb540e0870c8153) (w 0x16f61a38b7f1f4a 0x3e0c13a82791f2d 0x3b40fe87050e12 0x743a787eb0b7a)) (q (w 0x3c341a38b7f08ce 0x3f1c13c87648b7b 0x3f843188e9d0fd6 0x3ad415281c10376) (w 0x373e1a382d105aa 0x5260a4814506f9 0x2e543a3817906f9 0x1ecc33386a90436))) (q (q (w 0x9e413f82cb1f26 0x6c7e381f704ea 0x373c0a481fd0026 0x2dfc78685bd090a) (w 0x1d1e233854f068e 0x3ebc3a380a910b5 0x222a054c17d012e 0x23fc3a3c8291fe6)) (q (w 0x6e47f78ff110aa 0xf6437d874d07da 0x1c72765c541077a 0x3445bf833f1bd6) (w 0x3fbc00e85411d96 0x1c7623384971596 0x3f8c4298f8f0e8d 0x1c767f785410e3a)))) (q (q (q (w 0x1eaa3a3c59b1f69 0x73c36e87bf072a 0x1c742a7854d08ce 0x1214277817e8f7f) (w 0x119c7f7871d0d5e 0x25c35d8faf0152 0x3faa0bfc1e902fa 0x1e0c0fe871d87fe)) (q (w 0x3b405d86bb09f2 0x3e4e1ff83e29d97 0x153c2a68ecb0939 0x3ebc242809702fe) (w 0x3b2e23381e90d76 0x3a727cbc2a50ccd 0x2dd47f087830e3a 0x12140bf854f0a9a))) (q (q (w 0x5f404b86bb08ce 0x7b411b471d83d2 0x1dbc18b83e903de 0x102420383ff0f1a) (w 0x1e0c2b981bb0696 0x34405e8e9916fe 0x153c2a680a90e3a 0x1aec7d7848502fe)) (q (w 0x25c765849708ce 0x2ec77141ef83d2 0x1efc24e80ed003a 0x5f47d7846703de) (w 0x153c2a686bb0152 0x7be0f4809702fe 0x2aec7f484f102fd 0x3ebc04b81ef0386))))))) (q (q (q (q (q (q (w 0x3c0a11bc1e90d76 0x2aec11b848500ca 0x153c0f781c31d32 0x5f404b846702fe) (w 0x5fe0f486bb1f5e 0x5fc2a185471dc5 0x7be0f4801d012e 0x119c0f780ed04ed)) (q (w 0x5fc2a186bb1f5e 0x199a0f7c1e9012e 0xbbc4c84237986e 0x2dfc24e8395119a) (w 0x119c0f780eb017a 0x150c2a486bb1f5e 0x7be0f4809702fe 0x18cc331825b059d))) (q (q (w 0xbbe0e18bf90b9e 0x36a18bcbad10a9 0xc5a204ce9900ca 0x7bc24284ef0a02) (w 0x25c0bf854908ce 0x1f0c1f8417f83d2 0x7474e870d02da 0xc5e1528fc283df)) (q (w 0x6ec05e823716fd 0x1e6400e8fe90e1a 0xfc476e87b31cc2 0xe542a185490a8e) (w 0x8de0f4809708ce 0x13c639287530345 0x151c0be82371891 0x8de0f480970a86)))) (q (q (q (w 0x216a2b9c2330345 0x5fc23382371b76 0x18547e4876a846f 0x1c9c3f3866701b6) (w 0x1d5c3a982270b32 0xfb40fc874d0eaa 0xef402e849d0072 0x166600e831b000a)) (q (w 0x1edc2cc84d91891 0x3ebc04b817d08ce 0x3ee22ccc48303d2 0x2f424e866707b2) (w 0x5f42338ce70176 0x312426c801d03d2 0x16640f4817d012e 0x1c747ec8f848e3b))) (q (q (w 0x5f400e80970b32 0x16661ca846703d2 0x1dec3a984271c69 0x406d871f0e4a) (w 0x367c74a471d800a 0x127405e8427119a 0x29423b5cfd91d3a 0x1d6c3b087810e16)) (q (w 0xc009801b1f4e 0x25d2385c71d0ed6 0x207c1568e0d15da 0x1424385476190e2) (w 0x1664242850d09a2 0x25c0be84671f5e 0x12723b5c23703d2 0x1ede23380ed077a))))) (q (q (q (q (w 0x1b0c7cd82350c29 0xfc40f4809709b2 0x1efe3db870d0fce 0x15c4268fe71031) (w 0x109c24e80df134a 0x5f423380d10f7e 0x1dac11b81e9012e 0x1b223dfc01d0906)) (q (w 0xd5410b82e70c2a 0x1ed43d987990fc6 0x1b2674a84d90cce 0x25fc4e582351bd1) (w 0x2dfc0dd86c90a9a 0x1edc74e80bd1d32 0x1efc0fe849d084e 0x7a40be809708ce))) (q (q (w 0x74241876b046e 0x1b261ca817f10b6 0x216a3dbc8ff115d 0x1efe2688e950a12) (w 0xb1c7e38edf0dc5 0x1fcc36e86671d3a 0x10243d587b30382 0x14342848fbb0e52)) (q (w 0x5f423387d30d42 0xb1e0f4809709a2 0x7a404b87bf10b6 0x1b24242823702fe) (w 0xf8a11bc4670ed6 0x8dc21384230d92 0x3e5a11bc1e9012e 0xc4c30a46c98d4a)))) (q (q (q (w 0x2d3c32d86c30d8e 0x1dec3868acb0fbe 0x50c36546dd87e2 0x1b741fe84050af6) (w 0x25c2a1854701a2 0x36ec00e84ff03d2 0x2ec06d46dd88ce 0x741f887291596)) (q (w 0x1d863b088888ed7 0xc6c1e187531d3d 0x119c06d8e9d0e4a 0x7ca1e1c1e902fa) (w 0xb0c1c3819b04e6 0x6e41568fa88ea7 0x2e3454687531102 0xc141e18f6d0ec2))) (q (q (w 0x10142bd86cb02c2 0x7436e876b07fa 0x5f423384ff1b76 0x150c2a48547046e) (w 0x5fc42d81e9012e 0x1d4e509881c8dbb 0x212a3b0c9051031 0x5f44268761153e)) (q (w 0xbba36ec6dd03d2 0x1fac1dd8bf9085a 0x25c38687d30e9e 0x3a6455d81e900ca) (w 0x119c36e82370386 0x312211bc17f10b6 0x25c2a1854702fa 0xbbe2338dbb03d2)))))) (q (q (q (q (q (w 0xc440f78d3d0e75 0x151c0be80d102da 0x8dc27f80970a86 0x1b762338dbb03d2) (w 0x7ba39dcf6d0785 0x1efe5bf82d50382 0xc3c0fd85730d95 0x24843a88c1307b2)) (q (w 0x150c2a38edd0f56 0xdcc36547c39796 0x1f0c1fe84050af6 0x7f424e87bf068a) (w 0x36ec00e82ef0dba 0x119c2a3854309fe 0x8dc0f4817d012e 0x10147308ce685df))) (q (q (w 0xc442428f9b0d96 0x25c23380d10a1a 0x1b7611b81e902fa 0x1418d84f101b5) (w 0xf0c05d8aca89e3 0x121400e86dd0b32 0x109c74a43c388ce 0x119c76d8599893a)) (q (w 0x25c26882ef02fa 0x1cb23e1c50903d2 0x109c24e80ef0faa 0x3f1c13a82790b4a) (w 0x142438e87c30006 0x25c23383c309a2 0xbbc11b81e902fa 0xb340f943c38dba)))) (q (q (q (w 0x1d3460985731f06 0x109c37d8709093a 0x1f2c32f85531c02 0x1d3c7cd86c70d96) (w 0x3642868bcd0622 0x7a404b846701a2 0x15ce1e182ef046e 0x1f343d987bb0aa5)) (q (w 0x3a640dd821b0ed2 0x109c2788e9d017a 0x3a5210dc1fd093a 0xc3c7cd86cb080a) (w 0x1cec5e582ef0436 0x740fe849d084e 0xf0c0be8573090a 0x7a404b8467046e))) (q (q (w 0x119c0fe85988437 0x13442b983c305de 0x86c28481e9012e 0x1afc77d876889e3) (w 0x1d2460946bf8612 0x2edc1be86a502f2 0x127416582cd0d7e 0x9fc0e185a5084e)) (q (w 0x3f1c032827504f2 0x15cc10d850909e2 0x7a40be809708ce 0x86e1e182ef046e) (w 0x1c2c38e8edb1595 0xbbc36e86a11ec6 0x5f410d84670a9a 0x16921e1c1e9012e))))) (q (q (q (q (w 0xf0c7e3827504f2 0x5f42338c49090a 0x25c2a7854d05de 0x8dc10d86a11ec6) (w 0x1212177c6dd03d2 0xbbc2de8f0d058e 0x25c233821b0a9e 0x5e210dc23703d2)) (q (w 0xd143b642c780d2 0x34473081ee85df 0x14042bd848507fa 0x151c0be846702da) (w 0x86c05480970a86 0x26420f7c23703d2 0x12742a481cf017a 0x740fe87bf0682))) (q (q (w 0x151c233848503de 0x5f405480970a86 0x8dc0f4821b1f5e 0xf0e2338485072a) (w 0x10244648ff51175 0x7bc1e18e590e52 0x3ebc05485470a92 0x25c0bf82370436)) (q (w 0x1272054c1e902fa 0x2a20bfc1f90062 0x9ba0f7c467138e 0x397210dc0a908ce) (w 0xa0c5c442379f7e 0xf0e2688e9484df 0x2140bd82191fa9 0x1c643bb87450556)))) (q (q (q (w 0x1c7c3928723028e 0xc406d831b03f2 0x127405d8fd90072 0xf0c2138423085e) (w 0x1e4c5f942ab8c26 0x1d6c3ae87390eca 0x198c2cb82511f4e 0x6c7c08f4100ca)) (q (w 0xaac00180010026 0x119c38a86bd0c26 0x1434284809709a2 0x7a40be80a909fe) (w 0x1662001c1ef0906 0x134423382ab8176 0x7bc27f8509012e 0xc40fc43c383d2))) (q (q (w 0x127410c8fdd0072 0x10bc042831502f6 0x1e2c3a284270846 0x1c8c3bd87190eee) (w 0x3a7438f87250e4e 0x16bc0ce83c301b6 0x119c00186c1180a 0x1434284809709a2)) (q (w 0x7a40be80a909fe 0x2c62001c1ef0906 0x2f4c0f9825904ae 0x1a413780858d42) (w 0x1c5430981471f4e 0x864173899e84df 0x1b042d7819d062a 0x2f4333859704de)))))))) (q (q (q (q (q (q (q (w 0x1eac3f986a1000a 0x3d042cb8fa684df 0x36c00080130036 0x1e343bc826f0787) (w 0x153c3e987630e52 0x25c26884670006 0x5f4054850d0a12 0xe0f7848303d2)) (q (w 0x199c15482370ed9 0x165c2d586bd0c26 0x109c0de817e846f 0x1c9c3bd87071826) (w 0x5fe06d8e9d0e3e 0x16a20dec39b0151 0x8de2cb8237028e 0x7cc1bd82571fbd))) (q (q (w 0xaa626882aa84df 0xaae391875d0785 0x3bc0098c870e61 0xdf21e1c31b1d3a) (w 0x9fc0a381791832 0x86418481f90e2a 0x3a740bf80390062 0x23e41e1801b033a)) (q (w 0x3eec213842d093a 0x6f415482ab0e8a 0x2a45b0817d08ce 0xc0f784d10436) (w 0x9ba10cc1e9012e 0x184c3608eb71f2a 0x1eac3f985af010a 0xdfa042c4d10a9e)))) (q (q (q (w 0x304c12c81f9058e 0x1c5437183091242 0x2140ce81471ebe 0x2ec05e849d046e) (w 0x86c2338005037a 0x2d842a787ab0d42 0x1d2c0f784d10152 0x25c0be82190fa6)) (q (w 0x283415581e90006 0x7bc26882190a9e 0x2a45b0817d012e 0x14344e3400383d2) (w 0x2a42338003010b 0x8666f48e948007 0x1274213839b17aa 0x2d8423380eb16fe))) (q (q (w 0x134427f80a90006 0x4b210dc1e9012e 0x7a404b84670432 0x4b6054800316c2) (w 0x1d24053c17b014d 0xa0a0bdc76d1806 0x1cdc3bb8741014e 0x5ec17a80c10e7a)) (q (w 0x108c217849d059a 0x1940dd812d084e 0x3a7400980191f02 0x184c36086630b2e) (w 0x16bc2d6831b0d7a 0x25c26884ff02fa 0x6f40f7821b03d2 0x66054800308ce))))) (q (q (q (q (w 0x36c24e8f910e3d 0x86c00c801b03fa 0x25c23381ef09a2 0xc5b081e902fa) (w 0x143436540198152 0x119c0428018814f 0x3d5c3b240198152 0xdf40bc87430e72)) (q (w 0x4b4213849d059a 0x3e04032827504fe 0xc6c33185971d3a 0x13fc00c817d0b5a) (w 0x14340f4809709a2 0xc23381bd0436 0x1b0405486130d7a 0xa940bf408583de))) (q (q (w 0x184c042801b028e 0x134400c8b6102fa 0x86c28681e9012e 0x2a4001846703de) (w 0xc24187817e8007 0x6f40018715180a 0x7bc268850d0436 0x7a404b817d08ce)) (q (w 0xe00c80a916c2 0xc42682f110b5 0x216a00cc1ef09de 0x3f447e040858006) (w 0x216c0f784ef0a02 0x7a404b85490006 0x3e046058c04825b 0x16bc11a8318828f)))) (q (q (q (w 0xfa45bf81ed0682 0x6f4204814701b6 0x1ca43c687e51d9a 0x15bc27e8e590f56) (w 0x4b40f785010ada 0x5f404b85470a86 0x7a400c80030152 0x51e652884a825b)) (q (w 0x369a0bcc08510ba 0x3fdc382417b83d2 0x25c415f819b0636 0x28341d1884b055a) (w 0x153424283a10a9e 0x2a4233817910b6 0x5fe0f480970006 0x1abc484868b1895))) (q (q (w 0x119c65c8fe083db 0x86664b883483df 0x1e0c623819b132a 0x8de6a588048437) (w 0x3f3c11b82ad03dd 0x86c28587ab06b2 0x2a42a0817b10a6 0x1344277812d0006)) (q (w 0x7a404b854f02fe 0x5e6042801902f2 0x70c3158f531e1d 0x215a0bdc5410bba) (w 0x21742a0817b1f1e 0x2a40428179012e 0x6c623408583d2 0x373c0a4878303fa)))))) (q (q (q (q (q (w 0x3c345bf81bd090a 0x2142a6854f068e 0x119c00c812d02f2 0x2a40f4817d012e) (w 0x18f450740038006 0xcac0c5891c8033 0x25e3008de6810b 0xe22054c0031091)) (q (w 0x283c67e40198032 0x4b669f82850522 0x5e60d586071a0d 0x5ee6dd839310aa) (w 0x30b20becda708ce 0x22ec4168d4d01aa 0x5f67348da702fa 0x20f20bfc5131061))) (q (q (w 0x209406a88ad1afa 0xca43378c5c837b 0x7be0d58d4d057e 0x7bc41f421b904e) (w 0x1504042821b01aa 0x211a0decda7037a 0x22f406a8d4d0656 0x369c73481bd105e)) (q (w 0x744507417d82fa 0xe44148835c837b 0x5ec42d421b8716 0x7bc456417b88ce) (w 0x15040bd8a8d0322 0x5ee734817d0152 0x5f656c83050fb5 0xb0a0bdc17b10b9)))) (q (q (q (w 0x21320bec1ab02fa 0x253c58e417b82f6 0x9dc24241ef8d16 0x255c233884b01d2) (w 0x1aec5f580cf0d5e 0x8de2a0817b0a86 0x2fac06a817f1641 0x8de0bd82370d76)) (q (w 0x11fc06a84c9108d 0x8dc6db88b5105e 0x5ec2a086930926 0x24dc157891a846f) (w 0x9be19682c3057a 0xc841ae891b071d 0x2a213bc21b0662 0x3fb2154c17b04de))) (q (q (w 0x5ec11b82a91b6e 0xabc597417b909a 0x329415e82378cde 0xabc49186f88553) (w 0x3b45fd42ab8cea 0xd145bf837f0e0a 0x2f2c69e876c858f 0x21b442f82c70633)) (q (w 0xb1c18c86f68637 0xe4c18d81791096 0x2d3c0e542c7803a 0xd143b581cc8397) (w 0x36c0028b7f1d32 0x151c76e87230eba 0xc6e0b6801d0a86 0xc641c0825306f9))))) (q (q (q (q (w 0x1c3401a849c8633 0x5cc0678d230226 0x5f4413435988ce 0xe841fe8bcf105a) (w 0xd6440c43a18726 0x150c2a383a107e2 0x5ec2338485003a 0xc16343598152)) (q (w 0x212c18d8467090a 0x151c0018edd0f56 0x5ec23384850a86 0x21e2163c3590212) (w 0xb1a0bec87f02fa 0xb1e2338485072a 0x374418dc9c710a9 0xb1e23380a9058e))) (q (q (w 0x20621acc3fd07e1 0x109c42583a1945e 0x119c16383a39d2a 0xf661ec84848787) (w 0x2152204c467093a 0xdcc16a803d1ef6 0x206406784090226 0x6ac42581fd093a)) (q (w 0x1b1c18283110586 0x119c242801d02f6 0xf0c26c83ef1b4e 0x12142cf86f68787) (w 0x5e445d43ef88ce 0xe4c6d383c307de 0x27a21e1c467090a 0xc42f817d0b3e)))) (q (q (q (w 0x5f623384850726 0xc640b4806d1349 0xc4437d87090e22 0x127405d81fd01da) (w 0x121400e8003084e 0xb5218cc10908ce 0x1c7c01e8707068a 0x1ed21f7c0db1d3a)) (q (w 0xd142d085c70ede 0x2f45bf8e990cce 0xc440fe849d07de 0x13647a88f9b0f5a) (w 0x2f2c0be83191d2a 0x121400e82c702f6 0xf0c42d810908ce 0x5f423386aa82fb))) (q (q (w 0x119c21383a082fb 0xc662fe8d90858f 0xb4c1a285c70399 0x21521d0c49705a2) (w 0x5f40548dd11cd2 0x23e46e18e4c82fb 0x181c30c85be8787 0xe841a086ac87df)) (q (w 0x1405e8b7f093a 0xafa1d0c0db03fa 0xdbc42a81ab046e 0x39a42a080a910ba) (w 0x34a20bdc17d02f6 0xab4001886f143e 0x37444e388bc8813 0x5ec2048c4d08ce))))))) (q (q (q (q (q (q (w 0x2b2a0bdc17d0a82 0x18ac37a417d81da 0x10be4ac88308813 0x136641881811005) (w 0x13c64838947106d 0x13fc2778fd110b5 0x216a289c17b0a02 0x15ce418856d92e2)) (q (w 0x142426884670745 0x5ea1d1c85b02f6 0x3a522ccc6af1b72 0x1664418850b058e) (w 0xe8c0bd84d11096 0x13c442d42c78a26 0xe8c7f583a08747 0x1f343e78721095a))) (q (q (w 0x14241ff84030f96 0xc2338e950aa6 0x4240bd84d109de 0xe8616385131096) (w 0xe8e08e80571349 0x109c6f080df085e 0xe8616385130742 0x1a1c42b88f90295)) (q (w 0x216c47d8325165e 0x37c1d1414b8322 0x52c2338427093a 0x3a54213842d10a6) (w 0x15041d0850d0a16 0x144c0bd84d109de 0xc241be414b858e 0xe860d58318858f)))) (q (q (q (w 0x2d321d1c51310a5 0x20cc0c28d291a6e 0x12b615680031b4e 0x37240dc85d110ad) (w 0x10b46f080df05be 0x14242688e95084e 0x12b4156868b02f6 0x15040bd84ef0a1a)) (q (w 0x13c64a78cbe895b 0xe8c28984ad0295 0x253c508892c8747 0x75c4b044ad86ce) (w 0xe8c0f6885a8a17 0x52c2a0817b09de 0xa2414982228297 0x7b60c5884c82f7))) (q (q (w 0xe8e0c88185106d 0x2172289c1ab13e1 0x19d44b3414b8296 0x168606f88d48b33) (w 0x21322d2cbeb103d 0x399440c45bd9612 0x15dc0b084c48b8f 0x15ac349849308fe)) (q (w 0x28dc22185648d57 0x253c4d146ad96b2 0x235406f86aa8d7b 0x1afe31e86548d57) (w 0x1034192899302f6 0x1abc30f86cf0da2 0x1bde25688ce8dbb 0x251c42d470b8d16))))) (q (q (q (q (w 0x52c11584ef09fe 0x52c11585011062 0x1c4627f885a8457 0x207238ac9b5129d) (w 0x37c2de471994e2 0x52c46a884b0b7b 0x4b238ec14b0b8e 0x1c74054884d120a)) (q (w 0x1c2c418471d8456 0x235406f870b9096 0x1c7c06a8fd88e3f 0x7424c803b1b4e) (w 0x52c46a8467090a 0x369c286870a8e3f 0x216a385c8d501be 0x1c2c42586bd1212))) (q (q (w 0x13bc6d388d501be 0x137a385c14b0e3e 0x171c385471f8d46 0x1a8c4b1470b8296) (w 0xc4436586c7080a 0x42424280bb0462 0x235423384990076 0x1016156850a8463)) (q (w 0x378c6f381ff15b1 0xeec42b86010c6a 0x2a406f811d076a 0x24f20ffc50d085e) (w 0x7fc24c450b84e6 0x7fe11888d508ce 0x5e61c9817913d1 0x1a1c56b8bfd1f6d)))) (q (q (q (w 0x1abc1dd86dd10f6 0xc6442b423190fe 0x119c18d83bb0356 0x121424c83931092) (w 0xc660a5800308ce 0x37c5798df9119d 0x21b446a868b0d5e 0x2302390c00310be)) (q (w 0x3f340dc81d91606 0x1c96084887f1dd2 0x329423382310931 0x13bc39087250e42) (w 0xc6442988d501be 0x52c115871d03fe 0x4bc42a42318e16 0x1abc4b38ce51062))) (q (q (w 0x3b424c885b09de 0x214c11888d501d6 0x1c7438581ff08ce 0x4be18c814b0456) (w 0x180431a82930ca1 0x7fe18288fa8297 0x211a097c12f10b9 0x18043f7422b8a02)) (q (w 0x3722118cdc90cf2 0x95c0e64319855a 0x20b2385ce9916fe 0x1c8640f871d9bca) (w 0x3af4691842107e1 0x42c06b8579170e 0x235440c87258a92 0x119c09789970a92)))))) (q (q (q (q (q (w 0x1cc65988a0c8e4f 0x33c7b1854f0a9a 0x1cde350881901ae 0x348c3e94739825e) (w 0x35c39c849d0e77 0x1ce609784671032 0x150442984c910b5 0x132459088448993)) (q (w 0x1d8459044c982fe 0x11fc26480d5105a 0x16662cc82bc8993 0x223c06a8deb106e) (w 0x13262648887103e 0x216a39ecd811059 0x34b442b47419642 0x1c9c39c84c88e87))) (q (q (w 0x1712264c4930d26 0x35c38287931f76 0x235401d80bb1032 0x126435086e10852) (w 0x17162e38467025e 0x1c8406a817f0e81 0x39943b0873c8b8f 0x132439385c50b8e)) (q (w 0x20c2264c84d0152 0x214c18d850d010a 0x20c218dc4671a9a 0xc6c182832b157a) (w 0x216a18dc12f0a92 0x152448285c59b02 0x1c6a18dc31b025e 0x214a2e3cfe10e1a)))) (q (q (q (w 0x2a238dc12f0a92 0x171a18dc4c90636 0x16ba2e3c0d901a2 0xc6c42647218c1e) (w 0x1aac28089128637 0x1aae18d84c9120a 0x1c9e1618203070d 0x25fc27b83bb1311)) (q (w 0x10a412d8727060a 0x3d8c08e84991936 0x234c46a833f01be 0x1aac09784670d42) (w 0x171405484c90636 0xc6e42680a90d56 0x2fba264c68f15e5 0xf42e2c1cd0ec6))) (q (q (w 0x3ad416a85c904b2 0xd1c2a78467093a 0xf92355c003025e 0x3b8a393c39d0026) (w 0x9642e24739873a 0x1b9c78284290b92 0x126401d8003068e 0x1cf609788d508ce)) (q (w 0x1d0606780d70e19 0x16b42d4801b198d 0x1d1641388290b2e 0x119c09787370939) (w 0x1d2e19c8ab48e6f 0x1d3e46089711081 0x25c441f47618632 0x25c4418476b9176))))) (q (q (q (q (w 0x212c40c885b01aa 0x1d043e947378e6e 0x21fa3bbc0e7025e 0x6ac10c477989b6) (w 0x1ce443f877910f2 0x1c6406a852d0672 0x39c3bb887f103a 0x1534054881d01c6)) (q (w 0x1cdc38d812f0a9e 0x1c6e3ab87448433 0x1c6a39cc0d70e75 0xc41387d30736) (w 0x37440978739025e 0x86439b80df0632 0x374442a471b8152 0xdf4174877c8e73))) (q (q (w 0x1d6c36f86db0cce 0x1d3c79f88f90b2e 0x119c08580d50ed6 0x206407184970006) (w 0x8646e883190e36 0x2a418d873701be 0x3a440c4003825e 0xc18d86ab0433)) (q (w 0x272c1cd86148007 0x1eac3f284830f5a 0x178a174c6a11ec6 0x1a3c0ec82db13fa) (w 0x2f4333859510ae 0x25cc18c40bd855a 0x2f406d801110ae 0xed4565884b1c6e)))) (q (q (q (w 0x10bc08486a1093a 0x406d40bd8a92 0x143405e80bb01de 0x2a423382e9090a) (w 0x1cd4394854f0a9a 0xc6c00181090fa6 0x1ce40bc4003825e 0x1d2c43f40bd8736)) (q (w 0x119c2b98179906a 0x127401883e485d3 0x120c1748fe1077a 0xc097854f08ce) (w 0x121405e80a88007 0x7f2001c4670006 0x3b423387270b8e 0x153c00186ab092e))) (q (q (w 0xe097831b0a9a 0xd243978fbb1835 0x43c35088d301de 0x235423384990076) (w 0x96c31840bd825e 0xe7406c82e881df 0x2f424c803b0e02 0x119c76c88d50176)) (q (w 0xc6c0018109025e 0xba61ff83e881b3 0x13dc1f880d71a45 0x12143508f63017a) (w 0x4bc46a84670176 0x37c3b08178817b 0xc64414417988ce 0x2f40bc43ff903a))))))))) (q (q (q (q (q (q (q (q (w 0xec24280bb09f2 0x3b6424c88d50776 0x38f205ec12f08ce 0x73c691877f0f6a) (w 0x2f4071839d0736 0x43c05483bb07fe 0x119c24c803b01be 0x4bc18d800311aa)) (q (w 0xce42cc40a981b2 0xcfc4a68992817b 0xc39e80a881b3 0x3b7c1bd40038636) (w 0x11542c740a98dc6 0x181c30c8fb0825f 0x62c4d6417999ca 0xc6e1028126839f))) (q (q (w 0xe7642180d51055 0xffe0c284c30241 0x10be42380d5105d 0x2062241c00310b1) (w 0x1684574449d97d2 0x20f406a882489f3 0x235439284988ae7 0x3f14574459988ce)) (q (w 0x2ee22d0c2ad143e 0x1aae12d85c7846a 0x29aa36dce05141d 0x1eba38dc6a10622) (w 0x264c530472589fe 0xab436d4727857a 0x1cde77382108db7 0x288a301c603135d)))) (q (q (q (w 0x152446a4739834e 0x1cf631c85da8e77 0x15ea3a2c51b07f1 0x3a40b98a2f1952) (w 0x1d3e0ba8a048e97 0x6614e80190de9 0xa243adc63f0ca9 0xf8a3b0c9930d9a)) (q (w 0x181c2dc47778802 0xce416147798c32 0x2b4c51182228efb 0x84c12e89931bb6) (w 0x130c6cd477f841e 0xb2627f82c88f07 0x1a5a3c5c0791cf9 0x6ac30482bf0cde))) (q (q (w 0xafc3378e248f1b 0x1ece50085b88f27 0x2cba3daca110585 0x19bc1618325065a) (w 0x1a043a147bb857e 0x120c3c9819b1c4a 0x6ac3bf474390aa 0x3a439d477f8f16)) (q (w 0x1e2e3a083f08e77 0x2a823c9c0e91c05 0x2f441f47bf8672 0x1e343a140bd81aa) (w 0xabc48b47438906 0x234a3e1c2bd0586 0x6246a547cd8a92 0xf042a784988f9f))))) (q (q (q (q (w 0x1f5622a87608fa7 0x1dfe3fe86070efd 0x1bd23edc59b0ef1 0x5ec31e821104ca) (w 0xaa615483251326 0x14de20b84e10a6d 0x21343f1c32d1659 0x27e439e47ef9c4a)) (q (w 0x5ec39b486d8446 0x8c415988e5087e 0x1262118c1d91b92 0x18ac2b44737876a) (w 0x233669183f09177 0x173a483ca91001d 0x9740f34917892e 0x24b61dd89de9247))) (q (q (w 0x24de28484f71241 0x2f1249ec30516b9 0x1154773494784ae 0x9b44ea494d8cae) (w 0x86e18f821a92b3 0xe424b0c50d102d 0x86a18fc183063e 0xa141c7421b8306)) (q (w 0x86e0c1821b06c6 0x88a142c3b51175 0x258e36b88bb8c42 0x1de2177c34105dd) (w 0x88a4b9cce50ce2 0x97c11f49918e7a 0x215a11fc3910716 0x19c4564499f8d02)))) (q (q (q (w 0x26962288ade9347 0x17fe2ff8605116d 0x21a2312c62506b9 0xd7467949ad94fa) (w 0x110c5ac49af8662 0x2a824efc6af0de2 0x17fe2ff89fd8736 0xcb453989fd10a9)) (q (w 0x2806426832d165a 0x346a4f1c17113c5 0x3372502c2db13a2 0xc9c19d8a238c7a) (w 0x28042f28696864f 0x28042f4899e8677 0x39bc45b499f8676 0x1a0433585e508fe))) (q (q (w 0x179473788668d03 0x11fc34085f10fde 0x267c19d866b1402 0x1a0606a88408677) (w 0x120a3f7c33b10b1 0x2f9c328433b8676 0x267e57186351c3a 0x6d4500ce6b075d)) (q (w 0x21542fa8848946f 0x29ae32185da94a3 0x24323edc1ab0fb5 0xcb451b45378a6e) (w 0x166c30c85b90b6e 0x28de2f28d0110ce 0x18640d68a010b6d 0x11fc59f859b0ef2)))))) (q (q (q (q (q (w 0x10e42314a018bca 0x19440c8818d081a 0x186448f83910cb2 0x280441488b7053a) (w 0x17e42f98a370bca 0x35c41e74a0188fe 0x3b5c30c8435104e 0x2c4431c86570ca2)) (q (w 0xc8419889f9053a 0x28dc50088570926 0x179423f85f90be6 0x2682198c7ef0676) (w 0x247c56484ef0ce2 0x17b4001433b8c32 0x2a02198c3310fde 0x1cf442b49a19cae))) (q (q (w 0x19c4359836d13a2 0x15dc277892f0cd2 0x58436c80030bca 0xa741c489a1123a) (w 0x2806074884a93a3 0x3546a6827b05e1 0x29c663b878484f7 0x29f60d88a810712)) (q (w 0x9ec196854913a1 0x17e4196847f146e 0x1fbc00185ed0be6 0x9bc45e427b8662) (w 0x17cc51b832d1a9a 0x9ec3f780030bf2 0x52a13dc84d08fe 0x27e4535414b8c42)))) (q (q (q (w 0x88a198c6870446 0x30844b147ef8c72 0x258e36986710d66 0x21724e8c25d0ca1) (w 0x17ac5e44a3792a2 0x2a8631f864e94d7 0x20f24e8c26913a1 0x148436a4ab582ca)) (q (w 0x6e414245218d62 0x1acc6108222850b 0x17ec6884abb8ce2 0x112e2258578957b) (w 0x44a56fc7ab1ebd 0x190c54c4b3180b2 0x2d36274813a9533 0x3a5a5aec05d03f1))) (q (q (w 0x12d452d4b898ac2 0x2ede1568aec94b7 0x1e9a5e4c68f1841 0x17bc77747a7845a) (w 0x2f563458ee0979f 0xaaa11bc2ad046d 0x181473742ab8cde 0x2fbe0e38e7897d3)) (q (w 0x8c2002c0050e15 0xb9c17642318c02 0x12f4336848a85db 0x3a02385ca7b0a4a) (w 0xce45964bf38bd2 0x29cc3358be8980b 0x302e04a884097d3 0xf9260cc9971159))))) (q (q (q (q (w 0x262c4564c1b8776 0x1a5c2f285ff13fa 0x2fa413d8339180a 0x17943a145ff88fe) (w 0x22ea51bca3713fb 0x22ee36986d70d66 0x1d0a602c1ab0ef1 0x10fc7aa47438bd2)) (q (w 0x8c67638ded0462 0x30860b68173102d 0x205a2ccc5490b31 0x5b466b4095812a) (w 0x9ec1b784f8985b 0x214c2498eab0d0a 0x39a43df822a89f3 0x230c59a88bd0be2))) (q (q (w 0x21bc23f8a7f17d2 0x39a43df8a388457 0x21ec43c89e90be2 0x17fc4c58c0a8f7f) (w 0x2fa453f827b0f7e 0x344c4344b3588fe 0x8ac53f8549166a 0x5f43e98fe08457)) (q (w 0x22bc456883d1cd2 0x11fc53f8be90bfe 0x219445a887708ce 0x5f642c84f90456) (w 0x150433f87d11319 0x8ae7338b5111aa 0x8ac0db801103f9 0x465ed813d0efa)))) (q (q (q (w 0x21040fe801b1a59 0xc945ad41fd907e 0x21542808e688457 0x2cbc2a088d503fa) (w 0xdbc53f87bf0022 0x19fc34b85e504f6 0x5f468e822b194a 0x4642988591092)) (q (w 0x57205ec0bd104d 0x1b5c21886b3048a 0x14b44b383391cce 0x48c57d81b682bb) (w 0x19bc3f082bf143e 0x5f62618ce10d32 0x5840b78d4b1001 0x124c0be849c83fb))) (q (q (w 0x2fa2008c01102ba 0x195a008c01108fe 0x55a0aecdf904be 0x4442c417d89d2) (w 0x42218ca370023 0x2fa460c44e98e86 0x119c23f83bb09d2 0x10c4008860310ae)) (q (w 0x13a634088288863 0x259c27487430179 0x1e3453186970cd2 0x27f400884310c06) (w 0x842008c8590022 0xc944c9817b03a2 0x264c3e140bd950a 0x4452880028863))))))) (q (q (q (q (q (q (w 0x219c2f3886889f3 0x17bc45745ff9a32 0xa14373460390ca 0x1a062a489971e0a) (w 0x1d0e30c8f090da9 0x1cde2a087371bc5 0x1cf23c6c3470d01 0x274467287bf8cd2)) (q (w 0xcec242899309de 0x18642cd85b70726 0x179423384f91a02 0x253a19dc0110006) (w 0xcc20a5ce1d0296 0x2b5a198c17b1366 0x217435786350e6e 0x4400185e508ce))) (q (q (w 0x13bc1eb848489f3 0x12641da8c811bf2 0x217470e8ad70a82 0x119c27c866b0ce2) (w 0xf5e008833b0006 0x13e645e85e71185 0xf5c42a8cc30005 0x244445743d78022)) (q (w 0xb8c19f86e68e6f 0x177c2b486790c56 0x265c24d83b501be 0x22b42efc5490d1e) (w 0x1f462f980028f87 0x1f44456878d10f1 0x1e3600185e508ce 0x1e340ec87d10f85)))) (q (q (q (w 0xcec00185e508ce 0xf5e008827b07ae 0x443c6cb3f0005 0x1f462f688b68f87) (w 0x119c24284ef1d41 0x272432c47d38726 0x21ea3f0c38104e6 0x2cec4bc49118bda)) (q (w 0x52c59e4967858a 0x110c27383f892f3 0x2f6c62686dd19ba 0x25e42ce84f91d0e) (w 0x2cf400144e7855a 0x10f477346dd8022 0x124c2188ddd1902 0x1a1c3578ad70676))) (q (q (w 0x24e441846dd8dba 0x25e635784ef0a02 0x20a23a5c4670e95 0xaa24d9c8270bce) (w 0x5d42a0880f00f6 0x195c223857b0aea 0x26cc21882890c7a 0x1cdc76289790e96)) (q (w 0x179427386dd09f2 0x4413d836f0006 0x179c3b542a98676 0x10c64d984e901aa) (w 0x1ec4ba81990989 0x2cec4b880bd0862 0x1a4c23f86bb0926 0xcec13d836f0bca))))) (q (q (q (q (w 0x2f6008800307ae 0x3c144cb85c310ad 0x152405e8ec5068e 0x119c15483d70e6e) (w 0x46008827b0006 0x440d587d307dd 0x1cec04a40bd8676 0xce405e87190ae6)) (q (w 0x19c41c98dd10e86 0x1dfc0d5877907de 0xcec13d84670022 0x264c5c982228023) (w 0x2f62f987d0812b 0x3b5a13dc5f3104d 0xa2431c8ddd129a 0xfe2154c0950442))) (q (q (w 0x14a43388ac90faa 0x6ac4b987790a32 0x4619d80110f86 0x216219dc3b51909) (w 0x4442743d794fe 0x10c612f822287df 0x18ac2b488e51461 0x197446d86e1067e)) (q (w 0x139e34785490bbe 0x137a2b9c30718a1 0x137e2a6846d0d4e 0x1ffa2e1c40b0761) (w 0x139a2efcd4b02d2 0x377a273c1d90c02 0x18ac19f85e30cf2 0x127c17988db076a)))) (q (q (q (w 0x3c1a36ec68f0936 0x3a475a862b1dea 0xbca3a1c0e91ece 0x3a44df8dd3050a) (w 0x236c34042858a92 0x7f41be46818a92 0x1dae13f81fa83fb 0xdf23bcc3a707f1)) (q (w 0xe5c39847c382e6 0x1dd2398c3e907ce 0x127c1798b330852 0x1f4602d81128eeb) (w 0xf9211fc18b047d 0x39c59847d387fa 0x1f4607387d08fab 0xbcc24d825b11b5))) (q (q (w 0xccc11f47758eea 0xcce18289c2847f 0xfe2407c3431825 0xc9c4a2447d88fa) (w 0xfcc1fa856491cb 0x2536236849a8acb 0x5842ef49738a9a 0x25e62378efc8bbf)) (q (w 0x3af42bc8b851885 0x1b9c55484989367 0x23ac67449c391b6 0x12fc2928593013a) (w 0x2726695869c813b 0x27f64868be70711 0x28c6336867b05b5 0x195251bc6610931)))))) (q (q (q (q (q (w 0x2042554c81508b2 0x11444014b3188a2 0x2c0db8c109667 0x1ab43378303026e) (w 0xd7414e828d0f0a 0x1abc564849313fa 0x14742b5890d0c42 0x4de690832d11f6)) (q (w 0x1e6a181c0e913c5 0x87c1b646ad808e 0x32bc247479b843a 0x87450d49e38016) (w 0xb6c0dc8b0293fb 0x2cd653f88569437 0x16da5a8c6851d81 0x10ce30c8433090e))) (q (q (w 0x33940bc86b10ef1 0xb4c3328aca82f3 0x371440c44878386 0x13044e44b938cfe) (w 0x27245c9882e9393 0x2f9e33f8d169727 0x2e4c07484871091 0x289452289ac890f)) (q (w 0x121c5f380e91cb6 0x12420a3c1471726 0x1f8c34c44878826 0x192c6938196935b) (w 0x2c943688c7f0c42 0xe2415e82c30cea 0x1f8c11586970f0a 0xcb44e48e5b1642)))) (q (q (q (w 0x29cc33584328fc7 0x21344d687e30c0a 0x2f9e0c8809c935b 0x4bc5f4c4430ca9) (w 0x1e143ad4c0b88aa 0x2b5a190c3211622 0x18340ae475b8ab2 0x157c31d86870dea)) (q (w 0x57622a852517fa 0x19cc2698d03091d 0x2d2426d4c11925e 0x136e4978673065a) (w 0x2d2629288490bea 0x306625f87d910b9 0x11d46cb89e30269 0x32746e3815d07f2))) (q (q (w 0x20bc11589e38d5e 0x30662928e5b1832 0x342461bc02b057d 0x338c33d87d91102) (w 0x1f6629284bf1a92 0x2074511ca230129 0x149474487d9105e 0x342461b8ce28fb3)) (q (w 0x21ba61bc4bf055a 0x278e2928e5b13c6 0x15642478b9d0f75 0x14940ae83f908ea) (w 0x5766e38c9d0d5e 0x224442381651489 0x3a411589e302ba 0x288a115ce5b058a))))) (q (q (q (q (w 0x21740ae85251d12 0x278e0f589328f77 0x19ec30f8b99057d 0x149458788f319c6) (w 0x67c1cf85ac9447 0x230a2fbc5f70b5b 0x18fc32785fb1836 0x123c1c9877908aa)) (q (w 0x2542fc806b0ce6 0x3a2435d8901105e 0x1ac430c88fd0b3e 0x149467286731a92) (w 0x22ee58888ba9733 0xeec24f8aad1605 0x2e7623688ca955b 0x1ce40bd8dad0445))) (q (q (w 0x181c30c86710d66 0x1ce65f9882882f7 0x23ca60dc1631ad9 0x149425f88eb1352) (w 0x230a623c8191887 0x1954300862b17e6 0x2c59c4c499c8a 0xfe423a8d97026a)) (q (w 0x2541108e5b193a 0xb4a625c5251d12 0x16a433185971d86 0x3347ad848f0726) (w 0x3146074811301a6 0x31444408b3b1671 0x1ac423a86cf0c1e 0x93c29281e907ea)))) (q (q (q (w 0x22f459e8e5b108e 0x187c22d8c489673 0x20bc0b28b3907f2 0x22f444888471886) (w 0x2541448e5b1896 0x3eca59cc5251d12 0x1fb2624c16102c6 0x388c2474c4b8eba)) (q (w 0x37e4135844507a6 0x157c33686870dea 0x14943578bfd0c76 0x124c42e845507e6) (w 0x111435683d29903 0xf4e1fb83f30136 0x23c20bdc17b02f1 0x70c51f46ad8a82))) (q (q (w 0x70c1dd8a3e91e3 0x29b419f8408990b 0x1a72204c0e91e0e 0xeec4574c878982) (w 0x32a62a0849e992f 0x102265cc0e90225 0x214a204c0e91952 0x2122654c84d026e)) (q (w 0x13bc0ff4cbf9da6 0x20c40b6857706fa 0x387472d8541067e 0x7fe357885715ae) (w 0x337265fc855197e 0x212c5ed8bf30c56 0x7fc6548853197e 0x21e2661cca910a6)))))))) (q (q (q (q (q (q (w 0x32a465f8cc3194a 0x2ccc2bc4ca990a6 0x136c6ba8b20997f 0x59c4144cc3909a) (w 0x17d46614cc79082 0x32a442e85491092 0x3376617884c9987 0x3b32661ccc310a5)) (q (w 0x14142bd4ce78ae6 0x9d41bf4505889a 0x30ae6158ce699e7 0xfae5c287ab07d5) (w 0x16ac1ea8661132d 0xe043d382270b5e 0x25412789210ae6 0x112427787ab1d12))) (q (q (w 0x2e1428285790aee 0x218c419810f02da 0x17cc24986bb10de 0x11241f5883087ab) (w 0x152472d8ebd0af2 0x16be0b6883087d7 0x21742a4810f07d6 0x32a46618e5b07aa)) (q (w 0x1d940318f3c87ab 0x96431887eb0dfe 0x236c3738f051db2 0x243c1a3897901da) (w 0x1daa1f5c10f1da6 0xd0c7eb476580d2 0xf561ea88528ed7 0x21523d3c5730701)))) (q (q (q (w 0x58453c43d587aa 0x218e09b884c9067 0x7ac7274a7990ba 0x1e9e60987a69953) (w 0x1e9c661c7d51745 0x32a449947a7821e 0xe041be83430dbe 0x2e8c2b94ca98b2e)) (q (w 0x153c7a18ca919cf 0x33ca681c7a70a9a 0xcb448f4d118692 0x195422c87789a33) (w 0x5ac403828f091e 0xa3c22888069a37 0x346c2bc84470caa 0x18ac68c8f9d1bd6))) (q (q (w 0x19cc34f86b10dc2 0x152430c8ce5123e 0xc845d0428f94f2 0x18ac53886548643) (w 0xc84564869f0dc2 0x91c01043218c32 0xc8442640218166 0xa3c2778575088e)) (q (w 0x91e1ea8a790a92 0xe0422382730ca9 0x9fc554428f8af2 0x1de431f838104e6) (w 0x3e745d6816d091e 0x18642cf86bb1202 0x3394358867311fa 0xa3a190c91f060a))))) (q (q (q (q (w 0x1524370862b0b5e 0x1a7c18283211cb6 0xa3e30c8ce5123e 0x19541fc863b10b9) (w 0xe042bd8273088e 0x18645f2816d060a 0xa3c277852f0a3a 0x15da190c61917ae)) (q (w 0x13bc19085490b5e 0xf54123828f0a66 0x70c768424790a6 0x38fc0698d24851f) (w 0xc865c28ebd0af2 0xc3618682790701 0x236c077c0ef0dc1 0x72c24f43d58cba))) (q (q (w 0x14be46583bb0cc2 0x150c370c4f50aed 0x29e62b582469203 0x19842368ad11cfd) (w 0x2aa654a88cb038e 0x13bc32b86391175 0x2eb62bc8577088e 0x215a09bc13710b9)) (q (w 0xb2273c84b09ce 0x21725ebca790ad6 0x1124554884d03fe 0x7fe2bc8ebd17ae) (w 0x21340b68e5b1061 0x7fe0ff8bd71553 0x9644658ed90b89 0x3c1437388db01da)))) (q (q (q (w 0x7a44268347121e 0x3b60ff8bd714f2 0x238c01c846f1f79 0x7fe54a88cb0a5e) (w 0x2244438814b1116 0x2f5c0848a7903d2 0x14bc461414b81da 0x1d74297887a8b8b)) (q (w 0xdf419f8a0d1c3a 0x1abc369830515e2 0x1d7418c85c48dcf 0x1b9c4408a0d12ce) (w 0x252441a45c583d2 0x37c7e089090d7a 0x171423684f50936 0x15dc75e844909de))) (q (q (w 0x29e40a58aa90af2 0x238a0a5c0ed17ae 0x3ccc50644f581be 0x14bc32e846d0eba) (w 0x7fc27345c59196 0x42453c81e90296 0xb444440ed81da 0x10e477f81788297)) (q (w 0xa746bf8651088e 0x3dca0bcc6190c0e 0x3d1c56840eb81d6 0x2c0c5f98597038e) (w 0x21543578ad710ae 0x15242a084931d56 0x7fe07685430a8e 0x2c0c3c08259196d)))))) (q (q (q (q (q (w 0xc143f044e797e6 0x1abc47e8ac909de 0x213475586518c32 0x29e4249860702f2) (w 0xe920bcc1ff01da 0x7fe1f383e3002e 0x3b42a081791f11 0x5e607684931d56)) (q (w 0x139a32ec6070ca1 0x2b5c42b83bb1eb2 0x9dc42646bd8d5e 0x150435e885484ef) (w 0x15c42a185470a92 0x13522b8c0ed02f2 0x14cc47e44d588de 0x29e413b816d1062))) (q (q (w 0x5e62b8817902c2 0x1b438984d50dfd 0x3dd41f183e7002e 0x5e46db40178776) (w 0x3484418406d81da 0x3b640c884d02ce 0x127a0bcc3bb0811 0x141476e857907ba)) (q (w 0x9de00980cd0e0a 0x37ac1378d1f106d 0x3a40898f5b04ee 0x29e435d85a501da) (w 0x2062076c6d900da 0x9dc089440980da 0x15c64a4883089ab 0x3a40898f5b09aa)))) (q (q (q (w 0x252440b44d58812 0x3b426a817302da 0x312c0e640ed80da 0xbcc21485c907aa) (w 0x126c53c81e910ba 0x95c074849f007a 0x3a40768df71ba6 0xf60768db70812)) (q (w 0xab419b84f11325 0x171444040ed8d16 0x135601e884a87ab 0xd413b846f172d) (w 0x44c24d849f0026 0x13c6137887084ef 0x171615680ed0579 0x7c46644f189e2))) (q (q (w 0x165c72885a91846 0x183c2b8890110aa 0xf4278865d11ea 0x4413b840914f2) (w 0x10242bb84ef1d7a 0x187c1e983f889e3 0x3a2436b86b104da 0x137414e892f1176)) (q (w 0x25dc2238c89065a 0x247472d8567032e 0x124c4408871065a 0xf40368a790ad6) (w 0xcb44d084dc80db 0x1b453c884d032f 0xf52036c4f10b82 0x7a42788ebd007a))))) (q (q (q (w 0x3643e1403d94f2 0x2bd436940d9860a 0xf406c89f1034a 0x15dc13b84ef01be) (w 0x102453c801100da 0x29e42e284d4807b 0xf6249803d1d56 0x230a036c0ed11f5)) (q (w 0x37c18c88410642 0x13bc008806d04ee 0x396c01e84090aee 0x3aaa01eca7909aa) (w 0x124c26a803d0b8a 0x20cc426403d94f2 0x1354204803d02e6 0x2152036c5ed007b))) (q (q (w 0xf6c49a40d98bce 0x230c2a483470af2 0xd1c34040ed90f6 0x52e0a5882684ef) (w 0x301440f832d15a5 0x52e0a5877f0356 0x1d8431d84371319 0x23f45648ba10cd6)) (w 0x190c6af180a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,1026874047126118425),(8,16979255381),(11,257522661221307960915172458512),(12,1148539963723727017),(16,515044718533180521813973803150),(22,1008923427472744601),(27,247720521641435143),(30,9335011834545096630359),(31,68725181653069),(42,85771571437601),(47,3837377657284981891077),(50,57177356419077),(54,9335011834545029521495),(65,4021840617514677665836),(66,123708011520157),(71,66498963782546637051805829),(73,68725986533393),(74,139102986289324),(75,1148544911861424294),(78,1139534415078359193),(83,563009332753956893),(84,906210496653136089734894305340),(94,126459139006569),(96,1270064574820999191),(108,125352446599271),(117,1787976884513071108),(118,5152301546755594630750656023502880),(119,110621398517228527652814911),(130,117657945956485),(135,69825297129531),(136,1026906483659022361),(143,8191327264454791602311),(150,140200685936800),(151,1013431976714690720),(155,9335011874128991625303),(160,68726725247027),(163,631425893781072473289273385047),(164,51131653275677),(165,76472823191329953253163032),(174,631425893744246570478185398440),(188,9408307908583805607961),(189,9335183030712350187689),(190,8228238769199743475852),(191,106113677393948),(195,7121298999746992775313),(203,139101174423721),(208,160531650773029),(222,869298644213637287),(229,727940178971584252433408524311),(231,123708011634845),(246,123705863938112),(247,140202632208556),(254,4564091872695744309953853405757465),(255,97926828761958442332684358),(256,1026939476591927428),(268,83568722632727),(269,1148524019194241177),(277,344406966016805584449638599400816510427161),(280,1040457422366761129),(283,1148557008100130995),(284,105015844151461),(287,1139534415548391581),(291,9335061424722827747415),(311,140204712665257),(315,70126220505421030774808631),(317,1026904286045216792),(318,292766964148076561),(322,70126220505421030774726681),(325,106115355779217),(327,4058752127205888040982),(330,1787959290313760772),(340,626467786099349260521702785193),(341,1148539963522310316),(355,562985691710447648),(356,4686035998007800537143),(364,104465886920854),(368,11611119749),(372,468425493705162760),(374,311980235037594151600418504708),(375,1819489987813892140),(376,16980345025),(377,572017632124526614),(384,1148553159809392795),(385,3579060193706555678737),(390,292758717542432797),(395,441397847553171511),(396,127005875314838),(397,8597155608787969900697),(399,869291496783978649),(400,1148557008570065065),(403,1148557005885464733),(408,5172603778516096750461322916217001),(409,8781695128561189920800),(413,109414628261896),(425,1432213955031851062),(427,68725651152941),(428,1837518131426869317),(430,140200686117036),(444,1837538475210555468),(450,1026939476591558788),(462,1116978479696379989),(464,127008962543785),(465,1013398437112578076),(468,9408852905719624155286),(481,906210194384796718875747663942),(482,15053002578593220976646),(486,1013431975707672733),(491,1892472),(492,414377900465774601),(501,314468205776462259270340501545),(502,88255422205017766615908356),(503,16980279383),(504,224306412503116),(511,1121520012810723478),(514,1148518521636044935),(519,130857454641328),(524,869287647956467848),(533,38387453479846891496267846),(535,1144000077460652117),(536,105015844151468),(537,76473745614135025456586965),(549,436900846203306001),(551,563003284902903825),(553,5152252032179510946872818614321299),(568,53332622827552),(574,75566055071188231870718099),(576,4021840617514677665853),(577,136346421878869),(579,1067474072463122637),(590,10470228053),(595,999917878962077846),(598,1148522920622235805),(603,136904768757975),(610,74961665921338909939409046),(611,9187523506980572004504),(612,127005875363990),(617,139102986444964),(620,88520953921552),(621,9335043410325995847781),(622,106115624304809),(623,572007736318550042),(627,38084963802053049397657676),(628,1035913686403563605),(634,83020040880215),(636,9371981942711529709673),(642,53331481591837),(645,105015239254048),(648,29017651170518961356374044),(649,125906699346089),(650,468418346409599001),(656,1139540462795194525),(663,88859885128365020432220200),(666,139103053660317),(667,631425892858780334742899753116),(668,1135030266232471708),(671,4021840609816753848364),(682,4649007398023202455628),(690,123160269340877),(692,1071984270166769830),(694,12282208380),(697,1819489987679600669),(716,572010484829167641),(720,139654487007382),(721,1247550429136035916),(722,684616420914888728),(726,468429893160738821),(727,85768417058849),(734,140200013987863),(737,125358352932996),(739,4021678471983831302172),(742,468430992672546863),(745,14757823148216879308818),(746,77078245421935184387170482),(747,9076798001593969721415),(750,495452590638030889),(751,557140121178661710935707852824),(752,125358822826131),(763,55531914207237),(767,1035953269896061033),(769,8486511172590022500448),(779,140204511649982),(786,1148557008569901247),(804,1148553160547639473),(808,77078356097894921062064160),(832,70126220505421030774784055),(842,1013430876934611104),(853,33551713172779043142451228),(854,1004350549820629014),(860,9076816018191838306482),(863,1148547661311639727),(868,563003834994483255),(877,1107991623890297001),(878,69822218338743175975985174),(880,436900847008612381),(884,140203236565190),(890,140203706269886),(891,9408947463716861091990),(893,213856219611140),(894,14351814601070975533060),(895,216055242866692),(896,1992356458997280194564),(897,222855504085979434330626260996),(898,218254266122244),(899,213858904293420),(900,222652312633348),(901,139104932864213),(902,224851335888900),(903,117108324352147),(904,138544975421525),(906,9408911461860494532791),(907,468429892288651341),(908,819740904289640502),(909,572025877857574941),(910,869278299288158232),(911,4612109407376003186714),(912,1067410293070004260),(913,3252501),(914,4686035998007800537120),(915,864796143762391196),(916,3350805),(917,3186967),(919,3252503),(920,2109620689871750406034878000857092),(921,139104060145843),(922,3350807),(923,8486529217774857560160),(924,8486186881529672294424),(925,4685909891720541560857),(926,9076843046387410395302),(927,3350811),(928,224855832338438),(929,70126220505415531538866201),(930,1013431426019328157),(931,129757876101316),(932,3318049),(933,29319845718424221232062489),(935,53332488495121),(936,3252517),(937,9408839382822220644376),(939,3350821),(940,468418346409451527),(941,1148555359436939483),(942,3252519),(943,869298094659051665),(945,3350823),(946,468410098126192657),(947,1787960941527588882),(948,217707194990636),(949,571992890763640861),(950,222105241501740),(951,224854020571180),(953,1148555359436914878),(954,4685932413567103057924),(955,490949539155984452),(956,1031444175731146949),(957,213861052039244),(958,16979886237),(959,139103590228121),(960,216060075294796),(961,136904298537113),(962,12953534641),(964,378317763405463556),(965,3320796782122099744774),(966,125352446451797),(967,3187007),(969,463918596079673369),(970,4648863265240792809516),(972,3350847),(973,139650796011693),(975,3318085),(977,118210252169366),(978,4021840617514879008812),(979,2576098778687682655868873735381017),(980,468427692124086289),(981,222657145061452),(982,563017029805154349),(983,572010485164728352),(984,15052948535398095282194),(985,70126147164364328347664516),(986,11678285981),(987,9408870925062982385760),(988,110016861721360227189096492),(989,76473708702630279631929470),(990,216060880781411),(991,9261310487124505911462),(992,3187055),(993,436884902144081945),(994,9334872225705158426652),(995,1121523860765065240),(996,468427692862636064),(998,572025878663061566),(999,1013431976714281105),(1000,47830903496711),(1001,468418896635412488),(1002,391835709717291015),(1003,3285359),(1004,626466576952114645219276144664),(1005,139103724937385),(1006,140202833862860),(1009,76473745596117877295423656),(1012,8560329705973257527462),(1015,131407143190700),(1016,1135033013065031836),(1019,1071984270032773325),(1020,140204578439324),(1021,1343635),(1022,15369314451),(1031,14905541204448349921321),(1073,9408979005402094690368),(1078,74357498236005666696560809),(1117,139102986444974),(1125,56631157776466),(1127,135252682399894),(1128,12617851013),(1129,69827377741886),(1130,51682885672982),(1131,779213455983091866),(1132,563009333223923780),(1133,69825297276990),(1134,12953469085),(1135,9408812373322977894598),(1136,3837386676579804168214),(1137,56631157776406),(1138,1148557006959206557),(1139,1148518522240204950),(1140,140203706269907),(1141,139102919524565),(1142,8117549265122436989068),(1143,67624126308374),(1144,3800421130838347161625),(1145,1139540462862532821),(1147,9408852906269715611798),(1148,495453140528439366),(1149,140204712886460),(1151,140203236565158),(1153,192970331111500),(1154,106113677860960),(1155,9076694401208206639236),(1157,468429892288667684),(1158,140204713017532),(1159,572008834085085206),(1160,1035927977974374454),(1161,106113677860892),(1162,572024229395554366),(1163,31435871780664538833403927),(1164,3172948079714691497988),(1165,106115355779241),(1166,106115489931424),(1167,139103590645948),(1168,3320765255823988736044),(1169,1035927981732978822),(1170,16711950551),(1171,968374537145360519),(1172,16711876791),(1173,1540243),(1174,572013784035156053),(1175,139104999932097),(1176,120960776331477),(1177,2109620692289712716710386317246500),(1179,37782363340203724858834988),(1180,139104999932061),(1181,9076798001593969074199),(1182,869291495843684413),(1183,1139529467276443805),(1184,121510330744989),(1185,139102986543292),(1186,139101979771037),(1187,4648867771589668995111),(1189,16980000925),(1190,51683154124822),(1191,140200551833772),(1192,17114800360),(1193,9297843613625530097688),(1194,1044941227764777096),(1195,1148555358832697527),(1196,76170886951897569451958444),(1197,69825498669118),(1198,1139534415481462938),(1199,9335065933273479381197),(1200,5756068766866458976280),(1201,76473634933671682308014263),(1202,17114800344),(1204,981903480318476494),(1205,118207768879236),(1206,972883632921452680),(1207,968374537145335958),(1208,16980041885),(1209,69825095983126),(1210,100615582834820),(1212,51682885427219),(1213,97317584117820),(1214,121508719468666),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,869298093920936096),(1219,201766424133708),(1220,4095636601008770613294),(1221,38387195238940657437827113),(1222,1148557009711120606),(1223,83572547723273),(1224,74357498236005666696560806),(1225,16980091054),(1226,1499300),(1227,572010484829143110),(1228,9335160511064274591891),(1229,62871706505693199774892168),(1230,3984965149814021595204),(1231,1148557008771539137),(1233,139103590703292),(1234,468427692124217361),(1235,9335160511064878760114),(1236,139104127500494),(1237,139105067180238),(1238,9335174020763846246464),(1239,1148557009710751933),(1240,1026926273861558336),(1241,14610393316863263375389),(1242,130857454665901),(1243,136904768676053),(1244,9408974512256620175567),(1245,71939646538214769784389806),(1246,140204578291884),(1247,4685909891719534927897),(1248,1071984268556165296),(1249,609136323133165828765366542398),(1250,83015275585544),(1251,55531511914578),(1252,136903493222553),(1253,69827377856604),(1254,130300517498972),(1255,2140029502323630850052),(1256,129757942767783),(1257,106115691372721),(1258,9298230997419579277484),(1259,454902049835130905),(1260,70126147164337935236169813),(1261,468429892288561160),(1262,454910296306556953),(1263,1148557009710866622),(1264,138001393885276),(1265,17282012711237326575291484710883368999),(1266,116562259910788),(1267,201764276387884),(1268,1026920776303419446),(1269,563017029805252677),(1270,1071986469256175665),(1271,125358554259621),(1272,12617965732),(1273,468400752277372953),(1274,77078245480477032680317118),(1275,12013584516),(1276,1040433780048076967),(1277,1040435429114175645),(1278,105565935550637),(1279,125906699346093),(1280,100061396803607),(1281,137997098778716),(1282,609136019684333936175377432744),(1283,4058752127206357917734),(1284,108312969494662),(1285,468412848717242393),(1286,217709342736460),(1287,12953559214),(1288,12685000861),(1289,140202632290487),(1290,1143993478645817425),(1291,68725651431484),(1292,563000536661000252),(1293,74355948493304299130757207),(1294,1139538264443338916),(1295,1458349),(1296,12617809971),(1297,1139536065151566037),(1298,864776896871931929),(1299,69825297104947),(1300,563003286044188704),(1301,436900846605959197),(1302,563003286043729945),(1303,391858252256043033),(1304,116011228913830),(1305,122606351818844),(1306,247715573369208839),(1307,54432134520902),(1308,6715317457704702353462),(1309,38387896237737305700835372),(1310,117112149426308),(1311,391851654179504153),(1312,8560320698775009263749),(1313,47833453846550),(1314,22542136057878),(1315,7674624745369370738828),(1316,563003286044024861),(1317,9224480046622218576019),(1318,4575283472122610548773),(1319,7674552683927042113669),(1320,125355600846953),(1321,1121531562716471449),(1322,139646366089276),(1323,4095636594410358423596),(1324,4095636596059961507884),(1325,999917329071923353),(1326,53199193175658590463164552),(1327,292766963879641105),(1328,1135012672032882844),(1329,136904768757913),(1330,1013431975908450337),(1331,140202699579488),(1332,118761685950660),(1333,486445391383175204),(1334,4058752127208035762198),(1335,106115624075409),(1336,1139536612759666865),(1337,16712122597),(1338,1148524020469334161),(1339,869282697468674064),(1340,9335011860384760733783),(1341,136905708282069),(1342,9335083931727191007397),(1343,2040039),(1344,106115691372716),(1345,74357239914028594649227462),(1346,1540279),(1347,118209782145156),(1348,9408965501208202059959),(1349,74357239909522245437104278),(1350,17114341536),(1351,1013416030843027613),(1352,1107994922022486151),(1353,38387490413869084560539692),(1354,468430992404308006),(1355,16711999704),(1356,9408884439714383716527),(1357,972869339471618183),(1358,972875386785570949),(1359,12953510048),(1360,1062977069368598703),(1361,1013428677844263072),(1362,609136019573621941037767655577),(1363,9076870067985173766183),(1365,105011884302430),(1366,74355690216328037239865431),(1367,869299193432563872),(1368,2056380),(1369,16980345020),(1370,8264843959344669401113),(1371,1040432131183132807),(1372,1040435979809603759),(1373,76473819464163364680687788),(1374,129757876101284),(1375,896273507364388902),(1376,1148524020133937318),(1377,9076811516241478590614),(1378,12617588869),(1379,105014636109975),(1380,139105000005820),(1381,56630687973398),(1382,105015374389413),(1383,12953551008),(1385,15235252388),(1386,9408947490108965699750),(1387,140204511650014),(1388,1859748),(1389,9408965512751396298927),(1390,1040457422433992870),(1391,38386715538020300755558444),(1392,9076667379610442653856),(1393,140203236270257),(1394,1130533264211607716),(1395,495453140528324646),(1396,1144049558168723606),(1397,9298023808193663434908),(1398,15369388165),(1399,1108016912255041711),(1400,140204712632503),(1401,135252212572310),(1403,495453140528439334),(1404,127006345191574),(1405,117659959222405),(1406,140200014872726),(1407,8117414159882596360325),(1408,468430992873930790),(1409,56631627538470),(1410,1139540462862303355),(1411,1139531664621674661),(1412,140200686051478),(1413,1148553160883183793),(1414,136901949841543),(1415,1139534415280120018),(1416,139101174472878),(1417,1148553160883159219),(1418,9076870068535266418886),(1419,972894631594369157),(1420,69827377872958),(1421,9297978754048064987190),(1422,1148553159809417388),(1423,9298194926832661831741),(1424,16980123808),(1425,117659757895814),(1426,125355601207437),(1427,136901949841558),(1428,16712007863),(1429,118211795779737),(1430,2023612),(1431,77078356160941473930887350),(1432,1035907085978312785),(1433,9664471121),(1434,2039910),(1435,824242854582960260),(1436,42041460313224997640678503376797769815),(1437,12282306693),(1438,1144039658134380649),(1439,15301812329),(1440,1026920778719633462),(1441,1013431976714764495),(1442,1148541614803321039),(1443,1148524019664150688),(1444,76472860084831299375669349),(1445,7047444454062500708488),(1446,122608030015634),(1447,468430992672219143),(1448,136905774383158),(1449,6936444201607549853764),(1450,9076766473646993752159),(1451,31131979875570177766735876),(1452,1148557009710989502),(1453,1540283),(1454,468400752277372935),(1455,9261373529272213880982),(1456,563007134804648013),(1457,105559626096665),(1458,29319771904421380357472300),(1459,140203236507838),(1460,37782769240639187515318308),(1461,3837386676580274069545),(1462,572024230267854903),(1463,3173083187703512612868),(1464,122604070346814),(1465,279253416822448153),(1466,468422194566078471),(1467,15089819488501457166344),(1468,9297978721614351212598),(1469,15089819488502061203481),(1470,53332421550148),(1471,47832917008403),(1472,34088551653395),(1473,544992186538844167),(1474,572010485097168925),(1475,572010485097603104),(1476,1148538315932745878),(1477,1148557008100319422),(1478,106115690905654),(1479,1148540514956067020),(1480,45633893752854),(1481,1121513416478933016),(1482,4575067281746162974748),(1483,378317763069919236),(1484,626466879183569548876570370135),(1485,105011884277854),(1486,56631157809239),(1487,3837386691973973729321),(1488,139103053717710),(1489,222653050986502),(1490,69822679752751),(1491,468429892288643080),(1492,454910296977645593),(1493,85768416796697),(1494,626467786099205121136518742048),(1495,106113677893648),(1496,120960709206212),(1497,968374535333232772),(1498,563003285440167968),(1499,15369429125),(1500,2361457992901016780828),(1501,69826370846779),(1502,12953510062),(1503,9408974506756511072358),(1504,175375997321260),(1505,4648867771589467684908),(1506,4648867771589669011500),(1507,68916889244808477129572509),(1508,1044962122311065775),(1509,68725651284027),(1510,68725651234845),(1511,4464575966839121977352),(1512,9408965508355497582782),(1513,69827176046639),(1514,9408965508355497320620),(1516,563016480653541461),(1517,17114833069),(1518,8707800048278948495422),(1519,954842292349993041),(1520,7932919676104843198518),(1521,3542180230654153293840),(1523,1139534415078629529),(1524,1062972121566273712),(1525,869278299422949400),(1526,572024229395554336),(1527,468430989786751023),(1528,279253416017141785),(1529,60480052568151),(1530,1148544911525994671),(1531,76170591758970140204089500),(1532,4058752127206894788649),(1533,30239858483222),(1534,1148557009711014095),(1535,572025876515348512),(1536,167679415926828),(1537,2361444477154332344336),(1539,314456114820962973672685223952),(1540,247725470584791078),(1541,8707876633667238756512),(1542,178671847522308),(1543,102266461061265),(1544,76473155264272672914505896),(1545,1819489987478298665),(1546,68726725025851),(1547,12616884261),(1548,626472621691947250744766218264),(1549,15944596504593),(1550,32946549363266367393218604),(1551,571992890025566240),(1552,702645111263600673),(1553,3837386691975785865248),(1554,869298094457880751),(1555,2056356),(1556,563007134804615245),(1557,14905261975772418277405),(1558,4685909879624235933725),(1559,16980123831),(1560,121332028120386471392262094857),(1561,103912372674652),(1562,105007051849766),(1563,76472970819349933284720793),(1564,1148545463832150192),(1565,486445941273698372),(1566,5030646715912979893412611723821206),(1567,1783495277937418316),(1568,9408947493957323702462),(1569,1139534415078736025),(1570,139101174423716),(1571,1139534415078735896),(1572,557140121178841854371046858777),(1574,140204712902839),(1575,9076798001594171441302),(1576,20098022828518693537817334641239096768680138350617),(1577,563017030409134125),(1578,3173159765939943784452),(1579,314465183056012789434441646124),(1580,50583642480708),(1581,1139540462862303419),(1582,1148553159809441964),(1583,468429891281420293),(1584,468430992873914404),(1585,12953510045),(1586,3837386668332527419400),(1587,34088820334614),(1588,4990022472863264961743147158880390),(1589,999917878961684551),(1590,999917878961037335),(1591,68915708495538681137045658),(1592,131407143452876),(1593,1026939476592181380),(1594,1144051207436165270),(1595,139103590383803),(1596,4990037330259578008139171506864280),(1597,7674633752568625479820),(1598,572025878461554743),(1599,139104999653550),(1600,76472970819349934894989399),(1601,609133602681357536392912240786),(1602,463918594066292761),(1603,136904768659609),(1604,121502545199136),(1605,68726725247067),(1606,563017030140698653),(1607,1824027674583752780),(1608,14646962510098753191940),(1609,3837386668332997222436),(1610,8523395679932774531204),(1611,1035951066040688711),(1612,34088820334630),(1613,69827377872990),(1614,140204712829133),(1615,53332018831392),(1616,572024777003687974),(1617,139105066926284),(1618,17114833079),(1619,11946803357),(1620,11602018582973133514256548643260326144429311467552),(1621,31435871794158843363450912),(1622,563007134804754509),(1623,130307430326404),(1624,68726255427661),(1625,463901001544548359),(1626,468430992672694351),(1628,391843406298685448),(1629,7674638256168252850309),(1630,9408902454662783434928),(1631,79171347529760),(1632,130300517253180),(1633,14942254535414454132761),(1634,1148538315999994054),(1635,8486204919017993150497),(1636,42374132388109497791028127430919815206),(1637,131407076188294),(1638,123709890928846),(1639,119859250946199),(1640,16711868569),(1641,53332622442513),(1642,53332622385169),(1643,571992890830938144),(1644,104465885880343),(1645,140200686117024),(1646,16980041792),(1647,122601385640006),(1648,136904298651801),(1649,1139534415280120004),(1650,139105000005852),(1651,2398351474450225111046),(1652,123709689569486),(1653,140204444491929),(1654,9076770962401871995015),(1655,1067410293070250052),(1656,74357129233564152391721113),(1657,292768063793995808),(1658,972865490711093381),(1659,609136020532996765652402487430),(1660,9187514495383337353363),(1661,16711983320),(1662,1148524020469432480),(1663,1148541612991152281),(1664,126455112474729),(1665,1416262034054337587187101323933677703380836377),(1666,118757994471559),(1667,127558718357668),(1668,125356607864964),(1669,55312193634059060834254911),(1670,55313042283380487756718167),(1671,127558718603437),(1672,571992889958408224),(1673,56631157776469),(1674,9076770979996407218326),(1675,140204713099457),(1678,17114800357),(1681,1842020078028251140),(1684,1148539963052540076),(1687,123709823836373),(1688,1035925232349929606),(1689,9187527981989809660036),(1690,1139540463198052540),(1692,7969961830873688367239),(1693,563003285842878496),(1694,563000535318634528),(1696,9224480049372071608498),(1697,8302034753247350628505),(1698,13221986438),(1699,140202632265903),(1700,1013430876733325465),(1702,15369470121),(1703,123709689569484),(1704,1148548761964372158),(1705,140202833731774),(1706,8523368657784919343254),(1707,9335178530960543547549),(1708,2662693),(1709,9076770979996205965462),(1710,118761551708365),(1711,9408879927867479834831),(1712,436884902143926289),(1713,572025878327336989),(1714,1013428677710028996),(1715,9076798002144061571207),(1716,8191327264457945718919),(1717,136904768684247),(1718,17593863946257),(1719,4686035998007800373303),(1721,1139528917520195737),(1723,1139534415078588569),(1724,1130525566757953671),(1725,292768064666312729),(1728,139101174309024),(1729,118207835979923),(1730,118207836004499),(1731,9408852908468806017232),(1732,120960776315027),(1733,8560158541147924627616),(1734,1071986467646464175),(1735,8302007728900203028615),(1737,972865490710093833),(1738,571992890830938160),(1739,9408852908469007302810),(1740,140201759989950),(1741,16711876777),(1742,571992890495352854),(1744,9076798003793396162695),(1745,7563957791726800871560),(1746,139103590686877),(1748,2597141),(1749,6936696433977169420421),(1751,1117020816129425449),(1752,436884902144081949),(1753,1148545462288638128),(1754,609136020754362200886062203014),(1758,120960709206169),(1759,9076798003793396162710),(1760,1013428673951506582),(1765,8781713156154913759408),(1766,30829748465705265861550086),(1768,15369429161),(1769,423386197419933718),(1770,1013422626637562001),(1771,1121531562716487833),(1772,12617998500),(1775,1040435979809603750),(1777,9408911461862038323398),(1779,1148545463832068262),(1780,38386715538020300621275180),(1781,139100905013276),(1783,79171347292193),(1784,83569393803297),(1785,9335115471767049961629),(1786,563003285440069692),(1787,423386197889835033),(1788,1139548159443722414),(1789,8302034750497363517593),(1790,8449626711987856973988),(1791,563000534983090213),(1793,56630687997974),(1795,1121513419298078873),(1796,121504558719036),(1797,7859258839086102732925),(1799,9408852905718818726041),(1800,562985691710226461),(1801,562985691710201881),(1802,631424986976139899957829845014),(1803,140204712763580),(1804,1139534415213011097),(1805,1728676),(1806,140204712976574),(1807,490949539357368390),(1808,1044931882184417446),(1810,16712122537),(1811,631423777755100336306609701014),(1812,140200686117053),(1813,2023588),(1814,1121523864859607193),(1815,572025879535558743),(1816,15053115173532311601228),(1817,125907034923177),(1820,1040437628137422984),(1821,84023517582450822507331602),(1824,972870438983245957),(1825,116561924366501),(1826,1139538264174731440),(1827,1013431976445812881),(1828,139103322169557),(1829,1148553159809417339),(1830,544992186539229222),(1831,544996034964398118),(1833,15101280465),(1834,292768063391211537),(1836,1837521980522930254),(1837,16980287645),(1839,314469716896762211421487816748),(1841,3837386660635610390535),(1844,55531511930965),(1846,121510263562405),(1848,56630687506451),(1849,16711606441),(1850,121332028120386467543837097988),(1851,33539064520742),(1853,1049457474729033893),(1855,495453140528414807),(1857,66498778860206049009991750),(1858,9408965501757622247602),(1860,16980345005),(1861,1139534415615705294),(1862,139103322218702),(1863,1148541614467260561),(1864,423386199231766547),(1865,572025878461669447),(1866,4649011904371877331020),(1869,563017029335531597),(1870,126113984913915908),(1873,1747451633954234372),(1874,972895727750684819),(1875,423386197419933721),(1876,1013427027099984008),(1877,139652338819167),(1878,999917878961823879),(1879,999917878961578119),(1880,85770296369245),(1881,702630267856863264),(1882,572017629976780822),(1883,38386900045993434027507756),(1884,544991085618315332),(1885,124809335447748),(1886,53332622811168),(1887,977398225181523992),(1892,572017632325853246),(1894,14905261978522136944672),(1895,103365099987078),(1896,4058752127205888016406),(1897,463926292795285545),(1898,76473265962750964663812252),(1901,126113985249460228),(1902,1783478785128718412),(1903,1648378493358686257),(1906,9371909829592087273534),(1909,9076870068535266394247),(1910,4095641109555126394930),(1912,4685972946511357853718),(1913,1148555359906750654),(1915,4827785482278566801817606686490711),(1916,3210048751038498021398),(1920,4685909891719199383577),(1922,572008833883758630),(1923,391851654649405465),(1925,135252682399910),(1926,38387232159450402621153321),(1928,468429893160902701),(1929,572013783833829438),(1930,436884902143983641),(1931,38387232159441056772317225),(1932,309512213530320782689804173358),(1933,25993934493259411985842180),(1934,68726725238869),(1935,1004372540053184550),(1936,463904850170945558),(1937,468400752277356569),(1938,126457663250599),(1939,69827377856572),(1940,162179173105668),(1941,2109625644049131880372248789434372),(1942,2576175538225075449395465706487852),(1943,126457663250575),(1944,563016480653582421),(1945,572024229798355023),(1946,30226244885681618611650564),(1947,68725584339012),(1948,68726255476821),(1949,69825901322327),(1950,3837377666631099293704),(1952,3837377684775725506565),(1953,4464575992130506661895),(1954,468427692728123400),(1956,69826370871355),(1957,1842033274382549031),(1958,468418346275381273),(1959,143617668984422448746939432964),(1960,68726725271643),(1966,30829748429675369062522886),(1967,1819524072808636460),(1968,9408695262138332397718),(1970,8523409194030192042134),(1972,1071986468787191953),(1973,554003234286264358),(1975,3837386689776091324457),(1976,240189082819664412155060797484),(1978,468430991934283783),(1979,972883632921452694),(1980,9076798001593164652694),(1982,319770968316895236),(1983,1148557009711014109),(1987,14499388562457818710020),(1989,123616465476733266517180420),(1990,123315119465542951681663035),(1993,468425493705179204),(1996,68725651497020),(1998,16980345006),(1999,5756059760215013638172),(2000,16980123702),(2001,16979066934),(2005,1013431426824650909),(2006,123709890871453),(2018,9076667379610442629270),(2019,57177826205701),(2021,140200014823574),(2023,123705863905296),(2025,139103321989273),(2029,563000536124137532),(2033,77077211823232327721869353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e42b585f30295 0x1794142414b807a 0x4dc44843d3807a 0x2eb209bc85707a6) (w 0x220443d829d0a92 0x218c0a5813710e2 0x1b401e85e514f2 0x29e41908b3e826f)) (q (w 0x9dc59e4321807a 0x3b43ed803d0bca 0x1b401e8a790642 0x1dfc5a040ed826e) (w 0xf453c80ed103a 0xcfc2a08df681db 0x4de3578e1d15ae 0xa142f987db1179))) (q (q (w 0x179453c8857026e 0x1b4076884b007a 0x222c2f3888881db 0x9de0368856826f) (w 0x212a190cb3f0079 0x52c431885d050a 0x52e01e85e504ee 0x2f4036877f1051)) (q (w 0x52c0b9803d14f2 0x17cc41f406d81da 0x5b403687db1cb6 0x3b401e8a790296) (w 0x1b62f6888a807b 0x20a2076c47507f1 0xa160b9814b8bda 0x124c13b82310641)))) (q (q (q (w 0x213201ec03d14f2 0x2d24413423197ce 0x91c1188277903e 0x195c31f8ca28643) (w 0x39143398b0f0b12 0x353c32b43d3851a 0x39141e9838d04da 0xcb4497828d0d62)) (q (w 0x321444543d58a4a 0x3e741ea886110e2 0xf5612385250642 0x18fc6bb81610665) (w 0xcce621809d08aa 0x20744148ed3104d 0xd1c78343db9036 0x21a442f84098776))) (q (q (w 0xd1c6bd884089ab 0x340c43c44f19e1a 0x13c443d883502ca 0xf6c18287bb09aa) (w 0x149434983331566 0x93c2ff82471cb6 0xf5412385251f3a 0x21e45a488708667)) (q (w 0x1a4c66b8c1887ab 0x4246bb83051096 0x183419943db82c2 0x321442b43338d26) (w 0x222c642881e89ab 0xcb46a4886110e2 0x186436786731a6a 0x13c612385250666))))) (q (q (q (q (w 0x282a2b3c16106f9 0x58460545718726 0xd1c6ca837d04e6 0x17161dd8a0a8b53) (w 0x16a442f887b103a 0x352424783930ef2 0x1ac468084f11732 0x34d436783050ce6)) (q (w 0xccc30c82470a4a 0x238c2378700848f 0xf442943339196 0xe045d1880e807b) (w 0x23ca278c16506fa 0xafc6718a230b6a 0x16a61568525097e 0x15c22ffccdd048d))) (q (q (w 0xc146bb45718776 0x15342ef8ca88cbb 0xc1c4f146bd8a82 0x1b7c35e85df06fe) (w 0x16b419985410a9a 0x1ce4581824f0c5a 0x205c7ce85971e86 0xb1441488270fb2)) (q (w 0x16a472d85ff0a4a 0x2124680803d048e 0x2d5c3868f8c8667 0x2c0c79e839f196a) (w 0x16b61fe85971e86 0x44c1d280e71819 0x16b441f816501a6 0x39c42e2851507fa)))) (q (q (q (w 0x16b600883bb00d6 0x348c398835913ad 0x2ec2a7854d092e 0x34c12787a70226) (w 0x21047ce806b02ca 0xccc3dd85ad116e 0x17fc29286931092 0xcce680803d1cb6)) (q (w 0x15c44208b7509e1 0x123c1c988491032 0x33945cc83050ce6 0x396c2d48333123e) (w 0x14941238d010bfe 0x348c3d04247807a 0xd660b287a68667 0x8c601e82311031))) (q (q (w 0x19cc0b0860f18a1 0x24bc6c088311a6a 0x22ec1278085065a 0x2f4123852503d2) (w 0x2140cb884a810b 0x215401e82470462 0x1b7c4714085909a 0x2e44565419797e6)) (q (w 0xd1c6408c428463 0x125c32e837c892f 0xf4042809d02c2 0x15c66408c46892f) (w 0x20622d4cc811671 0x72c0cb4497892e 0x65a0e5c5970776 0x212c42a8b0319b2)))))) (q (q (q (q (q (w 0x394c2c545ad867e 0x14944758f130a82 0x15c440c85ad097e 0x16a224bc497007a) (w 0x214123803d06de 0x72c5c18f288ae3 0x317a0cbce71032e 0xeec0cb81cb80c2)) (q (w 0x741f2419783d2 0x27c40cd89328b53 0xdfc1be8305060e 0x1534425883102ca) (w 0x2fcc789862f0c5a 0x10240cb85971cb6 0x91c24b80850ae2 0x3a42042c0d910aa))) (q (q (w 0x39c479540d988de 0x5ec67241978776 0xb342e8417b8a4a 0x5ec01e440994da) (w 0x127a042c085048e 0x3a47838a6d0dbe 0xe6403083e482f7 0x154c74a87cb0dfe)) (q (w 0x29b424f846d085a 0xeec0748f75145e 0x21442b42479ce2 0x125e1a38742810b) (w 0x272190c1090641 0xc8401e8c3707b6 0x267c26d88bc813b 0x149404286930456)))) (q (q (q (w 0x15046244321807a 0x20dc03587750226 0xf4c1c643db90c2 0x1494196892f051a) (w 0xf6e06983da87a7 0x1d0c19f83d3106e 0x396c04285c10642 0x9dc07485251f3a)) (q (w 0x1eea190c03d013a 0xc84608883707b6 0x2142e0869301d2 0x9dc2928e891cb6) (w 0xf5213bc03d013a 0x9de01e827719ba 0xf4349822b105d 0xfac2a085de8457))) (q (q (w 0xc8640d8827102e 0x37dc0b2854103f9 0x8ac1a3837d0642 0xb140ae8ab3060a) (w 0x396c04e85250d26 0x57613b836f007a 0x7f601e86930f75 0xc1427880e70225)) (q (w 0x20d4559806b02ca 0x2062073c81d10be 0x25ec2c7422b813a 0xf3c22a843d0cae) (w 0x3aec1828caf0012 0x2f244b185690d9e 0x1a3c29284931576 0x20c2190c1dd0c72))))) (q (q (q (q (w 0xd66127854106b2 0xcfc17180df1489 0x163a1e9c16106fa 0xc1442483d306b2) (w 0x1a3c36786d30c96 0x282c424435983ba 0x178c24783b50726 0xc841ac86710ce6)) (q (w 0x3e7431c81dd0456 0xab4042868f1d12 0x9dc0ae81fd01ce 0xf4292809d1cb6) (w 0x264c5838094813b 0x39e1108f9c812b 0x149474486010551 0x57601e80850926))) (q (q (w 0xc142b3409d813a 0x7643478f0a83fb 0x2740ae8a508443 0x18644e887be813b) (w 0x264c2cd8ce50bf6 0xf4292809d010a 0x27401e8525123e 0x3c4a042c859007b)) (q (w 0x3004140409d868e 0x348c37083f082bb 0x272440d422b81a6 0x1a14556427790d6) (w 0x262c40e8281855a 0x209c5c985490553 0x2144e489ad104a 0x21ba13bc03d04ee)))) (q (q (q (w 0xa0442f4321828e 0x219c1908549137e 0x2172140c3bb10ca 0x8ac41a4147828e) (w 0x1134224811311e2 0x5cc1dd85490af2 0x44c06f8c7500d6 0x396c0b981470db2)) (q (w 0xa043f1885300d6 0x51e04289ad04ee 0x20a472d8cc71971 0x8ae01e88bf1392) (w 0x34c2d080df0ee9 0x21ec65288c30a92 0x2104457822b16a2 0x2724414806b1cb6))) (q (q (w 0x51c434803d117e 0x51c3858084828f 0x20020a3c08514fe 0x1b92115c16d02ea) (w 0x82213bc6a90696 0x6a43da828714ba 0xa0603d8181010e 0x1adc5e489bb0bb1)) (q (w 0x2b8c77986710d6a 0x1b1a143c3610c6a 0x17bc2e5432189fe 0x11cc25884a486b3) (w 0xf56577865487a7 0x7ca1edc6371629 0x6ec7a743eb802a 0x32d42118a3689b7))))))) (q (q (q (q (q (q (w 0x154e0ba857889e3 0x78a2b3c1c715ed 0x15c62ed85d900a6 0x4d22d6c265155d) (w 0x172e06282fb029a 0x177e1cd85e91875 0x192c6b588a51146 0x1b3c3078a9719ca)) (q (w 0x224a2ffc6b10a32 0x17fc3258d6b11d6 0x17fe35885190d9e 0x4d4253800d07a1) (w 0x197636982fb0b96 0x36fc06280e70269 0x39e4ae865d0d1a 0x1ac41fb858d030a))) (q (q (w 0x1af600888510a32 0x16344ae814d0da5 0x6520a6c5190d62 0x1ac435e858d1272) (w 0x1b8628c858b08c2 0x1a3425283b507c5 0x25742f9839b0cba 0xfdc411882708f2)) (q (w 0x3394008858b088e 0x1634370818b0d62 0xe22373c6bd0a32 0x4d436b835b0c9a) (w 0x359c06285cb0206 0x257432e868d1b7e 0x162c35883f708f2 0x172e28c858d0316)))) (q (q (q (w 0x228c03385f3174d 0x1b8437385cb1016 0x111c3588ce508c2 0x1af400885190b16) (w 0x11842e581948c9b 0x53428c858b0b1a 0x5342ff88a6829b 0x193400885190b16)) (q (w 0x1b3c325869c829b 0x5340c280e7114e 0x1ac41fb80110c9a 0x39e28c858b0b1a) (w 0x39e07388eb109d 0x536441803d1109 0x172e089893b07cd 0x213a2ffc03d109d))) (q (q (w 0x5bc401464b897e 0xb8a326c84d02df 0x442ff465d80a6 0x1b862ac89568d7b) (w 0x29f2373c0671011 0x2142380cc45065a 0x3dac371470b9c92 0x1cc621f86548e27)) (q (w 0x216239cc01110a1 0x25141fc4761924a 0x129433b85e28eeb 0x1a244c647a78d1a) (w 0x1efe21a83f88f77 0x39a3e5c55b07f1 0x19a45af40e78aae 0x1f6e00481028fb3))))) (q (q (q (q (w 0x1f8618883131789 0x1f8e32083c71bc5 0xe02407c0130225 0x5cc40dc279061e) (w 0x34f45e587689067 0x1a242ae8b5890bf 0x1ba402988fe90c3 0x6d456c8a4090c7)) (q (w 0x219e27983f090cb 0x44c01980350b9d 0x2f2c78c48699706 0x2fec1bf486b9432) (w 0xa9401989ce90df 0xb4416a880f0226 0x1292019cb8110de 0x21ca45dc66f0cf6))) (q (q (w 0x2212466c8750022 0xc1415e48eb8006 0x23ce08b85a091e3 0x88c4de82f90ba9) (w 0x2fd41c7838b0476 0xacc3c242f986c2 0x4401e88948567 0x29ac11681f28bab)) (q (w 0x186455e48f5833a 0x240625c859091fb 0x242623684d10931 0x154249ac4031f25) (w 0x15743dd45519206 0x24e616688e29207 0x251665a83b907c5 0x2b224a4cd5d0761)))) (q (q (q (w 0x18b42a849578d5e 0x259e213892092c7 0x12ba0b5c16b19a5 0x10d41e8497787a2) (w 0x267e1828e0892f7 0x2eea480c55d1201 0x13cc64549a18696 0x26ee2938490935b)) (q (w 0x16324e4c55d1585 0x272a4f1c5570a2e 0x149c6974a0b8c1e 0x33c06b87089447) (w 0x28de259848c945f 0x3a1252ec4ef091d 0x12f44b24a6b855a 0x26ee25f89ba94f3))) (q (q (w 0x1ad435b83311bc5 0x2b5c31a86010ce2 0x2c240278ac08663 0x3e42024a7d855a) (w 0x2a5e2868bd8880b 0x2aa62cb85cd1955 0x297a556ce7b0585 0x13fc4644a5f82ea)) (q (w 0x242e4858484955f 0x252626089491c0d 0x65e030805b032d 0x15ea55dc507108d) (w 0xf6a568c44d0a06 0xac24843db878e 0x2dc21d80ac95eb 0x2bde3428a728877)))))) (q (q (q (q (q (w 0x28da583c547093d 0x230a51bc4730056 0x10f43bc4b1595ba 0x11cc64a84ab09c2) (w 0x110c2534b398d1a 0x1ac6324443887e 0x16c01c8112967b 0x2d2603585ca8073)) (q (w 0x2a0e34683c71505 0x2d6623985170915 0xfe25afc5230d29 0x278e5518b5f13c6) (w 0x2dd611a822d0701 0x55251ac05b1469 0x139409d4b83818a 0x2e462fc8f228277))) (q (q (w 0xe925c9cb5b0f09 0x5a41c043fd87fa 0x155c6df4b998622 0x2eb614e820a974f) (w 0x28f25ddc51f0915 0x3414093848b004a 0x26ee0c285271376 0xfe27f803f0af5)) (q (w 0x122a255c0f70955 0xe9c6b24bc989de 0x2f964bd84a697af 0x23e1fa852b011d) (w 0xfe2527c441149d 0x1d142c646958d2a 0xa9426d4745879a 0xace159838897cf)))) (q (q (q (w 0xc7e0c18b47063d 0x2d1e1a5834d1771 0x2fd632c86350c19 0x29c61468b1114e1) (w 0x19f2065c2b70195 0x12342718b39018e 0x166c34684730916 0xade34683da818f)) (q (w 0x31a1edc61b0e8d 0x36841e840c78016 0x16c38244e3998a 0x12d42524b1180c2) (w 0x1a446784b3988e6 0x1ba443183ce97f7 0x30163468b389803 0x2d1a46fc8e911bd))) (q (q (w 0x10d446f4b47868e 0x2d3c65944398872 0x1a2431289de969f 0x23be4778b6c8c4b) (w 0x61a4efc1b91601 0x158c3dd4b018542 0x6c0d14c0b8c76 0xade2fd82b68037)) (q (w 0xe02077c0ef0dc9 0x11242ba4c0d82e6 0x1aac64d4c118a96 0x234c4bf82e70d86) (w 0x1a2462e46ab8d42 0x30de1e58d549833 0xb7a621c17319ad 0x311634882b501fe))))) (q (q (q (q (w 0x15e2623c2a11ed1 0x12a2624c4a90a82 0x148c1fc4c4b8d1a 0x5cc0b386aa98a3) (w 0x155c3e54c5f8aee 0x3206114837e98cb 0x5cc1a380331886 0x32560b88d6c9917)) (q (w 0x23b24d9cc3f1365 0x8a40194c3f8016 0x37e4136898c8067 0x217a4c6c6af0de6) (w 0xeba42fcaa90e0a 0x13c220ac029082a 0x8ec21844f18842 0x10f44fa443185ee))) (q (q (w 0xbdc15e43cf879e 0x32457c49f5855a 0xbf454249f593ea 0x166c34789f50cfa) (w 0x343c11149f5855a 0x2be64fa859b03ba 0x6c42dc82490581 0x1a3c4fa8af91322)) (q (w 0x1fa24c8c2ad0b36 0x166c34781e11522 0x2bb44c8800f055a 0x17e41f241e1855a) (w 0x11e44d347e980d6 0x7862fd81e09323 0xcde0d883370581 0x27fa4d3c1b11bf9)))) (q (q (q (w 0x2ada4faca81141e 0x40455b49ff81f2 0x287c4738ae89523 0x444114ab7855a) (w 0x1de42db4af99042 0x11a427b871e9947 0x32a613f8b988e3f 0xdf436582531839)) (q (w 0x307669e8bcb0702 0x1c122e3c2e70b8d 0x23f2655c0d30faa 0x32ce30c87471cda) (w 0x35343f889fb0bb5 0x18042cd81ab1c56 0x2a420389868fe3 0x1344350897f0d8a))) (q (q (w 0x234c21686a10d8e 0x15743e740a99632 0x272634489c8930f 0x15dc2bc84f316c9) (w 0x2e944f349fb9d7a 0xe643bb49e79dbe 0x1db449a87091396 0x1b121ccc62f1526)) (q (w 0x1dde187837b045a 0x12541528eed0d91 0x2dfc118854d0732 0x12567ba83bb11a6) (w 0x25e4465846d0731 0x3dd424a834b0dbe 0xe7c1f143998776 0xe7e3d584250c2a)))))))) (q (q (q (q (q (q (q (w 0x24d44e584011c3d 0x10943ac8704892b 0x11b42378921073e 0x1f9c64d849f0932) (w 0x1db43b787691d6e 0x11be12d8c9a873f 0xc441bd449991a6 0x1a0c6eb4759868e)) (q (w 0x25e629687ce926b 0x1b82480c1911201 0x11ec25546e18d6a 0x2d662588b588957) (w 0x27d221cc5630871 0x14b411f49f586be 0x276e2f989da847f 0x23a143c68b050d))) (q (q (w 0x17c42e2408f8016 0x237e2b188de8b8b 0x2c1a47ac5eb11e9 0x17c459e4b07876e) (w 0x242e1cd890a967b 0x65a437c34510dd 0x179c434419780d6 0x2bc13080a090d3)) (q (w 0x17b446040a1816e 0x2a0448d8e2084c3 0xd6e0ec822106b6 0x6ac71989f91759) (w 0x216a4fcc59b1a1e 0x183c3a34b658022 0x176c12e857096ff 0x1ad43ad45718ca6)))) (q (q (q (w 0x2eb628688308eb7 0x176a65ac5ef10ad 0x1a1c33889bd04ba 0x33162f68856996f) (w 0x2102222c4550889 0x6ac3d94cd78bda 0xa3d9c59b0742 0x38c40774cd98bf2)) (q (w 0x19141094cdd8fea 0x1ecc3f885b9004a 0x11fc2cd83a10356 0x212400185e50022) (w 0x27e21d0c0030bf2 0x1e3400183a10bca 0xe8600185f91092 0x215a1bcc37919b9))) (q (q (w 0xe8600185ed0742 0x1b1a322c21d15d5 0x225a351c6a309a2 0x16c3a047b38022) (w 0x188c20e47f196ee 0x89c2d549f98122 0x3407f89768b57 0x2a0416d49778d22)) (q (w 0x220c1d0888495d7 0x30240f94cdd911a 0x15d45498a589813 0x359a52cc8d31936) (w 0x15c2671c6890aba 0x1a340da81ab13ca 0x17ec3a38abd0b36 0x12de30284b68ae3))))) (q (q (q (q (w 0x22624f2c46118f5 0x2d0a63dc011007a 0x35e46da4b438ab6 0x33c6339866907e6) (w 0x3a4a5a1cb4307f1 0x5144bf4427884e 0x108c64d4d038286 0x96c2e84425884a)) (q (w 0xff41f245d184ae 0x10342c843fd87ce 0x7945604d198b1a 0xbe607c82f915c2) (w 0x2382570c57f0915 0x346e2f788e18386 0x6ac719891b0415 0x2c2408b82f89237))) (q (q (w 0x1a145948929055a 0x15a4026827085f3 0x2a72026c5fb03be 0x3522138cb170cf6) (w 0x386a68fc4750a2e 0x3c4a690cb170046 0x342e1dd85491a16 0x23da4b7c2ad12dd)) (q (w 0x23de25c80f708f6 0x3944c08ba519cd 0x339e0b98c431916 0x7343b187f51dbd) (w 0xbac73b8f49122a 0x24544f341cd972a 0xd1c3508b190612 0x39411481cd0452)))) (q (q (q (w 0xd1c4c08ba51916 0x73667381731886 0x30ea4f3c5331761 0x1d041e24c3b8bce) (w 0x92c20d8628878b 0x184c7888f268497 0x25fc09f86aa8c27 0x152427984df0aee)) (q (w 0x12662a48498827f 0xf9a26fcf4b0fe9 0x1fb43c08b110fa6 0x2ed2355c6330fd6) (w 0x30a41f447d382e6 0x290c1684397872e 0xa6614c8c0e8fdb 0x15ea521ca2f0ed9))) (q (q (w 0xfc25dac16d0a0e 0x185478e4c0f8fe2 0x3c9a614c7e707e2 0x171c3634b7596ea) (w 0x1452645c6a11396 0x337c37c45158bf2 0xfe266fc67308ca 0x1fde31a875b0fee)) (q (w 0x2e8260ecc1d0af5 0x34964c68d239816 0x140c2ba84010d85 0x34ae04680b29a4f) (w 0x173a696c76f1851 0x119433082d31276 0xd1438345cf8cca 0x24ee30d86528cc3)))))) (q (q (q (q (q (w 0x349249cc9391529 0x31b416a4a958d12 0xd1c0e185ef1e2e 0x349602281e698db) (w 0x3a9a697cf391851 0x3cba69ac0e91de2 0xcb45c944418882 0x30260dd8c089727)) (q (w 0x27aa69bc55f025d 0x328437144038806 0x216a4f5c3470386 0x3d144d94ca1807a) (w 0x352e0328b969a7f 0x35562cd85fb1a1d 0x1aa4152834b05e9 0x34c14a8a4485eb))) (q (q (w 0x1aa603581671a7e 0x2ada69fc5011139 0xf43d94d658cda 0x35ae17e82228f67) (w 0x30da6b6c4610169 0x4541384c3781f6 0xa9c5f342718232 0x2a7c17c88f297cf)) (q (w 0x26fa17cc6851c4a 0x1ce442d48f38b92 0x35d635a83f89ae3 0x27526bbc26503cd) (w 0x35145344d7d8c56 0x6f60de891a9aff 0x281248dc55d03dd 0x105c31442b38566)))) (q (q (q (w 0x28161d0884e882f 0xe8444f4d9190a2 0xe8441c48ab9156 0x14345054d959076) (w 0x311e3078c469b3f 0x369e45283a11131 0x195c32a861b0c19 0x278e25889e29b5b)) (q (w 0x36de0aa813b02bd 0x6f4289432f865e 0x362457a800e837b 0x4fc6938a589b13) (w 0x1a844bf83130616 0x24f44bf413f8a0e 0x141c41c493d91a6 0x2b8c698483989fe))) (q (q (w 0x214252cc38909ba 0x31ec45243ef87de 0x17562ea88a09b73 0x3cb26ddc7b31145) (w 0xf1c46f4dbf8a06 0xc3c3b748df8c82 0x37161b38ab89b87 0xfe21afc35f1571)) (q (w 0x28440af4dc7879a 0x373e52488349b93 0xe7e51d83b7073d 0x18a251dc9410915) (w 0xac41604dd78492 0x25362a1894c8583 0xb1a4b4ca8312d1 0x35bc40f4ddb8682))))) (q (q (q (q (w 0xb445f382d49bbb 0x35463208d5097cf 0x37860088147109d 0xe8e41b83a30e89) (w 0x1d1653a8e2914dd 0x213a53ac4751775 0xc146fa4bbb89fe 0x350415c86d49bc7)) (q (w 0xae6358851d08ea 0x395223ac0e910a1 0x2bd470d4d41868e 0xc4441d4de58916) (w 0x10b42a84ded910a 0x220c00888849bef 0xdc06b89ce9bf3 0xd1c5ff8d111702))) (q (q (w 0x379e0dc8de6939f 0x14f26fec5071075 0xfcc2c58591030a 0xd0433043f387ee) (w 0x198600587da8a7b 0xaea3edc7790911 0x2732700c1b10652 0x273637786550d3e)) (q (w 0x16442c9855f1999 0x71c0e48a429c0b 0x38362a785109c0f 0x32ee05a8cbb0101) (w 0x125419084811395 0x152c2a286a109fe 0x2dd65ba8f5e8903 0x302c4c68c9d171d)))) (q (q (q (w 0xd1c4774e1f8d12 0x257e22d895e91df 0x388630c87790e8d 0x363631e8d8d0de1) (w 0x138a711c54708e1 0x15da271c3f70ac2 0x17b40bd4e2989e6 0x17244cb417b8776)) (q (w 0x35ea46dcec911b6 0xd1c4c08ba50ae6 0x29fc44c499782ca 0x12e42714e319136) (w 0x1b8c6fb88d29c67 0x109c1f34df78d42 0x340c0894e35884a 0x196420585be9c6f))) (q (q (w 0xabc33e440b8c36 0x12b41104e3d8d6e 0xabc19182ba8443 0x4e627281389c7f) (w 0x139625884730fb5 0x313a3edc4bf1375 0xc246e149bb8d12 0x136c5ae8708989f)) (q (w 0x156428d87ce96bb 0x36c41868f5e9b87 0x3d7a728c16d0f56 0x5b46d8830d1986) (w 0x1c240e586149987 0x1c1c3b68f510fbe 0x72415284951526 0x18bc16a82d10b92))))))) (q (q (q (q (q (q (w 0x17b44698b811632 0x234c27d89628393 0x25fa4b1c97f1632 0x143e18889630a1e) (w 0x16aa4b1cd351da1 0x63454645ab845a 0x1ad42b086ee9cab 0x19d415d4e578d12)) (q (w 0x216a72ec32d1592 0x39861a4834d1f46 0x164414c8fad0329 0x188c22d86550b16) (w 0x178c25183c707f2 0x1bd4563821f0ce2 0x1d6c198891b15ae 0x3592198c55d0c6a))) (q (q (w 0x33d2563cbfb01fa 0x2d3c48c4e65831e 0x2466332846b05a6 0xcba5a7cd951085) (w 0x118465d432f843e 0x24042068d429b2b 0x2da448549018aba 0x323c4fd4b698736)) (q (w 0x16602c81fa93f7 0x1a626a1c9751611 0xa8c15f4e679c56 0x399c3368e7a9cd7) (w 0xbe617c89289cdb 0x3c2494c37703e5 0x260c16a803b054e 0x1cbc0e185ef16d6)))) (q (q (q (w 0x39be1a3876914ae 0x1aa2159c4dd0565 0x25fc45a46a98bf2 0x280423a88749cf3) (w 0x146028865c88eb 0x88c00781df0e79 0x17bc0e1896283bf 0x19ac620465d81d2)) (q (w 0x310666085be92c7 0x1bc2660cee510b9 0x2a844c94e7d929e 0xbce2a482f29543) (w 0x4fa740c4f30f01 0x2dd41be413f8a92 0x126c074834e96eb 0x26241bc846d0f32))) (q (q (w 0xcd40d782ba869f 0xde60d882ba835f 0x38a22a9c4510aa5 0x11bc4ad47998a8a) (w 0x1f940418707191e 0x1b0430a8c110fbe 0x1b066918e1e88df 0x11ba34dc6850d35)) (q (w 0x272c69382e7046a 0x1a84469832109fe 0x248449b8f9888df 0x348e043815e8fcb) (w 0x30a23fbc5fb0fed 0x7842b84e1f8846 0x2fee25c8bfa9c53 0xdf24cbcba3132d))))) (q (q (q (q (w 0x33c43df4c819902 0x33c633984a50b16 0x3a165e982511ed5 0x2dfa743c62f1631) (w 0x2e942b94b7f8726 0x3a466b78b649d13 0x1a7c32d8cef0da9 0xfa421089da99df)) (q (w 0x167435c8e8a8843 0x8dc31a8b2f131a 0x1a245fe8903189a 0x14a44a14e8b8aba) (w 0x214439c85fe9287 0x1a341e384ae8bff 0x2cd659a88588e73 0x2c3c25e808510a1))) (q (q (w 0x149449786731c92 0x2a0c6784b0f909e 0x26a433986690ab6 0x39c196892f0dae) (w 0x14a407387ca99e3 0xcb415e47cb99e2 0xaf274ac2b11d27 0x3a5400783c91176)) (q (w 0x14a43e583f9065a 0x106274bc0e719e2 0x13740d48ac51aee 0x195c32a86190c1a) (w 0x129c22183c71726 0x115474b80090cc2 0xcb416287cb07f2 0x14a407389251fa6)))) (q (q (q (w 0x1614178441999e2 0x88a221c4191b02 0x444413409b8136 0x13a226ec9c70223) (w 0xb3c06f81c30e72 0x1374332846505a2 0x13bc424833f0e73 0x3f4c20c857d0a5a)) (q (w 0x1db23e5cb0f0886 0x6744854cf196ba 0xd341a58cf10222 0x1ce4235842f1f8e) (w 0x21841c6827309ba 0x3f4c1968a510f96 0x2c3c3b084431092 0x15f42c2852d09de))) (q (q (w 0x67653881118832 0x19541b6c26d06d9 0x6741c6861918ee 0x10642c18585058a) (w 0xfe419681110c4a 0x24ba088c5290a32 0x44419686d71356 0x18341e38a8a833b)) (q (w 0x2c00486570206 0x4bc22a87850c7e 0x1864122855b036e 0x3f4c16284d3012a) (w 0x19a419686d7124a 0x44449786b30ce6 0x11fc1f7819d0886 0x28d44cb400b961e)))))) (q (q (q (q (q (w 0x216425e8d9a812b 0x21446f085ff07de 0x4461dd8fe28207 0x352457a89751ac9) (w 0x1ec0a3412f932a 0x6761648b64828f 0xab434584ad05b5 0x18b42a7842a8593)) (q (w 0x144c4244419884a 0x4c01a8e9c8857 0x1bf2009c3e907c6 0x2de4439403581c2) (w 0x20e469f884487d3 0x12b651c88728887 0x134e43983a110e9 0x13760058c2f10e9))) (q (q (w 0x2dd46278bd3183d 0x113c3cc87ab07e2 0x49a28cc6a102ea 0x12d46398b17120a) (w 0x3612294c85108e6 0x3c195831d0272 0x4e65958dbd1a8a 0x1384596832d0a75)) (q (w 0x6440238eaf1a2a 0x3ec68281231eee 0x36f45958411096a 0x4e41d685288afb) (w 0x14a64288b2b0afa 0x1bca109c2131091 0x29522c1c55d19b6 0xcac1828585975a)))) (q (q (q (w 0x309c7158583158a 0x49c42d884f0046 0x214c0c88b210972 0x24722c1c52910a2) (w 0x163403f84ef1866 0x64446985411c8e 0x644752800e8b1b 0xcac161460d8972)) (q (w 0x160c30688528c4b 0x2a3445a458390a2 0x183641e850d12fe 0x22b2359ce9b1a59) (w 0x17e42f988491a9a 0x1ce661386f08dfb 0x216a3b0c6790579 0xc14196832b0c1a))) (q (q (w 0x1f2e0cd82ba8c1b 0x183644a860d0715 0xaf2497c29d1091 0x21240e182cf0546) (w 0xe4248ec33f123a 0x47402b81fb04e6 0x1bf4161819b01f6 0x38e237eccd11162)) (q (w 0x1bf4424807303b6 0x76e306891d115e 0xb3a37ec1ab1091 0x11408e491d9442) (w 0x3ec0ed887712de 0x21442948583120a 0xd742868e7883b7 0xcac194885b107a))))) (q (q (q (q (w 0x18340ed8305065a 0x76e2948895120a 0x3412146c28d0721 0x160c0ed81910972) (w 0x1d440a41db90a2 0x15d449e80a5001e 0x14a65dd82730aee 0x14a42c1cd210271)) (q (w 0x227a294cea51a0a 0xcac41c897f0b0a 0x160c0078ac5060a 0x3a9429485411d5e) (w 0x205404988468a53 0xcac41c858392fe 0x16165628075060a 0x283c5e6824f1805))) (q (q (w 0xd5c46e82bd108e 0x3c44f82b109fe 0x1f04318460d86de 0x7dc14181c30ee2) (w 0xb0c19f819b0dc6 0x25fc6088305070e 0x1a84139836f06ae 0x28c3068bbb174a)) (q (w 0x12d42c2805700fe 0xaf2051c8490a52 0x150459684af0cf6 0x2eec4bf893d060a) (w 0x15043378f788507 0x1144423857511ba 0x227c40a84ff0126 0x28c03780470506)))) (q (q (q (w 0x9cc29484b50232 0xa0e04988028147 0x28e051818d1226 0x31242bd84730885) (w 0x46c34486bb1666 0x5840c1818d022a 0x76c42880a3151a 0x4560cd87fa8147)) (q (w 0x108c20087e5109d 0x15dc2bd86a50466 0x20e402a86c70d96 0x1d4182832b1656) (w 0x3a08dcac5004a 0x7e40dd811b022a 0x456424805703f6 0x15043468e1b095d))) (q (q (w 0x3ec2bd85771662 0x20e402a804700de 0x2f3c08a857d00de 0x21240fd819b0c4a) (w 0x76c42880a300ae 0x28c2fc88488147 0x2204478897e8147 0x3c1f48e550562)) (q (w 0x45635d813900fe 0x189440280931069 0x45608a802300ea 0x1e8c54083290579) (w 0x45608a82ad01fa 0x15d4596867b16a9 0x1144049883511ba 0x24c19588348237))))))))) (q (q (q (q (q (q (q (q (w 0x25bc1f488050236 0x15f40378045008e 0x28c35d811501f6 0x160a023c1db10a2) (w 0x2fdc0c684e11832 0x25b409383050652 0x11cc2be8d7f1792 0x1aec2b58dbd096a)) (q (w 0x6345ef857a8147 0x28c427411582c2 0x6e40e18b148147 0xa8c18282d312fe) (w 0x21540da8aed0586 0x2124798800f151a 0x3dc07d84a309fe 0x28c08e812701be))) (q (q (w 0x6c41228bf48237 0xca414b82c3139a 0x634599857a8273 0x28c27f811b02c2) (w 0x128e79888548237 0x212c07e87a313ea 0x214402380a30236 0x1404400404783b6)) (q (w 0x21541cd8b53134a 0x11c42d832d1092 0x60c59040a383b6 0x11c42d80a30237) (w 0x14a654087a28147 0x32cc206836d1b59 0x2acc76a8389185e 0x46c5c9861918ee)))) (q (q (q (w 0x1a4c0ed856b0146 0x11fc023885b065a 0x28c0c68b208147 0x35fa051c04710b6) (w 0xcb442784b50afa 0x46e023885b10a2 0x212408d85f90145 0x28c3448d168147)) (q (w 0x11e428804710b6 0x20e42a080550aed 0x69472a821b1832 0x15ac016826f10b6) (w 0x641c182c28147 0x2a340b085770a82 0x216c05186251072 0x11c016885104de))) (q (q (w 0x227a00cc1db0ad6 0x25fc50b88bd138e 0xc1430388390147 0x6a446889550c4a) (w 0xb0a08dc56b005a 0x255430380a3060a 0x11c01688390032 0x2152051c1db0ad6)) (q (w 0x20e4427821b97b2 0xb405181ab04df 0x28e0ed80470ad6 0x28c0c1896b0239) (w 0x11c0ed80190236 0x242c404401990a2 0x28e2f9857b08a2 0x15ac016877f10aa))))) (q (q (q (q (w 0x216c590818d02c2 0xabc63f411b8336 0x82415d82650cea 0xe2417884ef0236) (w 0x76c00c885b065a 0x3a00cc047053a 0xa0c418411b9d2a 0x1cc0c1811b10b6)) (q (w 0x9ba08dc07b00f2 0x9be3fe856b005a 0x105c314841b02bd 0x9b42bd84470ca6) (w 0xe1c0d282050446 0x9bc19586250262 0xa740078d850ffa 0x6408d807900e6))) (q (q (w 0x216c0ed8851008e 0x213c485885484db 0x694102886d017a 0x4c459687610336) (w 0x36143fe832b0c4a 0xb4136800f00aa 0x1ec03c80730ad6 0x21440ed80470032)) (q (w 0x11c0ed811b1642 0x2eec42d40198032 0xb400c84ef05e2 0x660ed856b008e) (w 0x11e1c88acd0715 0x216208dc0fd15e5 0x664288cd10032 0x76e64f85550aed)))) (q (q (q (w 0xd741118adb0711 0x159421b846284db 0xfe2137c6ef0caa 0x18ec32384ed083a) (w 0x90c09a826f0dda 0xc7c1c48539048a 0x29cc68b8e5513de 0x259432484c104da)) (q (w 0xabc158885912a2 0x6424982bd0cf6 0xb0c67f8ab1165a 0x21dc2ee88ae826b) (w 0x15ec22381388507 0xe24376869302c2 0xabc13681a50f0a 0x4d415e8a8d1562))) (q (q (w 0xb0c5968d1710b6 0x216c54681831d62 0x18d41418b2d1a2e 0x69442488550c56) (w 0x2ac4157826d0362 0x33fc15e82ad165a 0x9b4122826f0586 0x642498e550f0a)) (q (w 0xb0c67f8ab1165a 0x2ab209ac2bd055e 0x19ec5968a530982 0x281442c4139857a) (w 0xaf2137c01904db 0x3aac7594047808e 0x60c0b0849310a6 0xa0e00c8135159e)))))) (q (q (q (q (q (w 0x175401e80a30f65 0x2b2427788590926 0x2ac4141885b0da6 0x6340b082c30336) (w 0x15da051c019159e 0x37844828eab0886 0x28c7128a730272 0x124c56781610306)) (q (w 0x28e09a8b2d0032 0xb0c0518191008d 0x399c0118d32808f 0xca453184c3024e) (w 0x82051c191008e 0x12346ae877908ae 0x399468f82bf036e 0x4d61d088588043))) (q (q (w 0x29bc135802104d9 0x2c8c0648a0f0516 0xcac00c8493020e 0x28c023831d0652) (w 0x860c881211a0a 0x28c01084bf04dd 0x41e546889e8043 0x12fc6908d0500fd)) (q (w 0x9b203fc1911d52 0x8403f80190146 0x1fe09a80188043 0x298c261831b1ccd) (w 0x25641c740a38322 0x6ac1028203141e 0x283a09cc329065a 0x163442e41839b16)))) (q (q (q (w 0x644720832d10b6 0x60c103838f067e 0x64468281270272 0x1fc32580470042) (w 0x8409680210146 0x366423140218322 0x18f4207865700ff 0xca4507835d1caa)) (q (w 0xc743c28021008e 0x159403f40a3808e 0x16c4715873880ff 0x159403f86550c52) (w 0xd7472a863d1a8e 0xca400c8493141e 0x28c0108047065a 0x1fe023831d0f0a))) (q (q (w 0x214a051c54710a5 0xcfc660405580aa 0x642498a6f10a6 0x84023832d10b6) (w 0x15da096c18d00fe 0x124c75587cd1576 0xcb442d801910a6 0x84096805500fe)) (q (w 0xe3c19f80470656 0x4e6023831d0f0a 0x216c3d785071225 0x214c42e8019065a) (w 0x4b402a807f0272 0x86023832b0042 0x1562a784251d05 0x179430181bd0e6d))))) (q (q (q (q (w 0x39a4456407f8006 0x2c3407a800f176e 0xd7c03f88b1164e 0x22545078a810a1a) (w 0xca41958019107a 0xab4023832d10b6 0xbe4010407f8042 0x2f209cc859025b)) (q (w 0x1b6a0c1c5e506b6 0xc4bf889f0d16 0xc1400c8dd10306 0x84023832d10b6) (w 0x25fc08a81068307 0xcb442d8839060a 0x212466c80470656 0x1fc41c81390306))) (q (q (w 0xcb442d832b0032 0x2bbc70a407f808e 0x1a7c584868b01be 0x25fc50b86c710ba) (w 0x28c3bd4107855a 0x11fc0ff8e830f3a 0xd7c0168d010032 0xab4023807f141e)) (q (w 0x382c45a40a38042 0xcb442d8ac11462 0x11c03f83291502 0x277c08ac021055a) (w 0x265468488ad0056 0x22bc1dd802d1a02 0x11c03f8a0f06be 0x4e600c8021055a)))) (q (q (q (w 0xe4c0fa81b90229 0x1a404183e5045a 0x1540518be31e4e 0x25fc24a84ef09f6) (w 0x167c5db8d43116a 0x20f445783bb0272 0x66c424832b060a 0x3404196885b132a)) (q (w 0x1fc507835f005a 0x6401082ad008e 0x29f408b8d888147 0x342c42e8f9f151a) (w 0x41c27785071082 0x641b78d010146 0xcb442d832b060a 0x2a044ca802d058a))) (q (q (w 0x1fc507835f0652 0x216401082ad008e 0x64454f4019825a 0x212200cc0210032) (w 0x182c424402180e6 0x11e3c18848805b 0x33e2039c19d10b9 0x1fe25d8a7f01ee)) (q (w 0x2702051c20f1091 0x1ba431a8c0115c6 0x19c456b41078bf6 0x3be208ac5630fc6) (w 0x17642ed83b50372 0xed46f3411781d2 0xcfc78382d5025b 0x18d4074811712c6))))))) (q (q (q (q (q (q (w 0x142c20741398d0e 0x3f457e41838de2 0x6ae14b824c831b 0x295a0dec35d0719) (w 0x7fe5b681f5885a 0x2842101c65f144e 0x81615682db03a2 0x81e27b85091bed)) (q (w 0x217442d83a112fe 0x21c03a80ac841f 0x3e407a8267001e 0x253c1028aa505b6) (w 0xaf450f8ab71422 0x1a2c15688311006 0x5840b681751be2 0x1174695422d86de))) (q (q (w 0x11844cd83f884df 0x13ac5ea42839aa6 0x23b43ee821d04c6 0x2ac22e8dc902ae) (w 0x1f3a055c527001a 0x2ac057808d0fba 0x36da055c5271ada 0x87c19a808b1706)) (q (w 0x20c4140800e815f 0x98e3458ab682af 0xdbc59d800f01ea 0x2142140c819080a) (w 0x12fc261826d84da 0x7940298a9b1c1e 0x14e3458af31f96 0x17ac145c483109d)))) (q (q (q (w 0x33d442a84bf0986 0x3d4428800f176e 0x200c02980fd01f2 0x5840b4885310ae) (w 0xa044248819045a 0x2b2c233884e853b 0xbe642984bf05e3 0x200c02b827f03f1)) (q (w 0x6e417c8cf5024e 0x21544a785eb05b6 0x21440078bb705c2 0x37c07e80f901ea) (w 0x214c42b883100a6 0xa74424868b055a 0x58411688190502 0x14c0b2883080a7))) (q (q (w 0x157c13783f8845b 0x99c13486f50ab2 0x9be0f28d3106ce 0xb7a140c8e90751) (w 0x5bc345816104de 0x9be02982ad045a 0xfe422b8099148d 0x266045851b0a56)) (q (w 0x2640ad8b4d0f9d 0x253c1b283350116 0x2e241414099801a 0x17bc427800310a2) (w 0x11402588590156 0x2641718b2700a2 0x21240b7885704de 0x14c3458161055a))))) (q (q (q (q (w 0x1a2c11686f7045a 0x12e029817310a6 0xfe42af84570b1d 0x3140648dd51b2e) (w 0xa2a04cc105001e 0x1240218b0d0156 0x2162055c8510132 0x3262f285ef12a2)) (q (w 0x22c056823913e1 0x10c4a78365066a 0x32404c80ab0092 0x34a2024c8571092) (w 0x14ac1fc855f015e 0xb2204cc2ad0a36 0x2640248ca703a2 0x354c7d64049855a))) (q (q (w 0x124057894f130e 0x5cc025885302de 0x20c40b080530212 0x39f2024c05302ca) (w 0x5545588ccf043e 0x37143da8a11164a 0x1d6c0f0868b055a 0x12e02481610c6a)) (q (w 0xab404b8b3b120d 0x12402581d90d16 0x284446b82c28097 0x2062029c367129e) (w 0x157c1fc8dd50c9a 0x284432186f50ab2 0x314110805318de 0xdbc156804b01ea)))) (q (q (q (w 0x12e02481e102c2 0x14e41881651031 0x200c42784bf19e9 0x214400781690742) (w 0x14c0b0883110b2 0x12c02989ff01ea 0x12e0248a7f055a 0x4ec32086b70df1)) (q (w 0x21c69181551f5a 0x284432186f4812f 0x5bc057894f012e 0x4040298819001e) (w 0x12c07e855d01fe 0x12e024868b02c2 0x329a04bcdf110a5 0x26602482ad1b8a))) (q (q (w 0x26402585af10a5 0x308455a88248097 0x2ae6f788528133 0x12e1b7804b04c5) (w 0x12fc26184b904d9 0x5a403a8802818b 0x49c07a8831001e 0x3140b081211a0a)) (q (w 0x204c1d08808818b 0x12fc13640c99016 0x5841ff81210972 0x9c46c840c5818a) (w 0x3f4670885912ea 0x3f46c840c5818a 0x31409384bf023a 0x49c261885902c2)))))) (q (q (q (q (q (w 0x215a062c161018a 0x29fc260813b85e2 0x3f442880df10b2 0x26545048e0a843f) (w 0xc24d884f08ca 0x1af40ab885b14a2 0x214c428816d1d56 0x2ac67a821f10ba)) (q (w 0x3e407a800f176e 0x58415680df01fa 0x20f207cc0c50096 0x1ed4115880d02d2) (w 0x1d40118e2b15e6 0x3e40628161023a 0x55e34285a08047 0x16bc10fc0c510a5))) (q (q (w 0x1f341ba81fa8443 0x1ec42888491a02 0x3434405422b80ae 0x4740ba822b1022) (w 0x48425a897110b6 0x26540cd885d02c2 0x8841568ca70992 0x216410f804b01f2)) (q (w 0x48602580f902ae 0x2bcc4678453001d 0xab403784c50d22 0x2ac0ab8d65023a) (w 0x12c0b082210242 0x8c07c80c506de 0x31613389e48047 0x1ddc172862f1485)))) (q (q (q (w 0x2bcc19f836b1632 0x2a440808857119e 0x1a841b782ad005e 0x29444f940f990ba) (w 0x6e442481e503c2 0x23446c1800e8243 0xe84428896f0242 0x3fc6d5800e8243)) (q (w 0xdbc1b582ff0242 0xe84428816f02c2 0x15ac1078377060a 0x20642b6833f0d76) (w 0x2b2090c04b0046 0x3fc0078087158a 0x484579826b04be 0x58419f820f060a))) (q (q (w 0x3e435d816f0ad6 0x20642b683a110a2 0x25fa090c04b0046 0x2944277819b1252) (w 0x234469182c31092 0x2bb404380c51422 0xb6c07f81b9001e 0x214407c8121119e)) (q (w 0x5bc0b082ad0742 0x217401188190ada 0x9746ca40c58096 0x81402780f984ce) (w 0x329c0b7816105b6 0xdbc57482ad057a 0x48601188190096 0xcfc469854d1c19))))) (q (q (q (q (w 0x25fc79384070242 0x288c15e8851060a 0x4f415680c5109e 0x12c42e856d0ad6) (w 0x10644848510818b 0x25fc79383bb080e 0x21441d08b2d060a 0x314347869110ae)) (q (w 0x4f4025885d0ada 0x31601180970ad6 0x32ea090c023012d 0x39cc23080b50086) (w 0x8c0b0826b04be 0xb6c10280f882af 0x2a145088157161a 0x48442c8685055a))) (q (q (w 0x3e601180c502c2 0x3e40b780231031 0x12c1b78c7481f3 0x14c062885901f2) (w 0x100c61d40238046 0xe4c79b404b8c22 0x1561db8054818b 0x25e42ab855b0ee9)) (q (w 0x2144492885281f3 0x29cc4248de1000e 0x213a090c6851ce6 0x4242b6849d1c92) (w 0x48442c86bd10a2 0x2bb4543415790b6 0x214c0038ab7040b 0x1a441b782ad02ae)))) (q (q (q (w 0x48442c86bd10a2 0x88a0abc84910b6 0x144c0d2859d1332 0x2bcc18c899313e2) (w 0x2cec00780ff08f6 0x21443488157124e 0x216c09088590d7a 0x15844d44121855a)) (q (w 0x302c4a78b8b121a 0xf4466415797b6 0x3cdc3c5420f90ea 0x2fb43cc8c56843f) (w 0x37d418282ba8443 0x8b671288488457 0x2d9212ec01917d5 0x1a24271425f8e4a))) (q (q (w 0x9b625c890084c7 0x2baa137c0190ea5 0x11ec4bb4283855a 0x13631c804c8517) (w 0x33b214ec6891c65 0x6456342c98d0a 0xb8e317856685c3 0x3a12172c5f11edd)) (q (w 0x6409742f184aa 0xbe62f383c2825f 0x2a8218cc66d19bd 0x17cc210431b8d9a) (w 0xc7e1e08418863b 0xe5a1adc5ed0731 0x165c434436b8be6 0x287c6b58ab086db)))))))) (q (q (q (q (q (q (q (w 0xa4442443878cea 0xa4e14988488523 0x21220d2c1a51091 0x1824424429b8536) (w 0xe5e30388488717 0x21221ccc5fd1091 0xa7c42443b78c02 0xa261448848853f)) (q (w 0x212203dc07b1091 0x1dc424407980f2 0x1c6038884880ef 0x21220d4c1a91091) (w 0x74c42441d183a2 0x7560ea884883a7 0x21220ecc1d91091 0x6b442441a7834e))) (q (q (w 0x75e0eb8848835b 0x2122105c20b1091 0x84442442098412 0x83610688488423) (w 0x7920f1c1e903c5 0x7a40db41e583d2 0x2060f48080836f 0xce1bf803306f9)) (q (w 0x233a0f4c2a51cdd 0x1bf42dd43c193ea 0xffe345885c8787 0xaca202c1d7001d) (w 0x2c4c16d42b386c2 0x11441f344198d16 0x108613281e28837 0x4a229c3970785)))) (q (q (q (w 0x2fc18880db0b46 0x3ce44e38df5033e 0x32c427f839b1216 0x5765e9815c817f) (w 0xb5415282590405 0x1a8c60e420385a2 0x1552168c57b0846 0x217a22bc9ad1396)) (q (w 0x3e2c3fa445d86da 0xeec27382f908da 0x10a41a744639ce2 0x38bc4df8d2704ee) (w 0x15246b787cd0932 0x314c10142778d42 0x80e350834716da 0xeda1a7c1610225))) (q (q (w 0x19c42ec85e303c6 0x6ba214cad70c6a 0x6444541af8cea 0x84a23dca7f1052) (w 0xa2411144838526 0xe9c2df449b8526 0xe5c32c44c58c36 0x132622d861b125e)) (q (w 0x10605b80410165 0x2ce416803d1041 0xb7c19f86791385 0x76436e80df05b2) (w 0x4c406540b78d1e 0x4c675681e48197 0xe9e29883a70921 0x19ec23b82c9001d))))) (q (q (q (q (w 0x19140f282da8593 0xab45428ced14c2 0x2f4223bc0190d16 0x2e7c3158663186a) (w 0x2652271c1c317f2 0xb434e44eb8352 0x13ee14f821289db 0x2902285ccf71a29)) (q (w 0x144e1cc859b035a 0xaf229cc3ad14d1 0x2caa2a6c48b12fa 0x9647ae4559875a) (w 0x159e78f8c6c8acb 0x15b634c8e6d0d39 0xb0a2bec6fd1c59 0xb2473d45838352))) (q (q (w 0x3a164c69b132a 0x26522c2c9071a72 0x11cc285458d946e 0x168e0128a688a17) (w 0x178415886fd057d 0xb7413281e48563 0x79615a80ff188a 0x28a2bec38b0af9)) (q (w 0x2652051c2131246 0xd1c05445b18dfa 0x7641db82108b77 0x304c1778c988bb3) (w 0xc3c26d45eb84f2 0x70c3db45fd8612 0x101c29f46018372 0x180e342822c880f)))) (q (q (q (w 0x13ea303c02d12a1 0xd24743460980ee 0x326c2e689668c17 0x165c54986e311f2) (w 0x17b445745cd8d42 0xadc15c8ca28c1b 0x166c48f8cb30bf6 0x1a34196861911fa)) (q (w 0x184621a87308573 0xb6a320cbe9095d 0xd841568a7d14b2 0x283c0e882828c87) (w 0x10346c642838652 0x187c70b86cf1326 0x255c2ce440d8d5e 0xfe431e8e568c3f))) (q (q (w 0x302c344840d1326 0x2932324c9570c8f 0x165c2ef8c61128a 0x192e0d2835c8bbf) (w 0x11411181a50425 0x395c1fc466383a6 0x15842508bf68d33 0x18ec21c86568943)) (q (w 0x1a6e0d2820a8873 0x19d419481a50575 0x18ec2b186ef1832 0x74420c46a38d12) (w 0x192c16144198c7a 0x1e6c1c4464b8712 0x1b4e19682c28d9f 0x1cf2320c6110c81)))))) (q (q (q (q (q (w 0x1b4236dc3b703aa 0x70c50346d1865a 0x28747228e428dbb 0xbf4338849b0b6e) (w 0xe5c30c891f19ca 0x1a413f8bce85fb 0x1e9c133809e8b6f 0x111425c8e471ad2)) (q (w 0x21ca04fc55b078e 0x1116441800b185e 0x193c32a8daf0935 0xc6c4d18a1c8de3) (w 0x38a237bc3970dfa 0x2d1467446f98c32 0x1c9625c829d1b0e 0xe5c30e82930cb1))) (q (q (w 0xfce22a83f28e63 0x16fe1cb86fd0b7d 0x1a242ae8ce31b69 0xf9c27884628e6f) (w 0xeec0cb8cad0396 0x16fa1f3c5970bda 0xbe2231c7790c36 0xbe672688f909be)) (q (w 0x32da26fc4b111bd 0x13c631a8c39136a 0x2b9239cc1930e89 0x6ce31381b30756) (w 0xf4c37a843f0e6d 0xeae2ae84730962 0xf320c8c1910721 0x35d4379443f8316)))) (q (q (q (w 0x189e344855d1aa6 0xed431580df0501 0x70c7f186dd05aa 0x74c03e42818aba) (w 0x198e331820a8e7b 0x24bc61c840f1a9d 0x1d1631a875b076e 0x10a42f1804f0751)) (q (w 0x19c431a88e90d0e 0x1952214c55d15ae 0x1d8622d87538c46 0x10a621483c707f2) (w 0x104c2448581071d 0x1e14291845b0caa 0x354433986b707f2 0x18d43ad8b670c2e))) (q (q (w 0x40402883a8871f 0x36bc0d98051801e 0x19d448d86230cb2 0x1574544828b0ce6) (w 0x354c1fc845b0d16 0x2a02080c6e106c2 0xa0c1c489f1034a 0x102c1fc41b3925e)) (q (w 0x69c30e8abc8753 0x122638c8872834f 0x27c22c0c079001d 0x2bcc57e8993034a) (w 0x2ada370c68901fa 0x23ac44140f581ea 0x21cc00188748ee3 0x35e466584a48ef7))))) (q (q (q (q (w 0x1a2437986f50ce6 0x19f4192861e8eff 0x158423c8237165e 0x302c370840d07f2) (w 0x177a30fc6890d5e 0xe5c32845df96fa 0x177e1cd85de8ca3 0xc30fc61f10a1)) (q (w 0xb0c1c98de28cfb 0x1b861cb86fd1a0e 0xe4c2df478390aa 0x3cc43c147858c1e) (w 0x187a33ec67d10b6 0x1b84130461f8022 0x187e33e80bd0c3e 0x98c33ec40d07f1))) (q (q (w 0x36ea370c6891816 0x5cc3288c9f0bbe 0x1aec3708823114a 0x187c0018693099a) (w 0x3c743c288788bbf 0xc2aa8f391e6e 0x15ec2bb8423007e 0x10ac10d465189fe)) (q (w 0xb4418286d90ca2 0x207210dc4ff0aee 0x86c328c1730046 0x16541e1421b90b6) (w 0xf0e3e48c230726 0x3cdc78e8785104d 0x1e0e00185551e72 0x1e0c3f88d2f03b5)))) (q (q (q (w 0x108c69e803f0006 0x25c27f857b0aee 0x177c36c821b10b6 0x16c405e41db8c3e) (w 0x12a433d82ba8437 0xc143b7886f01be 0x150421182d11852 0x15dc01f8d3d0af6)) (q (w 0x244404b84ff1796 0x1a2437082610436 0x1a4c26686fd0be6 0x17b46dc45df817a) (w 0xa8c1ef822a8f07 0xd141bf8251059e 0x15ec2118c290ede 0x2f2c2bb803f1a7a))) (q (q (w 0x86c488828509fe 0x1bf42ef878304c2 0x187c0ed80bd0be6 0x198c2c0821283b7) (w 0xe5c3da8e3f0512 0xbba10dc6fd0ff6 0x313c1c0837d0b56 0x213a115c3f10f56)) (q (w 0x31ac20d41db83b6 0x3254033854101be 0x76c426425199aa 0x2f041a841db90a6) (w 0xf4423e8c6884c3 0xfdc1fa86b508f2 0x381c16a42858d12 0x2fbc521410b8216))))))) (q (q (q (q (q (w 0x2632151ca3506fe 0x3a3436b43519efe 0x25721e8cc0b0c42 0x18f41fc822305fe) (w 0x240c605894307a2 0xfcc7d543d190c2 0x157425c829d0e4a 0xc141e8885a87bf)) (q (w 0xfde1d0885087eb 0x3a2c6058e8d05f9 0x20fa17ec1db10b6 0x114c1be831117b2) (w 0x361c0b084ef0822 0xfe433b845b1a32 0x1dfc1f9833f0e6e 0x157425c829d07be))) (q (q (w 0xa7617e86bb03b6 0xfe431180910499 0x2c7437981a50d6a 0x246344855d1aa6) (w 0x365c31e830106d1 0x157423c851b1cae 0x11546d9424d8d12 0xe5c37e840b07f2)) (q (w 0x102e19a80908603 0x3541be8831067e 0xc144f8441b8526 0x69401188190836) (w 0xa740ed884b1236 0x18a431d86548837 0xa7614e881888f3 0x1184180847907f1)))) (q (q (q (w 0x5840b78273079a 0xcfc126837d06f6 0xc06344855d163a 0xc0414989fd0815) (w 0x1aec0ed80d51062 0xa7417e841b058a 0x13bc31d89cc8603 0xa7c3e7840b87f2)) (q (w 0x5840b783cd08c2 0x11e4151885688f3 0x1a242ae833f049a 0xa4c04842a3858a) (w 0x1a242ae82a3163a 0xc3c18883091062 0x76c14e8301060a 0xfdc66282fd0836))) (q (q (w 0x15741a84091909e 0x24442641db8d12 0xa461488cfc8123 0x216a149c0190121) (w 0x1bf41d4429d8dc2 0x24bc41386a3072e 0x2ebc53b42a384c6 0x17b412880d51062)) (q (w 0x1b6479882a310ae 0xa4c34984cd053a 0xe42128c8530122 0xa460c5832b0522) (w 0xca4363835d1c95 0xca43254293860a 0x3064048892f053b 0x94604882510aba))))) (q (q (q (q (w 0x1292151c62b17a1 0x94442742fd8ce6 0x15c65c891084a3 0x84c71581b302c2) (w 0x2f40a586fd151a 0x24bc42880030bca 0xc06048801904a2 0x10ac0dc8b03112d)) (q (w 0x1a2c15682831582 0x127c21686aa86a3 0x71c5368e71129a 0xd4443980e9147e) (w 0x225441083bb0bda 0x1b6418088991126 0x71e048801904a2 0x1b9c07481630225))) (q (q (w 0xd4439c88730192 0xa441d08b4f1042 0x640e388511b4e 0x246349809104a2) (w 0x7ba064c4ab001d 0xfe436b85610c42 0x23941938c0b0a6a 0x7be0018850838f)) (q (w 0x3a11bc2371321 0x69424142518352 0xb862ae82e08523 0x183c180cad30b71) (w 0x2d3c6f680a6864f 0x61409340a78d26 0x28641c98c4086a3 0xea614482128723)))) (q (q (w 0xb5e16b84310411 0xc9a0c3c29b030d 0x1f8c674429b860a 0x157456b867109e2) (w 0x4541fc43278eb6 0x276208ac6351cae 0x1a6220dc59b0dfa 0xafa215cc0b081a)) (q (w 0x1b6c1118431855e 0x11e62cd8d550dfa 0x216a20dc3990835 0x120e31a847d8856) (w 0x106c25144ab8d0e 0x146e04884ab09fe 0xedc14481d50421 0x423))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,1026874047126118425),(5,139103321989175),(8,16979255381),(9,3837283092687050965010),(11,257522661221307960915172458512),(12,1581209),(13,160535408902181),(16,84121834545192),(17,12281454625),(22,16712015912),(25,2398355982997856133142),(26,1751930493294796804),(27,247720521641435143),(28,21442624430087),(30,139102516093015),(31,563003285440143392),(32,7674638256168252833927),(35,136904298405928),(36,1148544361098125345),(37,4612235524109293625421),(38,8523427190833897922695),(40,42374132395544696949446846597471289476),(41,85772108046369),(42,66498778963805884010651727),(44,3837138962656105013255),(47,3837377657284981891077),(50,57177356419077),(54,1035933475532513344),(56,79723788034088),(57,1143967637505220663),(59,79723788017704),(60,84121834528808),(61,84122371432488),(63,136903627317395),(64,684622468900487209),(65,4021840617514677665836),(66,139104865656919),(71,1013422626838913157),(72,1148544363044741160),(73,68725986533393),(74,4685765758936722677785),(75,123155503390753),(76,1008892088639037473),(77,932347388990988431),(78,4685936917166730780727),(79,8781690634309157380249),(80,62871743399174749788635270),(81,70126183859667699789512744),(83,4340960599792309760630947893133397),(84,4686036000755103023164),(85,123154966519841),(87,779210707002646673),(89,5608368711287790272536),(91,8523219990610918957096),(94,126459139006569),(95,309516445619334247870114373656),(96,1270064574820999191),(98,108310284689493),(99,69823915677937673894011027),(100,74356907868122318575288452),(101,945858736622321811),(108,51682885181459),(115,1139534415481471191),(117,1787976884513071108),(118,117112150016204),(119,13503588686185123004494),(122,1107991073731584147),(124,9335065929423309217937),(128,5172628536712198137777280926482473),(129,139103523578070),(130,117657945956485),(131,1148544913942167745),(133,255041340054112651657076809753),(135,69825297129531),(136,77077211823232328862720041),(138,1148545463832207564),(139,609138438975003871652071530521),(141,1108003718115483801),(143,8191327264454791602311),(144,100613635973145),(150,1148545463831027751),(151,8302025743848871223449),(152,69521425955105633276846121),(154,16643711061),(155,8486529200182671515712),(156,77077581330136376671658009),(157,126458064986134),(159,4686035998007800365085),(160,68726725247027),(163,76472970765273749857050711),(164,51131653275677),(165,1035911485299957784),(166,9335016377178527531072),(171,1148557007630336183),(174,38387896039554180803002384),(181,53332622417937),(183,79169199546393),(188,9408307908583805607961),(189,4686017986907825692697),(190,8228238769199743475852),(191,106113677393948),(193,631424986976139923055492735008),(195,7121298999745717608488),(198,1148536114761793689),(200,1013416031648350361),(203,31435871780660138572193801),(206,572010484829167671),(208,160531650773029),(210,11611185192),(211,127008962355240),(212,11074052136),(213,8707732500884695056524),(214,125905155432488),(215,138000320405637),(217,135252883726376),(219,1026915284114505769),(222,9408708775685859410080),(227,1148557007630295197),(228,2576175541247389840785158816604182),(229,468429891281559557),(230,38387158345440414719606809),(231,123708011634845),(232,100617059360808),(233,96218475716648),(234,127005338427432),(235,100616522227752),(236,127005875298344),(237,140204712927447),(239,609136625549358421578225959044),(240,15504023735),(241,819750800901324841),(242,74357424376948135702872105),(244,1416262035217067225583749366279567945563971608),(246,123705863938112),(247,117655865196629),(250,4095636603756207259692),(254,103914653884478),(255,2576168107864461350941290377101356),(256,1026939476591927428),(257,38388006918205595376345110),(258,1031442524450209943),(259,38388006891179600975142974),(260,792724804889280552),(261,1044931881714614312),(262,8560081975006121230376),(263,1139528365683712054),(264,127005338173480),(265,1044931881580167208),(268,83568722632727),(269,125904618725416),(271,37782068160772249273704454),(272,21104030036372685446239567487525290016),(277,170158465473180469058262676274184978808864),(278,16712122408),(280,463918594536169494),(283,631425893670450585335227932864),(284,105015844151461),(287,139103321989277),(291,38085000704551694606196761),(293,138554371768461),(294,631417430193539546860234391709),(296,90719508283432),(302,106111328813080),(303,572010484829167648),(304,38083524784860919811653676),(305,1148544363515281623),(310,9408852905719288570009),(311,1148539963722612760),(312,959350843404001413),(315,38388006918203397829484569),(317,1026904286045216792),(318,292766964148076561),(320,631417430045465645774994333737),(321,1107991623890296872),(322,42373807869564909776436282844815491206),(323,1148545463832027319),(324,11879702568),(325,8486502191234995904659),(326,106115489980576),(327,4058752127205888040982),(328,127554959769640),(329,77078097798422107819843676),(330,1787959290313760772),(332,12483698833),(333,1044961018638082109),(334,1148524019664134184),(335,11879456808),(337,9408965499558934593647),(340,338946495361295688851917250520001003462680),(341,1148539963522310316),(344,118761551192104),(345,9408947489556995211447),(347,127008962699471),(348,1139537714687434945),(352,12617810067),(355,562985691710447648),(356,9187451443337139265668),(360,37782510959200007860224032),(363,57733181580107307199561768),(364,104465886920854),(368,9408852906269715390617),(369,4685941425715099918383),(370,463922444504588329),(372,468425493705162760),(374,311980235037594151600418504708),(375,1819489987813892140),(376,572014334193311791),(377,572017632325853206),(378,571990141984759834),(380,2555883222985489329609869976092716),(382,9261373532570816012486),(384,1062977070777729188),(385,3579060193706555678737),(390,292758717542432797),(395,441397847553171511),(396,9408911450314413629510),(397,9335097457920578281661),(398,4464566976134622248968),(399,572025879065714767),(400,563017030140862524),(403,1148545463832289495),(407,7121222423158889529484),(408,5172623585254272451159288867651735),(409,1463717709329129476),(411,139103590301869),(413,109414628261896),(423,88512363937800),(424,1013428673951506568),(425,1432213955031851062),(427,68725651152941),(428,4464607518428148318249),(429,314474553374961569013124489260),(430,140200686117036),(431,1040437629077045423),(437,563016480653418504),(438,4464575992126815543303),(444,125906699305133),(450,1026939476591558788),(451,2056366),(453,136904835899432),(455,9408879932815147802814),(456,70126146885093315647807548),(459,15638241320),(460,128108608659496),(462,1116978479696379989),(463,11602063208964857975671800951727438177526618636332),(464,8120885333),(465,557140121031331022552951160860),(467,1031443076219510941),(468,1044931331824353320),(469,77078097834468498770403518),(475,15638257704),(480,1108011415368032406),(481,574473393068976076498267340832),(482,30830781623002576042795014),(486,1013431975707672733),(487,77078245480472634096861318),(488,1148557008301646012),(489,9076811516241478590662),(490,74357645706351824906617007),(491,1892472),(492,414377900465774601),(493,127008962617540),(495,631425590848695363870840299673),(499,311998673296354778566795640857),(500,9298113876332685008950),(501,3837138962656239099909),(502,88255422205017766615908356),(503,16980295892),(504,224306412503116),(505,76170628670472686065541273),(506,1148541614467022909),(507,14362288213),(510,97926828761958441661038596),(511,16577388670),(513,68727664648261),(514,824250550828695592),(515,4021840619162602684460),(516,33249297426088228964261943),(517,5172623582534041796593379932766333),(518,140204713099469),(519,130857454641328),(522,14228693133),(523,1135037413527888044),(524,1148522370866470952),(525,8523427155094132138024),(528,860287595594170409),(530,69827377635407),(531,69827377619015),(532,42373970151126170817317549511334543533),(533,1148557009711120599),(535,1144000077460652117),(536,1532068),(537,76473745614135025456586965),(540,9408884431467107180720),(541,7637744768020833730696),(543,1013431975707943069),(544,15436669071),(545,1135023664799686749),(546,1139534415010627648),(549,436900846203306001),(551,563003284902903825),(553,125909249589288),(555,309517654397570906560058212428),(558,170161290143531123540902925155333061099524),(561,8449590687589555871784),(567,4686035999657739141205),(568,53332622827552),(570,117659958190103),(571,631425590848654813878249791529),(572,135255434240040),(573,136896043286552),(574,1148553160883363964),(576,314474552747722727613100892230),(577,1148553160413601916),(579,1067474072463122637),(580,954863187030900790),(586,572025879132741702),(587,70126220505415531740192793),(588,572025878663061551),(589,12483698728),(590,10470228053),(592,5172638438419049904432238447263895),(593,1026889442638176341),(595,999917878962077846),(597,140203236450428),(598,7822239228153448603702),(603,136904567431383),(610,1044961021927202980),(611,9187523506980572004504),(612,1031448023484866600),(617,963886880704634934),(618,1035875746742345753),(620,88520953921552),(621,17531453724441157293981700),(622,1139534415145738326),(623,9408879932815282184399),(625,5172633486054134205238603736866857),(626,69219305198682468769243342),(627,38084963802053049397657676),(628,1035913686403563605),(629,12282011688),(630,16711876648),(632,1148555909259911376),(634,83020040880215),(636,9371981942711529709673),(637,1044925283235332136),(642,53331481591837),(645,74357424381469331945603206),(647,314474552710811219017844899869),(648,29017651170518961356374044),(649,1040457422299242536),(650,544979540074897433),(652,4686035998007196393489),(653,77076954055213952960995368),(656,1139540462795194525),(660,968380035039068310),(663,88859885128365020432220200),(667,631425892858780334742899753116),(668,1031443076353794181),(670,1751935993403334700),(671,4021840609816753848364),(678,7969952822023823532154),(680,3542202753600629358668),(681,53332622712849),(682,4649007398023202455628),(684,1031442526463271045),(690,33551454891329966674599942),(691,35893516918730857462395918892006711334),(692,1071984270166769830),(694,16711876821),(696,71939794170730649237487798),(697,1819489987679600669),(702,1121522215592075304),(704,689131016531525672),(705,12617556008),(706,609131789255725604258800877700),(710,1121514519010926725),(716,572010484829167641),(720,139654487007382),(721,972895731307323525),(722,684616420914888728),(724,57179302330373),(725,468429893160804397),(726,106114617499808),(727,85768417058849),(728,15369429032),(731,4464575972337149878289),(733,4686036000755103006775),(734,140200013987863),(735,129757741613096),(737,125358352932996),(738,463918594938707993),(739,4021678473083544256540),(741,4990022472863264538348699038982152),(742,2576175536109455283082613892792364),(743,609133602643964089856338354214),(744,468430990793498671),(745,14757823148216879308818),(746,1139533865389334624),(747,9076798001593969721415),(748,1040432131048800296),(750,495452590638030889),(752,125358822826131),(757,14905261975772955222054),(763,55531914207237),(766,309504657116664303963546468356),(767,16980295801),(768,77077470618077465642606631),(769,16711606312),(771,17114800168),(772,1044925283235307560),(773,572025879065534511),(774,1035951067718557792),(776,129756265242800),(777,4686036001857030864941),(779,140204511649982),(786,12953354397),(787,1148541614467678398),(800,609137833884810180351634047126),(801,1148553157863243959),(802,1135012671898640540),(803,140204712845501),(804,140204712960215),(805,1148524020469465128),(806,105562780213273),(808,684600474036781089),(814,38387859348748908074704921),(816,100065759912069),(817,8560127016499953066024),(830,1148557009710956750),(832,70126220505421030774784055),(842,8302025744948584366240),(845,1044931882184392744),(852,38387859321709717184815129),(853,2555858464184223903071264458350610),(854,1004350549820629014),(857,2535603288052326241976796079046700),(860,9076816018191838306482),(862,16979533911),(863,1148547661311639727),(864,140204712845525),(868,563003834994483255),(871,9371815287538842992813),(872,139105000063169),(873,16980123812),(877,1108012517094187048),(878,4058752127206357917737),(884,140203236565190),(888,74962182529262065777508538),(890,140203706269886),(891,9335083947121696170024),(892,9335124485017309995220),(893,213856219611140),(894,15369281576),(895,216055242866692),(896,139103590424759),(897,222855504085979434330626260996),(898,218254266122244),(899,213858904293420),(900,222652312633348),(901,139103322153046),(902,224851335888900),(903,117108324352147),(904,138544975421525),(905,4685968447862754230310),(906,9408911461860494532791),(907,468429892288651341),(908,819740904289640502),(909,572025877857574941),(910,869278299288158232),(911,563001636575420442),(912,1067410293070004260),(913,3252501),(915,864796143762391196),(916,3350805),(917,3186967),(919,3252503),(920,125908041441320),(921,139104060145843),(922,3350807),(923,77077507516135194125549774),(925,4685909891720541560857),(926,52896666505286962776145960),(927,3350811),(928,224855832338438),(929,70126220505415531538866201),(930,1148544913673560104),(931,129757876101316),(932,3318049),(933,29319845718424221232062489),(935,53332488495121),(936,3252517),(937,1071971074282225837),(939,3350821),(940,4686035980413466705949),(941,140203236532443),(942,3252519),(943,869298094659051665),(944,1071980420131061933),(945,3350823),(946,468410098126192657),(947,1787960941527588882),(948,217707194990636),(949,571992890763640861),(950,222105241501740),(951,224854020571180),(952,7896161332229927927872),(953,1148555359436914878),(954,1139530566318129309),(955,563017027993190445),(956,1031444175731146949),(957,7896161326732369788982),(958,16979886237),(960,216060075294796),(964,378317763405463556),(965,3320796782122099744774),(966,125352446451797),(967,3187007),(969,463918596079673369),(970,4648863265240792809516),(975,3318085),(978,4021840617514879008812),(980,468427692124086289),(981,222657145061452),(982,563017029805154349),(983,572010485164728352),(984,15052948535398095282194),(985,1139536058171293783),(988,110016861721360227189096492),(989,1148557009174118615),(990,216060880781411),(991,119860794851527),(993,436884902144081945),(994,9334872225705158426652),(995,1121523860765065240),(997,12617924645),(998,572025878663061566),(999,1013431976714281105),(1000,47830903496711),(1001,4612122914325856264217),(1002,391835709717291015),(1003,3285359),(1004,1130522268155822230),(1005,123709353599129),(1006,140202833862860),(1008,4649142491166938611741),(1012,544974042382540825),(1014,391851654649405462),(1015,131407143190700),(1016,1842018980529963033),(1019,1148544913942257870),(1020,140204578439324),(1021,1343635),(1031,17593863946245),(1037,562985690569449504),(1049,4612122903328390979609),(1072,1148557008301646014),(1073,140203236565127),(1074,127558718496901),(1075,15053106167432971141196),(1077,2535529008627654552108231844962350),(1109,1144031967324389497),(1117,999917878962077875),(1125,56631157776466),(1127,135252682399894),(1129,69827377741886),(1130,51682885672982),(1132,563009333223923780),(1133,38387195238944507204976679),(1134,12953469085),(1136,3837386676579804192790),(1137,56631157776406),(1139,1148518522240204950),(1140,140203706269907),(1142,8117549265122436989068),(1143,572017630178107414),(1144,1458237),(1145,314470321470447071964445335577),(1146,463926289976598566),(1147,1148541614467260563),(1149,140204712886460),(1150,139103724937380),(1151,140203236565158),(1155,9076694401208206639236),(1157,468429892758446116),(1159,572008834085085206),(1160,1035927977974374454),(1162,572024229395554366),(1163,31435871780664538833403927),(1164,17282053276055325211179728296827092996),(1165,1148541614467506348),(1166,846766894060331046),(1167,139103590645948),(1168,3320765255823988736044),(1170,16711950551),(1173,1540243),(1174,572013784035156053),(1175,12953460776),(1176,120960776331477),(1177,2109620692289712716710386317246500),(1178,136904768675993),(1179,37782363340203724858834988),(1180,3837386689776091390007),(1181,8781695140107338227888),(1183,1139529467276443805),(1184,121510330744989),(1185,139103322087612),(1186,468430992672677956),(1187,4648867771589668995111),(1188,9187505486534479650948),(1189,16980000925),(1190,53332421566486),(1191,140200551833772),(1192,17114800360),(1193,9297843613625530097688),(1195,140204712960188),(1197,69825498669118),(1199,1139534415682797773),(1200,5756068766866458976280),(1201,1148548762098712766),(1202,17114800344),(1204,69823768099481484590227666),(1205,118207768879236),(1208,16980041885),(1209,69825095983126),(1210,100615582834820),(1213,126457864577158),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,869298093920936096),(1220,4095636601008770613294),(1221,38387195238940657437827113),(1223,83572547723273),(1225,16980091054),(1226,1499300),(1230,3984965149814021595204),(1231,121508719485053),(1232,69826370822199),(1234,468427692124217361),(1235,1031448573240705197),(1239,1148557009710751933),(1240,1026926273861558336),(1241,14610393316862055415837),(1242,130857454665901),(1243,136904768676053),(1244,9408974512256620175567),(1245,9408839394920943370390),(1246,140204578291884),(1250,83015275585544),(1251,55531511914578),(1252,1148541614467752086),(1253,69827377856604),(1254,631423777755100332456842076252),(1255,2576175530365655480172649411510297),(1256,129757942767783),(1257,106115691372721),(1258,9298230997419579277484),(1259,454902049835130905),(1260,70126147164337935236169813),(1261,544991085953859592),(1262,454910296306556953),(1264,138001393885276),(1265,123709488275616),(1267,1139528917520515229),(1268,1026920776303419446),(1269,4685968447310448222249),(1270,1071986469256175665),(1271,125358554259621),(1272,12617965732),(1273,468400752277372953),(1275,12013584516),(1276,8117504253867792375965),(1277,8214690364031415881901383115702304),(1278,105565935550637),(1280,100061396803607),(1281,137997098778716),(1284,108312969494662),(1285,130300651741276),(1286,217709342736460),(1287,12953559214),(1288,12685000861),(1289,140202632290487),(1290,1143993478645817425),(1293,74355948493304299130757207),(1294,1139538264443338916),(1295,1458349),(1297,123709488275613),(1298,864776896871931929),(1300,563003286044188704),(1301,436900846605959197),(1302,563003286043729945),(1303,222656809082886),(1304,116011228913830),(1305,122606351818844),(1306,30238717452295),(1309,972894631594934429),(1310,117112149426308),(1312,8560320698775009263749),(1314,22542136057878),(1316,563003286044024861),(1317,9224480046622218576019),(1319,62871780468309880617443461),(1321,1121531562716471449),(1322,139646366089276),(1323,4095636594410358423596),(1325,999917329071923353),(1326,117112082825309),(1327,436884902009708561),(1328,1135012672032882844),(1330,1013431975908450337),(1331,140202699579488),(1332,118761685950660),(1333,1148555359101272247),(1336,139103590424753),(1337,16712122597),(1338,120411020501149),(1340,140204444491989),(1341,136905708282069),(1342,140200686051463),(1343,2040039),(1344,106115691372716),(1345,8523409190731657134287),(1346,1540279),(1347,118209782145156),(1350,17114341536),(1351,1013416030843027613),(1353,38387490413869084560539692),(1354,1148557008100319445),(1355,563016480653484061),(1356,9408884439714383716527),(1358,972875386785570949),(1359,12953510048),(1361,1013428677844263072),(1363,9076870067985173766183),(1364,3837386693622905561120),(1365,105011884302430),(1367,9372080965826292457557),(1368,2056380),(1371,135252816617622),(1372,1040435979809603759),(1374,129757876101284),(1375,896273507364388902),(1377,9076811516241478590614),(1380,139105000005820),(1381,56630687973398),(1384,68725986926624),(1385,15235252388),(1386,9408947490108965699750),(1387,140204511650014),(1388,1859748),(1390,1040457422433992870),(1391,38386715538020300755558444),(1392,8302039254647753556129),(1393,140203236270257),(1394,1130533264211607716),(1395,495453140528324646),(1398,15369388165),(1400,140204712632503),(1401,135252212572310),(1403,16711983287),(1404,1139528367697231896),(1405,117659959222405),(1407,8117414159882596360325),(1408,869299194304897169),(1409,56631627538470),(1410,1139540462862303355),(1411,53332153065494),(1412,140200686051478),(1413,1148553160883183793),(1416,218254735982601),(1420,69827377872958),(1421,9297978754048064987190),(1422,1148553159809417388),(1423,9298194926832661831741),(1427,136901949841558),(1428,16712007863),(1429,118211795779737),(1430,2023612),(1434,983142),(1435,824242854582960260),(1436,9076798001594171441305),(1438,463901000940683289),(1439,15301812329),(1440,1026920778719633462),(1441,8302025744948584440012),(1442,1148541614803321039),(1443,4685756755037546446876),(1444,4990022472863264538348699643019289),(1445,7047444454062500708488),(1448,136905774383158),(1449,6936444201607549853764),(1451,31131979875570177766735876),(1452,123709756727509),(1453,1540283),(1454,8214633398538551623253020993798148),(1455,1013428677710028960),(1456,563007134804648013),(1457,105559626096665),(1458,8322211925),(1459,140203236507838),(1460,4612154448319676391460),(1461,3837386676580274069545),(1462,572024230267854903),(1463,3173083187703512612868),(1464,122604070346814),(1465,279253416822448153),(1467,15089819488501457166344),(1469,15089819488502061203481),(1470,53332421550148),(1471,127008961830981),(1472,34088551653395),(1474,572010485097168925),(1475,572010485097603104),(1477,1148557008100319422),(1478,106115690905654),(1479,1148540514956067020),(1480,544961945942655001),(1482,4575067281746162974748),(1483,378317763069919236),(1484,562985690770677777),(1485,105011884277854),(1486,56631157809239),(1487,3837386691973973729321),(1488,139103053717710),(1489,222653050986502),(1490,69822679752751),(1491,9076811514592278274198),(1492,454910296977645593),(1493,85768416796697),(1496,120960709206212),(1497,968374535333232772),(1498,563003285104500765),(1499,15369429125),(1500,2361457992901016780828),(1502,12953510062),(1503,9408974506756511072358),(1505,4648867771589467684908),(1506,4648867771589669011500),(1507,68916889244808477129572509),(1508,118761551708253),(1509,68725651284027),(1510,68725651234845),(1511,4464575966839121977352),(1515,1031448024223228109),(1517,17114833069),(1518,8707800048278948495422),(1520,7932919676104843198518),(1521,3542180230654153293840),(1522,69521425955105635625517190),(1523,2287643987311497232388),(1526,572024229395554336),(1527,468430989786751023),(1528,279253416017141785),(1529,60480052568151),(1533,8302034750498168823961),(1534,1148557009711014095),(1535,572025876515348512),(1536,1148544913942167758),(1537,2361444477154332344336),(1538,8523395679382884892825),(1539,314456114820962973672685223952),(1540,3837170492802037260324),(1541,140204712845519),(1542,436884902009765913),(1543,27203967239144243122667545),(1544,69825498677327),(1545,1819489987478298665),(1546,68726725025851),(1547,12616884261),(1548,1148539965200146604),(1549,15944596504593),(1552,702645111263600673),(1553,3837386691975785865248),(1554,869298094457880751),(1556,123315045737117300424278060),(1557,14905261975772418277405),(1558,4685909879624235933725),(1559,16980123831),(1560,121332028120386471392262094857),(1563,8523368657784918974599),(1566,5030646715912979893412611723821206),(1567,8117549265122436939909),(1569,4685909879624235933721),(1571,1071980419325501549),(1573,8523395679932775022742),(1574,140204712902839),(1575,1842040971433844782),(1576,1013431426824708302),(1577,563017030409134125),(1578,3173159765939943784452),(1580,50583642480708),(1581,1139540462862303419),(1582,1148553159809441964),(1583,4686035998008270356505),(1584,468430992873914404),(1585,12953510045),(1586,123710025162956),(1587,34088820334614),(1589,999917878961684551),(1590,4503229787092090940668270696914985),(1592,131407143452876),(1593,1026939476592181380),(1595,139103590383803),(1596,4990037330259578008139171506864280),(1597,1139537157682937943),(1598,572025878461554743),(1599,139104999653550),(1600,35738289020960),(1601,609133602681357536392912240786),(1602,463918594066292761),(1603,136904768659609),(1604,121502545199136),(1605,38388006873149258003234844),(1606,563017030140698653),(1607,1824027674583752780),(1608,14646962510098753191940),(1609,3837386668332997222436),(1611,1035951066040688711),(1613,69827377872990),(1614,140204712829133),(1616,117106310848599),(1618,17114833079),(1619,11946803357),(1620,562985690300915729),(1621,119989097514885949906165778),(1622,563007134804754509),(1623,130307430326404),(1624,68726255427661),(1625,1139537714687484116),(1626,126451958226985),(1627,77078282337941882249027756),(1630,9408902454662783434928),(1631,79171347529760),(1633,314466089639638480371205775385),(1635,8486204919017993150497),(1636,42374132388109497791028127430919815206),(1638,123709890928846),(1640,16711868569),(1641,53332622442513),(1642,53332622385169),(1643,1035913684323213340),(1644,66526292647977),(1646,1117010369560707136),(1648,136904298651801),(1649,9408852906269715611783),(1650,139105000005852),(1651,4685909879623900176409),(1653,140204444491929),(1655,76472675504762084393787460),(1657,292768063793995808),(1658,972865490711093381),(1661,16711983320),(1665,69827377242141),(1666,118757994471559),(1669,6752080345311889596503),(1670,55313042283380487756718167),(1671,127558718603437),(1672,571992889958408224),(1673,56631157776469),(1677,4464575975085928947734),(1678,17114800357),(1679,123709756711065),(1680,118761551110277),(1682,1035927981531652233),(1683,563017030140936269),(1690,4685972942113311342617),(1691,1148541614803247264),(1693,563003285842878496),(1694,563000535318634528),(1696,4685765758937326624785),(1701,31435170547653219069345798),(1704,1148544913673674942),(1705,140202833731774),(1706,15504023725),(1707,9335178530960543547549),(1708,2662693),(1709,9076770979996205965462),(1710,118761551708365),(1711,9408879927867479834831),(1712,436884902143926289),(1713,572025878327336989),(1715,9076798002144061571207),(1719,4686035998007800373303),(1720,14362312789),(1721,1139528917520195737),(1723,1035932929870848134),(1725,292768064666312729),(1726,9298203973619302105199),(1727,972895731307741318),(1731,9408852908468806017232),(1735,8302007728900203028615),(1736,14363033721),(1737,972865490710093833),(1742,571992890495352854),(1743,1067422939064475677),(1744,9076798003793396162695),(1745,7563957791726800871560),(1746,139103590686877),(1748,2597141),(1751,1117020816129425449),(1752,436884902144081949),(1756,1139537163924217958),(1758,120960709206169),(1759,314474553005990655443782287404),(1760,1013428673951506582),(1761,1148541614735728785),(1763,8302034752147167641757),(1765,8781713156154913759408),(1766,30829748465705265861550086),(1767,55011880739619910873260086),(1769,423386197419933718),(1771,1135037413527748797),(1772,12617998500),(1773,562985691509088288),(1774,475414918952767379477702828056),(1775,1040435979809603750),(1778,120960776315013),(1780,38386715538020300621275180),(1781,139100905013276),(1785,9335115471767049961629),(1786,563003285440069692),(1787,38388006891177951707627582),(1788,1139528367697559616),(1789,8302034750497363517593),(1790,7895909093815544946774),(1791,563000534983090213),(1792,125907034849453),(1793,56630687997974),(1794,9408852906269581377696),(1796,121504558719036),(1800,562985691710226461),(1801,562985691710201881),(1804,1139534415213011097),(1805,1728676),(1806,140204712976574),(1807,1010196854678509964920586076204),(1808,9335092958719668560078),(1809,53332153065504),(1811,631423777755100336306609701014),(1813,2023588),(1814,1121523864859607193),(1815,572025879535558743),(1816,116556286443604),(1818,572025879132758024),(1819,4686035960620243927048),(1821,84023517582450822507331602),(1822,1148553160078016699),(1823,12550701213),(1826,1139538264174731440),(1827,1013431976445812881),(1828,139103322169557),(1831,544996034964398118),(1832,2576106207235092483328596299292701),(1833,15101280465),(1836,1837521980522930254),(1837,16980287645),(1838,139103590424740),(1839,314469716896762211421487816748),(1840,69827310379055),(1841,3837386660635610390535),(1843,16711876772),(1844,55531511930965),(1845,1343539),(1847,1416262035217067225583749476978046786330763288),(1848,56630687506451),(1850,121332028120386467543837097988),(1851,33539064520742),(1853,1049457474729033893),(1855,495453140528414807),(1856,14499703845221684592716),(1860,122106193546839783446552605),(1862,139103322218702),(1863,1148541614467260561),(1864,4685909891720541642807),(1865,16980123826),(1869,563017029335531597),(1873,1747451633954234372),(1874,972895727750684819),(1875,423386197419933721),(1882,572017629976780822),(1883,38386900045993434027507756),(1884,544991085618315332),(1885,124809335447748),(1887,977398225181523992),(1894,14905261978522136944672),(1895,103365099987078),(1897,463926292795285545),(1901,126113985249460228),(1902,1783478785128718412),(1903,1648378493358686257),(1909,9076870068535266394247),(1915,4827785482278566801817606686490711),(1920,4685909891719199383577),(1922,572008833883758630),(1923,391851654649405465),(1926,38387232159450402621153321),(1929,572013783833829438),(1930,436884902143983641),(1931,38387232159441056772317225),(1933,25993934493259411985842180),(1934,68726725238869),(1936,463904850170945558),(1938,126457663250599),(1939,69827377856572),(1944,563016480653582421),(1945,572024229798355023),(1946,30226244885681618611650564),(1948,68726255476821),(1949,69825901322327),(1952,3837377684775725506565),(1954,468427692728123400),(1958,468418346275381273),(1960,68726725271643),(1967,1819524072808636460),(1968,9408695262138332397718),(1970,8523409194030192042134),(1976,240189082819664412155060797484),(1982,319770968316895236),(1987,14499388562457818710020),(2000,16980123702),(2018,9076667379610442629270),(2019,57177826205701),(2023,123705863905296),(2029,563000536124137532),(2033,77077211823232327721869353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a28dc51b10a5 0x177e28d853587de 0x106c3c68f311145 0x1dea20dc09109fe) (w 0x146c20d461f9682 0x45c43b441b8bbe 0x214a28dc59b03c2 0x103c08a441b8836)) (q (w 0x4564978635076e 0x11e22efcbfd0cf9 0x56c05346218d0e 0x1a4c66e818302c2) (w 0x116c327860f0742 0x185c12582ff05ee 0x13c4327849b082e 0xfe422d840f136a))) (q (q (w 0x177c42d86211372 0x18d41db875b064e 0x1d1420d80910d0e 0x1c12048c0910836) (w 0x213a002c75d000a 0x126c34d40918122 0x7646ef8365129e 0x138a053c3b7055a)) (q (w 0x12a42538673076a 0xc820adc0df0d12 0xcfc15141838d4a 0x92e0e182d5051e) (w 0x212a151ce3d0445 0x2bfc15d42f78046 0x20604080a085ff 0x1ae2050c33506f1)))) (q (q (q (w 0x56c125440f855e 0xed417e415b8bde 0x17bc3448fe302b6 0x92e25c82e082b7) (w 0x276c18e803b043d 0xee035839b0226 0x2fc210fc037145d 0x27cc2f5821f06ea)) (q (w 0x17f210fc5ef0386 0xfb2170c9f31f8e 0x19401a810d0e9a 0x1961f581f8806b) (w 0x32aa075c2cd01d6 0x17e404842fd819a 0x31345c5820e87d7 0x212c0e388308837))) (q (q (w 0x23ea0e3c85110b6 0x106c1c083050a6e 0x71c42d816d027a 0x71e19f8b6510a6) (w 0x216c2d28bdb0319 0x192442d418d8db2 0x63429bc0070837 0x6360488b6510a2)) (q (w 0x634459864702ad 0x1b645b2885117c2 0x2df20c6c1c702af 0x95c2aa81f907c2) (w 0xfc2bb87950846 0x212c011857b1a7a 0x13fc04886d91796 0x2442fc818d0926))))) (q (q (q (q (w 0x215c0f08854838f 0x177e65a80908b4b 0x7bc2f785f50b49 0x71e04881c71096) (w 0x17d445781e11159 0x71c42945a58bde 0x185c4f0838c838f 0x6440e45fd95c6)) (q (w 0x28cc54f463d90e2 0x3f446746479426 0x19f6323884c8cef 0x13fc0e386999096) (w 0x3364428418d831a 0x6360c68852838f 0x2e2c605840d171d 0x1a8e42d869b8d12))) (q (q (w 0x14f475146b9867e 0x1b841878dfe8dc3 0x2f3c0e181f3002a 0x13fc3dc8df48dc3) (w 0x15dc70f857a8dcf 0x1b9c1b98705807e 0xd0429e876f0fbe 0x215229ec4ff068a)) (q (w 0x7cc0dc885711fe 0x14f418786cb0466 0x63435c84ff0dc2 0x24435c80bf0122) (w 0x167c187853c8dc3 0x124c3708007181a 0x17e4048818d0d72 0x2442fc81ef0122)))) (q (q (q (w 0x2d9435188508a7b 0x6c60446e1867e 0x1f7c3f387070eae 0x1b1c373865f0d4a) (w 0x3445ae401b89fe 0x1d543a88787062a 0xb9c4a381f30346 0x30245e1401b8036)) (q (w 0x1b2c32f86a50b4e 0x1a9627f86c71bea 0xa9e15380bb05a5 0x36e18a8da901b5) (w 0x115c2aa85a716f9 0x50c515857b0846 0x251c0f982a701b6 0x2d8400386a505ce))) (q (q (w 0x13fc7e3801b0b3e 0x1a40bb857a8037 0x28bc068806987c2 0x1e443cb86ff0e92) (w 0x7cc0fd81c106aa 0x3f1c6fa86cb0466 0x34610a821709fe 0x1e5c067874900d1)) (q (w 0x23640e0835505da 0xc4c11a81f303f6 0x13fc7e380d1045e 0x17e400d8215042e) (w 0x63404886d90926 0x2440e386e10a7a 0x1b14284853e8037 0x6c42940698d8e)))))) (q (q (q (q (q (w 0xcfc430885a8037 0x3461d088510036 0x36e1c08a650d8d 0x1e5412b87cb03e5) (w 0x1b6406d83050612 0x1a7c33a80d10122 0x1bcc35a83f908b6 0xcfc6a9855d0d12)) (q (w 0x402068c3f70036 0x1a4c43f888f052e 0x10fc40b41018122 0x1e3c1a94177903e) (w 0xfec36286150fbe 0x71e20a81aa831b 0x188c43c887115ca 0x856137881e83f7))) (q (q (w 0x66c0fd8bfb00d6 0x98412b81f303f2 0x1b640c6830505ce 0x1ad41fc869f0ce6) (w 0x18d40808d530de6 0x1a242ae8b1d0dea 0xe84428833f10c2 0x636048801b01a2)) (q (w 0x20dc20e81af0765 0x36bc32c8297047a 0x188c22d84ef0a1a 0x21ec321888a83f7) (w 0xb9c13082571c9e 0x167c0fd86c7060a 0x24436c8693031a 0x1ad41fc869f0c56)))) (q (q (q (w 0x18d40808d530de6 0x1a242ae8b1d0dea 0xe84428833f10c2 0x20fa068c01b01a2) (w 0xaec0d889ef13f2 0xfec29f86c309de 0x177442b410188b6 0x36c18283110202)) (q (w 0x1ad41fc885b08b6 0x18ac31a86750d3e 0x157458e86f50de6 0x2446a9868910c2) (w 0xcfc1a0834510a2 0x5845bd817681b7 0x162c2c787e70972 0x1b14277850d0c2a))) (q (q (w 0x40622d83fb0d8e 0x71a0bbc3791111 0x188c6d789a70362 0x5dc14b8388831b) (w 0x19d40488101060a 0x1bcc35a83f90d3e 0x15743448b1d1aa6 0x13a2080c3a110a2)) (q (w 0x1774445826d087e 0x1bd431a862b0122 0x1a2437986b507f2 0x354c1d088510aba) (w 0x218442d81778202 0xe8406880db10a2 0x2c72068c33f0036 0x214406dc6890aba))))) (q (q (q (q (w 0xe841f580d1044a 0xdfa00dc33f0036 0x71e00d80d185ee 0x212c42689af0565) (w 0x7ee344885b1c3a 0x212a10bc1c71099 0x85c42984ff0c8e 0x3b6a0e3c1c703f6)) (q (w 0x7ee7e38bcf0062 0x15c410bc0bf10a9 0x1dcc34f86c30c1e 0x2f9c0fd88570c6a) (w 0xb1478a84ff1f8e 0x2441bd86a30622 0x389a11ec1c70036 0xb5431583b501be))) (q (q (w 0x1a240e186dd16d6 0x2da430088ac84af 0x1dcc33a87cb03e6 0xc1411e8257115e) (w 0x6c048837b0d46 0xa9c71d423d838e 0x248439a81410376 0x2fc22483f10106)) (q (w 0x2340aa81290e3e 0xc27f85af0aea 0xdec184830502c2 0xdfc04b81090156) (w 0x15841fc885307f6 0x1a8c11e85410ac6 0x2ae0e380910036 0x4a65c58257177d)))) (q (q (q (w 0x1c1fc818d1a1d 0x20a431d86710d6a 0xa4c00c86f50de6 0x244349888b1832) (w 0x13fc5b381558d12 0x244001825710a6 0x6c0e380ab0d46 0x2f3c1ee8b6a831b)) (q (w 0x215c2fe884c847b 0x15dc2ba8161047a 0x1504048801b09fe 0x2ac351818d10a6) (w 0x2e3442640ab838e 0x2ac00d80d10db2 0x18ac36e885681a3 0x1abc04887bb15ae))) (q (q (w 0x15843ba85ae831b 0x10820c6cc0b031a 0x85c0e3c8ff10c6 0x5b416281fb10ae) (w 0xc1478a818d10b6 0x6c048837f06f6 0x2440558fc717ce 0x7ee42980d10036)) (q (w 0x222c3dd862b0db9 0x14dc36c825d10b6 0x1a2400184830122 0x85c376847c842f) (w 0x173c1ec42178d12 0x13fc5e781c316d6 0x644748c3c847b 0x3e1c39642578d12))))))) (q (q (q (q (q (q (w 0x2ec3328e3b059e 0x1c12b89b1090a 0x8f442b8635038e 0xb1434480030d26) (w 0x6c10b84ff1f8e 0x1d4a11ec0df0122 0xfe41ae8b0b088e 0x1584376884d0aea)) (q (w 0x2f9c11e85410ac6 0x6c10b84ff1f8e 0x34404880ab0d12 0xc428885303f6) (w 0x21440c6884a8157 0xc3c429802310b6 0x6c1bf837b060a 0x1a62068c0ab0006))) (q (q (w 0x214c0c6c15709fe 0xd7442641fb81a2 0x214410b86a2847b 0x8d436142178006) (w 0x1dcc0aa42358d8e 0x185c42b415590a2 0x1a7c16781c3047a 0x85c27f82350cbe)) (q (w 0x34405582250036 0x2ae42981fb0122 0x2ac00d83f506f5 0x7ee011837e81a3) (w 0x8f600180d110a1 0x1adc4e682390575 0x34dc37784ef0cea 0x9341fc84550c76)))) (q (q (q (w 0xc1458d83cd0c4e 0xdfc1bd81610046 0x157434486bb06de 0x8e600d80ab047a) (w 0x6c11c81fb09a5 0x20a45c082e083f7 0xc141e8884107be 0x2ac456b42398622)) (q (w 0xa0406882390aba 0x2ac0fd837b060a 0x3460f7801b0122 0x7ee084824b0c79) (w 0x354c0d7828b00a1 0x19cc37a863501b6 0x1a242ae86f30cea 0x6be06a883680a3))) (q (q (w 0x7ec10a887100a2 0x34400188510aba 0x10fc24440518156 0x189c0fd80511426) (w 0xc06888510aba 0x34442640518156 0x14436c8b8d03f7 0x4a4112817680a3)) (q (w 0xc428855d01b6 0x2a5c1d140db8122 0x76c44784b907e6 0xd8c21441298aba) (w 0x1d6c0fd835d15c6 0xa0406d88570c6a 0x3444288051058a 0x6c04880030156))))) (q (q (q (q (w 0x213200dc0910bf2 0x3a6c29f4051850e 0x6441340ab8282 0x1f141828db081a3) (w 0x167c36c887f12ae 0x253c5ed885a81b7 0x214c351833f01b6 0x1b9c1bb870481b7)) (q (w 0x2f2c383876f0fbe 0x9e4429814189fe 0x6c048859f04ea 0x36e429818d01b6) (w 0x10ac1fc86ed046d 0x636605869b081a 0x167434481fb90b6 0x50210ac36f01b6))) (q (q (w 0x9d40018007017e 0x24410a885304f2 0x19f210ac0db0036 0x8de003863d09fe) (w 0x55c42980030122 0xc42880db042a 0x7ea06dc0910bf2 0xdbc344841b0b3a)) (q (w 0x1ae410b415783de 0xc0ab885101b6 0x1c05f415790a6 0xc13a81410b3e) (w 0x6c05fc4ff06ae 0xa9405541418122 0x60a055c65f0cca 0x2ac1678bc3178a)))) (q (q (q (w 0x13fc1ab81c317de 0x3d0448c89c68157 0x2ac2cf8597000e 0x13fc0a088570386) (w 0xc048801b0db2 0x177c06d815710a6 0xc42884ab0157 0x1ad41ed83f881b7)) (q (w 0xfe4223893a8283 0x55e2a085610aea 0x5041fc861d1b95 0x2a643b986b5137a) (w 0x17ec15b81571096 0x9cc055863509fe 0x1440e341418036 0x36c05f88510282))) (q (q (w 0x17ec00180910036 0x24405f82370156 0x14606d80030036 0x55c3078a0302a9) (w 0x17ec15b81c70ae2 0x2ac31a85c104e6 0x2fc42882c509fe 0x24400d80db00a2)) (q (w 0x34444440ab8006 0xb3c1298c0281a3 0x26940f586651cee 0xe6c48589c71bea) (w 0x2ac00380d109fe 0x13fc0288357017e 0x36c001801b0122 0x7c418e405190a6)))))) (q (q (q (q (q (w 0xe6c4858f3910d6 0x142055ccb104ea 0x76c028c0910bf2 0x36e1d0885110b6) (w 0x87431a875b0851 0x370c295840a8283 0x3a3c23087190f9e 0x5562ae8689100a)) (q (w 0xab412580a10939 0x36c13f81551236 0x244028801b04e6 0x3a3c40e40a190aa) (w 0x1f3c40b4157900a 0xec277850d0ffe 0x32c400d827f0156 0xee048805101b6))) (q (q (w 0x9cc0aa824b0092 0x6c048827f01b6 0x12605080510aba 0x55412580230075) (w 0x24413f80db10aa 0x17ec2ae801b04e6 0x17e40248051064e 0x56c408403b8122)) (q (w 0x15740488e8f0972 0xee449b8cc88093 0x3f8c19f834106e2 0x9d441481c30502) (w 0x2862ae868904f2 0x36c050821f10ad 0x24413f803b0092 0x1b12024c0510036)))) (q (q (q (w 0x116c32a860f11e2 0x9942f183c707f2 0x19c433a869f137a 0x1d6c56b81410dea) (w 0x36c13980490c6a 0x1442ae86890036 0x2442fc803b058a 0x284c426403b87ee)) (q (w 0xe84428855d1096 0x215a024c0510076 0x21442ae809102b6 0x189a050c0510742) (w 0x215c1e68281067e 0x244024855d03da 0x1441d0803b10a2 0xcfc4e381008157))) (q (q (w 0xa042e7850d044a 0x20a440b8c190386 0x157434480db103e 0x24402480a10972) (w 0x1441d0803b10a2 0x89c0bb40a18156 0x6c1408b3d067e 0xe8401d885101b6)) (q (w 0x28442b809100a2 0x50460c40498092 0x157431a86f506c2 0x20642eb87e88143) (w 0x1a240488bfb0662 0x26c42ae863511d2 0x17ec00d82730142 0x1441d08851064e))))) (q (q (q (q (w 0xed43f440ab8076 0x99409485e3103e 0x26c40558141137a 0x17ec33880a11112) (w 0x18d41938ad70dea 0x1a24048801b04e6 0xe8401d88510aba 0x17e4024401b80a2)) (q (w 0x6e42780910036 0x25343d585470895 0xd14177876901d6 0x297c6b0844f0612) (w 0xee0ba881b04fe 0xed41ee89c51375 0x1460338c308093 0x49a048cbef0ae5))) (q (q (w 0x35fc00781530b46 0x359c15884110a76 0x12d45958dbd04c6 0xb42050c4730d12) (w 0x2ae1888a490a0e 0x6c54a80a11031 0x216c54a801a8143 0x3c9402784ae81b7)) (q (w 0x1bf41cb820c81d7 0x1c42aa8cbe8203 0x126c1fc8101099e 0xe5c1e18e3f098a) (w 0x6c2f686d90dfa 0x34f402482f88253 0x8ac2798bcb0af6 0x1b6455485971846)))) (q (q (q (w 0x17b40b98ad10036 0xa1407581288283 0x1a2424983f90a3e 0x6c1cb84c508e6) (w 0x10c08040eb8dfa 0x4a61e484af009e 0x172c3c480490b51 0x11cc344847f0226)) (q (w 0x54415d41558036 0x87415580b1016a 0x79c6bb826708b2 0x15c03381011006) (w 0x126c075812902aa 0x50442a86fd1c7e 0x20c456885ed146a 0x6c08484730d12))) (q (q (w 0x212c42b81730156 0x28642980a101b6 0x6c075ca5b1031 0x2ae0b680aa8253) (w 0x3172050c0a11099 0x1a24050892f053a 0x18240cc81268143 0x3c5048a7500f2)) (q (w 0x357c6ae82b107f2 0x11cc25a8c371656 0x26f20a0c115076e 0x18d43b989630db6) (w 0xaec33a877282a3 0x56e0d289fd066a 0x5de00d81411031 0x88c71f80cb04a1)))))))) (q (q (q (q (q (q (q (w 0x39d4257824f0796 0xdfc6408b8101be 0x1a240a8833f0066 0x19c0ad801b08e6) (w 0x28d4418815500c2 0x5dc42680970156 0x2a5408a885b1096 0x214c00d80a10282)) (q (w 0x35540ea82a280c3 0x2cfc065c8ff0b36 0x456344801b08e6 0x2a1a030c0610142) (w 0xab455b82bf0352 0x1a240308a130143 0x6443308c7280c3 0xe5c20b824913fa))) (q (q (w 0x1adc24d84390c22 0xeac31d8b450dde 0x272454a84730e6e 0x50634483d30962) (w 0x2c20a8c3b7064d 0x654639808900ee 0xd8452d849b0e62 0x278c0a08365129e)) (q (w 0x338c4bd84410756 0x2d14293868907a6 0x12c423981510e6e 0x3cd2030c01b00c2) (w 0x3840aa87e901a6 0x29147a280370092 0x11cc23f86891692 0x1c2cf806b0036)))) (q (q (q (w 0x293a03bc0610926 0xf8c4028a3b088e 0x1d3c41a80f7001e 0x12a46b383b50726) (w 0x2ce45958bc90156 0x11cc40e863d096a 0xf1c4a088308113 0x346c42688570156)) (q (w 0x36f425483b501be 0x11cc34484b51672 0x206403080db0036 0x36c00d86890112) (w 0x2062044c0610bf2 0x22604480b18032 0xff406e87290f41 0x55405d80490002))) (q (q (w 0x1260558b49148a 0x11fc34488710ca2 0x1ac084801b08e6 0x17e424980070b3e) (w 0x2d8c03b40e180c2 0x38603085f901c2 0x5c4418808b1005 0x6ac425807702ce)) (q (w 0x317419481b10c3a 0x17e4044800701c2 0x36c03086890926 0x22600d80eb00ef) (w 0x11fc34480230091 0x1ac2fc801b08e6 0x18424980070b3e 0x1dc0448a13109a))))) (q (q (q (q (w 0x1642024c85301b6 0x44c28a8161088e 0x32a40ab407780d6 0x22651188350c7a) (w 0x3c2ac8daf1371 0x2a0c724869311ee 0x18428b8d5d07f2 0x1242588ce30916)) (q (w 0x138a06dc01b08e6 0x288c06d88290ff2 0x392442d8a830112 0xed453483930fd2) (w 0x122c28b8d5d07f2 0x11cc258868907a6 0x6c03080490bf2 0x647f1882881b7))) (q (q (w 0x1fa442d808901b6 0x145c1fc83931506 0x122c6ae8e4914d2 0x12c423980610bf2) (w 0x1a2402483d3076a 0x18403b81290036 0xed44e480df0962 0x12400d868907a6)) (q (w 0x216c64e801a8093 0x1242b1856107f2 0x1de3bc8bb080c3 0x3572044ca670091) (w 0x32f206dc473096a 0x45405e40e1876e 0x158c2b083f908c6 0x8aa075c01b0092)))) (q (q (q (w 0x38442b8aa90b2e 0x112414f8bb10826 0x32fc27784f3088e 0x215404b85770af2) (w 0x1504075884d1096 0x36c03083fb0aba 0x158c2b083f908c6 0xe1a030c01b0092)) (q (w 0x167453586eb0832 0x11cc2318061014e 0x1242b1856107f2 0x1242ae88530036) (w 0x104c35f8a0e80c3 0x111c2778bb10c96 0x2a340b085790aee 0x15841fc8541125e))) (q (q (w 0x18400d80490ac6 0x36c00d40618112 0x1242b1856107f2 0x30fc04040899032) (w 0xa8404685310082 0x2d8c401883108be 0x4241fc816102ce 0x13bc03b80068083)) (q (w 0x22466a80410aee 0x158c2a0801b0926 0x214c03080490ac2 0x2174020c0490aba) (w 0x2ffc28c815c8093 0xee432d835880c3 0x7da044cf330c5a 0x206202ec05d038a)))))) (q (q (q (q (q (w 0x1a0c11640e181fa 0x3de33a86d481d7 0x16e208ac25514ad 0xe2c34b41298732) (w 0x5461fd83f88283 0x8320aac605136d 0x340f24157835a 0x2d0a0adc68314fe)) (q (w 0x98a0bbc95f01ce 0x2d1422d83f90eb6 0x13fc44741839b0e 0x6564418191910e) (w 0x227a0d5c9531041 0x2c4464841ad955e 0x155c2ad84e4838b 0x20c4286884e83cb))) (q (q (w 0x7b64b0882083cf 0x5da006c00d11d9 0x5de258852503ca 0x363a04fc637013d) (w 0xbc40fc41ef8972 0x31440f241f1837e 0x3ec6ad41e58ab6 0x349410941fb801e)) (q (w 0x166c094420d8416 0x8564c48c9a8253 0x391a0abc39702ad 0x63c25f8b5f0fba) (w 0x85e00c882e831f 0x2c4426421d9122 0xbcc4798dd2843f 0x8ae44882258a92)))) (q (q (q (w 0x8de67286711439 0x8e642b8c851095 0x8f66a9863b0e29 0x29cc33584330d39) (w 0x93626089648497 0x9462a1854709cd 0x94e66a85410b95 0x1aaa12acdb91181)) (q (w 0x137444242578a8e 0x986222889c84bb 0x22a2131c1d105b5 0x34040425d84ba) (w 0x20619983fc801b 0x36046808f0019 0x20b2040c10d0101 0x94a046c71d0016))) (q (q (w 0x216a047c17108a2 0x2142086c8511c92 0x10444042538092 0x31541f2426590ea) (w 0x104452426d8226 0x104454426f9186 0xed456e427f9192 0xe4c0fb87e90372)) (q (w 0x186447e87470336 0x3aea140c06b0bf2 0xa162ed85690676 0xa1e44880411109) (w 0x22d2033c067011d 0xff2047c8a10082 0x1c2458883bf06da 0x17b43b687690f3e))))) (q (q (q (q (w 0x83e107887e8517 0xff20a6c14d111d 0x1d5437d879f00b6 0x174c33342938e9a) (w 0x323c23887aa852f 0xa760b68505170a 0x14fc75b85f3073d 0xad47e242a18d42)) (q (w 0xf8a07fc69101fe 0xa8e22685031fb6 0x71a159c2b71c41 0x17ec22a8d51047a) (w 0x974450423d9802 0xe8401e826084bb 0x1c4a12ec5d504ba 0x17bc31781bf1cc2))) (q (q (w 0x211c020883a837f 0xad600d889e84c3 0x195a168c50310cd 0x6c42e42e1925e) (w 0x2ce5b280b285cf 0x3ae2176c4f115ad 0xbb2177c427084a 0xbb63fb84550abe)) (q (w 0xbc625a84731895 0x216a179c3b70d01 0x236c78242f78d7a 0xc562f68d0a8627) (w 0x6140738aa30d29 0x328442843278a5a 0xcce6b7884c8663 0xcd65f98f3b1525)))) (q (q (q (w 0x1bf41cb8ad91439 0xd062a08c6c8677 0xd4e1a381c30acd 0x39421aac8351082) (w 0x2e1414e83578ae6 0x5b42bd844d1a22 0x13bc6b984b506aa 0x216c6de8ba1083e)) (q (w 0xcec426804110ba 0x36f428e80190566 0x38ac0fd435590b6 0x11cc25a86fd0562) (w 0xd4c45741fb8ab2 0xd544438877116a 0x147470c84b50566 0x36f45d081fb0082))) (q (q (w 0x322158c01910b6 0x3263468c37078e 0x1a44159c0fd0b41 0xac602082b106ab) (w 0xac41acccd110b1 0x9e403286fe8563 0x30c0788e6f0e5a 0x260c16a83bf054a)) (q (w 0x18b40e18f170c5e 0x1961a385f913d6 0x355a061c2b10661 0x13042b642b18672) (w 0x30e061885906bb 0x114c3bc840f0445 0x166c6aa82b70db6 0x253435543618d1a))))))) (q (q (q (q (q (q (w 0x3c1c1a284091ce2 0x3a458385ed0776 0x144c51e80ca86c7 0x252065c8630d0e) (w 0x74040409582ca 0x1ac2e283bb0226 0xd963fd800e8103 0x21941058213008a)) (q (w 0xdb637e8397125e 0xdfa102c2050781 0x26414e8c2d0122 0x1b4c40f4091868e) (w 0x19c415888170122 0x2874412814b1052 0x5dc30c839706c2 0x208c020882f0dfa))) (q (q (w 0x246061885b007a 0x30c04885b11039 0xd1c04c837c8123 0xc141588177109a) (w 0x19c433c82bb065a 0x1bf430c8397143a 0x216c061803d04a6 0xde65438af28297)) (q (w 0xa240e980710201 0x2c44069826c80e3 0x2642828b85141a 0x1c400780b910e2) (w 0x24440338805128a 0x21ec132883510ee 0xaec196899306f2 0x16541c983ad0562)))) (q (q (q (w 0x16fc33586710cf2 0x18641cb8361143a 0x11cc37e803d02ee 0x24442d80c30296) (w 0x24642d803d10a2 0x210204cc0c31031 0x1aa472d80350386 0x2e62fc8173148a)) (q (w 0x30e72d86a9106d 0x66c59e86a91081 0xcb472d87330576 0x18642cf80b90186) (w 0x48404c40b990ba 0x15cc7af87c28187 0x5cc688829d061a 0x48472d88348297))) (q (q (w 0x26414080b90296 0x52e42d80910082 0x309432a84591009 0xaec0d882230c7e) (w 0x1b5c3348ba100ce 0xcb463b8ac90e66 0x9b630c847314e2 0x2e4136814b1099)) (q (w 0x17e404c80410502 0xa1a0a5c85b0122 0x9b40a588810186 0x216c01e82810172) (w 0x2442fc80990082 0x30e34883c08173 0x52e04a8e5b1079 0x66c0a58e5d110d))))) (q (q (q (q (w 0x27b45c8414b967a 0x18fc0cd85b31e9a 0x37cc15d83930ef2 0x14cc19c89e70a42) (w 0x9b619b86190bf2 0x34c186876b0515 0x44c05d826d107a 0x22d4035847f0046)) (q (w 0x5dc14088af0082 0x1c04443426d855a 0x6fc0a5887704da 0x5dc14088b5115e) (w 0x10404880990172 0x1612048c33110b6 0x24442c409982b6 0x1bf41cb82368123))) (q (q (w 0x52e1928c768173 0x216c04886050495 0x3c2708da08123 0x156471587fb07f2) (w 0x5de0fd84b51b7a 0x1bf41cb84c51032 0x36c37e8176837f 0x5de0df885081b7)) (q (w 0x83410981930e79 0x24bc4f188650416 0x36c37e8361072e 0x86c687833c81b7) (w 0xb0c15f82af072e 0x1bf404886bb15b2 0x5dc0488ddd037f 0x824027812283f7)))) (q (q (q (w 0xeb411d800f0042 0x1fec24682af067a 0xb0c70d82bf0fb6 0x1bf404886bb097e) (w 0x93c71f8222809f 0x30541888a57102e 0x4a40d3860f1e4e 0x234c1ad854f1052)) (q (w 0x1bf43508b190eee 0x20ac40f83470122 0x5dc0fd8853009e 0xb04007404f8162) (w 0x150418284d9023e 0x2f24469897f1ac2 0x1a846468473096a 0x193c1788be48247))) (q (q (w 0x136473d811f12d6 0x48c2a0862b0c1e 0x234c58c89cb1ac2 0x2f242ac86a1191a) (w 0xd1c0488473096a 0x48e426804f10a2 0x31b44578a23163d 0x1aec469897f0a82)) (q (w 0x3243bc4177868e 0x11cc61b800f018e 0x31e2ac8b2b096a 0x13bc063817710b1) (w 0x214404884b51b7a 0x31e4268123009e 0x2622091cd6f0121 0x5de27784f300aa)))))) (q (q (q (q (q (w 0xd340fdcd271916 0x4fc3e68c9b05ca 0x1524091888d0bf2 0x7ca091c0910d42) (w 0x295c0dd8983182e 0x1ddc1828309022a 0x1a8458c8f0d0152 0xfe420f85f9068e)) (q (w 0x24425f8bd71a3e 0x213442c812310a6 0x13e40c804f018e 0x4fc24c81fb1c5d) (w 0x31e35085490f9a 0x6fa027c0b1009d 0x313c15141158032 0x18cc3f587f50f02))) (q (q (w 0x151c2a18b6b068a 0x70c17283bb15ce 0x313c16841238bf2 0x194c30786c50d86) (w 0x78c34f8cb7049e 0x18d420f8435079e 0x23fc43181c70d0e 0x17ec6aa8c010dd2)) (q (w 0xb14091885710ba 0x6fe04882530926 0xa8c36187e10b8d 0x18cc3f587810a06) (w 0x2dac5cf85d10cb6 0xeec57385470a86 0x7ee2fc81c305ca 0xc1452e85b50575)))) (q (q (q (w 0x194c30786c50d86 0xc64155869f196e 0xed421e8435079e 0x218c0e386870c6a) (w 0x35542fd8c010dd2 0x6fc44881fb1116 0x94c2498019058a 0x6fe02781150122)) (q (w 0x16dc7e78e0510b9 0x215a0e3c455097e 0x124c0e3885d047a 0x347c25f8bd707f2) (w 0x8f4088888a838f 0x640e388910abe 0x12fc5eb83f90926 0xb52088c5f91a3e))) (q (q (w 0x214a0e3c7ed154e 0x13c12981bf0222 0x8f445f404f822a 0x6fe0da8a408223) (w 0x13e40c804f10b1 0x1ddc28c82c702b9 0x1a841a38f1502e6 0x7ee0278091109a)) (q (w 0x82c10681d306c9 0xe5c0fd892f10ca 0x3ccc0e9c6fd058a 0x214c2e080910d42) (w 0x222c3128cc683f7 0xd840e981cd17da 0x1a8402786fd0212 0x22ba0e9c1fb0122))))) (q (q (q (q (w 0x74e0fd81d306c2 0x183c3128dfd1395 0x22940e68129110a 0x1bf40fd81d31142) (w 0x3c520e9c091009e 0x5cc3bb891500c2 0x94a030c6a1068e 0x89413b41d383a6)) (q (w 0x24442981fb81d2 0x16c0028a0c8413 0x2b447118113101e 0x3a44a6836302e6) (w 0x10242e88256800b 0xeec738823111c6 0x2244065806d1116 0x82400280e9129a))) (q (q (w 0x39ac16940058122 0xe5c497820b0372 0x1402dc0e90dfa 0x22ba002c04f03a6) (w 0x22d4065860d048e 0x74c0278209000a 0x32e5118850800b 0x12543078f511bed)) (q (w 0x129c33583b50b72 0x32c41d84b11586 0x1ddc2a081c901be 0x1bf4350834718fa) (w 0x32e1cb80910ad6 0xc2452b82591239 0x1bf406580a9060a 0x2db421683470eee)))) (q (q (q (w 0x2441298c7d0d42 0x30541278a568197 0x4a40d3860f0446 0x2445118e3f114a) (w 0xd8466b41d38dfa 0x32c2f681d31076 0x31f45b68777085a 0x24412986a1068e)) (q (w 0x35ec1a382528197 0x213404880cb0622 0x2142065c04f000a 0x1416280cb01b6) (w 0xa941de85648197 0x36743f6877705aa 0x1a840bd834716da 0x17b412340db81d2))) (q (q (w 0x2174176885683a7 0x36c0e983970413 0x88a06dc56b0122 0x3c6ec849b009a) (w 0xcfc79383050582 0x144c0d387430c1e 0x2440bd888b0252 0x222a026c3970dfa)) (q (w 0x2244176806d02f2 0xe5c02d80db009a 0x2164002804f0196 0xb1c71a8a56800b) (w 0x6ec166826f1632 0x1ac08980350386 0x31f2026c5f91036 0x1a846888bff03fe))))))))) (q (q (q (q (q (q (q (q (w 0x6e447f885c80b7 0x17e40358113006a 0x1342e0881b00b6 0x1b12026c0910b3e) (w 0x197c15286c7080e 0x9d41ba8377059e 0x70c59e8bcf044e 0x288c420406d80d6)) (q (w 0x1b445288af0197 0x27ca036c16502e6 0xc241bb8a570376 0x16ec5b68e350eee) (w 0x1ac12986a1068e 0x167c03685c10bf2 0x13c002804d0122 0x1b60748a44809b))) (q (q (w 0x22d434386350a35 0x125c10480db8bf6 0x1b40b984d50bf6 0x14027804d190a) (w 0x1f5c3de8296809b 0x2c6446986310fd6 0x9bc094c6a11c6a 0xb3416581c30376)) (q (w 0x17e408980bb006a 0x89c603416580d6 0x70c59e8bcf03e2 0x215c0bdc06b0bf2) (w 0x11fc048816502e2 0x35641d241a78b3e 0x3d3400f840307da 0x2cf45e7817b014a)))) (q (q (q (w 0x1a8403585f90386 0x7c06588a4803f 0x2440b281a710a6 0x296129859f08fe) (w 0x32e45289e3115d 0x5ec42889e3011d 0x2940b381630196 0x11fc2cf816502c2)) (q (w 0x4a4129408f8122 0xd40dd82cd0596 0x11fc2cf81130176 0x170403585f90122) (w 0x4cc0ef40a5811e 0x250403b8159081e 0x17ec0df8d550656 0x20c434682b70b36))) (q (q (w 0x1de4288161109a 0x59c42889e310a5 0x23c052816100ee 0x7e00f816480ef) (w 0x12c45618ba703c9 0x1403b804e811f 0x3a471b4077809a 0x144420182e8814b)) (q (w 0x17ec3a1834d1916 0x32e04886a108fe 0x20c20084031e99 0x17e435089cb046a) (w 0x7ec06588568253 0x17e40358e35014a 0x24407489730cba 0x13c03b804d000a))))) (q (q (q (q (w 0x45c343885c8197 0x166c1d38a7518e2 0x41c42341178bf6 0x215c2498117106e) (w 0x4242b581670996 0x1ac0898c850926 0x3a4002804d0196 0x2172026c04f00ee)) (q (w 0x215c24980db047a 0x1dc002804d190a 0x1642c80cb009e 0x1d8c4c485ed0a5d) (w 0x388c24c82d109e6 0x15247178d270aee 0x45440c404d8d42 0x122c58d8e08809f))) (q (q (w 0x1de35d863d04ca 0x212c065c3551031 0x36e00288510082 0x5da083c0051095) (w 0x152418a897f1a4e 0x17e43508e2f0932 0x2cda08aca85060a 0x217434588e701ea)) (q (w 0x26545db81b1022a 0x206415680910032 0x36c083804f10a6 0x11dc2778a5481b7) (w 0x12fc18287db025e 0x36c40c86bb150a 0x13c048810703c2 0x317c2a28128809f)))) (q (q (q (w 0x36e2fc806b1c6a 0x1cbc06e800101e5 0x44c3b480bb0e46 0x8c40d8d1117fe) (w 0x11fc426800180d6 0x16c4631813d0122 0x13c002810704a6 0x6000826081bb)) (q (w 0xe41df829307d9 0x4069885716de 0x1ac01181130176 0x3fc5768bb28003) (w 0x20ec41b8e010a52 0x30c4284039855a 0x291406d80df050e 0x30e2cf850702ce))) (q (q (w 0x12c40478539150d 0x814443408f8d22 0x21441568691011e 0x401c80910186) (w 0x24423f859f01ba 0x13c08385b103c2 0x101c7934001800a 0x20442b400592fe)) (q (w 0x141476e40398046 0x23e516816705fa 0x58404040c39062 0x7844268a9f10ae) (w 0x401c859f08fe 0x16c40f0847f0b3e 0x16c42fc804f020e 0x28b2000c859020e)))))) (q (q (q (q (q (w 0xe2c34e40398a92 0x554000404f8002 0x1c4508408190a2 0x36c42a988170ffe) (w 0x1fec00783470a92 0x1bf4161830510ca 0x12f4429857d0716 0x181c41740718002)) (q (w 0x15f4040881d00e2 0x1fb2038c001009e 0x3a41a38c43192e 0x376144866281b7) (w 0x2ed2079ca110646 0x1914106829f142a 0x181c45a80f3108e 0xb0c53f80910d76))) (q (q (w 0x3c1b7804f097a 0xe2c43286fd0ff6 0x29fc06d80ff8002 0x12f403883050102) (w 0x402786fd0586 0x2924079883480e3 0x1c443b80ff0a92 0xb0c43284bd001e)) (q (w 0x1bf41c5804f0ff6 0x13e00080810122 0x2038ca7f09a9 0x3a479040918ada) (w 0x8641dd88e081b7 0x29fc02788290be2 0x20400080910982 0x215c040804f190a)))) (q (q (q (w 0x13e425800114fe 0x313c1be88331ebd 0x2b4431787ab07e2 0x5cc7178f331a76) (w 0xdb440f40918d42 0xb92079c0010afa 0x254410e40ff8a92 0x20430280f301fe)) (q (w 0x3ce000804f08f6 0xdb4303822b1115 0x3cc074804f14fe 0x29fc26a80010102) (w 0x13e04080f30002 0x442984bd19f5 0x457b884b009e 0x1a1425980988003))) (q (q (w 0xa6c4e5404f855a 0x126a04cc3910103 0x3ce01082130862 0x28a07fc3970dfa) (w 0xe42051c00f00f2 0x41e44f88470622 0x38ac23c80ff0145 0x3fe1cb86fd0ff6)) (q (w 0x208441781ab0131 0xe5c37e800101fe 0x204a07fc33b10b6 0x84109829f0e9e) (w 0x13fc3fd84790146 0x6c344889b1056 0xe5c19d885b01fe 0x3fe42886fd0002))))) (q (q (q (q (w 0x4561a3834111a5 0x226208bc5ef1925 0x39ba094c89f00ca 0x27ac30587ad1e66) (w 0x13fc1298bcb0d42 0x4ce000885b0252 0xc3c2408f7d17cd 0x16ec1a38c7d1f8e)) (q (w 0x4a405f813304de 0x216c055859f0bf2 0x15bc50540bf8002 0x1ddc315805b0ae2) (w 0x1a841a38c7d16da 0x4a02dc5c10002 0xa74615401388d6 0x88a099c16d0253))) (q (q (w 0x34441ab415598b6 0x5b414e8505170a 0x58e00d885882b3 0x216c05f805b04a5) (w 0x94a02dc0010036 0x4cc42040bf80ca 0x2af43be80bf04de 0xa9c38440bf8c32)) (q (w 0x7dc2f5805d00c6 0x215c2fc81c3022e 0x18e44c98154822f 0x6c408b8cb30df2) (w 0x16c30c80bf0336 0x2240ac405b8002 0x216402d884a8113 0xc8202dc85101fe)))) (q (q (q (w 0x220c0ca80818102 0x2fe350856b0002 0x24c01084fb100d 0x86c3fd88370146) (w 0x1bf471584790032 0x1147674093872e 0x25fc109820b060a 0x24c0d5881f125e)) (q (w 0x41cb86fd10b6 0xc9406e80a28127 0x207c56987fb1326 0x11e40498e5d143a) (w 0x24e1cb86fd1c56 0x24c06ec217050d 0x2132049c0010036 0x340c00940ff8032))) (q (q (w 0xfc1ca844d1d36 0x272c11a85450106 0x4e2fc846f1822 0x15ac2cf8883032a) (w 0x45e000885b0d42 0x6441081ab0025 0x167c42d86a1022e 0xf742ba40138002)) (q (w 0xa3c16a8d1b0dbe 0xa9c37f872d01e2 0x70c02e81f700c6 0x247c41484ef0bf2) (w 0xcb472e82b90336 0x37400980ff103e 0x18f404980010036 0x208c00c88848027))))))) (q (q (q (q (q (q (w 0x2232009c05b0026 0x4c02ec82b0032 0xea44c9401380b6 0x28740518ad30042) (w 0x1bf43fd839711fa 0x15246b78dce80b7 0x16c42d8443020e 0x6c37e83970436)) (q (w 0x31ea031c0130002 0x17ec1a38f0d0d02 0x216c4c585f918f6 0x17e43bd40939ade) (w 0x24e24980010126 0x18c0498cd9113d 0x18e00980010036 0x20744178d6f0165))) (q (q (w 0x4c000801b00c6 0x1bf405f406390b2 0x124c3b885e51bf2 0x220c5b2801b1122) (w 0x222a049c0010032 0x17bc24289cb16fe 0x6c44887710126 0x220c0c88b6508ce)) (q (w 0x124c00c8df90ad6 0x67441740938002 0x24c00088210036 0x174031863d0026) (w 0x4427401380c6 0x15ec5bb8e5880bb 0x195c080844700ae 0x39dc5f6862b0372)))) (q (q (q (w 0x1845ca82eb1342 0x9cc5d2822901aa 0x5cc1a3898106fa 0xc02031c05d072e) (w 0xe5c37e86190672 0x108c3f88c288127 0x1f4c514803f1a7a 0x98404988c9035a)) (q (w 0x167c02e806301aa 0x18e0b980010036 0x4256809307d1 0x21fc0498718817f) (w 0x21cc13280bf0132 0x4c084800100c6 0x227a031c3970dfa 0x6b205fc01b1e02))) (q (q (w 0x2fc008874b0e76 0x166444040bf8036 0x2fe00d80bf10e6 0x26840e18bed1dbd) (w 0xdf460985eb05d6 0x1fcc0b983471302 0x17401b8a2f04a6 0x405f806302e6)) (q (w 0x1e92031c84b0026 0x2fb42bb857b0a8a 0x39740498836817f 0x17427f850110b6) (w 0x20206ec6fd00c6 0x24c0d740818d42 0x374040885b1cba 0x18c02e86fd072e))))) (q (q (q (q (w 0x37ac48f40818026 0x17427785010e22 0x19945b9409380c6 0x256c48a80831d36) (w 0x8d44e58b47017e 0x35442d86a10642 0x24c009805d0b3e 0x18e031884c8107)) (q (w 0x1d0431f815107e1 0xdc5f684470caa 0x129201bcb870af6 0x200c2a0845f0f7e) (w 0xcfc3728bdd07de 0xcb40b08171071a 0x1ac434f86730cd2 0x1a7c35880370da2))) (q (q (w 0x52c36884cd0446 0x18c72e8a710362 0x20404980830c32 0x4c02e81090ad6) (w 0x417340138002 0x4e4258013006f 0x1892031cb87181d 0x4c42c40818dfa)) (q (w 0x231432488a68027 0x20e000889b16ca 0x1ca049ce91043d 0x24d4428805d1a3a) (w 0x2202039c0130c0a 0x174039887b125a 0x29fc49a88511a3a 0x1ce40c80130c0a)))) (q (q (q (w 0x6046828cf5001d 0x1a5c34184c6817f 0x15ac00981090c0a 0x2912009c0730002) (w 0x33c06b809116de 0x1be42ff407382e6 0x216c0a582230c72 0x1bda06ecd550002)) (q (w 0x2e605c8e8d08aa 0x216c009805b104a 0x3c603288b080b7 0x3c425c835310b1) (w 0x1745b2885119a2 0x64426805b0026 0x207c032882a81e3 0x209457c808d096e))) (q (q (w 0x216c009800101e2 0x16e02d805d16ca 0x33443248253118d 0x20ba032cb6510a2) (w 0x1944128af903b6 0x17442d80130002 0x3cc051405b80b6 0xe5c37e85c10ff6)) (q (w 0x4c42940659032 0x12e41a98048811b 0x28e668885901fe 0x18b44c1877703d1) (w 0x1a841a389eb0c5e 0x6c1d088ab19ba 0x2162078c1c30d26 0x130c42c40f399f6)))))) (q (q (q (q (q (w 0x6407880f381e6 0x19404680a30002 0x1aca02dc05d00b6 0x109c3bb8665054a) (w 0x3c5c1a389830c16 0x1962f786a10386 0xe344c7827303f1 0x28e0c5832b1602)) (q (w 0x3c3202dc05b1031 0x264c58240f18be2 0x32cc31586390dc6 0x40600086190df2) (w 0x41e207824f0445 0x15c206ec0dd10ad 0x45e0008d550fde 0x12dc08b80dd117d))) (q (q (w 0x2d9430c88510296 0x9cc3ac40dd90b6 0x191442088c3041a 0x86c71582c308f2) (w 0x6435d86fd072e 0xc2418781f4822f 0x4ce05488d31632 0x6140fc8d9305a9)) (q (w 0x4cc58f82750376 0xd1c35d85f90152 0x4cc12781e282a3 0x2c6431585db1dd6) (w 0x5442cd85fb0d1a 0x6c08b84b9068e 0x16c04680dd0002 0x1741d0825300ba)))) (q (q (q (w 0xe844288019109a 0x12dc42c411780ba 0x45c079808c82a3 0x1424083892081e7) (w 0x272c78e8c1507f2 0x31f4307861b085a 0x2c6431585710eee 0x35542cd8001068e)) (q (w 0x41e34682b70d42 0x176c775898503c5 0x15042078dc6822f 0x18ac31c8c9b0446) (w 0x1a340c5832b022e 0xfec72f8b18822f 0x1d1c2b883af0c56 0x276411a860f036a))) (q (q (w 0x205c0f68bcd1396 0x41c40f8479022e 0x208c35082b70d1a 0x20ac17683a1105e) (w 0x29fc2cd8d550bf6 0x167c06e80f31052 0x23402d805d0002 0xd2c5a3800480b7)) (q (w 0x37601a82d4800b 0x93c73b822f1771 0x6e40f18f2703ee 0x15c477585db0c1e) (w 0x1a342fd859b0002 0x13dc1a38df681e7 0x2e444e41178a12 0x369442d41558002))))) (q (q (q (q (w 0x1a9c26886e482b3 0x5c60ac808c82cb 0x5c40bbc0951089 0x231402d849304fe) (w 0x5c604684b70172 0x88c30d840f07f1 0xadc34686db157a 0x2620c0c59b1aaa)) (q (w 0x4c000884f040e 0xe5c0b88191868e 0x210a0b8c4930dfa 0x12442c41958e36) (w 0x5c604684b702e2 0x60637e8181117d 0x167c0cec5ef01b9 0xe720d3c1c3068e))) (q (q (w 0x69c44d88c51b4a 0x69e08484b70002 0x40404a81591089 0x4060d3834710ae) (w 0x9fc15a8da5085d 0x56608480010036 0x4040ac8083118d 0x215a041c4b70926)) (q (w 0x167c427810700ca 0x2340b880830002 0x9e44e7406580b6 0x27ca041c34706fe) (w 0x40635086c706ee 0x196046806502a1 0xd426d83091d99 0x28d406b80cf145e)))) (q (q (q (w 0x17e4035881b0226 0x66c73582ce806b 0x1ac4f981f706ea 0x21640328048819f) (w 0xfba024c08d096e 0x70c0ce40658002 0xe5c0c84107868e 0x6ec06741518dfa)) (q (w 0xd408385f90266 0x216c42783a102a2 0x6c455834700ca 0x12402d80010b3e) (w 0x5546428e30806b 0x442d88510022 0x1bf471581408023 0x940ea815680cb))) (q (q (w 0x38fc1d7849b0446 0x355455e84530c36 0x6543c988bf0b36 0x1bf4032889b114e) (w 0x12401a80110002 0x224a012c05b011a 0x40404140cf990a 0x70c00985f1022e)) (q (w 0x36c000805b019e 0x29fc42b834700b6 0xd4008802510b2 0x4602d808d0092) (w 0x119c3108acb117d 0x226c45388c701d2 0x442012c00100ca 0x20e45388c7190a)))))))) (q (q (q (q (q (w 0x20c53f84d510a1 0x12401a8011004a 0x82a008c08d00b6 0x24bc170820d04d2) (w 0xd671a878a804b 0x40f380811099 0x1741cb86fd0132 0x23400880b910b6)) (q (w 0x20406a82608093 0x16c02e8049050e 0x2bb2024c4930022 0x25ec03e85891176) (w 0x9402285ad08c2 0x82c109820d18ca 0x60449784c90b82 0x1bf41cb8049111a))) (q (q (w 0x12dc008805b0212 0x2c4264025811a 0x44046800b90b6 0x17042cf801e808b) (w 0x89c00280dc803f 0x2cf406a8bcf03e2 0x7c0e185ef00d6 0x9424980110b3e)) (q (w 0x3ca002c04500b6 0x7e00085711b3e 0xfec1ed80c50aa1 0x326c111840f07f2) (w 0x7e00f862b0c72 0x1a3403585f91c6a 0x222c2cd8d55056e 0x1fd2024c4930026)))) (q (q (q (w 0x7040dd86310e82 0x1ac71a8b1901ba 0x13dc0e0803480fb 0x210464580a30a12) (w 0xcfc03585f90212 0x17e403e80d5069a 0x124c009801e806b 0x1a3415b8d550b36)) (q (w 0x12401a806b1c6a 0x94022800500ba 0x167c02d808d0022 0x124c12980250bf2) (w 0x1604684b710b2 0x2162000c0011b21 0x3214453401180ca 0x4464288508027))) (q (q (w 0x2cd402d80050002 0x852000c0050002 0x1628484f70aa2 0x3672000c0011095) (w 0xc2417a873f0182 0x4649083f1054a 0x226a00fc2af0445 0xad444d4025924a)) (q (w 0x1162d88000806b 0x46c48387d918fd 0x2edc4ba80f50972 0x52c0008691055a) (w 0x214c04488308093 0x216c022800112e2 0x216400081e110ae 0x231a032c03700b7))))) (q (q (q (q (w 0x16c03288c50c92 0xdbc024881880b7 0x16c000885b0242 0xdbc0708ab68093) (w 0x28ba02dc0010d22 0x78445785a51cc6 0x28a2032c0450002 0x68c032803f191e)) (q (w 0x1db43a8805b01ae 0x206c5ff8d110ed2 0x402e80230b3e 0x241c6fd403f808a) (w 0x434882ad176e 0x19dc07a833f16e2 0xdbc40c80010d22 0xdc4099403f807e))) (q (q (w 0x1db45178e6300b2 0x35c3b487510346 0x206c350859f00d2 0x17401f8d1117fe) (w 0x32d402280010046 0xdc000804503c2 0x3a01bc8590092 0x2174039802f15da)) (q (w 0x48442988571a3a 0xb140f082ad00b6 0x401b815b00ba 0x214401b84b7008a) (w 0xde09a805c805f 0xbe0008af7005e 0x213400082ad0409 0x401788510d22)))) (q (w 0x60008af7006e 0x66415d84590635 0x36bc28581250cde 0x168c595802b0012) (w 0x11cc6de8ba118e6 0x98002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,66527433515093),(2,2576175535504734082827271933640750),(3,1026874047126118425),(4,2821381865941958071782657942526324587382358057),(5,123703380148279),(6,306290688420809041223192467883493573140521),(8,21104029957138779870199728658398412828),(9,74961296563059140344487961),(11,257522661221307960915172458512),(12,1581209),(13,17114497145),(15,12013912236),(16,84121834545192),(17,12281454625),(18,1013428127886409812),(22,16712015912),(25,2398355982997856133142),(26,136353669955668),(28,4686035998007800078361),(29,309516445471715248288376889361),(30,139102516093015),(32,17114521721),(35,136904298405928),(37,4612235524109293625421),(38,314474553374898509820033564704),(39,9187446939737511723049),(40,14811038588914364183625737),(41,85772108046369),(42,66498778963805884010651727),(47,3837377657284981891077),(48,38388006895667805358981145),(49,314466089565910059668555956249),(51,74356870952064492213837841),(54,391843406902722585),(56,1121444139662385177),(59,35893476559428134754802439954201231384),(60,84121834528808),(61,84122371432488),(63,136903627317395),(66,139104865656919),(71,4612122915422750351385),(72,314474552710815723167227912217),(73,4685909891720541560856),(74,571992890495180825),(75,123155503390753),(77,932347388990988431),(78,4685936917166730780727),(79,1040455223410811033),(80,1108003718719529000),(81,557131355359687426283275624486),(82,38388006850626309782183944),(83,140203236188200),(84,4686036000755103023164),(85,68725986828317),(87,779210707002646673),(88,1581080),(89,684615321202122776),(91,8523219990610918957096),(94,126459139006569),(95,972863841443659921),(97,5755947154282954170393),(99,527400844742499210453561565248),(100,69823436044574059863941252),(101,139652406632472),(103,64685353232786858495516697),(104,125351036977176),(108,51682885181459),(112,118209782145048),(115,1139534415481471191),(117,16711868456),(118,117112150016204),(119,13503588686185123004494),(120,4685936913316963606569),(123,1139540462862303411),(124,9335065929423309217937),(127,1253440),(129,139103523578070),(130,117657945956485),(133,255041340054112651657076809753),(134,123709353328726),(135,69825297129531),(138,4381532826993660528865900709208105),(141,1108003718115483801),(143,8191327264454791602311),(144,100613635973145),(145,2555893131643738328004792118861865),(148,38386973733878991050506269),(150,1148545463831027751),(151,8302025743848871223449),(152,69521425955105633276846121),(153,4686036000755103023150),(155,8486529200182671515712),(156,77077581330136376671658009),(157,126458064986134),(159,4686035998007800365085),(163,76472970765273749857050711),(164,51131653275677),(166,7896071222853985009728),(174,38387896039554180803002384),(177,17114792148),(178,69825230233662),(181,53332622417937),(183,79169199546393),(187,76168082591897962146095129),(188,9408307908583805607961),(189,314473343784847472156553191440),(190,8228238769199743475852),(191,106113677393948),(193,1148541614803321047),(195,7121298999745717608488),(198,9408979023552694640832),(199,1148541614333042833),(203,31435871780660138572193801),(208,160531650773029),(210,11611185192),(212,11074052136),(217,135252883726376),(219,1026915284114505769),(222,9408708775685859410080),(226,14646962510098753273860),(227,609138438938087789088779722774),(228,2576175541247389840785158816604182),(229,468429891281559557),(230,38387158345440414719606809),(231,123708011634845),(232,100617059360808),(233,38085627893850200730951705),(234,127005338427432),(235,100616522227752),(236,127005875298344),(237,140204712927447),(247,1013428127551135879),(253,4686035998007800291353),(254,103914653884478),(256,1026939476591927428),(257,38388006918205595376345110),(263,963870384137904182),(264,127005338173480),(268,83568722632727),(271,524312),(272,21104030036372685446239567487525290016),(278,16712122408),(284,1035927975692148761),(287,139103321989277),(294,140204444393625),(296,38084963802056898225299532),(297,8456708182),(298,1035945570361876582),(302,9335016339795132284992),(303,572010484829167648),(305,9076653868811560542248),(312,959350843404001413),(317,1026904286045216792),(318,292766964148076561),(321,1107991623890296872),(322,4990062092083231689621448896086024),(324,11879702568),(326,106115489980576),(328,127554959769640),(330,1787959290313760772),(332,12483698833),(334,1824027674583506973),(335,11879456808),(336,172884214037712342551143232709379664232492),(340,338946495361295688851917250520001003462680),(345,1144049559712227481),(346,116556689252436),(355,562985691710447648),(356,9187451443337139265668),(360,1837537373954220110),(363,57733181580107307199561768),(364,104465886920854),(369,4685941425715099918383),(371,14228111481),(375,4686036011202879545412),(377,69820151992636553837338664),(378,571990141984759834),(379,8322490455),(380,2555883222985489329609869976092716),(383,8117414167029421940869),(385,3579060193706555678737),(390,292758717542432797),(393,38387195238944507204976695),(394,6752080354657738432599),(395,441397847553171511),(397,9335097457920578281661),(398,4464566976134622248968),(399,572025879065714767),(403,9335065929974876971161),(407,7121222423158889529484),(409,7084121750183130882103),(410,38387195256955056685531180),(423,88512363937800),(424,1013428673951506568),(425,534855081420106551980911419433),(426,139652406632601),(428,14429659256),(429,314474553374961569013124489260),(430,16711852185),(431,1040437629077045423),(433,311997463706425347988255072281),(434,11006951556),(437,563016480653418504),(450,1026939476591558788),(455,9408879932815147802814),(464,8120885333),(475,15638257704),(482,30830781623002576042795014),(490,74357645706351824906617007),(491,1892472),(499,311998673296354778566795640857),(511,16577388670),(514,824250550828695592),(523,1135037413527888044),(541,7637744768020833730696),(551,563003284902903825),(558,170161290143531123540902925155333061099524),(570,117659958190103),(573,136896043286552),(579,1067474072463122637),(587,70126220505415531740192793),(588,572025878663061551),(590,10470228053),(592,5172638438419049904432238447263895),(593,1026889442638176341),(595,999917878962077846),(618,1035875746742345753),(620,88520953921552),(623,9408879932815282184399),(627,38084963802053049397657676),(629,12282011688),(630,16711876648),(634,83020040880215),(636,9371981942711529709673),(642,53331481591837),(647,314474552710811219017844899869),(652,4686035998007196393489),(663,88859885128365020432220200),(666,14363033724),(678,7969952822023823532154),(680,3542202753600629358668),(694,16711876821),(704,689131016531525672),(705,12617556008),(710,1121514519010926725),(720,139654487007382),(725,468429893160804397),(734,140200013987863),(737,125358352932996),(738,463918594938707993),(742,2576175536109455283082613892792364),(748,1040432131048800296),(750,495452590638030889),(752,125358822826131),(763,55531914207237),(769,16711606312),(771,17114800168),(773,572025879065534511),(777,4686036001857030864941),(779,140204511649982),(783,8412679184492260171830),(786,12953354397),(798,100059853537304),(800,609137833884810180351634047126),(806,105562780213273),(827,1108003718585311385),(854,1004350549820629014),(862,16979533911),(864,140204712845525),(868,563003834994483255),(871,9371815287538842992813),(888,74962182529262065777508538),(890,140203706269886),(897,222855504085979434330626260996),(900,222652312633348),(901,139103322153046),(902,224851335888900),(903,117108324352147),(907,468429892288651341),(908,819740904289640502),(912,1067410293070004260),(915,864796143762391196),(917,3186967),(929,70126220505415531538866201),(941,140203236532443),(943,869298094659051665),(944,1071980420131061933),(945,3350823),(946,468410098126192657),(947,1787960941527588882),(948,217707194990636),(950,222105241501740),(952,7896161332229927927872),(953,1148555359436914878),(955,563017027993190445),(957,7896161326732369788982),(958,16979886237),(960,216060075294796),(966,125352446451797),(980,468427692124086289),(983,572010485164728352),(984,15052948535398095282194),(985,1139536058171293783),(995,1121523860765065240),(1000,47830903496711),(1002,391835709717291015),(1005,123709353599129),(1020,140204578439324),(1037,562985690569449504),(1125,56631157776466),(1129,69827377741886),(1130,51682885672982),(1134,12953469085),(1137,56631157776406),(1143,572017630178107414),(1144,1458237),(1146,463926289976598566),(1157,468429892758446116),(1159,572008834085085206),(1163,31435871780664538833403927),(1168,3320765255823988736044),(1170,16711950551),(1173,1540243),(1175,12953460776),(1176,120960776331477),(1177,2109620692289712716710386317246500),(1180,3837386689776091390007),(1183,1139529467276443805),(1184,121510330744989),(1185,139103322087612),(1188,9187505486534479650948),(1189,16980000925),(1191,140200551833772),(1197,69825498669118),(1204,69823768099481484590227666),(1209,69825095983126),(1210,100615582834820),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1220,4095636601008770613294),(1223,83572547723273),(1225,16980091054),(1226,1499300),(1230,3984965149814021595204),(1231,121508719485053),(1232,69826370822199),(1241,14610393316862055415837),(1244,9408974512256620175567),(1256,129757942767783),(1257,106115691372721),(1258,9298230997419579277484),(1259,454902049835130905),(1261,544991085953859592),(1262,454910296306556953),(1265,123709488275616),(1268,1026920776303419446),(1272,12617965732),(1275,12013584516),(1277,8214690364031415881901383115702304),(1280,100061396803607),(1286,217709342736460),(1287,12953559214),(1288,12685000861),(1289,140202632290487),(1293,74355948493304299130757207),(1295,1458349),(1297,123709488275613),(1298,864776896871931929),(1300,563003286044188704),(1302,563003286043729945),(1304,116011228913830),(1306,30238717452295),(1314,22542136057878),(1316,563003286044024861),(1317,9224480046622218576019),(1321,1121531562716471449),(1328,1135012672032882844),(1332,118761685950660),(1340,140204444491989),(1341,136905708282069),(1342,140200686051463),(1343,2040039),(1344,106115691372716),(1346,1540279),(1351,1013416030843027613),(1355,563016480653484061),(1358,972875386785570949),(1359,12953510048),(1364,3837386693622905561120),(1365,105011884302430),(1371,135252816617622),(1372,1040435979809603759),(1375,896273507364388902),(1384,68725986926624),(1386,9408947490108965699750),(1387,140204511650014),(1391,38386715538020300755558444),(1392,8302039254647753556129),(1393,140203236270257),(1400,140204712632503),(1405,117659959222405),(1409,56631627538470),(1412,140200686051478),(1420,69827377872958),(1423,9298194926832661831741),(1427,136901949841558),(1428,16712007863),(1430,2023612),(1439,15301812329),(1445,7047444454062500708488),(1448,136905774383158),(1449,6936444201607549853764),(1451,31131979875570177766735876),(1452,123709756727509),(1453,1540283),(1456,563007134804648013),(1458,8322211925),(1462,572024230267854903),(1472,34088551653395),(1482,4575067281746162974748),(1483,378317763069919236),(1484,562985690770677777),(1485,105011884277854),(1486,56631157809239),(1487,3837386691973973729321),(1488,139103053717710),(1489,222653050986502),(1490,69822679752751),(1492,454910296977645593),(1493,85768416796697),(1502,12953510062),(1507,68916889244808477129572509),(1521,3542180230654153293840),(1526,572024229395554336),(1528,279253416017141785),(1529,60480052568151),(1535,572025876515348512),(1538,8523395679382884892825),(1549,15944596504593),(1552,702645111263600673),(1553,3837386691975785865248),(1558,4685909879624235933725),(1559,16980123831),(1563,8523368657784918974599),(1571,1071980419325501549),(1575,1842040971433844782),(1577,563017030409134125),(1580,50583642480708),(1583,4686035998008270356505),(1584,468430992873914404),(1585,12953510045),(1587,34088820334614),(1589,999917878961684551),(1593,1026939476592181380),(1596,4990037330259578008139171506864280),(1600,35738289020960),(1601,609133602681357536392912240786),(1602,463918594066292761),(1603,136904768659609),(1604,121502545199136),(1605,38388006873149258003234844),(1613,69827377872990),(1618,17114833079),(1619,11946803357),(1620,562985690300915729),(1621,119989097514885949906165778),(1622,563007134804754509),(1623,130307430326404),(1624,68726255427661),(1633,314466089639638480371205775385),(1638,123709890928846),(1640,16711868569),(1641,53332622442513),(1648,136904298651801),(1649,9408852906269715611783),(1651,4685909879623900176409),(1653,140204444491929),(1655,76472675504762084393787460),(1657,292768063793995808),(1670,55313042283380487756718167),(1672,571992889958408224),(1673,56631157776469),(1679,123709756711065),(1680,118761551110277),(1683,563017030140936269),(1690,4685972942113311342617),(1691,1148541614803247264),(1694,563000535318634528),(1696,4685765758937326624785),(1701,31435170547653219069345798),(1705,140202833731774),(1710,118761551708365),(1712,436884902143926289),(1713,572025878327336989),(1719,4686035998007800373303),(1720,14362312789),(1726,9298203973619302105199),(1727,972895731307741318),(1745,7563957791726800871560),(1751,1117020816129425449),(1752,436884902144081949),(1758,120960709206169),(1759,314474553005990655443782287404),(1760,1013428673951506582),(1761,1148541614735728785),(1766,30829748465705265861550086),(1767,55011880739619910873260086),(1771,1135037413527748797),(1773,562985691509088288),(1775,1040435979809603750),(1778,120960776315013),(1780,38386715538020300621275180),(1787,38388006891177951707627582),(1788,1139528367697559616),(1793,56630687997974),(1794,9408852906269581377696),(1796,121504558719036),(1800,562985691710226461),(1801,562985691710201881),(1814,1121523864859607193),(1815,572025879535558743),(1816,116556286443604),(1818,572025879132758024),(1821,84023517582450822507331602),(1823,12550701213),(1826,1139538264174731440),(1828,139103322169557),(1833,15101280465),(1837,16980287645),(1843,16711876772),(1844,55531511930965),(1851,33539064520742),(1855,495453140528414807),(1856,14499703845221684592716),(1860,122106193546839783446552605),(1862,139103322218702),(1865,16980123826),(1874,972895727750684819),(1875,423386197419933721),(1882,572017629976780822),(1883,38386900045993434027507756),(1887,977398225181523992),(1897,463926292795285545),(1915,4827785482278566801817606686490711),(1920,4685909891719199383577),(1923,391851654649405465),(1929,572013783833829438),(1930,436884902143983641),(1933,25993934493259411985842180),(1939,69827377856572),(1944,563016480653582421),(1945,572024229798355023),(1948,68726255476821),(1949,69825901322327),(1967,1819524072808636460),(1968,9408695262138332397718),(1970,8523409194030192042134),(1976,240189082819664412155060797484),(2000,16980123702),(2023,123705863905296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x66431f84590de1 0x49c4c983250d9a 0x11cc6398d210b06 0xbe0008dbd1742) (w 0xc6c09384590331 0x31cc6d78d7f1a42 0x2e84017800901f6 0x2600084731b7a)) (q (w 0x2134425811510b1 0x54c093402f90ae 0x31cc6908583006f 0x46de84b508e6) (w 0x13bc6b18830807f 0x348401b40459b7a 0xbc61b80c91afe 0x12d42398941007e))) (q (q (w 0x114426402f9b7a 0x662017c85b005e 0x49c21b86550532 0x348460283250d9a) (w 0x32431b83c71afe 0x24fc5d08009186e 0x11cc6de84b5005e 0x2642788511032)) (q (w 0x1c32017c0611095 0x26843d885c90396 0x339c5ca8e77062e 0x2e0442b80bd0b2e) (w 0xdf4114895b174a 0xd1c01980e51e2a 0xce000817310aa 0x212c01985c10399)))) (q (q (q (w 0x4003802f10b2 0x264298009109a 0xa746d88e8906fd 0x3d7a017c34702da) (w 0x5741bf834913f6 0x2ffc6298bed0a32 0x26ca019c6a115a2 0x33428280d3038a)) (q (w 0xfe36c80ca806f 0x1c42a80330241 0xce0008023007e 0xafa022c583001d) (w 0xcc00440498352 0x1a44050403390a2 0xce019885280b3 0x16402dc007103d))) (q (q (w 0xcc443888506aa 0x2600086d90012 0xc1419c8c2d1061 0x66c39080f68067) (w 0x2d4c3be894b09de 0xcc017839b1062 0x216a017c00110aa 0x215401780339e62)) (q (w 0xbe004884b0002 0xbe0178001167d 0x1d3202ec3470291 0x8cc0d08e3b0e56) (w 0x2674485866508d6 0x37da030c39b090a 0x214a032cf391962 0x17241e2402f805e))))) (q (q (q (q (w 0x276c18e8e771342 0x28d45d28051172a 0x2e044c0837d1902 0x1461cd8095068e) (w 0xbe426802f10b1 0x152c27e856f00c5 0x1a6000885480c7 0x1ce0708691156d)) (q (w 0x1cc00084a30241 0x2134429802f0012 0x112004c85110b2 0xa0c15e402f9256) (w 0xda022c2ad0d22 0x1d7c401403782ce 0x2cb41578b3f00ce 0x11cc418832b057a))) (q (q (w 0xdc42540678002 0x2c4427804500ce 0x2c201bc8530012 0x1ce0048067800e) (w 0xda03ec0071031 0xbd201bc00100e6 0x1db4506830b0256 0x17dc60d8ba3052a)) (q (w 0x165c0bd862f195a 0x38d40e185dd11ea 0x2e7c1df806b0bea 0x214a039c5f50b2e) (w 0x2c40044037806e 0x61c6778b9a8103 0x216c40184ef00c6 0xe6c79887a916a6)))) (q (q (q (w 0x127442a8b3f0656 0xdc04080010032 0xcc42a40638012 0xdc0318fa10002) (w 0x19a019c8530012 0xcc00488530002 0x3ac004c85910a2 0xde03e803390a2)) (q (w 0x1fc05f8d611005 0xacc42583470976 0xcc42686d90d06 0xde00080370012) (w 0x4a440e80e10b41 0x1b640038c21102e 0xdc668805b0002 0x400486830066))) (q (q (w 0x401980070162 0x216a004c85110a6 0x22e444487b31ade 0x21400440338002) (w 0x37e41a38312806f 0xdc00485490926 0x35bc004403790b6 0x184c6df8c8a80b7)) (q (w 0x4fc64d82e30696 0x1524446813711a6 0x42cb85c10012 0x24019803700b6) (w 0x264c5ad82228067 0xde1db82110522 0xdc0a38cd31025 0x210c44688bf02da)))))) (q (q (q (q (q (w 0xcc2a48e5b007a 0xbca01bc0010012 0x124c6fc8899068e 0xdc415405b8012) (w 0x216c019805b007a 0x329a019c00916ca 0xedc1088291003e 0xde1998008803f)) (q (w 0x3c040a640338066 0x223202dcb650926 0x7ec02d40639e02 0xce004803300c6) (w 0x16e2498315041d 0xb7c15f81a912e9 0x16c12a81d90d1e 0x124c059820f055a))) (q (q (w 0x16e019800910b2 0x18e0008d0d10f1 0xd0c3098d270669 0x15242f3859711a6) (w 0x18e03180678d42 0x1ec40281750099 0x13203dc87b003e 0x377a03dc07b0046)) (q (w 0x210415681d914c2 0x292435d807b106a 0x18e03188190a92 0x21c468680b71115) (w 0xb62031c54900c6 0x1ee2a481d11556 0xbec16c870f0809 0x1ec1118ca70e4e)))) (q (q (q (w 0x13ac5428a1f12ea 0x97c44d407b855a 0x21f4011882b00f6 0x2402d8063111a) (w 0x484447405b8066 0x83c5b2884f007a 0x16c01988590926 0x5cc02640638012)) (q (w 0x16c019884d0012 0x170c1ea407b80c6 0x122c248866d195e 0xa243d784ef0996) (w 0x242498049194e 0x226a03ec001055a 0x2924421807d1452 0x1ec446887d02e6))) (q (q (w 0xcc02d810900c6 0x20a2019c0090a92 0x213464383471e26 0x2453f8549005a) (w 0x243c426405b8066 0x16c00480e90a92 0x38c404e888280b7 0x35c4349854900b6)) (q (w 0x18e00484930066 0x213c0168c870f8d 0x1f6090887e80f7 0x18ac5f9407f911e) (w 0x111c402829f0cae 0x21e441a857902d6 0x8b4512868516a2 0x1524016807f1cb6))))) (q (q (q (q (w 0x18c03d80010012 0x2401984931ae2 0x1ec301887280f7 0x242498d7100c6) (w 0x24c44140638066 0x220a03dc0091ade 0x15240748d6f11aa 0x18c02d807b0012)) (q (w 0x19b40d4894880b7 0x1ee0008a531c5a 0x1a1403fcaab1435 0x20a440e8081855a) (w 0x453f8549104e 0x38ba03dc02d00f6 0x329c50f82891afa 0x401686bb0cde))) (q (q (w 0x21e427a85a08107 0x22600086d9116e 0x3ccc16887630a5d 0x1a842a4887b0bd2) (w 0x2aac16d408d8f5e 0x224653808d03a2 0xab404640938a92 0x29fc04180890126)) (q (w 0x20fa041c54902e6 0x2102044c0011492 0x1a140448a4900fe 0x15240418dcf055a) (w 0x222a03dc07b14fe 0x1ec44488710102 0x453f80090a92 0x1ee02d80630066)))) (q (q (q (w 0x152442580230aed 0x11ea03fc84f09fe 0x1524427807f1a26 0x5cc12f884e8103) (w 0x1ec42680090102 0xce019806300b6 0x16e004808510b5 0x1da2031c1730619)) (q (w 0x5cc661830719e6 0x16c427407b80c6 0x882040c00916ca 0x1a8469384991036) (w 0x314c15040838a92 0xdcc43c8f2700ce 0x43c69380830046 0x15246b7849911a6))) (q (q (w 0x216400086a10012 0xde01b808080cf 0x36bc30789d11461 0x2ae4793802b091e) (w 0x287c6538305036e 0x21c41568a85132a 0x20dc64584ef006e 0x4fc64d833f04b6)) (q (w 0xcc2a4806711a6 0xde00080810012 0x1dea033c0830011 0x19c01188790bea) (w 0x400484931ade 0x17d43b8406790b2 0x19c0008889111a 0x242498081006e))))))) (q (q (q (q (q (q (w 0x287c0db40378066 0x209c154882880cf 0xcc004854906ba 0x206000803714fe) (w 0x1b60b9806d0011 0x2e8c6558f5f00f5 0x20d43e880cd00c6 0x4140db406382e6)) (q (w 0x1ee4ca85a1143e 0xab408484930db2 0x396c03180010d0a 0x24040806d00fa) (w 0x18e42680370066 0x1b66b7809110f5 0x287c0db8c891bc9 0x1f600082ad132a))) (q (q (w 0x1ee156868500f5 0x1b64040810900da 0x29fc01980090926 0x18e0008063006e) (w 0xb2403e81611539 0x13047698871055a 0x222453f888b0a92 0x1ec438406d8002)) (q (w 0x222c036881f190a 0x2424986d900c6 0x401b8a7f0066 0xde24985348067) (w 0xcc01b8d6f00fd 0x234a019c84d0012 0x20ac13d80c71272 0x400c836f0a92)))) (q (q (q (w 0xcc02d800903f6 0x34342f980c6806f 0xdbc41580d10c7a 0x210a031c0010032) (w 0x6a4100406d8072 0x1ee000862511ba 0x21645d5804d0011 0xdc03184cb00f6)) (q (w 0x2401980190926 0x232c4c4404d80b6 0x17e4245846500aa 0x322c27784f30996) (w 0x12644698a2d1a4e 0xdbc2a484931c5e 0x18c02686a10032 0x24019805b006e))) (q (q (w 0x21f4631806c8033 0x16c01b80630032 0x226a00cc0090066 0x640048b6505ee) (w 0x43c68896806f 0x3cc405b8898809b 0x1366868549009a 0x317c3f5836b1d01)) (q (w 0x38d444b825b0c62 0x1ac46980031936 0x187c686804d0bf2 0x216400085490926) (w 0x6401b80b103f6 0x216a00cc0330012 0x1354116866f1d26 0x6400480b114fe))))) (q (q (q (q (w 0xe442040378066 0x8b433788dd11c6 0x29fc26a8a7f0a92 0x6401b80b101d2) (w 0x21fa01bc0090066 0x8b433786851d26 0x8e4617885a809b 0x64058804d14fe)) (q (w 0x13601b80090066 0x21e46318039107d 0x91432a40398002 0xe0c540844713e2) (w 0x286c2bc862b13a6 0x1a1415685491c5e 0x210202aca9f02c2 0x212c6318055145a))) (q (q (w 0x29fc05880390a92 0xcc00c8037009a 0x24ca004c8530012 0x67c02f866708da) (w 0x291200cc7090ece 0x245c469403381c6 0x2c9c16f833f0372 0xde34282ad01be)) (q (w 0xe634886d90565 0x12e42398d1f12d1 0x9645f8837e809b 0x1a845b68347174a) (w 0x2144511883080ab 0x242b5850f00b7 0x1f6c411405f868e 0x13441d40639446)))) (q (q (q (w 0x2a2026c8171082 0x17c031804d0622 0x241a3870b10b6 0x11cc2588076809b) (w 0x17e43a8a2310ea 0x12fc09788f11c11 0x17c156803f1046 0xfe004804d021a)) (q (w 0x3a026c4b9064d 0x160c49583f903de 0x17e25c80e71286 0x213c418805d00c1) (w 0xfc004804d068e 0x13642d881900d2 0x391405e809f07f1 0x17c07389930512))) (q (q (w 0x9ec00084b90bca 0x442d8009009a 0x250c0fe8592809b 0x27c74683f908b6) (w 0xd4c25c80e710ae 0x20641a380090972 0x136428885b009a 0x13440c80391095)) (q (w 0x3a942c0403990a2 0x12e40c28351023e 0x213c54b8830809b 0x1a44698541009a) (w 0x192026c3470012 0xab434882dd067e 0x15ac42580e1109e 0xfc034804d0012)))))) (q (q (q (q (q (w 0x3c6a01fc8510072 0x7cc4c180150062 0x80c13a81bb03f2 0xe41a381150266) (w 0x4c200ac0690bea 0x234c09985410b82 0x19dc08d82df067e 0x8c34880fd1a22)) (q (w 0x212c00484b9055a 0xe400484b9002a 0x5640c8851007e 0x5442883591031) (w 0xca4367401581fe 0x42398c788063 0x5600a88188073 0x24511870b02ed))) (q (q (w 0x3e40b7403f802a 0x216c418833900a2 0x1a401f8095109e 0x5da01fc009002a) (w 0x1360048a231c92 0x1c5c5f1816518b1 0x1ac5d4839b063a 0x17d4026884f1a82)) (q (w 0x54004856b007e 0x117201fc34700d2 0x165c06b86c90216 0x44099846902ca) (w 0x10b470980551962 0x1a843bb8b1911a6 0xd1c00a80691702 0x129c1658abe809b)))) (q (q (q (w 0x72426b80df0cce 0x143c305804b0022 0x10b42a0856b0b2e 0x1a843bb8b1911a6) (w 0x213c2588069068e 0x460048015009a 0x80c58f80df1ec9 0x213c51180110152)) (q (w 0x244698541009a 0x17cc35d834700d2 0x212a008c069007e 0xfe00a80110242) (w 0x19479c82ef15bd 0x314c004856b13d2 0x1360008cb10d42 0x3ce41a482ef1241))) (q (q (w 0x242b580650736 0x2ffc65886a118a6 0x24c2026c04d0046 0x16c188897f09de) (w 0x134004884f0962 0x4601f801100d2 0x190201fc0090016 0xfe433786290b0e)) (q (w 0x2d642a68d5d0916 0x64c4018c1b01be 0x11cc25889e30062 0x2134427805b125e) (w 0x1a8435d80090db2 0xd2c2e6404d8002 0x12c004856b1bee 0x1462cb86130d42))))) (q (q (q (q (w 0x320a026c2c50099 0x278c42b868d15c2 0x11cc25885e100e6 0xb14084884f00b6) (w 0x4402680010012 0x13601f8069002a 0x1440028a971915 0xe6c79c834d05de)) (q (w 0x1a4004856b00ca 0x17cc008803f009a 0x164438400580d2 0xfc022884a807f) (w 0x15fc63589d6807f 0x37c534848b0726 0x12c44f181610226 0xfc427806b08e6))) (q (q (w 0x1400880150012 0x8fc38c403f80d2 0x2112022c10910fe 0x11461781cf01aa) (w 0x140088009109a 0x2132022c015007e 0xa3454740118022 0x136497818b0656)) (q (w 0x1140048a971062 0x14601f801100d2 0x3bc41a85c90145 0x154454f833f1936) (w 0x1e043f5817f00ca 0x3ce417789d701aa 0x2d8400880510736 0x15ac01f80450d42)))) (q (q (q (w 0x1a400a81090012 0x214403485f3000a 0x15c13985d8800b 0x37c011811306fe) (w 0x76416d833f05be 0x2162008c2ad0d1e 0x24940044005800a 0x6240064005800a)) (q (w 0x160028850801b 0x241d087db109d 0xd6c0544015800a 0xc4435087771632) (w 0xd1c35e883110b6 0x267c42d403f800a 0xf425f812f150a 0xfc425884f0012))) (q (q (w 0x206400a80050742 0xfe42c821f002b 0x34d410185c91e0d 0x212c022c8ef068e) (w 0xbdc0028a0100d2 0x125a028c005109a 0x3c1c2e48255076e 0x3a41a38eb505aa)) (q (w 0x11202ac493041e 0x116034800501d2 0x156002812100a9 0x11b406c87670ccd) (w 0xc7c4908eb70ed2 0x215c2cb804b0c16 0x144011801117fe 0x1a84629804506de)))))))) (q (q (q (q (q (q (q (w 0x15602a8069000a 0x124c2b5825d10b5 0x24846f48c6680b3 0x184c425806905c6) (w 0x1a842cb804b063e 0x16e002806912e6 0x84402eca0f0711 0xedc3a18057067e)) (q (w 0x1344188857014a 0x16c425892f0012 0x13602880051402 0x215c19f863900b9) (w 0x179c4ea862b1632 0x24bc018804d0bca 0x1aec03486d900a2 0x72c38140318002))) (q (q (w 0x65c1dd8f3b02c2 0xb14002884d153e 0x12c18f80690b2e 0x13600280690d42) (w 0x213442b868f0365 0x16a02ec04d00b7 0x1a4018805d0bce 0x2402a805900aa)) (q (w 0xc642c803f000a 0x6201fc2f70009 0x12c18f8eb701b2 0x1a8403485f50b2e) (w 0x663b68769000a 0xcc6e68cab1a95 0x1f541d087690032 0x6600280690bea)))) (q (q (q (w 0x1f546e680331a95 0x34445ff80188067 0x1a43508c530046 0x541b78051008a) (w 0x2200ac031007e 0x6600a800500b2 0x6da01fc015043d 0x19ec17f82bb0486)) (q (w 0x149c195815f178e 0x15ac418817f008b 0x1ac052404b8002 0x14442580090096) (w 0xd7c5de404b800a 0x17d4026884d10ae 0x213c02582ad00d2 0xe8400a8019007e))) (q (q (w 0x5642c8031000a 0x66000818b0089 0xc60008067057d 0x208440e82191c05) (w 0x11c53f80051052 0xb459484ed097a 0x4ea01fc0150012 0x13b425e8a7f1402)) (q (w 0x5401f802d1652 0x15b2016c009000a 0xfe0048015097a 0x215a022c0010205) (w 0x5453f800501e2 0x370441a4047805a 0x380c73480df0a1a 0x2074427887b0986))))) (q (q (q (q (w 0xfc022885b008e 0x1424980690012 0xfe10f801514fe 0x5400280711095) (w 0x380a01fc03f005a 0x1a44148597006e 0xde0028b6514fe 0x1a41cd85c50009)) (q (w 0xb453f803710ae 0x213c59485e519c2 0x54342800914f6 0xa0c0174005807e) (w 0x214436088c68013 0x2140028253000a 0x160c100401590b6 0xb9a016c001057a))) (q (q (w 0x63201bc005002a 0x17042ce836f0d12 0xdc0028001118e 0x216c00a80351ae2) (w 0x141294015800a 0x217201fc859006f 0x313c13e4045800a 0x11e27982d11242)) (q (w 0x11c2bb8d3d1ee1 0x376c5548c23089e 0x11e0ba85e70b2e 0x112427382511739) (w 0x165c6568047002e 0x206200bc0050bce 0x5400b88530fb6 0x179c01f8003006a)))) (q (q (q (w 0x238a023c00500d2 0x16ac16682f9085a 0x5a45cc8ddb1c22 0x20c442e818f1006) (w 0xeec2cb8e7f1606 0x214c40c80050bce 0xd400a8047002e 0x1a42f3803f0006)) (q (w 0xd8a00ac84b000a 0x212c00281d3000a 0x121a00ac03f002a 0x46eb8249082e) (w 0x5600a8858802f 0xfe00787f91495 0x20644ba83ff156d 0x11e00282ad0092))) (q (q (w 0x54090801506de 0xab41b382628097 0x1a2c01f404d8d16 0x75c53082da807f) (w 0x1a2c0268ca7007e 0x12402586bb008a 0xab42e0859d06de 0x94a00ac001002a)) (q (w 0x6c27c80038006 0x142e08015006a 0xb5c4f840158002 0xb6c021894f034a) (w 0x329c01f81d705be 0x13434582ad0092 0x5600a8858807f 0x7540a78b3f0509)))))) (q (q (q (q (q (w 0x3c50881190e1e 0x1e4010802f070a 0xedc31a801f00ae 0x215c00086870036) (w 0x20644188045002a 0x18d4729864e801f 0xb400b8857076e 0x6c01e84bf1a3e)) (q (w 0x5405588531032 0xdc01e885b001e 0x2142007c0450036 0x4b424f40178082) (w 0xedc09c85411d4e 0x5442b801f81d2 0x212c0078037008a 0xfc00d400f90b2))) (q (q (w 0x4002859d1186 0xdbc00a80470022 0x29c45f4011801e 0x540078011118e) (w 0x181c022400f800a 0x215a007c00f0023 0x87c425801f02f2 0x10442880690be6)) (q (w 0x3e42c8045001e 0x2f443c8179116d 0x29f400440158002 0x1a2c053859d007e) (w 0x40228035001e 0x11fc0b14009800a 0x260088009008a 0x3182007c0ab1061)))) (q (q (q (w 0xb1c0f58b57003a 0x6e47b0833f1e2a 0x37c0b9881b055a 0x242fa800701c6) (w 0x5cc3ea8d4b0002 0x1c42a85f501c6 0x2ada008c0010012 0xab433f8031020a)) (q (w 0x5f43b9401b8012 0x123c35a83b10052 0x44a083f901da 0x2d4045809a803b) (w 0x368c00e84590876 0x1bc1b2401d8532 0x3b4247401f80ea 0x2d41d884591282))) (q (q (w 0xda45a5826b010e 0xa6400f8da3003a 0xc200ec0011c7e 0x2403a806f13ee) (w 0x2bec05781b6803f 0x200c00e801f023a 0x20c442b803b09b2 0x1041b781231032)) (q (w 0xf442d80ab0bf2 0x40048853002e 0x5e022884b000a 0x7640c824d10b1) (w 0x2b200bc045002e 0x9cc133880309b2 0x9c4013838105b6 0x329c4788765129e))))) (q (q (q (q (w 0x66c1208ab70062 0xab41b78995150a 0x4f42fc80230d16 0x216a00fc8190012) (w 0x7c5428af1001e 0x11400b801d10a6 0x11d404b8a44801f 0x5e02080090212)) (q (w 0x400484d5000d 0x7642c8a7f1096 0x3c022801710a6 0x16541da8ad4802f) (w 0x17dc0e581b910ae 0x21545cb8d4b0022 0x1a2c00387d50242 0x1ac08980bb0bf2))) (q (q (w 0x2ac00080090046 0x5c02288530242 0x6c42c4011801e 0x1c249810906de) (w 0x4442980010012 0x3e022800f002e 0x22c1974011843e 0x20c4571832b037a)) (q (w 0x23c42b880302c2 0x216c6428303148a 0x104426884b08ea 0x1a4c26585e10012) (w 0x401e81090082 0x5e020885110a6 0x216442580710011 0x214c00b801c8037)))) (q (q (q (w 0x5e00780450022 0x213442d8c630185 0x1044288009007a 0x1284509401d90a6) (w 0x7e2398c631612 0x2234004858d009d 0xc200fcca5003e 0x4244268b09020a)) (q (w 0x7400f8009055a 0x11400780170022 0x399c6d7400f909e 0x29a426f89b90056) (w 0x148c28b838507f2 0x11cc0ed818319c6 0x2401b88511d7e 0x33ac41040118002))) (q (q (w 0x3f3a00bc005006a 0x240c288311952 0x347c25f8e531c0a 0x4401e885b1032) (w 0x206467588588023 0x3c02280170022 0xa644c781f88023 0x774111876104e6)) (q (w 0x1adc2a08ef70372 0x185c37a83f90ce2 0x354c15686350eb6 0xcfc0e340178012) (w 0x1a1c56b86f50ce2 0x4410f401d8c6a 0x3600683f88023 0x149c6e184611a6e))))))) (q (q (q (q (w 0x584084805302de 0x1ac07481130012 0x7e01b884b0012 0x12c42ae86890071) (w 0x6c08488510043 0x114008884f003e 0xf9c42a401b801e 0x14162812110ae)) (q (w 0x9d4019401f8002 0x206c70982c706fe 0x170400b8121067e 0x4242fc8037003e) (w 0x11401182c50022 0x5e004800f0036 0x11400b8a7910b1 0x215a00bc84f001e))) (q (q (w 0x54004884b1da6 0x20dc666800c802b 0x4241c78d530c9a 0x36004875b1ca6) (w 0x20d200dc6ad0039 0xcfc00d88710032 0x4240108475001a 0x311c365400d8012)) (q (w 0x2134425800b1006 0x3460d81450286 0x8403584750226 0x2400a86350212) (w 0x21f400988be8017 0x2c1eb800914f2 0x2e084802110a2 0x38c44398025019d)))) (q (q (q (w 0x3c022800b056a 0x1400480170022 0x2a7c2de834e8017 0x114004806b109a) (w 0x2e00880170016 0x17d4001400d88fe 0x240058005117a 0x58c00288c70002)) (q (w 0x1c4294003801a 0x242498cd11032 0xc49280030002 0x13fc73480688003) (w 0x46b8885110a6 0x442840078016 0x14346e08846801b 0x130c7018e6901be))) (q (w 0xc0008d7119d6 0x20640058005000e 0x2772000c00d00d2 0x3400080690776) (w 0x29fc42b800b0012 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h36 h44 h58 h59 h64 h79 h92 h120 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u90 := (R (R (R Z3964 u15 15) u26 26) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3896,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1019,(R u37 Z1908 37),(R u120 Z2680 120)⟩,⟨⟨(R Z191 u100 100),Z4064,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1205 u56 56),(R u10 Z2124 10),(R u121 Z3027 121)⟩,⟨Z558,(R u85 Z1493 85),Z2342,Z3320⟩,⟨Z814,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2468,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u120 Z2794 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4124,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1228 120),Z2203,(R u57 Z3106 57)⟩,⟨(R (R Z614 u74 74) u92 92),Z1530,Z2365,Z3413⟩,⟨(R (R Z904 u17 17) u26 26),Z1729,Z2547,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z2849⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),Z2265,Z3178⟩,⟨(R u10 Z677 10),Z1554,Z2382,Z3469⟩,⟨Z944,Z1782,Z2594,Z3706⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4019,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1158 85),(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨Z515,(R Z1392 u92 92),(R u101 Z2304 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1586,Z2420,Z3505⟩,⟨Z982,(R u36 Z1831 36),Z2645,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u37 Z1914 37),Z2688⟩,⟨⟨Z285,Z4071,Z285,Z285⟩,(R u120 Z1215 120),(R Z2164 u122 122),(R u121 Z3037 121)⟩,⟨Z565,Z1504,Z2346,Z3325⟩,⟨Z818,(R (R Z1654 u92 92) u128 128),Z2479,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3933,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R Z2804 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1254 57),Z2219,(R u57 Z3118 57)⟩,⟨Z618,(R u90 Z1537 90),Z2369,Z3420⟩,⟨(R u90 Z923 90),Z1756,(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3963 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),(R u36 Z2016 36),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1353,(R Z2273 u100 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z690 10),Z1562,Z2388,Z3473⟩,⟨Z956,Z1809,Z2613,Z3747⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4027,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨Z522,(R u21 Z1452 21),(R u101 Z2317 101),(R (R Z3237 u59 59) u191 191)⟩,⟨Z791,(R Z1600 u79 79),(R Z2433 u79 79),Z3521⟩,⟨Z989,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u36 Z2650 36),Z3818⟩⟩⟩,⟨⟨⟨⟨Z35,Z3911,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1936 101),Z2770⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,Z1219,(R (R Z2169 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨(R u10 Z576 10),Z1516,Z2351,Z3351⟩,⟨Z822,(R (R Z1658 u92 92) u128 128),(R Z2486 u128 128),Z3608⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3940 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1082 21),(R u37 Z1974 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,(R u121 (R u90 Z1271 90) 121),Z2250,(R u121 Z3137 121)⟩,⟨Z650,Z1541,Z2373,Z3427⟩,⟨(R u90 Z927 90),(R (R Z1761 u97 97) u100 100),Z2580,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3971 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u36 Z2029 36),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u10 Z466 10),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z711,Z1575,(R Z2404 u15 15),Z3491⟩,⟨Z967,(R (R Z1814 u97 97) u100 100),(R (R Z2619 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z1180,(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨(R Z534 u15 15),(R u21 Z1464 21),Z2330,(R Z3259 u128 128)⟩,⟨Z795,Z1608,Z2444,Z3545⟩,⟨Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u36 Z2657 36),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z3919 u15 15) u79 79),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u21 Z1050 21),(R u101 Z1940 101),(R u120 Z2790 120)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u120 Z1224 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z600,(R Z1525 u26 26),Z2358,Z3376⟩,⟨(R Z827 u79 79),(R u36 Z1725 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3612⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u120 Z2839 120)⟩,⟨⟨Z406,Z4145,Z406,Z406⟩,(R u90 Z1319 90),Z2256,(R u121 Z3150 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u90 Z1545 90),Z2378,Z3443⟩,⟨Z936,(R u36 Z1771 36),(R Z2589 u122 122),Z3694⟩⟩,⟨⟨⟨Z149,(R (R Z3978 u15 15) u79 79),Z149,Z149⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u10 Z477 10),(R Z1388 u92 92),(R u37 Z2290 37),Z3211⟩,⟨(R Z720 u74 74),(R Z1579 u15 15),Z2411,Z3498⟩,⟨Z971,(R u36 Z1822 36),Z2641,Z3769⟩⟩,⟨⟨⟨Z181,Z4057,Z181,Z181⟩,Z1193,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨Z546,(R u85 Z1478 85),Z2336,Z3263⟩,⟨(R Z799 u15 15),(R (R Z1627 u28 28) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u36 Z2667 36),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3897 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,(R u37 Z1910 37),Z2682⟩,⟨⟨(R Z270 u5 5),Z4068,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1206 u56 56),(R u10 Z2135 10),(R u121 Z3028 121)⟩,⟨(R Z559 u79 79),Z1496,Z2343,Z3321⟩,⟨Z815,Z1635,Z2472,Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),(R u120 Z2795 120)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1235,Z2205,(R u57 Z3111 57)⟩,⟨(R (R Z615 u74 74) u92 92),(R u90 Z1532 90),Z2366,Z3415⟩,⟨(R (R Z908 u17 17) u26 26),Z1732,Z2548,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z2850⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),Z2268,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z683 10),Z1557,Z2383,Z3470⟩,⟨Z945,Z1785,Z2604,Z3742⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4024,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1159 85),(R Z2059 u100 100),(R u57 Z2927 57)⟩,⟨Z516,Z1393,(R u101 Z2310 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z788,Z1588,Z2425,Z3506⟩,⟨(R Z983 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2646,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u101 Z1932 101),(R u120 Z2691 120)⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,Z1216,(R (R Z2166 u74 74) u122 122),(R u121 Z3038 121)⟩,⟨(R u10 Z566 10),Z1510,Z2347,Z3326⟩,⟨Z819,(R (R Z1655 u92 92) u128 128),(R Z2482 u128 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R u37 Z1971 37),Z2806⟩,⟨⟨Z395,Z4132,Z395,Z395⟩,(R (R Z1256 u17 17) u26 26),Z2220,(R u57 Z3124 57)⟩,⟨Z628,(R u90 Z1538 90),Z2370,Z3422⟩,⟨(R u90 Z924 90),Z1757,(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3965 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),Z2020,(R u120 Z2897 120)⟩,⟨(R Z455 u74 74),Z1355,(R Z2274 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z695 u142 142),Z1566,Z2390,Z3475⟩,⟨(R Z957 u17 17),Z1811,(R (R Z2615 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4031,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨Z528,(R u21 Z1456 21),(R u101 Z2322 101),Z3253⟩,⟨Z792,(R Z1603 u79 79),Z2435,Z3522⟩,⟨Z990,(R u37 Z1873 37),Z2651,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3915,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1041 u92 92),(R u101 Z1937 101),Z2771⟩,⟨⟨(R Z297 u69 69),Z4114,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1221 120),Z2170,Z3052⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1520,Z2353,Z3352⟩,⟨Z823,Z1712,(R Z2487 u128 128),Z3609⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R Z1983 u167 167),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R u121 Z1274 121),Z2252,(R u121 Z3138 121)⟩,⟨Z651,Z1542,Z2374,Z3428⟩,⟨Z928,(R (R Z1762 u97 97) u100 100),Z2583,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3972 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨(R u10 Z470 10),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z713,(R Z1576 u15 15),(R Z2406 u15 15),Z3493⟩,⟨Z968,(R (R Z1815 u97 97) u100 100),Z2626,Z3757⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,Z1182,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R Z538 u15 15),(R u21 Z1467 21),Z2332,(R Z3260 u128 128)⟩,⟨Z796,Z1609,Z2450,Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u36 Z2661 36),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3922,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨Z336,Z4121,Z336,Z336⟩,Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3102 u92 92) u122 122)⟩,⟨Z609,(R Z1526 u26 26),Z2359,Z3384⟩,⟨Z883,(R u36 Z1726 36),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u120 Z2840 120)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4146,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2259,Z3158⟩,⟨(R (R Z670 u69 69) u79 79),Z1546,Z2379,Z3445⟩,⟨Z941,(R u36 Z1773 36),(R Z2591 u122 122),Z3696⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z3979 u15 15) u79 79),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1144 21),(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨(R (R u10 Z480 10) u26 26),(R Z1389 u92 92),(R u37 Z2291 37),Z3225⟩,⟨Z721,Z1580,Z2413,Z3500⟩,⟨Z972,(R u36 Z1824 36),Z2642,Z3773⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1194,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨Z547,(R u85 Z1481 85),Z2339,Z3317⟩,⟨(R Z800 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3553⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,(R u120 Z2674 120),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3902,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1031,(R u37 Z1911 37),(R u120 Z2684 120)⟩,⟨⟨(R Z272 u5 5),Z4069,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨(R Z560 u79 79),Z1500,Z2344,Z3322⟩,⟨Z816,Z1646,Z2474,Z3598⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u37 Z1961 37),Z2797⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,(R u57 Z1248 57),Z2217,(R u57 Z3112 57)⟩,⟨(R Z616 u92 92),(R u90 Z1533 90),Z2367,Z3417⟩,⟨(R u90 Z920 90),(R Z1737 u33 33),Z2551,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z2009,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R Z2270 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z684 10),Z1558,Z2385,Z3471⟩,⟨Z946,(R Z1791 u33 33),Z2607,Z3743⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u85 Z1166 85),Z2064,(R u57 Z2928 57)⟩,⟨Z520,Z1447,(R u101 Z2311 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z789,Z1592,(R Z2430 u79 79),Z3517⟩,⟨(R Z985 u81 81),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2647,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u101 Z1933 101),(R Z2697 u100 100)⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,(R u120 Z1217 120),(R (R Z2167 u74 74) u122 122),(R u121 Z3039 121)⟩,⟨(R u10 Z567 10),Z1514,Z2348,Z3327⟩,⟨Z820,(R Z1656 u128 128),(R Z2484 u128 128),Z3604⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3938,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z2823⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u121 (R u90 Z1265 90) 121),Z2221,(R Z3129 u53 53)⟩,⟨(R (R Z640 u5 5) u15 15),(R u90 Z1539 90),Z2371,Z3424⟩,⟨Z925,Z1758,(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3966 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R u36 Z2022 36),(R u120 Z2901 120)⟩,⟨(R u10 Z460 10),Z1358,(R Z2275 u100 100),Z3204⟩,⟨Z700,Z1571,Z2394,Z3488⟩,⟨(R Z959 u17 17),(R (R Z1812 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨Z532,(R u21 Z1458 21),Z2325,Z3257⟩,⟨Z793,(R Z1605 u79 79),Z2437,Z3524⟩,⟨Z992,(R u37 Z1875 37),(R u36 Z2655 36),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1938 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,Z2183,(R (R Z3099 u122 122) u128 128)⟩,⟨Z596,(R Z1521 u26 26),Z2354,Z3372⟩,⟨(R Z824 u79 79),(R u36 Z1723 36),Z2488,Z3610⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u120 Z2837 120)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R u121 Z1277 121),Z2253,(R u121 Z3143 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u90 Z1543 90),Z2375,Z3430⟩,⟨(R u90 Z929 90),Z1765,Z2586,Z3670⟩⟩,⟨⟨⟨Z139,(R (R Z3973 u15 15) u79 79),Z139,Z139⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u10 Z472 10),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨(R Z718 u74 74),(R Z1577 u15 15),(R Z2408 u15 15),Z3495⟩,⟨Z969,(R u36 Z1819 36),Z2627,Z3765⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,Z1187,(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨Z541,(R Z1470 u157 157),Z2333,(R Z3261 u128 128)⟩,⟨Z797,Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3547⟩,⟨(R Z1012 u148 148),(R u101 Z1891 101),Z2662,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3924,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1060 85),Z1957,(R u120 Z2792 120)⟩,⟨⟨Z345,Z4122,Z345,Z345⟩,(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R (R Z612 u74 74) u92 92),(R u90 Z1527 90),Z2361,Z3385⟩,⟨Z896,(R u36 Z1727 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R u120 Z2841 120)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4147,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),Z2261,Z3166⟩,⟨Z671,Z1550,Z2380,Z3446⟩,⟨Z942,(R u36 Z1774 36),(R Z2592 u122 122),Z3697⟩⟩,⟨⟨⟨(R u36 Z151 36),(R (R Z3980 u15 15) u79 79),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1156 85),Z2052,(R u57 Z2924 57)⟩,⟨(R (R u10 Z484 10) u26 26),(R Z1390 u92 92),(R u37 Z2296 37),Z3227⟩,⟨(R Z722 u74 74),Z1583,Z2414,Z3501⟩,⟨Z980,(R u36 Z1825 36),Z2643,Z3774⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4062,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1196,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z548,(R u85 Z1482 85),Z2340,Z3318⟩,⟨(R Z801 u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2462,Z3555⟩,⟨Z1016,(R u37 Z1906 37),Z2677,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3903,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1034,(R u37 Z1913 37),(R u120 Z2686 120)⟩,⟨⟨Z284,Z4070,Z284,Z284⟩,Z1214,Z2154,(R u121 Z3036 121)⟩,⟨(R Z564 u79 79),Z1503,Z2345,Z3323⟩,⟨Z817,(R Z1653 u92 92),Z2476,Z3601⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3932,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z2798⟩,⟨⟨(R Z375 u136 136),Z4130,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1251 57),Z2218,(R u57 Z3117 57)⟩,⟨(R (R Z617 u74 74) u92 92),Z1536,Z2368,Z3418⟩,⟨Z922,Z1755,Z2560,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2011,(R u120 Z2891 120)⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1352,(R Z2271 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z689 10),Z1560,Z2387,Z3472⟩,⟨Z954,Z1808,Z2610,Z3746⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4026,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z521,(R u21 Z1449 21),(R u101 Z2313 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z790,Z1597,(R Z2431 u79 79),Z3519⟩,⟨(R Z988 u81 81),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2649,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3910,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1039 u92 92),(R u101 Z1934 101),Z2753⟩,⟨⟨Z291,Z4077,Z291,Z291⟩,(R u120 Z1218 120),(R (R Z2168 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨Z570,Z1515,Z2349,Z3328⟩,⟨Z821,(R (R Z1657 u92 92) u128 128),(R Z2485 u128 128),Z3606⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R u21 Z1081 21),(R u37 Z1973 37),Z2824⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u121 (R u90 Z1268 90) 121),Z2222,(R u121 Z3132 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1540,Z2372,Z3425⟩,⟨(R u90 Z926 90),(R (R Z1760 u97 97) u100 100),(R (R Z2567 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3970 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2026,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u10 Z463 10),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R (R Z3205 u122 122) u128 128)⟩,⟨Z707,(R Z1574 u15 15),Z2399,Z3489⟩,⟨(R Z962 u17 17),(R (R Z1813 u97 97) u100 100),(R (R Z2618 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨(R Z533 u15 15),(R u21 Z1462 21),Z2329,(R Z3258 u128 128)⟩,⟨Z794,Z1606,Z2439,Z3525⟩,⟨Z995,(R u37 Z1879 37),Z2656,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u101 Z1939 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4116,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1223 120),Z2188,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z598,(R Z1523 u26 26),Z2356,Z3375⟩,⟨(R Z825 u79 79),(R u36 Z1724 36),(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1102 u150 150),(R u101 Z1986 101),(R u120 Z2838 120)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R u121 Z1280 121),Z2255,(R u121 Z3144 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u90 Z1544 90),Z2377,Z3441⟩,⟨(R Z932 u81 81),(R u36 Z1770 36),(R Z2588 u122 122),Z3690⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u15 15) u79 79),Z141,Z141⟩,(R u21 Z1140 21),Z2046,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u10 Z474 10),Z1384,(R u37 Z2287 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z719 u74 74),(R Z1578 u15 15),Z2409,Z3496⟩,⟨Z970,(R u36 Z1821 36),Z2630,Z3767⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,Z1188,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨Z542,(R u85 Z1475 85),Z2335,(R Z3262 u128 128)⟩,⟨(R Z798 u15 15),Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R u36 Z2663 36),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),Z1958,(R u120 Z2793 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4123,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1227 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z613 u74 74),Z1529,Z2362,Z3412⟩,⟨Z899,(R u36 Z1728 36),Z2541,Z3639⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3953,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u120 Z2842 120)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4151,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),Z2262,Z3168⟩,⟨Z674,Z1553,Z2381,Z3449⟩,⟨Z943,(R u36 Z1775 36),(R Z2593 u122 122),Z3703⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,(R u85 Z1157 85),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨Z512,(R Z1391 u92 92),(R Z2299 u173 173),Z3231⟩,⟨(R Z723 u74 74),Z1584,Z2416,Z3503⟩,⟨Z981,(R u36 Z1830 36),Z2644,Z3810⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4063,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1199,Z2117,(R u121 Z3026 121)⟩,⟨Z554,(R u85 Z1487 85),Z2341,Z3319⟩,⟨(R Z802 u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2465,Z3557⟩,⟨Z1018,(R u37 Z1907 37),(R u120 Z2678 120),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2752404 : Store4 := (node (node (node (node (node (lf 155655) (lf 6912860231) (lf 3211543) (lf 17046683744)) (node (lf 14429642887) (lf 120960574963908) (lf 3318163) (lf 14429642887)) (node (lf 15906218149) (lf 8634112179769926238370) (lf 14362001436) (lf 15906218149)) (node (lf 4228341811) (lf 17114800375) (lf 138550545711156) (lf 4228341811))) (node (node (lf 4630814725) (lf 1695949) (lf 3309867) (lf 17046683755)) (node (lf 29140078370853) (lf 16711885013) (lf 3424615) (lf 29140078370853)) (node (lf 35737416605737) (lf 2040039) (lf 1335363) (lf 35737416605737)) (node (lf 139100906021045) (lf 8523833435) (lf 1597504) (lf 139100906021045))) (node (node (lf 2751537157) (lf 14832738501) (lf 3408193) (lf 2751537157)) (node (lf 1368103) (lf 53332555702301) (lf 3187075) (lf 1368103)) (node (lf 4094074931) (lf 68726792429613) (lf 2031779) (lf 4094074931)) (node (lf 17114325179) (lf 1139548160517701820) (lf 1597536) (lf 17114325179))) (node (node (lf 1243039678521819140) (lf 1728595) (lf 3342667) (lf 1243039678521819140)) (node (lf 22542605918217) (lf 69825364418639) (lf 524304) (lf 22542605918217)) (node (lf 105015642841255) (lf 130857723101360) (lf 15771959336) (lf 105015642841255)) (node (lf 1728707) (lf 3195139) (lf 16644735060) (lf 1728707)))) (node (node (node (lf 1597573) (lf 56630687883271) (lf 3227941) (lf 16644866148)) (node (lf 4093878299) (lf 1540282755446358086) (lf 3490145) (lf 4093878299)) (node (lf 4228259887) (lf 1603340847750594596) (lf 1925148) (lf 4228259887)) (node (lf 1548349) (lf 17114783975) (lf 13087719478) (lf 1548349))) (node (node (lf 882795696314450053) (lf 1794255) (lf 3375413) (lf 882795696314450053)) (node (lf 55528088969221) (lf 9224371956933029675162) (lf 3178861) (lf 55528088969221)) (node (lf 1466419) (lf 2039977) (lf 14362001443) (lf 1466419)) (node (lf 1564735) (lf 16980598971) (lf 15301640256) (lf 1564735))) (node (node (lf 112711552835717) (lf 7449747535) (lf 3547567) (lf 112711552835717)) (node (lf 56627600613383) (lf 68725718556701) (lf 3416479) (lf 56627600613383)) (node (lf 103366442524850) (lf 16980484301) (lf 17046986878) (lf 103366442524850)) (node (lf 17114325167) (lf 1720444884832075838) (lf 15436636262) (lf 17114325167))) (node (node (lf 1252030384766599174) (lf 6107619411) (lf 3424597) (lf 1252030384766599174)) (node (lf 1333091880732491784) (lf 140202699579599) (lf 15435874320) (lf 1333091880732491784)) (node (lf 9076626847213796245654) (lf 811091) (lf 100067638165556) (lf 9076626847213796245654)) (node (lf 6778626117) (lf 3293443) (lf 125358687682646) (lf 6778626117)))) (node (node (node (lf 1335443) (lf 5436399685) (lf 3408169) (lf 15772467302)) (node (lf 319523) (lf 9076798002144061571270) (lf 3342691) (lf 319523)) (node (lf 7449600047) (lf 1062975421309026468) (lf 11274616867) (lf 7449600047)) (node (lf 35738221977645) (lf 16577781943) (lf 125356540198966) (lf 35738221977645))) (node (node (lf 4765048839) (lf 1679437) (lf 3359031) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 53332555816989) (lf 3211631) (lf 88255274378863047984037892)) (node (lf 92484965266054652776169490) (lf 876643) (lf 15301640227) (lf 92484965266054652776169490)) (node (lf 69823350956087) (lf 1711436586065690716) (lf 2031680) (lf 69823350956087))) (node (node (lf 3557007379) (lf 14966972615) (lf 3408201) (lf 3557007379)) (node (lf 88859811120685952352403462) (lf 138553297944780) (lf 3359103) (lf 88859811120685952352403462)) (node (lf 1499191) (lf 69826438291503) (lf 11274838056) (lf 1499191)) (node (lf 175926223028272) (lf 140203773386943) (lf 16913031292) (lf 175926223028272))) (node (node (lf 14429642899) (lf 14295916691) (lf 3359063) (lf 14429642899)) (node (lf 1053944579064430754) (lf 53332690051153) (lf 286748) (lf 1053944579064430754)) (node (lf 136901614297269) (lf 2056439) (lf 116560312827956) (lf 136901614297269)) (node (lf 55531042086981) (lf 3416479) (lf 138552827412566) (lf 55531042086981)))) (node (node (node (lf 2483101701) (lf 180324605132808) (lf 3522857) (lf 2031723)) (node (lf 1368227) (lf 9076798002144061472918) (lf 3506533) (lf 1368227)) (node (lf 16040583343) (lf 1612345298024710182) (lf 12214255651) (lf 16040583343)) (node (lf 68723839311917) (lf 2056315) (lf 16644489270) (lf 68723839311917))) (node (node (lf 13356032135) (lf 7315497029) (lf 3506487) (lf 13356032135)) (node (lf 125906229469349) (lf 53332555767885) (lf 3359091) (lf 125906229469349)) (node (lf 12550856883) (lf 1925347) (lf 1925155) (lf 12550856883)) (node (lf 11732696719620923932718) (lf 139104127525053) (lf 14228676692) (lf 11732696719620923932718))) (node (node (lf 5704491013) (lf 6510223439) (lf 3162443) (lf 5704491013)) (node (lf 127005875364007) (lf 53332690001999) (lf 3506559) (lf 127005875364007)) (node (lf 1396149973036711958) (lf 17114718415) (lf 11275075624) (lf 1396149973036711958)) (node (lf 680003) (lf 1148555359906676926) (lf 125358553464916) (lf 680003))) (node (node (lf 12282159239) (lf 1744981) (lf 3490135) (lf 12282159239)) (node (lf 7315267629) (lf 193520556818512) (lf 12214255644) (lf 7315267629)) (node (lf 12416622761) (lf 2056403) (lf 126455917625396) (lf 12416622761)) (node (lf 125908377182341) (lf 3383707) (lf 876640) (lf 125908377182341))))) (node (node (node (node (lf 9518817198302440767492) (lf 6912925767) (lf 3277079) (lf 126459138850916)) (node (lf 1237129) (lf 120960776315076) (lf 3375457) (lf 1237129)) (node (lf 15906349229) (lf 1876069) (lf 786460) (lf 15906349229)) (node (lf 12819341499) (lf 16712130791) (lf 139650057355316) (lf 12819341499))) (node (node (lf 11074084997) (lf 1679555) (lf 3326251) (lf 17047576702)) (node (lf 55528357437477) (lf 104576584825608357357961242) (lf 3457383) (lf 55528357437477)) (node (lf 35737416605713) (lf 1892521) (lf 1597603) (lf 35737416605713)) (node (lf 139100905971885) (lf 8523833403) (lf 14227767360) (lf 139100905971885))) (node (node (lf 2751602697) (lf 1695823) (lf 3440961) (lf 2751602697)) (node (lf 30239724216359) (lf 68725987057693) (lf 3219847) (lf 30239724216359)) (node (lf 3557187621) (lf 13429720636300764741676) (lf 16912449571) (lf 3557187621)) (node (lf 12819292335) (lf 139104060407996) (lf 15301640259) (lf 12819292335))) (node (node (lf 1237015) (lf 5839167571) (lf 3391821) (lf 1237015)) (node (lf 1333091880732508196) (lf 140202699612375) (lf 14362001424) (lf 1333091880732508196)) (node (lf 7010591510958326464662) (lf 1007715) (lf 16644374568) (lf 7010591510958326464662)) (node (lf 1859779) (lf 3227907) (lf 138552693194836) (lf 1859779)))) (node (node (node (lf 1204359) (lf 127008023109831) (lf 3309861) (lf 138553766936676)) (node (lf 1827007) (lf 1540282755446358038) (lf 3514795) (lf 1827007)) (node (lf 7449485359) (lf 1603336999258325028) (lf 2031644) (lf 7449485359)) (node (lf 35738222026805) (lf 17114783959) (lf 116560447045686) (lf 35738222026805))) (node (node (lf 1105927) (lf 1794243) (lf 3391797) (lf 1105927)) (node (lf 55528894341157) (lf 1810525) (lf 3244397) (lf 55528894341157)) (node (lf 3691421747) (lf 136354878750888) (lf 14362632278) (lf 3691421747)) (node (lf 35738356244535) (lf 17114816731) (lf 15435874368) (lf 35738356244535))) (node (node (lf 188435) (lf 6375989319) (lf 3227973) (lf 188435)) (node (lf 56628540203047) (lf 68725718491165) (lf 3441021) (lf 56628540203047)) (node (lf 101167217918116) (lf 16980484269) (lf 98967321215016) (lf 101167217918116)) (node (lf 35738356260913) (lf 1720444884831944766) (lf 2031683) (lf 35738356260913))) (node (node (lf 1252047976952643590) (lf 5839151123) (lf 3473749) (lf 1252047976952643590)) (node (lf 11879653543) (lf 14967038159) (lf 2031632) (lf 11879653543)) (node (lf 9076653869361651826838) (lf 811059) (lf 12080119860) (lf 9076653869361651826838)) (node (lf 6778691653) (lf 3318163) (lf 126458199326806) (lf 6778691653)))) (node (node (node (lf 1597587) (lf 4765294601) (lf 3424553) (lf 16644882534)) (node (lf 417827) (lf 8191327264458147414166) (lf 3375461) (lf 417827)) (node (lf 12819243183) (lf 1892455) (lf 11275624488) (lf 12819243183)) (node (lf 35738221977629) (lf 16577650871) (lf 126456051843126) (lf 35738221977629))) (node (node (lf 10134560903) (lf 5436448837) (lf 3408183) (lf 10134560903)) (node (lf 99517413531813) (lf 68725718605909) (lf 3285391) (lf 99517413531813)) (node (lf 12282405043) (lf 1007723) (lf 15302156388) (lf 12282405043)) (node (lf 69823350956079) (lf 1711436586065690684) (lf 16912449600) (lf 69823350956079))) (node (node (lf 5704491027) (lf 16040714439) (lf 3424585) (lf 5704491027)) (node (lf 100617059377319) (lf 1826911) (lf 3383707) (lf 100617059377319)) (node (lf 34638307680279) (lf 13503516619794991923246) (lf 13087604776) (lf 34638307680279)) (node (lf 175926223011888) (lf 1148555360443678942) (lf 17046683715) (lf 175926223011888))) (node (node (lf 1237127) (lf 14698602707) (lf 3408215) (lf 1237127)) (node (lf 1417261) (lf 1585320401457348688) (lf 1335324) (lf 1417261)) (node (lf 12416639145) (lf 2023651) (lf 117659824472116) (lf 12416639145)) (node (lf 55531042021381) (lf 3449251) (lf 139652339056726) (lf 55531042021381)))) (node (node (node (lf 4630585349) (lf 180325276237832) (lf 3162411) (lf 2031851)) (node (lf 1466531) (lf 136903762043093) (lf 3539301) (lf 1466531)) (node (lf 1450033) (lf 1612349146650951718) (lf 12215148598) (lf 1450033)) (node (lf 68723839311901) (lf 8523849851) (lf 138550679928886) (lf 68723839311901))) (node (node (lf 1122313) (lf 7315628109) (lf 3522871) (lf 1122313)) (node (lf 125906229436549) (lf 68725987057749) (lf 3391859) (lf 125906229436549)) (node (lf 12282388627) (lf 2056427) (lf 1335403) (lf 12282388627)) (node (lf 11732696719070832541742) (lf 139105000063196) (lf 14362001475) (lf 11732696719070832541742))) (node (node (lf 5704687645) (lf 6510223437) (lf 3195211) (lf 5704687645)) (node (lf 8486322024707362447522) (lf 69825498701911) (lf 3539327) (lf 8486322024707362447522)) (node (lf 1396146124410372118) (lf 17114718383) (lf 125355600674856) (lf 1396146124410372118)) (node (lf 811075) (lf 1148553160883421374) (lf 126458065109076) (lf 811075))) (node (node (lf 14429642887) (lf 1531274456545771588) (lf 3539287) (lf 14429642887)) (node (lf 7315234853) (lf 193520556802128) (lf 524316) (lf 7315234853)) (node (lf 16711622837) (lf 2056371) (lf 12080472116) (lf 16711622837)) (node (lf 1026932878448541828) (lf 3178773) (lf 1925216) (lf 1026932878448541828))))) (node (node (node (node (lf 1204357) (lf 5839052807) (lf 3293463) (lf 15301697636)) (node (lf 118759605059720) (lf 1761367) (lf 3408225) (lf 118759605059720)) (node (lf 1433647) (lf 59930162274341) (lf 15301640220) (lf 1433647)) (node (lf 12685107379) (lf 16712130775) (lf 12214337590) (lf 12685107379))) (node (node (lf 13221568645) (lf 1794253) (lf 3178801) (lf 16913465468)) (node (lf 29139809902597) (lf 14967087323) (lf 3506535) (lf 29139809902597)) (node (lf 35737416572945) (lf 2040037) (lf 14227767331) (lf 35737416572945)) (node (lf 103916332548268) (lf 17114833147) (lf 14362001472) (lf 103916332548268))) (node (node (lf 11342520453) (lf 5436465223) (lf 3506497) (lf 11342520453)) (node (lf 30239321546759) (lf 68725718556749) (lf 3375485) (lf 30239321546759)) (node (lf 1387141674136125476) (lf 13429788191944845393964) (lf 16912769148) (lf 1387141674136125476)) (node (lf 140200551833775) (lf 2089087) (lf 15302418532) (lf 140200551833775))) (node (node (lf 47832446984211) (lf 6107603027) (lf 3375445) (lf 47832446984211)) (node (lf 1333088032240467976) (lf 14967070935) (lf 786448) (lf 1333088032240467976)) (node (lf 9076653869361651925158) (lf 1007699) (lf 138549740404776) (lf 9076653869361651925158)) (node (lf 1613893) (lf 3252619) (lf 139652204838996) (lf 1613893)))) (node (node (node (lf 1335431) (lf 127008023044231) (lf 3227943) (lf 139653278580836)) (node (lf 1335331) (lf 1540278906820018198) (lf 3539297) (lf 1335331)) (node (lf 4228243495) (lf 1603340847750348836) (lf 16912449564) (lf 4228243495)) (node (lf 35738222026781) (lf 17114783927) (lf 117659958689846) (lf 35738222026781))) (node (node (lf 2617434119) (lf 1925339) (lf 3473717) (lf 2617434119)) (node (lf 55528894275589) (lf 53332555817045) (lf 3309933) (lf 55528894275589)) (node (lf 3959873587) (lf 893035) (lf 786467) (lf 3959873587)) (node (lf 69823350956091) (lf 17114816699) (lf 876608) (lf 69823350956091))) (node (node (lf 221203) (lf 7449731143) (lf 3293509) (lf 221203)) (node (lf 56628540137479) (lf 139103053766869) (lf 3506557) (lf 56628540137479)) (node (lf 103366241173668) (lf 1957999) (lf 100066832859176) (lf 103366241173668)) (node (lf 1441187619047702576) (lf 1720444884026638398) (lf 2031811) (lf 1441187619047702576))) (node (node (lf 1237139) (lf 14430150867) (lf 3490133) (lf 1237139)) (node (lf 10994736881380318609442) (lf 17114587351) (lf 16912449552) (lf 10994736881380318609442)) (node (lf 101717107974313) (lf 679987) (lf 12080144436) (lf 101717107974313)) (node (lf 5704818693) (lf 3326211) (lf 15772336214) (lf 5704818693)))) (node (node (node (lf 873787397950718084) (lf 5436399625) (lf 3457321) (lf 138553901154406)) (node (lf 811043) (lf 9076798002144061571222) (lf 3391845) (lf 811043)) (node (lf 12819226791) (lf 1612349146651181126) (lf 12080021539) (lf 12819226791)) (node (lf 68723839311925) (lf 16712130745) (lf 12214689846) (lf 68723839311925))) (node (node (lf 13355786375) (lf 6241787981) (lf 3424567) (lf 13355786375)) (node (lf 95119098552453) (lf 51133398294557) (lf 3342703) (lf 95119098552453)) (node (lf 12550840499) (lf 1941739) (lf 15435874339) (lf 12550840499)) (node (lf 69823216705591) (lf 1711436586065559612) (lf 17046683712) (lf 69823216705591))) (node (node (lf 5704687635) (lf 16040845519) (lf 3457353) (lf 5704687635)) (node (lf 100616656707719) (lf 53332690034775) (lf 3408255) (lf 100616656707719)) (node (lf 34638307581975) (lf 13503584176538449985582) (lf 116559507521576) (lf 34638307581975)) (node (lf 565315) (lf 1148555360443678910) (lf 117661971955796) (lf 565315))) (node (node (lf 1499287) (lf 14430134419) (lf 3424599) (lf 1499287)) (node (lf 3288703013) (lf 193520556818524) (lf 11274616860) (lf 3288703013)) (node (lf 136901614297257) (lf 2023635) (lf 12080382004) (lf 136901614297257)) (node (lf 97926681115943859833552900) (lf 3514795) (lf 15301640288) (lf 97926681115943859833552900)))) (node (node (node (lf 303109) (lf 180325276221448) (lf 3244331) (lf 16912449643)) (node (lf 1859747) (lf 14564384981) (lf 3359079) (lf 1859747)) (node (lf 35737416622121) (lf 16040911047) (lf 524323) (lf 35737416622121)) (node (lf 68723570810925) (lf 8389615707) (lf 139650191573046) (lf 68723570810925))) (node (node (lf 2751537159) (lf 100344827939109294114897932) (lf 3277119) (lf 2751537159)) (node (lf 8412490009117514285188) (lf 53332555767837) (lf 3252619) (lf 8412490009117514285188)) (node (lf 6863008549520194945170) (lf 1941613) (lf 1925283) (lf 6863008549520194945170)) (node (lf 12819325111) (lf 139105000063164) (lf 14362894422) (lf 12819325111))) (node (node (lf 5704687621) (lf 5436448785) (lf 3244363) (lf 5704687621)) (node (lf 8486285992611741450374) (lf 69825498701903) (lf 11274616848) (lf 8486285992611741450374)) (node (lf 1396149973036613654) (lf 140203773452463) (lf 126455112319016) (lf 1396149973036613654)) (node (lf 1614019) (lf 3162371) (lf 14227955796) (lf 1614019))) (node (node (lf 14429905047) (lf 120960776315090) (lf 3391835) (lf 14429905047)) (node (lf 7315365933) (lf 6913040483) (lf 1597468) (lf 7315365933)) (node (lf 16711622825) (lf 1728691) (lf 15772057652) (lf 16711622825)) (node (lf 1630279) (lf 3227925) (lf 2031712) (lf 1630279))))) (node (node (node (node (lf 1335429) (lf 56630687948871) (lf 3178789) (lf 15772450916)) (node (lf 14698373275) (lf 52232641372183) (lf 3440993) (lf 14698373275)) (node (lf 3288719399) (lf 1603340847750594628) (lf 15435874332) (lf 3288719399)) (node (lf 12685107355) (lf 16712130743) (lf 12214362166) (lf 12685107355))) (node (node (lf 13221798021) (lf 1695939) (lf 3227955) (lf 17047683198)) (node (lf 55528894308389) (lf 14967070931) (lf 3539303) (lf 55528894308389)) (node (lf 11215908654132681342992) (lf 1876137) (lf 14228414548) (lf 11215908654132681342992)) (node (lf 138551150198956) (lf 16980599003) (lf 786496) (lf 138551150198956))) (node (node (lf 42333143965709) (lf 6376005711) (lf 3522881) (lf 42333143965709)) (node (lf 56628540153895) (lf 51132995575837) (lf 3391869) (lf 56628540153895)) (node (lf 846777897163571364) (lf 16980484325) (lf 17046683683) (lf 846777897163571364)) (node (lf 17114325175) (lf 1720444884832075870) (lf 15435874371) (lf 17114325175))) (node (node (lf 47832446984199) (lf 5704933395) (lf 3391829) (lf 47832446984199)) (node (lf 1333091880732508168) (lf 17114587355) (lf 15301640208) (lf 1333091880732508168)) (node (lf 9076653869361651925142) (lf 1007667) (lf 139649252048936) (lf 9076653869361651925142)) (node (lf 5704884293) (lf 3260675) (lf 14362083414) (lf 5704884293)))) (node (node (node (lf 1597575) (lf 1035941177349128326) (lf 3375401) (lf 15435915366)) (node (lf 303139) (lf 1540282755446259734) (lf 3228003) (lf 303139)) (node (lf 7449468967) (lf 15369543845) (lf 17046683676) (lf 7449468967)) (node (lf 68723839311931) (lf 16577781975) (lf 12214599734) (lf 68723839311931))) (node (node (lf 4764917767) (lf 1053962173398220994) (lf 3522869) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 68725987057755) (lf 3342701) (lf 88253503491431971867082756)) (node (lf 3691405331) (lf 909419) (lf 1335392) (lf 3691405331)) (node (lf 35738356211759) (lf 2072701) (lf 1925184) (lf 35738356211759))) (node (node (lf 945853788618670227) (lf 7449862223) (lf 3375433) (lf 945853788618670227)) (node (lf 88859811084653856798556166) (lf 139103053717709) (lf 3539325) (lf 88859811084653856798556166)) (node (lf 103366442524836) (lf 69826438291535) (lf 11274813480) (lf 103366442524836)) (node (lf 175926223028284) (lf 14093884496544365527102) (lf 16912449603) (lf 175926223028284))) (node (node (lf 12282159251) (lf 14698586323) (lf 3539285) (lf 12282159251)) (node (lf 1925295) (lf 17114587343) (lf 17046683664) (lf 1925295)) (node (lf 12416639157) (lf 1666398938913718322) (lf 13087703092) (lf 12416639157)) (node (lf 6778560517) (lf 3350935) (lf 16644751446) (lf 6778560517)))) (node (node (node (lf 73733) (lf 180325276237892) (lf 3506473) (lf 139653412798566)) (node (lf 1351843) (lf 9076770979996205891734) (lf 3457381) (lf 1351843)) (node (lf 16040452263) (lf 1612349146651181094) (lf 12080930868) (lf 16040452263)) (node (lf 35738221912093) (lf 136905708208312) (lf 15772074038) (lf 35738221912093))) (node (node (lf 13355901063) (lf 7315529805) (lf 3473719) (lf 13355901063)) (node (lf 99517145063557) (lf 68725718605853) (lf 3482023) (lf 99517145063557)) (node (lf 12148170899) (lf 1958123) (lf 15436374118) (lf 12148170899)) (node (lf 69823216672815) (lf 1711436585126035516) (lf 14227767363) (lf 69823216672815))) (node (node (lf 3557007365) (lf 1712209) (lf 3490121) (lf 3557007365)) (node (lf 127005875314855) (lf 69825498701915) (lf 3441023) (lf 127005875314855)) (node (lf 1396149973036711974) (lf 17114718439) (lf 117659019165736) (lf 1396149973036711974)) (node (lf 581699) (lf 1148555360443547838) (lf 14227865684) (lf 581699))) (node (node (lf 1761431) (lf 8043744303020015894674) (lf 3473751) (lf 1761431)) (node (lf 4094042157) (lf 1585320401457348688) (lf 12080021532) (lf 4094042157)) (node (lf 16711622839) (lf 2023603) (lf 125356405981236) (lf 16711622839)) (node (lf 117111747289221) (lf 3547567) (lf 15435874400) (lf 117111747289221)))) (node (node (node (lf 565253) (lf 12175328519692063703106) (lf 3260715) (lf 16913358972)) (node (lf 1351717) (lf 16711885015) (lf 3408231) (lf 1351717)) (node (lf 35737416622097) (lf 1892581) (lf 1335360) (lf 35737416622097)) (node (lf 68723570810909) (lf 8389615675) (lf 548928) (lf 68723570810909))) (node (node (lf 22541129293829) (lf 14832771277) (lf 3375425) (lf 22541129293829)) (node (lf 8412526037914533249156) (lf 68725987057741) (lf 3449251) (lf 8412526037914533249156)) (node (lf 1482805) (lf 68726792429645) (lf 2031651) (lf 1482805)) (node (lf 140200551866551) (lf 139104999932092) (lf 786499) (lf 140200551866551))) (node (node (lf 1243022086335774724) (lf 6510223377) (lf 3293515) (lf 1243022086335774724)) (node (lf 1384489) (lf 69825364451415) (lf 12214255632) (lf 1384489)) (node (lf 11437260579116744491030) (lf 1958125) (lf 11275165736) (lf 11437260579116744491030)) (node (lf 1630403) (lf 3187075) (lf 15772319828) (lf 1630403))) (node (node (lf 14429642899) (lf 118761551708356) (lf 3490139) (lf 14429642899)) (node (lf 12684992677) (lf 106993846205060452603936802) (lf 14227767324) (lf 12684992677)) (node (lf 4228358203) (lf 1126035161941164210) (lf 16644472884) (lf 4228358203)) (node (lf 5839118407) (lf 3162391) (lf 16912449632) (lf 5839118407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa22314c2030511 0x5aa315c20705b2 0x121a0b1c16306ee 0x4cc0b3416b897e) (w 0x18be1cd83ca8c5b 0xf2a318c2630515 0x132424a463386ca 0x18de26984708c6b)) (q (w 0x134c2184639889e 0x18f626484c68c77 0xbd41d8863f890a 0x190e137827c8c83) (w 0x19161e5836702b1 0xfcc1fa84d70872 0x9f2323c47508f2 0xeea324c3bb06f2))) (q (q (w 0xe2c14a464b874a 0x1342327c0770c9b 0x1cc00a465189a6 0xdd414c465380da) (w 0x192c2c142938526 0xe941df42998b02 0x11c426984648cab 0x196626484408caf)) (q (w 0x120a32dc4c308b5 0x197e268865d89a6 0x12e61fc84b906dd 0x5e60bc817b0ac5) (w 0x198625184b708ed 0x58a331c63b0851 0xda41854665838e 0xe340e381668ccf)))) (q (q (q (w 0x19ae26484668cd3 0x1974238466d890a 0x122624584888cbb 0x19c617c866f888a) (w 0x11a2339c6590855 0x5f42bf4469897e 0xef20bcc1790a96 0x6c41e54675874a)) (q (w 0x19e6269843e8cef 0x10fa200c40100d1 0x10c40ab467b8c76 0xfae1f584048863) (w 0x87c210848108bd 0xe141cb440581da 0x19fe1c383968cfb 0x108a340c189077d))) (q (q (w 0x9f2211c0ed07de 0xe340b3468384da 0x1a1e31982888d0b 0x193a344c36b0615) (w 0x1324215464f85da 0x15042e680148857 0x125c25b846a8b9b 0x19b633682fa8d17)) (q (w 0x13420dfc1bf01e1 0x19cc0e944d18cf2 0x1a36245846c8cf3 0x1272347c33d0785) (w 0xe841e5469189a6 0xdd41be81688d27 0xe9e1d382a88d2b 0xe5a210c42101d9))))) (q (q (q (q (w 0x18cc14546978702 0x14ac2de86528d33 0xe4c0b4465380ee 0x1a6e04c809b0a36) (w 0xed233dc67b039d 0x5ec2b4469d8586 0x5dc2c5469f82ee 0x6c433d81568d43)) (q (w 0x73c32c84c68d47 0x104c25f84428cb3 0x1a9e0c986a28d4b 0xd4c10f865b0961) (w 0x11e4343465b8366 0x10e41f983f509ae 0x6c416d8157086a 0xfd625f847487e7))) (q (q (w 0x19dc144847589ae 0xb6c1f9836706da 0x114e25f845287e7 0xbe410d8687890e) (w 0x1aae1d283d28d53 0x10d626b84bf0869 0x1074356c4bd07c5 0x68c07846af8006)) (q (w 0x1ace25f84128d63 0x1172358c1a10d61 0x1ab610f80030d5a 0x1ad61f884c70769) (w 0xbec35bc63f0769 0x1aee09581448d73 0x52a35ec3630611 0xb6c14446bf8266)))) (q (q (q (w 0x1b0e09581568d83 0xfb2362c0a70615 0x4dc02743ed87de 0x9ec1b48306809f) (w 0xfbe1f88467092a 0x5240de80ff01e1 0x1256099862d0296 0x10e4363c48b08f1)) (q (w 0x1b2605380e28873 0xfe4365c48305e9 0x1b3e14486cd88e2 0x1b0a368c2bb04c6) (w 0xe6c1da46d38362 0x1b5e31f82fa8dab 0x1b6617a866f039d 0xa2236dc1eb0b51))) (q (q (w 0x19641da46dd84c6 0x19ce33981ce8dbf 0xf5235bc6b705e9 0xeb407846e1838e) (w 0x1b8e21c815a875b 0x105c22bc48b08ad 0x1b96073821b082f 0x9ea373c2e50529)) (q (w 0x11a426546e983d6 0xf941f1800288d3 0xf961fc843087c7 0x12d21fcc1eb0aed) (w 0x4cc0a344318846 0x5ae0b58412828f 0x10ea209c3f70831 0xfdc217441987ee)))))) (q (q (q (q (q (w 0x10be35780ec87ef 0xbea21dc1710d7d 0x107407644cb8d0e 0x117622e821e883b) (w 0x131c13d83650769 0x85a1f8c3f108ce 0x1042233c2fb0d0e 0x3fc0a444c78c6a)) (q (w 0x115625b84548d5f 0xa375c1710c59 0x10521eec3df07ba 0xaf417a43df896e) (w 0x1bb6371828c882b 0xeb2368c2db0da1 0x1b3436043ad8676 0xe941ea46cd85b6))) (q (q (w 0x1bc613186c08ddf 0x10c2379c2bd09f1 0xf2c0888353035a 0xaac13e4431878e) (w 0xe6c0d886de8deb 0x1be605380e48def 0xed233dc67b0d85 0xb6c2b346fb86ce)) (q (w 0x19bc17d46fd8aae 0x122c24c830c8dff 0x1c0e269840e8e03 0x512382c06302b5) (w 0x9b414a46738ce6 0x1c2609281d28e0f 0x57e0af84390519 0x86207fc0ff034d)))) (q (q (q (w 0x79414141a7882e 0x10e6136827e882f 0x59a269c4d30925 0xc22385c17700ea) (w 0xd8c1e7470d86d6 0xda418a43cf862a 0x12fc26b470f851a 0x1c4e09981488e23)) (q (w 0x5a238ac6610519 0x101238bc0370072 0xc6238cc34f06a2 0x18e410c471b86d2) (w 0x59c08a80dc8c73 0xc620b3c37d0d2a 0x11e41b5848b094a 0xef20afc28d02be))) (q (q (w 0x1c442504479867a 0x1c7619285908e23 0x1272251c4b70945 0x1c04236449d8e06) (w 0x125e25b849688db 0x52c0a4818301fd 0x36606c816481ff 0x17aa25bc3470779)) (q (w 0x11c2380c5db04c6 0x7ac146830b09a6 0xf4a238c2fd0406 0xfb400144d386ae) (w 0x1c0e021821c87db 0x6fa38fc20302bd 0x2ec0a541bf838a 0xf5408b81648177))))) (q (q (q (q (w 0x45e1c683a5038a 0x4cc316811502d1 0x71617e831682cb 0x111a357c6af0295) (w 0x6fc31644478892 0x80c17e83188893 0x12560b284948e43 0x1ac2224c38d0891)) (q (w 0x128208bc133022e 0x11b413d44a1897e 0x4cc03a866888db 0x3c40e083d6897f) (w 0xdc41ed43ad875a 0x7ac30543d987b2 0x36e04c80da87b7 0x83a09ec09b0279))) (q (q (w 0x78c180420f83be 0x9de0f082768603 0x3720fdc1dd03f5 0x25c05e40dd8132) (w 0x2fe04b80be817b 0x12fa375c3870dd5 0xa7421c44bf82de 0xd1619683448873)) (q (w 0x3421a1c32d0685 0x24406740d18122 0x4c60498130819f 0x2ba0fac1d503e9) (w 0xcbc1aa40af811e 0xd4e197835286ab 0x2c217fc33105fd 0x5c438940b1811e)))) (q (q (q (w 0x1c2e1c3870a8e27 0x1c620b3c37502cd 0xfa40014719865e 0xf861f0800287d3) (w 0x3b2001c3e70005 0x107c07643e78836 0x4c6213813081db 0x87a20dc459043d)) (q (w 0x117c10f441f88b6 0x87e230821e884f 0xa8a11ec4630479 0x11fc151445988fa) (w 0x116e24782fe8547 0xdba17fc49105fd 0x132411e436f8976 0x11662648458847b))) (q (q (w 0xa8a1b7c4c906dd 0x13041ff42a38916 0xf9e26083e687ff 0xf8220dc4c10835) (w 0x130c20f43e18986 0xff625e83fc883f 0x1032204c4bd0811 0x12f4225440d897a)) (q (w 0x4c625e81308897 0xa22dc4bd08b5 0x12cc07640038966 0x1136240844c81db) (w 0x109a1f4c48107d1 0x89c00a44278902 0x7860f08014844f 0x520eec1dd0029))))))) (q (q (q (q (q (q (w 0x78c00a41df83be 0x88e111801483c7 0x52115c22b0029 0x171400a445f8aa6) (w 0x118e2dc801488c3 0x5223ec5a10029 0x16f400a447f8ba2 0x122e2c480148903)) (q (w 0x52247c5c90029 0x15bc00a44918b82 0x5627e80148967 0x8ba009c013045d) (w 0x2411744bb8a46 0x3e007822e8013 0xc02117c53d0975 0x2740f14301813a))) (q (q (w 0xbfe04a82fe83c7 0x117a22dc09508b5 0x14cc230445f8a26 0x118e293846288c3) (w 0x11fa23ec51f08f9 0x14ac240447f8a8a 0x122e28d848a8903 0x1242247c537091d)) (q (w 0x145c25944918a5e 0x5627980148967 0x51225dc0a70619 0x10ac31a80a70d12) (w 0x3c00985cc897b 0x1732260c61b0012 0xefa261c07900de 0x6fc34244c98206)))) (q (q (q (w 0x13f6101857889e7 0x7a4023825d0479 0x1832023c33f0596 0x66c27b423d83d6) (w 0x19e40a2425d832a 0x147e0f282808a37 0x148e13382650d59 0xc2a265c4cb0439)) (q (w 0x9ec1b4814f013e 0xf5a29ec66b0c6a 0x4d40a44553874a 0x15be16b8692826b) (w 0x87a2c4c0c70389 0x197c17a45a1855a 0xab416b856f0b73 0x170609781588b7b))) (q (q (w 0x154a2e2c2d705e9 0x154a2e4c38b05da 0xb8c26045d18716 0xea61d483be8cf3) (w 0xc622e2c2b10b89 0xb942604685818e 0x4c23e468985d6 0x56a349c009001e)) (q (w 0x194432240c5818a 0x191624684830832 0x5fc0dc80ed0879 0x1ab619983b08373) (w 0x1732391c39f0769 0x9ea03fc07f0102 0xd12040c1d903aa 0x8dc20dc41b0952))))) (q (q (q (q (w 0x106a392c32d01f2 0x1c9e07c841b865a 0x49e09383e70849 0x10721a2c0f90689) (w 0xc62098c1810262 0x4240ab418186d6 0x1ab619686ac884b 0xfba394c0f7076d)) (q (w 0x1c8a395c33f03e2 0xbc18c418f831e 0x42c08381c48e47 0x92c12783148217) (w 0x1c8e0168722838b 0xc1a396c01f0615 0x96422e472f85fa 0xd1421184ae8e63))) (q (q (w 0xcbc1e344af865a 0xe8c1e547338666 0x8ec18343a3835a 0x1cde17e87228e6b) (w 0xf1a39cc33d0775 0x1cee16e82f90492 0x118239ec01d01c9 0x1cfe0048013001e)) (q (w 0xf2a394c0f90e51 0x16bc34947418352 0x68c1a586748d27 0x109c25683428e87) (w 0xd4e25a83528e8b 0x12d608e81210841 0x4c004800f0901 0x1a1c10e47478bda)))) (q (q (q (w 0x19441e5468785f2 0x10f40dd4749887e 0x74435280e68377 0x1a963a481ce887b) (w 0xf321d1c3a30809 0x1a2414947498ca2 0x3e4184474b80fe 0x1d3e0db84208e9b)) (q (w 0x9f413f824103f5 0x1b52002c0050ea3 0x16e431746598cb2 0x1aac08c83ac8b73) (w 0xef22e8c7430ba2 0x1d4e07886b10696 0x1ada333c66704f5 0x240fd47558736))) (q (q (w 0x1d5c120827c8eaf 0x1064253475784fe 0xb0c0cd86de8eb3 0xb7416b84268dbf) (w 0xb7619085da85af 0x120a1f2c3e5081d 0xc842d547498e92 0x1d7614d827e8eb7)) (q (w 0x1d7e136829b04f9 0x1a4a3b0c66f05e9 0xbd23b1c2e505d6 0xb0c17a47658576) (w 0x10fc31d81588ecf 0xc0619c83008ed3 0x10f20b5c16b01cd 0x62423c443d818e)))))) (q (q (q (q (q (w 0xbd432f83c688f3 0x1dae1cd83c68cbf 0x1db61a482cf0c95 0x1dbe1ad81c907a9) (w 0x45e0b881170e25 0xbe206cc1c301b1 0x1c4e12c82170496 0xcfe0f4833f060d)) (q (w 0x9ea226c44d0959 0x55a256c4990d1a 0x56a065c1af0196 0x91418a4771819a) (w 0x12c41aa42498492 0x75c0ea821686ab 0x1dce17182908963 0x83a3bac1950765))) (q (q (w 0xc7618e825384a6 0x1dde1c2829f072d 0xd0a3bcc3250ab5 0x1bba254c3e70952) (w 0xd1c1dd477b871a 0x1dfe190855c8efb 0xbda354c2030d51 0x197414542f78c7e)) (q (w 0xcf4183463f85ea 0x1e0603e82948cbb 0x1ad61cd86b509a9 0x1a5603e8695052d) (w 0x1e0e14a8251041d 0x2f6013830f0179 0x1e1635b83650c7d 0x18a236bc6d7076d)))) (q (q (q (w 0x7ac236471b8e36 0x1e1e0e1870a88db 0x195e31486570dd1 0x128c1da83630631) (w 0x18a423984770c7a 0x1e2610182bb04c6 0xa5a3c5c37b07ad 0x80c147478d84da)) (q (w 0x106e07d841a8f1f 0x2f23c8c3810aa5 0x1a4438740bd8d5e 0x113c10d470f8c6e) (w 0x66439481d28f27 0x10dc25183188333 0x1e5615d80808e53 0x191a3cbc3290aa1))) (q (q (w 0x1542323c2db0362 0xc8419485c70d0a 0x1e6625181db03ae 0xf6220ac2db0829) (w 0xe24269479b86b6 0x9b414e864e89a7 0x1e7e1c782968f3b 0x1e860ed81d70d09)) (q (w 0x1e8e1ac82ef07b1 0x1dba3d2c2ab0ca9 0x94414b47a7874a 0xa6c14a47a9852a) (w 0x111c0e947ab870a 0x9f4120827e8f5b 0x1ec617487aa8f5f 0x7423b4c769039d))))) (q (q (q (q (w 0xe6c33b47b3824a 0x1ede19085c68f6b 0xde14880370529 0xda3d0c7a10f6d) (w 0x1ee61c2826d0536 0x1ed23ddc0c707e5 0xde401b47bd85b6 0x44c1b0437186e2)) (q (w 0x1efe0d881588227 0x110a01bc273006d 0x5f43bb47c188a6 0x1f161d284b68f87) (w 0x16ec1c083f30ba5 0x16fc0eb8777072e 0xc842e380c70b3e 0x18d4362856d02f6))) (q (q (w 0x76c2c387a1093e 0xc942e183290aa2 0xbc4258459f83aa 0x129431486e908ae) (w 0x171c2e1846b08ee 0xc8419287990f42 0xa842db85bf03b2 0x161c2cf829f0b76)) (q (w 0xe2c3d344b18f2e 0x12c625885ca8b0f 0xa422cfc0df0655 0xa7434145c7841e) (w 0x1b9e13986e68d07 0x172a3cbc2730529 0x1e86258879982ee 0x19a23e3c3a50ef9)))) (q (q (q (w 0x172a3c5c1c70f16 0x30433247c9864a 0xe5a3e5c5d300c6 0xaac39c47cd8542) (w 0xe9404087cf860e 0x1f342db87950b9e 0x12c41c381db03aa 0xdba3e8c49308ca)) (q (w 0x15b41cc87d38286 0xcf404f843b0776 0xc1c18582ab0b9e 0x1f342db80810f2a) (w 0xe1c0ed81d503b2 0x174c36084730962 0x75c23284930fa2 0x1f2c18c408183b2))) (q (q (w 0x18dc34886c1051a 0x76c0ec81d70102 0x170c2e587b70962 0x20625887990f92) (w 0xa7c2588393072d 0x2042dd87a10b96 0x1c5c04582928103 0xa7c03e839301ba)) (q (w 0x16fa045c11502c2 0x9404240818102 0x4561c98706804b 0xe1c0b0c1770f99) (w 0x16ee0ca81ce860f 0x3c004801308c5 0x38410c45c38bbe 0x1902070c7210406)))))))) (q (q (q (q (q (q (q (w 0x197a2e9c2bb0736 0xfb2320c2bb0736 0xfc232fc05500ba 0x9c402747078576) (w 0x1dee0df877a809f 0xeec081818301e1 0x9cc3b94103877e 0xa8413f41838716)) (q (w 0xe6c0cf869c84e7 0x1a762118352833f 0x102403380c50161 0x1026210841d07d2) (w 0x151c29a820307e5 0xfce04883810706 0x1ada238c26308e1 0x5223b9c2c30336))) (q (q (w 0x23429c81c30d62 0x1baa046c1710266 0x236046853980ea 0xc6238ac7150631) (w 0x1e5604a80910406 0x7940f582730a49 0x18d41b7830b04c2 0x1e6604a808f0126)) (q (w 0x1f434a808b0dd5 0xc6429481fd053e 0x14c43cc849f0f2a 0x2540488329064a) (w 0x150c1cd8171070e 0x12fc2a38535011a 0x1f414b408b8642 0x22e045853e811b)))) (q (q (q (w 0x23c2a1c1eb0615 0xe4406c4547812a 0x1a561a4867481b3 0xa2a375c37d0295) (w 0xe2437746e38dc6 0x5ec3bb435786ae 0x144619485108f33 0x151c292817b0f99)) (q (w 0x14d43ca849f0c6a 0xfcc19285310642 0x14b404585190a3a 0xf1a045c7990a52) (w 0xbea1f9c39b05b6 0x22c29f451984be 0x14961fb81448117 0x1ba2294c1890d1d))) (q (q (w 0x72c0a2452d8d16 0x1a2e1bc82808a8f 0xdba347c3f7094d 0xd9436047958742) (w 0xc623d0c73b048a 0x125c072830b0426 0x10a4216869107be 0x24604a808f0122)) (q (w 0x2440a2819309e1 0xc9419085310a6a 0x22c28a808f0126 0x22e29f851d0a22) (w 0xbfa047c1db08b5 0x9b43d5409183b6 0x25613687b08127 0x1caa0edc2cd0c85))))) (q (q (q (q (w 0x9c400242ff858a 0x9c61c585d0800b 0x148c32f85a104f5 0x86412d8259007a) (w 0x116e045805d042e 0x13c615682b9043d 0x10ba288c2fd0d89 0x4240bf804b0e46)) (q (w 0x1b0c0ad80e3028a 0x4ac20c841307ee 0x512217c08b018e 0xfdc21780e301ee) (w 0x3de063812b0826 0x42c08883e501c5 0xfa2085c589018e 0x56c00f87230096))) (q (q (w 0x103c31a863b0616 0x544258812b0822 0x22c06380a705fa 0x12c400b80f687cb) (w 0x84c18540f782a2 0x394109c0f70936 0x31c18c842107ca 0x29c095810b05fa)) (q (w 0x42e0458589065e 0x3942c4832f0425 0x84e17e80c70632 0x5fc20e8719011d) (w 0x18bc1e380fd0222 0x116426c86ad0762 0x11cc363863d06de 0x4bc032804d0c62)))) (q (q (q (w 0x22c13181510962 0x4440bf841c809b 0xec431783c701fa 0x1b1c31e84d90d5a) (w 0x814033828d08e6 0x12c41fd83fd07ba 0x1d3a047c08b02a2 0xec431780fd02fe)) (q (w 0x1b1c31e84d90d5a 0x107218cc08b08e6 0x131439983b101fa 0x6dc1b784b909aa) (w 0xf96045815302fe 0x87c02f80890545 0x18f41b786ad0282 0xf941e584d509b2))) (q (q (w 0xa240ff82030122 0xf8c1f483ed0632 0x23c0a884b100ce 0x6dc25440898116) (w 0xec431780fd02fe 0x1b1c31e84d90d5a 0x134044863108e6 0x79c0f681eb04c6)) (q (w 0x24425c404d8116 0x80c032815307da 0xa24145862f040a 0x54425886370ca2) (w 0x1341da40898116 0x7ac0f68089098a 0x3f434e404d84c6 0x7fc101817f036e)))))) (q (q (q (q (q (w 0xf1c39983b1076a 0x194426682890c5e 0x9ec232868d0c6e 0x1360458263009a) (w 0xc2a044c7990b49 0x115424b808f81c2 0x1ba4232846b0d22 0x224048c2fd04c6)) (q (w 0x22415e85a68113 0x153c27d85a30db6 0x16a419085ab0652 0x2f40a54089864a) (w 0xe5c1ba837704fe 0x22405ec2a102f6 0x197c27840898652 0x7ea0a9c08b0dd2))) (q (q (w 0xc520bfc027061e 0xa8e17e81fb8406 0xf0a187c6070e7d 0xa3218ac34b0346) (w 0x1d640ad428d8406 0x4bc0ad43198e42 0xfec02f43b180ca 0x19c02fc08b07ba)) (q (w 0xb403543e580ca 0xa4a035c15902ae 0xf1a019c033006a 0xbd201ac3a105be) (w 0x10c211ac2f9046a 0x22c1ee43fd8116 0xe045800287bb 0x148a1f0c08b07c1)))) (q (q (q (w 0x22c1f6442f8116 0xf8e04583e287db 0x10821f4c08b07d1 0x22c21144218116) (w 0x1076045841c8847 0x3b21f3c08b07cd 0x22c1d140ed8116 0x101604584048747)) (q (w 0x12d2098c08b0261 0x22c09344318116 0x116604584ae824f 0x10220dcc08b0371) (w 0xa742f7408b8116 0xe0c2c944098542 0x102414f85d48707 0x12be12f84ec8953))) (q (q (w 0x102e05883e90815 0x124225ac3810d55 0x17ec0098009001e 0x14561f6821e89db) (w 0x7c4025802f048a 0xa2431882f3003e 0x19ac1fa848904f6 0x98c26a84d709b2)) (q (w 0x6ac218401f85b6 0x85a122c1cf03a6 0x45228ec25903fe 0x74205411580fa) (w 0xf84200440b828a 0x3b607681ba87c3 0x6ee16c82d508b9 0x145205dc16f0175))))) (q (q (q (q (w 0xc8430d440183ce 0xe6c16d804c8a47 0x14c606386c2809b 0x14d603280670a29) (w 0xe143dc826d0b8d 0x6d407e810a8a7f 0x10ac0958531028a 0xc2420786910c76)) (q (w 0xbf405384110c6a 0x171e33086288b43 0x1f342ef82630e42 0x190e0f580908ba3) (w 0xd4a32fc5a101c5 0xcec1dd43538846 0x194145469d866a 0x39e02180e68d8b))) (q (q (w 0x17c15a82c708b9 0x64c28446db87c6 0x2be00e80ae8a13 0x1c660c581910845) (w 0x18dc32886330c51 0x187a39fc43f0e57 0x29c32f461f8d3a 0x7ac288465f818e)) (q (w 0x1c6e101871a8d3b 0x1d3e38d82ed0bd9 0x187e15582bb0c3d 0xb4c2cb80c70e9d) (w 0x1a4431b85230c22 0xcec1c086e08e9f 0x5ec2be46e1866e 0x38c2f680a70ba2)))) (q (q (q (w 0x1d3c06382ed081e 0x184408d86e10b2e 0xb4c19286070a46 0xcdc19d838107a6) (w 0xca430d45d18c36 0x55a2e8c5d10ac2 0x106434881818302 0x142429284da8dc3)) (q (w 0x1d3e16d86c10c66 0x11ec22385090399 0x4cc2be80a70e9e 0x58c0b481a90252) (w 0x80c3dd85970236 0x148c30885d10c46 0x1eec2cb80750b5e 0x18442e886230406))) (q (q (w 0xc9430385af0a46 0x17ec3dd8597070e 0x174431185610406 0x5dc2d785230c22) (w 0x80c2fd87bb0b2e 0x188c29186110b5e 0x1dda0e6c5610ba2 0x7342f6874f82ee)) (q (w 0x197c3cc857c8f57 0x184408d87ab0b2e 0xc9430385610a46 0x174431181cd0bda) (w 0x174603b8292839b 0xf820e6c3290399 0x73430d47ab80aa 0x18dc348871a839b))))))) (q (q (q (q (q (q (w 0xe601c820e8e37 0x1b22075c0eb0399 0xc94303869d098e 0x30429186110236) (w 0x3ac2b0861b039a 0xdfc3cc8276898f 0xe1c19c833b0266 0x186c263857d01b6)) (q (w 0x3bc07580dd0016 0x9e41168523039a 0x2c0b085de8017 0x3bc07580db070e) (w 0x2e30d8523039a 0x10a206dc7cd0bbd 0xda40fd40eb8e36 0x135c1fa84a10c52))) (q (q (w 0x9ea077c2db07e6 0xca42b0416184c6 0x8b61b68628839b 0x129420c86c702ae) (w 0x165c0638721094e 0xf4c0d482d3038e 0xcdc19d838107aa 0x17b41928607039a)) (q (w 0x36a19cc3210c22 0xfce24186370de2 0xfcc179861f01b5 0x1eec16d8597070e) (w 0x7342d783390c46 0xcd419b836104ae 0x18442f682030016 0x2e3bb85fb0642)))) (q (q (q (w 0x1ba206dc76103a5 0x198c0a241cd88d2 0x1424095853104af 0x5ec2cb857d014e) (w 0x184430385af02ee 0xca419083250ac2 0xe5431183d50352 0xbce19b833b0016)) (q (w 0x10f219ac0a70289 0x29c12b43378362 0xc9430886070a62 0x6c40be85610642) (w 0x4ac2d7850905e6 0x5dc2cb817b0afa 0x4b40ab400b8016 0x9a416f828884af))) (q (q (w 0x48407442df8406 0x7cc18542f38146 0x9ac1f141f38152 0xcee0f482168673) (w 0x73a1cac2b905f5 0x6b421043f38352 0x31c38d443d8366 0x131e03383e288d3)) (q (w 0x4460868111062d 0xe03580030805 0x29c17e80f701c9 0x2e005861a81ef) (w 0x7c60f8873504f5 0x394074810701a1 0xd740e486ee81a3 0xb1c28a41078712))))) (q (q (q (q (w 0x1cf215ac059056a 0x7407442c7802e 0xcc425c4317802e 0x1743d543338666) (w 0xe8410f435d8102 0x9361e683cb049a 0xbc1c4c08107c1 0xb14159845c879b)) (q (w 0x100e025838887c3 0x12aa188c3b90621 0x8e41a143b987c6 0x81401e82188473) (w 0x12ae063831a8687 0x170215ac0530569 0x2c07844b980ca 0x1256005849481e3))) (q (q (w 0x1ac20dfc00b037d 0x2c1d645098016 0x11260058448875b 0x22279c00b09e5) (w 0x2c00740098016 0x4e0058012801f 0x1d4a138c00b04e1 0x2c3ab45238016)) (q (w 0x45e00581168ac3 0x1dea081c00b0205 0x46c071400b8016 0x24259411b813e) (w 0x165e0d784208afb 0x16be00480130915 0x24009800f091d 0x92c12382168b83)))) (q (q (q (w 0x4c007857c848f 0xe3403a878a8497 0x24009845e8afb 0x17b60e4879a8bbf) (w 0xbf418445fb8a12 0x18460e480f08c0f 0x13d230dc3670289 0x186c1da461f8336)) (q (w 0x188e1ad85088c37 0x198e04d80970295 0x1952358c2fd0615 0x101c05845fb8bf6) (w 0x70c0de80f08163 0xb9c1778692837b 0x4c00780148387 0x2ac0a240158012))) (q (q (w 0x3c2ef46f18322 0x16be00785ae8bbf 0x33a39ac2bd0a1d 0x33e1d884b9021a) (w 0x7c2086c1ed0801 0x100631a866b05fa 0x12e610186390511 0x1c8231cc0750929)) (q (w 0x112239ec28d0cc2 0x142407f44498986 0x5b42bf40ff8292 0x97c336416d82ea) (w 0xb9c26041758dd2 0x98c0ba84ea8cdb 0x9320bac50b057a 0xfb4335863503e2)))))) (q (q (q (q (q (w 0xf2c02c848506c6 0x16f416d801f0d9a 0xaf413181b1082a 0xb6c3238630803f) (w 0x5d60ba85fc849b 0x5d60ba83270c11 0xed2036c06d0915 0xca40ba41cd839a)) (q (w 0x13615d804c82eb 0x1b6a1e5c01d07c9 0x8643748247002e 0x18dc22b868d0dba) (w 0x19403384930932 0xbf410184710616 0xc2a123c1eb04c6 0x19841514415895a))) (q (q (w 0x824066815e895b 0x7c033863e82bf 0xb6c13182bd00a6 0x1ba428e84f0803f) (w 0x11dc1f6866b08aa 0x18a425c801908e6 0x9ea25cc263048e 0x46408145bd8f9e)) (q (w 0xe943c881198d56 0x13641e746618702 0xa2423b86c70946 0xf3e10382e1069e) (w 0x11ca336c2ef0cd9 0x98c14684710fa6 0x50c18546db85fa 0x1b720a1c63506de)))) (q (q (q (w 0xb840ff87b508ea 0x1b6039806c83ff 0x1ce17d866f03a5 0x195a23ac4ad0c51) (w 0x71c38544ad84c6 0x1d4e20681ba8caf 0x1d5e10482070a29 0x135200cc0190431)) (q (w 0x82437647618f2a 0x4ac3df477b819a 0x165e0d585968f17 0xe6433586350b79) (w 0x98c14686db08e6 0x16f236dc2fd03d6 0x19ac31a81430732 0xb4c1a686aa8287))) (q (q (w 0x11cc24f86dd0546 0x98c17e81eb0286 0x50a2dec2030702 0x84a0a1c2fd03d6) (w 0x19c3bd46dd8d22 0x1e5619085f68ef7 0x1c0a27dc05b09f5 0xc94301470384be)) (q (w 0xc942fa479b8642 0x1ec619285a88f57 0x126c24984130db9 0x1b7617e80a70612) (w 0x12ea3dbc3250c19 0x195419e82ab0a5a 0x1aaa25dc1eb0cea 0x14b61c0835905de))))) (q (q (q (q (w 0xe941ea82550aa5 0x1154251808e84ab 0xbf423984770c6a 0x15d42bb83f90d82) (w 0x23e10182630a96 0x2462bb83f90121 0xd3416985c70955 0x80c1d283d50aa6)) (q (w 0x226044856a8b8f 0x75408644fb89f6 0x75615284c0821b 0x84a3dcc31f0c25) (w 0x29c21b83df0946 0x142c02d857e8f7f 0x13ee27d85b08f93 0x14c23e5c1c101e1))) (q (q (w 0x1f460d887cf8f7e 0x6fc1ac81d507ad 0xefc1a583490016 0xe341d285410cea) (w 0xd2c1af800a83ab 0x1144346845a871b 0x1a740a182030932 0x183430b8621047a)) (q (w 0x9da11ec08104c6 0x4404d837f054e 0xe1c1af838d0d56 0x190c2824277874a) (w 0x9dc1dd82ab0a0e 0xc0402d823d074a 0xa9e13c82850642 0x1d021c6c0a708d9)))) (q (q (q (w 0x50c282445b8ca2 0x16c283862908e6 0xc8413182a705b6 0xaac13b8298854f) (w 0x15e404780910b06 0x9e41908301054e 0x8f2047c3af050a 0x9de131838d0f4a)) (q (w 0x171c153c1c10c21 0x18342c886030702 0xcf41a582770a66 0x4ac2ca427784c6) (w 0x14741a1814502a6 0x126422883f70d1a 0x7ac18684bd0936 0xd2e2588263014e))) (q (q (w 0xfdc20a836b0289 0x54c1f6846f09e2 0xcb4228851d0686 0x29c0f5834b097a) (w 0x15402e84b104c6 0x16c0c4850502a7 0x8f413b8674865b 0xff211ec32d0642)) (q (w 0x115c1cc86290a3a 0xefc31b86510666 0xc3415584930932 0x13ec16d8263071a) (w 0x19da13bc1eb014e 0x1ba42c984650ca2 0xef41558399095a 0x9de13b833d0786))))))))) (q (q (q (q (q (q (q (q (w 0x9da196c2030f75 0x98c0a981410322 0x1e6a0a0c4fb05b6 0x50438e8191865a) (w 0x50611e84fb0642 0x6240a981910b21 0x50627d823d0282 0x91c15e83cb0e79)) (q (w 0x98c2bc8091018e 0x15dc2b4857b0962 0x23e04781410642 0x50c228834306b9) (w 0x7ac19085f70db6 0x2462fa815104c6 0x163c0d887cf0f29 0x98c27d84bb0c02))) (q (q (w 0x84c3ca41418122 0x127c20880a70b1e 0x7ac0a08189097a 0x23c2fa808f0122) (w 0x23e192808f0aea 0x16f423986c10acd 0x1dfc13182030286 0x23c3bc854b0ab2)) (q (w 0x5dc1cb408f8f92 0x17020a0c3870123 0xe64340414385ce 0x646050814482a7) (w 0x2ea08ac29d0229 0x1d403640bb8266 0x8f60ec842e80db 0x1162123c2ed04e1)))) (q (q (q (w 0x20402f427181f2 0x9de14d853e80bf 0x1d5a199c6630929 0x19c0af41d783ae) (w 0x3fe33180fe82bf 0x84a000c001019d 0x1ccc1fe40cf814e 0xd2e0e085228427)) (q (w 0x1dbc28481350a45 0xe36060871a86bb 0xf0e34883df019d 0xf2e23786e108c9) (w 0x15040ea86230015 0xd2c1ab400b8e86 0x1042083c3a5020e 0x1d419941d5897a))) (q (q (w 0x5dc1c3808f0697 0x105639a864287fb 0xc8419286170c1a 0x1bcc321442f8ace) (w 0x180a22cc5930b22 0xcb43078507003e 0xc8427d808108b2 0x7ac25c446d864a)) (q (w 0x15742a6855b00ce 0x204025846d0abe 0xc9419082db027e 0x13ec126845888db) (w 0x1164126854c88b3 0x13ec190832508da 0xf3c15a424d885e 0x17d4281864302be))))) (q (q (q (q (w 0x98c19083250bee 0x13ec0d885f90102 0x9342ac86010b1e 0x18fa126c08f07fa) (w 0x14c15e86cd079a 0x98c0a8850b00b2 0x7c285405385b6 0x14c2cc85cb0c32)) (q (w 0x18242fe84fb0c4e 0xcb43dc401f849a 0x13ec029859900b3 0x158c2fe8627003e) (w 0x8bc1d6401f849a 0xe04355835906b6 0x4d60d0813480a7 0x3c433a8101029d))) (q (q (w 0x4d43d386630a12 0x7c047838102f6 0x41c32186128203 0x182428582bd0a82) (w 0x4042b1801f011e 0xc4408d8360820f 0x1c6c120823f081e 0xdcc1ec82d30cda)) (q (w 0x184c06387a70392 0x1664284835b063e 0x2c1a384b70efa 0x1122005c541074a) (w 0x5bc09980bb0d5e 0x2c083411b8a82 0x7c04781010ac6 0xe940bd835c8017)))) (q (q (q (w 0x2c2fe852f0702 0x1c7a005c01f011e 0x16c27c401f818e 0x40602d8504811f) (w 0x11dc20c84a30301 0x5d4005410788f6 0x14241d480f08017 0x6060c58270826b)) (q (w 0x18cc1e3873b0cb5 0x123426d82350e66 0x192a0c5c1d906ca 0x5a20d0c3a50992) (w 0x130204cc09b0132 0x520ecc2cd059e 0x108200ac2cd059e 0x22a120c18d032e))) (q (q (w 0x1a62045c0a70142 0x6c43c58647086a 0x4ac04540a185b6 0x92a045c1510962) (w 0x182126c2cd059e 0x18604083dd07f6 0x1cc2138c26b0d89 0xad611a82f90b8a)) (q (w 0xc460db80c30d85 0xcd2062c0670189 0x12f21a3c0a70e1a 0x105c25e435d8a3e) (w 0xdce02b83e886c3 0x142a1d4c12b0669 0x18d430343ad8326 0xf1e1de849f067a)))))) (q (q (q (q (q (w 0x134a1e6c17b0ad5 0xf3e3b683a50cda 0x6841df80870349 0x1a4c1ba82cd0552) (w 0x1db40e187a307ae 0x96c19d4087874a 0x3c40e087a2834b 0x19b42fd85ed03b2)) (q (w 0x70e2a0876d0e86 0x274117826f06fd 0x6141bf409d8136 0x16140c984f8830b) (w 0x3c40f0818484df 0x8bc0098009001e 0xd5c3d182e70602 0xe043d383a50f22))) (q (q (w 0x8a41778052830b 0xefc0c28103013a 0x1db41d287c70342 0x7ea029c3810f4e) (w 0xbf419a84290d22 0xc94187409d869a 0x64c1bf8129013a 0x17042ef81e103c6)) (q (w 0x4c004800f002a 0x1e8c3778087045e 0x1db41c083a506ae 0x4f200ac053059a) (w 0x52043c1c1038e 0x7841bf80870652 0x3c0f18381045e 0x14b400983a50012)))) (q (q (q (w 0x563b68053059a 0x14e1d281c90205 0x18dc19a836d0d81 0x21e24d849307ee) (w 0x1074093803f07c5 0x31418880f9036a 0x1b7436180e50762 0x31c2d0865f0f7e)) (q (w 0x29c0a884b10256 0x2761c38382807f 0x4ac36e84790669 0x1c8424e86f8818b) (w 0x56c1b4872881f3 0xc8429b413d8dda 0x7060638720830b 0x1cb20e4c2ef0bd9))) (q (q (w 0xc1c2c241e38152 0x129c1fb80c4845f 0x30407540c58382 0x1d40948665066a) (w 0xa32075c1770cae 0xc5409a42a986da 0x12ac3ac85308603 0x3da187c34d0352)) (q (w 0x1f2a07bc413018e 0x141a188c7a30392 0xcee2ae83350326 0x9020a1c2ef0285) (w 0xc5409a8245020a 0x96415582b1084e 0x4d617c82f5046a 0xbea120c2410489))))) (q (q (q (q (w 0x742122c25b0582 0x9040d782ef823a 0x87439280e88483 0xfa40548041061a) (w 0x2a621381e90686 0xbba10ec68b0775 0xde439c41b38366 0xbbe31a835d068e)) (q (w 0xbe2186c16f0c71 0xc5632886370f42 0x100a1a1c01d00c1 0x1bc4055836b0e5a) (w 0xa2c1448213005e 0x131a017c2690742 0xa8c30740ab80ca 0x43c1aa4213865e))) (q (q (w 0x84c1518721083e 0x85c00d81f4821f 0x112c0dd401b8436 0x9ac1c4401b8036) (w 0xa2e18b84028513 0x10741f480ab0ee1 0x7ea18bc1ab0b2e 0x64c36c41fb8e22)) (q (w 0x1bf42b384f50362 0x10414443478ab2 0x3a4314828f0e6e 0x18dc348872b0396) (w 0x126c24980870826 0x21e16d8203014e 0x11ec1a787270f59 0x1b3436084750562)))) (q (q (q (w 0x16a2074c2db0406 0x153c1e685ab018a 0xfa062c3a50d2e 0x16d42d585a90b5a) (w 0xcac15080c50a9e 0xfe195822f0ad6 0x1db400a852d0495 0x31619582a103b6)) (q (w 0x92e13487610add 0x2b40f482430a69 0xd24184872f0bbe 0x2b617e855f067a) (w 0x192414282ab068d 0x1cac249824b015a 0x159c17e81b10142 0x15642ae86fd0ab6))) (q (q (w 0x902056c12b050a 0x104287844707d2 0x1940e080f9094e 0x4f4306862100ce) (w 0x20410180c7065a 0x1af433b424b8256 0x10a42168651092e 0x29c095833d0676)) (q (w 0xaac0c486d88513 0x1492158c3bb077a 0x19dc28384db0326 0xb6c14482b10732) (w 0x180c30b80a70362 0x1b4a125c12b0496 0x180406381c10eb2 0x2b412585f70bea))))))) (q (q (q (q (q (q (w 0x1eec2c140ad8102 0x15e42ba854b09fa 0xcac15081db015a 0x1c9a056c0c5007e) (w 0x3a412180db04d2 0xb3c13784f90b5e 0x7a419e821d0556 0x21c288860703ca)) (q (w 0x29c00a859d05b6 0x163c2c985690a9a 0x2041d780ad0e3a 0xcac150814103b6) (w 0x2f41954015807e 0xeb4339403f802a 0xbba056c12b0362 0x123424280c587ee))) (q (q (w 0x8440ea80d081d3 0x11ca068c0a7040a 0x62a062c47b018a 0x3420eac36d0a4a) (w 0x3140ea86c1042a 0x171417c82b5081a 0x64c16d80a701d2 0x7a401783a2818b)) (q (w 0x18d425e86370ca2 0x1234242848307ee 0xbd4121811d0242 0x31415581d901b6) (w 0xb6c30c85cb0326 0x29c05683130a16 0xf3c31386090afe 0xbe2b1803f0b62)))) (q (q (q (w 0x19440e781530ced 0x6c42468483088e 0xe8c10a82f2815b 0x18dc32886b30d82) (w 0x110c223818b04b2 0x171417c8235087e 0xc0408280ad026a 0x15bc05440ad85b6)) (q (w 0x194422980650482 0x191422384130c6a 0x12342428483090e 0xaac0ec82f50486) (w 0x172c1d781b1015a 0xb6c28585410c32 0xe442a0830c8153 0x70c31380a90b32))) (q (q (w 0x158c30483130b62 0xc842fe803f005e 0x6c42a6402f807e 0xc8401f40a98ace) (w 0x2b614f8696807f 0x11741f082b700c1 0x512030c08107c6 0x4ac20c83f70116)) (q (w 0xa5c175820e8117 0x15c40058572818b 0x3a60f5872e81a3 0x170a046c3930119) (w 0x642082c7470016 0xdf43d7411d833a 0xfdc2a386c8826b 0x1c8405384a70826))))) (q (q (q (q (w 0x18b409480c10ae2 0xe1c0d4870b02c6 0xf1a0a9c07502ee 0x30433987210312) (w 0x1c2c0b1812906f6 0x62e053807502ee 0x73c0e881b30301 0x1444303843f03d2)) (q (w 0x179416d80870e56 0x544053818b038e 0x1cac3654087875e 0x179418082db0556) (w 0x21c2b8811702ca 0xe1c293807502a6 0xd2a043c5d902ee 0x176a08bc38702ee))) (q (q (w 0x178c2eb8321010e 0xc9425485550b46 0x21e0bb867f0652 0xb4c16d857d0bc9) (w 0xcd41fa822c82cb 0x1cac317842909ae 0x15c40ca80eb0bca 0xc842ed8153022e)) (q (w 0x45e0bb816481d7 0x3ac0a9c3250bb1 0x21e2d18117010e 0x175c04383290aa9) (w 0x21c3a785d4810f 0x3ae18e8292810f 0xf4a08bc3250a65 0x193c176837901d6)))) (q (q (q (w 0xa7c1c282850ca6 0x1a6a075c00d000e 0x1c008848b02ee 0x44245807d001a) (w 0xe5a0b2c00d000e 0x1f3c230418182f6 0x117c1908325091e 0x1e64259877702fa)) (q (w 0x3ac2a481650362 0x34003801108fa 0x14c43ac81c081d7 0x594194851282cb) (w 0x1b404c418b8362 0x44245838702ee 0x52a036c00d000e 0x25e04b809b02f6))) (q (q (w 0x2c23183290029 0x5600680070022 0x11f42a4818b00d9 0x25c25980eb0a56) (w 0x1b60088007001a 0x127c08781c50c51 0x12f416282b308e6 0x98c0ba845f0c86)) (q (w 0x6543e6852703d6 0x12cc29080150a8a 0xc0c0088007001a 0xe041e282fd0626) (w 0x1aec347810a802b 0x15140d581950682 0x1b74053800b0f9e 0x44003800d0966)))))) (q (q (q (q (q (w 0x1040ca808a8133 0x6bc0d584a700ca 0x70418c80f90a8a 0x264231803f02ca) (w 0x117c245812b018e 0x1b400a817d02ee 0x3ac295847d0a76 0x3404b84b30606)) (q (w 0x15040c28011000e 0x452003c541022e 0x9b41c9807d018a 0x80410b400d853a) (w 0x17400140118492 0x118200ac12b00aa 0x10b2036c3250c86 0x1da204bc4290786))) (q (q (w 0x9fa04cc12b032a 0x53c04dc7af02fe 0x3ae31e861a818b 0x10ac31e86fb0669) (w 0x3ae21580ea8217 0x6000875304e1 0x45e33586350ccd 0x160c2f283290179)) (q (w 0x5f61948626829f 0x5fe12d82bf05f5 0x2fa0a7c14f0c4d 0x9c14140bf864a) (w 0x6161ba809a804f 0x19ca05fc13f017d 0x1bfc384413f832a 0x13bc0c9818b84be)))) (q (q (q (w 0x80c09e41918a1e 0x6442b3413d818e 0x2fc01385b50556 0x5f431386010542) (w 0x7d2013c5e5029e 0x25c19a40bf8466 0x93c1e440978256 0xb432880610f6a)) (q (w 0xb2c21f801d00a2 0x1bdc0e7813f0ed2 0x6c41cd812b0d46 0xc942bb414f8336) (w 0x1c6038829682fb 0x1ed20c8c2db0ea9 0x1a7c0cec25d0d6a 0x190c2bc41c3879a))) (q (q (w 0xc941908577038b 0x71619081c483a3 0x1bbc1e2835f0531 0x16041c08255049a) (w 0x14e28b805283ab 0x1604029852d0499 0xbb425a405383aa 0xdb437441d587a2)) (q (w 0x127c20c866b02ae 0xd340638589094e 0x75419084b50af2 0xc942bb85710ad2) (w 0xaac194854b0352 0x34428b83a50206 0x2b20eac0530b02 0x3440ea81510d3e))))) (q (q (q (q (w 0x3442c3858100a6 0x3442e4858100a6 0x1262029c58100a6 0xca401f40ad8912) (w 0xa14068803f864a 0xc9401740d18b02 0x34403b8572805f 0x1ea4126875e83ab)) (q (w 0x160414f826d03aa 0x7560688573070a 0x15dc0d886330dd1 0x19441cb83250d3e) (w 0xbd424284830cd6 0xa7c2b580530b06 0xaf40688573070a 0x7a627b81d50ae2))) (q (q (w 0x6c406383cb0dd1 0xe5c192869f0aee 0x7542b882bd0ad6 0xca42a5857909ee) (w 0x7f41c2829504c2 0x14c2c180770526 0x15cc14f81e905a6 0x14e2ba832101a2)) (q (w 0x15c2068c3290a95 0x7442a541d58ebe 0xaec0ea41d182ea 0x15ca0eac0530556) (w 0xc942bb829f038a 0x83a0e2c5710576 0x1e0201bc183006e 0x1dc3cb41838726)))) (q (q (q (w 0x15a20f4c385053e 0xe041c385830f7a 0x1c8c3b841f580a6 0xba41c586aa840b) (w 0x100420d420f86b2 0x3a631a854301d2 0x1172106c20d0f3d 0xb6c1a786290672)) (q (w 0x8563ce85828423 0x58a10ec38f0529 0x1b542b484c508b6 0xe6c1908039033a) (w 0x13dc0cd81c300a6 0x1ea416986f5042a 0xe14049856b052e 0xa7403b857f00a6))) (q (q (w 0x4641eb419d84da 0x6c43d94119874a 0x856204827c8387 0xb8421e823b084d) (w 0x1dac1e483b3076a 0xfdc32884cf006a 0xc5201ac39b0852 0x113405f422d85b6)) (q (w 0x8407d83050472 0x43e189810e817f 0x7bc13487370421 0xcfc1858629051e) (w 0x135c31a83f50942 0x80c17e82db09aa 0x7bc00c40ef81de 0xcfc01682690422)))))))) (q (q (q (q (q (q (q (w 0x1c8431482a3051e 0x18d416d820301de 0x128422983f509aa 0xc4c10982fd09ae) (w 0x6626b84a10102 0x3be2f0800b0bdd 0xedc08482370809 0x6640c781d3039e)) (q (w 0x7a617281e8831f 0xd4a038c27500e1 0x7ac08b41ef865e 0x560408014822f) (w 0x122a0c7c6ad031d 0x2360ef81e1011a 0x38a108c25b0729 0xc8430a4213884a))) (q (q (w 0x8d619283da8467 0x31c10181070c51 0x32c18b423784c6 0x8ce11986248473) (w 0x28c184834501c5 0xfa40ae81110842 0x4bc09684190946 0x18c4371847b08ee)) (q (w 0x103c06385cf0c3a 0x7cc131846503e2 0x8cc17e85650926 0x4b6051874c8223) (w 0x4b40aec5970b65 0x28c0ae412d8c3a 0x31c30e812d01c6 0x8cc30582fd0aca)))) (q (q (q (w 0xfa411b8493081e 0x124c0f985cf00ca 0x182c11982fd0aca 0x44409783b8825b) (w 0x98c2e7812d0dc6 0x159424981f3018e 0x446119860b05fa 0x4b610480670e29)) (q (w 0xbf4096871b0221 0x8cc2b280c70c16 0xc94312411184c6 0x3a424f41118222) (w 0xc9430582fd0e42 0x8cc06382630b9e 0xb5416c86250aca 0x11c2088c5ff0222))) (q (q (w 0xccc21d8063013e 0xc94190860b0c2a 0x166c0298171070e 0x3a2088c6250222) (w 0x190c239834f055a 0x182c17e862908ea 0x173c19083250c2a 0xb6c2b2862504c6)) (q (w 0xb9c1eb40e98bfe 0x18ac087412d8756 0xab415c86370d22 0x182c34e86430926) (w 0xc8419280e90c2a 0x17fc13185cf0222 0x1892074c5650c4a 0x3a607481118652))))) (q (q (q (q (w 0x44631281110179 0x9d4375802308fd 0x1a1a011c2950066 0xec2ff84af046a) (w 0xa7c041802305a6 0x3a42f8817b070a 0x8e31281110bc6 0x17c414f817b0109)) (q (w 0x1dc08885e301d2 0x3a42f886250046 0x132a011c1110bc6 0x17a412f81eb0086) (w 0x20e0ea85748067 0x15ac2ba877309ed 0x14c2c1839b05a6 0x1c5c0b3411185da))) (q (q (w 0x1a4434285690d3e 0x9840fe86e908ca 0x1dc14a829306fa 0x15e417e819d0ae2) (w 0x145c19283210aee 0xca42a58083070a 0x122411640838222 0x15ca088c43f088a)) (q (w 0x14c15d808303a2 0x1d9c27b412f8aea 0xec419f83e30376 0x129420c86350912) (w 0x31c0e084a7093e 0x15cc029856d0af6 0xf402085750106 0xc1c2b4415d85fa)))) (q (q (q (w 0xc842bb857902ba 0x3440978571064a 0x66c161807281a3 0x4be15d816080e7) (w 0x113c348872102f9 0x15e406380830ae6 0x5760bc869f0642 0x160c24482db0ecd)) (q (w 0x14c0fa838109b2 0x20c2b985750ad6 0x73a0b0c39709ee 0x2fc1db41678362) (w 0x127c209863d01ca 0x15dc1fc81c1094e 0x31c10d8219064a 0x574190857909fa))) (q (q (w 0xb0c0b081790d3e 0x15cc06884f70336 0x15ac02985750106 0x20c15081c48107) (w 0x152a029c57500a6 0x15cc2b8805302ea 0x14e041829f0542 0x20e17f84850421)) (q (w 0x2fe12c820108cd 0x34616a82690d9d 0xbea0aec25905f1 0x586161819b031e) (w 0xf9a029c0530afd 0xa340004171835e 0x605583ed04d6 0x30c20c84130425)))))) (q (q (q (q (q (w 0x5f615e85e28187 0x8320c7c2e90cf1 0x5bc0a5419d80f6 0x6431741c58266) (w 0x17c407485e28033 0xaec16184fe83a3 0xbd4075848483ab 0x7d600585e683e3)) (q (w 0x42e1b082ab0215 0xed2100c4d10c5d 0x74055420986c6 0x544258813f0ed2) (w 0xfa209fc1950256 0x1bc42cb8067003a 0x1b0c0ad83b1028a 0x544258841907ee))) (q (q (w 0xb400a401d8256 0x56095815902ae 0x1762016c1f50bad 0x45c22841458202) (w 0x62438341598e06 0x15520adc2bb0a7a 0x187c2b241f583d6 0x111c1f9420d8a9e)) (q (w 0x84e3a482f48423 0x26210dc2e509d9 0x6ac0b840998362 0x6ae123805282e3) (w 0x14a116c0bd00a5 0x44c1ea41498292 0x32c20e411386b6 0x87c1ce81cc8197)))) (q (q (q (w 0x81400883ed047a 0x1c1c2198451093e 0x4ac2ad81f505fa 0x17402a854d064a) (w 0x15440ca829f0282 0x153c190855d0abe 0x14a102c5550576 0x8c410282338f32)) (q (w 0x8141768276840b 0x1eba102c2210642 0xa5a11ac29b04da 0x5dc1be81630072) (w 0x19640d480a90e16 0x155415d829f00ee 0x153c1908195046a 0x8142b383850442))) (q (q (w 0x146426e40398aca 0x7d415d815b090a 0x1582102c17b0aaa 0x894110823584da) (w 0xa7c192855b040a 0xe62b2803900a6 0x572068c2af01a1 0x4ac3bd420585b2)) (q (w 0x6ec1f186570a9a 0x15742af85510d9e 0x6540c885670642 0xb543b942218a9e) (w 0x15c11081d7073a 0x15742af82c300a2 0x98427a854f0642 0xa8411881350f5e))))) (q (q (q (q (w 0xe42b2822d0aae 0x75e02d84f4826b 0x18dc3bd81ed0001 0x120c1b384190e0e) (w 0x146435c848d090a 0xb6410f81bb04be 0x34413182bb0d9e 0x12fc2a684dd0406)) (q (w 0x157c2a881d700a6 0x80c36885670462 0x15542b283210aba 0x83401c8557026a) (w 0x159404187788003 0x1b5c1ce87448073 0x1ba40cc820d0d72 0x1214223866b0c7a))) (q (q (w 0x137412f8519091a 0x177c12187a904c2 0x157c2a881e900ee 0x159415d83850a9e) (w 0x155414f80010072 0x1e8c09685de8073 0x8a41718036825b 0x177c03b8094806f)) (q (w 0xe140008321006e 0x31204ac0390536 0x1bdc02981790312 0x60c031854d0132) (w 0x9b414d854f0126 0x177a04cc75f0556 0x26415280c585d6 0xe43af80010aca)))) (q (q (q (w 0x159a01cc0950ace 0x4dc02940958322 0x159416184f48133 0x4de0d487a2826b) (w 0x153c0d485390151 0x2a410081ce8153 0x2a62a785670dfa 0xfc424f80d1021d)) (q (w 0x80c0fa8083017e 0xc9405e855b0aaa 0x154402980a9078a 0x2a62ab83210aba) (w 0xe7c09f863b0195 0x1534079843f06ce 0x71c15381cf0dbe 0x157c1c0812d0352))) (q (q (w 0x153c190855d0a26 0x13d42ab80a9012a 0x401c8135041a 0x2cc02940018aca) (w 0x2560bd80528073 0x14a054c14b00a5 0x2dc02940b3829a 0x2f60b78052816f)) (q (w 0x14a05fc13300a5 0x68c02940b98172 0x3460a380528197 0x14a079c33300a5) (w 0x1abc029412d897e 0x4d628480528267 0x14a09fc74300a5 0x1afc029404f809e))))))) (q (q (q (q (q (q (w 0x2ee05d8052828f 0x14a0a5c5fb00a5 0x46c02940ff81fe 0x8e01180528237) (w 0x14a0a6c1c500a5 0x56c029416f8302 0x56e16e85e080a7 0x17420bdc6910d09)) (q (w 0xbdc0cf418185da 0xd943b941838586 0x66609283368323 0x1a440ab836b0d09) (w 0xeac17183d2833f 0x2c07441a38716 0x7161bb80a881d3 0x17ba0e3c09502de))) (q (q (w 0x6140e341d78652 0x2c60b880b0830b 0x39a0b8c1950cf5 0x49438484430d66) (w 0xc842f580c70326 0x17bc0bb80950b1a 0x75c2ab84e30a02 0xaf401940e78b4a)) (q (w 0x1632019c5ef0952 0x17cc1cb8337070e 0x14042f380330d2e 0x17ac07385a5024a) (w 0x138c02185ef0642 0x17bc19281d70aae 0x156400085628067 0x75e12f82f881cf)))) (q (q (q (w 0x9b43d782e50189 0xa52062c5630536 0xa6c13680c500ee 0x155a062c563070a) (w 0xbe2b180c5005e 0x158c01780010ab1 0x79c12d82168003 0x31605e80f2805f)) (q (w 0xe641b1865d0781 0x155400580e683cf 0x16c119400b8002 0x155c27a80010aaa) (w 0xc8c000c5630016 0x130419085c08017 0x13602680e881cf 0x5f60ea817d0a19))) (q (q (w 0x20eac6f30b15 0xc410c41ed8652 0x2e605c80008063 0x5620fac7590d09) (w 0x4bc074415983d6 0x80606386e4825f 0x33a0acc0a702b1 0x1a742d084930d22)) (q (w 0xb3c166800e841b 0x86e175821a842f 0x74c0d681210845 0x74e0d98719039e) (w 0x772110c3290b99 0x88400041dd800e 0x11fc01f84c08443 0x1c113822b0446))))) (q (q (q (q (w 0x12043ae85cc807f 0x77400381e1007e 0x4ac3df8704807f 0x23414b80c708c2) (w 0x1f0c14f8001064a 0xe1407381e103be 0x8ac01f81050982 0x1c113822308fe)) (q (w 0x8ac1198104811b 0x1c113822308fe 0xda01fc08d007e 0x1d9407440378716) (w 0x39e0ff80e8811b 0x2082c78901d1 0x128c22a80e102ea 0x11cc31a86b108ee))) (q (q (w 0x3860f58263051a 0x205ac0b50001 0xc9c00040398072 0x116022800082eb) (w 0x205bc0b70001 0x5b4000417382e6 0x34e069800082db 0x206bc0d70001)) (q (w 0x37c06e400181aa 0xfe01f85cc81ab 0x37605f80bd0291 0x1b2017c02f021d) (w 0x120424884630576 0x123c01f829f0542 0x1b611085cd0642 0x7841c28077052d)))) (q (q (q (w 0x1b42e6800703be 0x37e1c0816e80db 0x120432182bb0921 0xfc139846300da) (w 0x1c0f0848f03ba 0xc9423082210642 0x6000803f8b9a 0x392036c00b0c25)) (q (w 0x1144208803d0062 0xfdc266861a8063 0xfa01ec46f0d1a 0x26009800f0012) (w 0x4e2c6878f0b25 0x1a4426782090d09 0x5320eec42907ee 0x1e0c3c640b7816e))) (q (q (w 0x77e0fa8530829b 0x5ba0f0c1f90871 0x9b40a6416f830a 0x26405c80a8829b) (w 0xb2002c179000a 0x2662ff802d860e 0x4e40b180d301e1 0x2054c4f3037e)) (q (w 0x4e633486650276 0x72c25384130d91 0x31c0b281c1012e 0x115c00880608277) (w 0x126431a80310d22 0x17402a82c50926 0x3a4321869d03d6 0x4ec2c783070bae)))))) (q (q (q (q (q (w 0x7b42d385f9014e 0x4619085f705fa 0x175c070806301e5 0xe0419085f7060e) (w 0xf92018c011012a 0x190c07081f30592 0x127c31a82fd01d2 0xa8406f40558382)) (q (w 0xc42c780550bae 0xc842fb85bf0022 0xfa008c7ab03da 0x3ca018c07900de) (w 0x15604a838700ea 0x17c00b81a7058d 0x194086827b0592 0x98c073801f02be))) (q (q (w 0x41c16f83cb01d2 0x5e06382030362 0x21401d819909c9 0x18c154813c803f) (w 0x5c2eb82a1003e 0x163c06381b1020e 0x169c2fc809500aa 0xc842fb820303da)) (q (w 0x1eaa00bc0110c02 0x7e19085f70276 0x7b400b83350f55 0x169c0ca80988077) (w 0x7c2c7803b00ab 0xa140f680170b4e 0xac02084028077 0x30406a873d01f2)))) (q (q (q (w 0x17dc03a878702d2 0x163c0bb83870642 0x169c0f68017003e 0xc942fa836d0252) (w 0x163c142802c8057 0x169c0f68017003e 0x484064828a805b 0x1a4401a831b0e1e)) (q (w 0xd621683df0852 0xd41a781d3043d 0xe6c36a87750476 0x133c16f802d0bfe) (w 0x10ac1fb86370882 0x154015803b0852 0x80c14285f90b7e 0x7c2c783210bee))) (q (q (w 0x7b40088601002e 0x2e40a340118b4e 0x4600885fc802f 0x484218859704ad) (w 0x4d411f8112803f 0xe941a486950776 0x32c01c80d08057 0x442f3402d82da)) (q (w 0xdc41298290806b 0xe2c1eb83d906f2 0xac0d180088073 0x4ac08e402b841e) (w 0xac1ad81348077 0x22015c38b0f8a 0xa743d74055859a 0x1cd42f2405d84da))))) (q (q (q (q (w 0x185c34e860c80bf 0x1be053811680c3 0xe2c08c876d031d 0x1a0c2f04079800e) (w 0x216155850b057a 0x25600382ed0cc1 0x178204cc1ed0109 0xaf428340cb8f3a)) (q (w 0xaac3af815b0642 0x1d7c0a940d1810a 0x4ac06386a681ab 0xc9438e85050c1a) (w 0x38614f80950282 0x13fc3508193012d 0x35414f867d0ebe 0x34404280990556))) (q (q (w 0x5043e881d481ab 0x25402f829f01c2 0x34406a827902fa 0x17e1558099010a) (w 0x140a042c75f0bad 0xaac042809580b6 0x17e02f85fd00be 0x2162d382bb0b65)) (q (w 0x14a404b40998b46 0xaec2ed40d18dba 0x17c2d840d58c2a 0x16a2073c1ed01c3) (w 0x504192858501a2 0xaac073875f0132 0x17c070875b053e 0x83c0ec807880bf)))) (q (q (w 0x26600380f080f3 0x89a068c0070269 0x1c0d540e1800e 0x3c6003810281cf) (w 0x6f207cc0070295 0x1c08c4103800e 0x4360038310820f 0xaa054c0070151)) (q (w 0x16c2f04007800e 0xa1420482348057 0x4663ce86268227 0x4ac02880570005) (w 0x1a8c21f80cd0c76 0x1e431381b102ce 0x4ac0c985cb050a 0x38a16)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,824250550828695592),(1,626472621212277801152737108021),(2,972894627365814312),(3,1148557008570081332),(4,14631420108),(5,1892392),(6,1035946126090887302),(7,119860593524871),(8,786519),(9,103371644043195082955210774),(10,11437368682001281245237),(11,1031425482018947112),(12,314474552710833743065242067006),(13,446468079699696563647250194224706793029698),(14,8782545832198088765692615363829798),(15,1000349247404609903721594560550),(17,16912449588),(18,972885833756622981),(19,139649050722388),(21,136353669357597),(22,1139511322648936488),(23,3992279861939812085493766346155898412651298882),(24,12282159236),(25,1753174),(26,1753184),(27,1148544363515281623),(28,9408875427566454497470),(29,11363757329598632009769),(30,12581242458804897357860),(31,9798992004),(34,9195003944),(35,15385147562957692182545),(38,572010484829167671),(39,959351393092788276),(41,1032497607963850357529677168692),(42,1139532216055480524),(44,614087475174631445589416927273),(46,14430150861),(47,14429167669),(48,881490083247265448577141743657),(53,93702007797182400056147986),(54,16643833896),(55,15385039471619370033193),(56,1108004270018969747),(57,4612122911576070422557),(63,136353871487108),(64,67),(65,563005485268770893),(66,138544706920512),(67,136903426236500),(68,16710631476),(69,589386673542727774707744133008072867201028),(70,1585320401457307733),(71,100061262823477),(72,136905708208311),(73,1121518367436087446),(74,6443147317),(75,3800484175735572308009),(76,12483674284),(77,118761551708325),(78,136905774383158),(80,38386973832963681350492182),(84,9408668240540165390376),(85,14647106643980540108804),(86,2924897),(87,1315079681447624741),(88,2150183025642303247206571399487492),(89,103366039732276),(90,95118829854760),(91,100614239846440),(92,125905154768936),(93,125906363392052),(94,12416639028),(95,12282388532),(97,15975128093302922223652),(98,135252212367412),(101,140204377301076),(103,108209781791927237838544937),(104,139100905914420),(105,100617059360808),(106,9298194957618987671645),(107,127005875298344),(108,1040432681274720431),(109,3579091739246523285552),(110,12617965620),(111,140204444418100),(112,113809252466820),(115,140204712845364),(116,8322211925),(117,15385147558008749203492),(118,38085074311363111413989420),(119,139104865665236),(120,1139548159443722414),(121,1107986675685048372),(123,1072164276793168497290850508841),(124,1148557008100360244),(127,860288695844323380),(128,125351037149237),(129,12819292332),(130,31133418946813200335077414),(131,1148557009710989532),(133,1032507282617142320124358205481),(134,17114456236),(135,7261414630130764430353781572075586),(136,1445725305884565583),(137,1026940576238051534),(138,122060220833975),(139,1878056576125411364),(140,136353871995006),(141,1148554259790749748),(147,32038895664264827462058000),(150,17114259508),(151,1531277205459083332),(152,262462330902642123870004674578),(153,101167016550452),(155,17114456127),(156,9408668240538688847912),(157,31133566489228495978668073),(158,3800421122591674408982),(159,140204712501300),(160,16711876791),(161,1148544363783618662),(162,125358553464885),(164,103366442500148),(166,74357424381469331945603206),(167,38388006936200202005422109),(172,30528956027997584833716241),(173,14227914836),(174,193520556818511),(176,63145470000283397004500115044417675293),(177,855785096552431766),(178,31133566489226846711226409),(179,1441221704109490231),(181,1589797059492626440),(183,136903694917684),(184,4611978786491718869030),(185,12416639016),(186,1876008),(188,12415565864),(189,15237474529526476628009),(191,193522435891277),(192,140202229817542),(193,38388006895683749955411997),(197,3579082717203525869585),(199,1148554259388358860),(200,4612122919273859915805),(206,1040450275608510599),(207,1022632168001088806074351689766),(208,140204712886445),(210,1477236209624916038),(217,1441221704109383721),(220,38085074315869460290191404),(221,119687567288493311217205314),(224,13208332683068834242601),(225,11806488200064608313361),(226,135802035404852),(227,136903694516276),(228,17114456239),(230,37783433323425292444385340),(232,138552828133500),(233,123624471543818438381576233),(235,193520556818449),(236,1139547059999383758),(237,139102919524565),(238,765084727010671615886188011561),(239,31133455732201210788618281),(240,125908511531141),(241,1603336999258103813),(243,107603732989098573951705156),(244,16711901399),(246,2039848),(247,4095636594410358423596),(248,37782510954696407897251876),(253,1724939137335443543),(256,31132791649410708484202504),(258,193520556761167),(262,38387195256953955764576297),(264,238057085739068),(265,4685968444013859799102),(266,120960574963798),(267,1139532216055480455),(269,122609976574048),(270,8523395679932775022742),(271,15053020595190753755202),(279,136903492370486),(281,16711868468),(284,3456759802611396243640586916833859183545827332),(288,122113314174702019078856733),(290,193520556679197),(311,100059652210741),(329,999917878962077846),(363,122408425186410819356295234),(387,16711852215),(391,72240364842119498454966313),(406,38387195238940657437827113),(415,1603350193599430733),(417,378322711543431174),(439,1878068121400131634),(441,14942159966419147702278),(452,243207025469734916),(454,1860078462237917271),(467,9335052421375286984858),(468,11363649245956488470569),(495,3481897),(500,1823994134176776196),(501,3318039),(503,15385071001765033975876),(504,15385147558010427047996),(507,3547445),(511,3186967),(514,262470492037476332793191841836),(516,14564368470),(517,51177306242105847302383458256748167174),(521,3547433),(522,628911624920775236546443517993),(524,3547447),(531,14942340130748496445506),(533,3416373),(536,14905446628855839596585),(540,14430150852),(547,3547457),(554,3481929),(555,3514697),(564,15237474527328594223145),(580,3514721),(593,3481959),(596,136903760986196),(598,3800484194429753286741),(600,1491011),(602,1148557009912447198),(608,136354073264332),(609,136351724003460),(650,262470492037476332790507159556),(652,193520556802065),(653,2398346974700297912356),(662,140204713124047),(664,11437445230550093045801),(666,2150158273491163044391432973639684),(681,1148557009710989502),(702,140202632216759),(715,14905446628856175190060),(719,136354878750761),(732,4686035998008270356542),(733,1441220604597878837),(738,1585336894333083677),(745,4686036004055785652309),(758,17114579119),(788,1540287703718486098),(794,3416421),(795,3383639),(797,3383607),(798,3416445),(799,3579091739247999860758),(800,4686036005155297280085),(801,3800484193329906098217),(806,9408839395470833500310),(810,140204712886460),(811,140204444147890),(815,38387195256937462955900969),(818,1148519072331514006),(821,3416405),(822,140204377366732),(823,2892097),(824,176478126587984),(827,14093884496543291547703),(833,14765711573),(836,136354408882380),(840,3383655),(847,136901613240372),(849,4685765761687045423142),(850,4686022485558174400572),(852,3800466180030908203016),(859,4612235510914550038588),(860,4612235510914415722556),(861,1387141674270367780),(864,12618144956902162448454),(867,3514711),(871,3579091739247999860806),(876,3579091739246523301948),(878,3984960646211910934569),(883,1108005919353659542),(884,1531279404817883218),(890,118761551708253),(891,4686035995257544867895),(896,1035945576267300947),(897,1477234008655208465),(900,1441187618913329169),(905,1585447395251576900),(906,31133455808773400576704534),(909,1860043277261791270),(917,15237582618667923464254),(921,210015244607582),(927,11843381709105365966910),(933,9150557956290641444996),(935,16711868599),(936,1026939476592181380),(941,16710942784),(945,122609976574016),(947,1585335794821480477),(948,2398355985748178911254),(950,140204712829133),(953,4612235510914549817373),(962,37782510954696409709248534),(966,9076770979996407218326),(969,226504764604424),(973,16710942820),(974,17114521813),(977,17114456254),(980,9076770979996205965462),(983,118761551708365),(984,16710926400),(987,139654687866980),(988,16644874342),(992,2695489),(994,140204712960188),(995,140204712960220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752404,get4 s2752404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14630c814f0231 0x142c02880030c49 0x184c28585b10056 0x9b410b82148007) (w 0x97c2754051850a 0x1894169850b0306 0xa1420487a900a2 0x4541c9807d04da)) (q (w 0x4640018599001a 0xe285802b0bfa 0x16c065400d8016 0x10ac22081670c4e) (w 0x64c18f86090752 0x16c400680030a16 0x1b9c1288112801b 0xa7408a831f0f1a))) (q (q (w 0xe3c285805b0bc2 0x342cc807d0006 0x3621980148007 0x1ea200ac0870b15) (w 0x59a015c0e100f6 0x1ebc3b140518326 0x1dc14f826d0126 0x16a40ac84e080f3)) (q (w 0x7b403c85a3064a 0x1ea43d7800e80f3 0xe14190826d029a 0x3e0f48077053e) (w 0x176c05381170019 0x33c0a2400d8c06 0x14c421b83df0946 0x3614281b1001a)))) (q (q (q (w 0xc84006808f0b15 0x126c24f80f6801b 0x1674306806100de 0x3430b86210bca) (w 0x7b403c8321064a 0xa7c1c28091001e 0x24c3d7821a801b 0x3403b829f04da)) (q (w 0x163c10685f4801f 0x17dc14f8141064a 0x7b400785d70642 0x1e74006c00d0c02) (w 0x180c0ac84e8801f 0xc9400783210bb6 0x6a40ef406183da 0xbb40c0803903fa))) (q (q (w 0x3c190814505fa 0xa7c00681ed064a 0x23c00a403980c2 0x175a007c00f0072) (w 0x1d3c007879d012a 0xe02f8003001a 0x10c10184690f25 0x19c4028400d84be)) (q (w 0x15c1d08514801f 0x3c352811104b6 0x6c416d819300a2 0x3e050806700ca) (w 0x17bc30c85cb0a16 0xe600186270b62 0x14616d873f039d 0x17e24181d709d5))))) (q (q (q (q (w 0x189c16d80618e56 0x5cc1c6816280df 0x1bc0d4805f00ea 0x189c16d800b0c26) (w 0xe42cc80030bde 0x10c12f86a88017 0x294218851a8073 0x9ac034838907d6)) (q (w 0x87a02fc0c906da 0x74c12285c5040a 0x1c22034c43f0906 0x64c27581d70cde) (w 0xc2f7862705b6 0x2e28585b10016 0x2642608187074d 0x3c40d083750f46))) (q (q (w 0x1db41d28655020e 0x844246406f8bda 0xaac0ec85190f46 0x64c005807980de) (w 0x2c203dc2d30b62 0x3ac02385bb00ae 0x12141cf8405088e 0x1ae4091811f091a)) (q (w 0x189416180730a32 0x64c30c85cb00f6 0xb6416a85b10b32 0x13ac12f80030bde) (w 0x1b62023c05b0bc2 0x1bc15581d9026e 0x102a02bc76d0cda 0x55407a83f7003a)))) (q (q (q (w 0x7c4246806500ce 0x1d9c3c286d901b6 0x11c02b86250586 0x64c00586190b96) (w 0x166402d85e10256 0x7600185ef0b62 0x11e2f0807909d5 0xb0c037c18b09d5)) (q (w 0xb4c023c0470c4a 0x7402d81930016 0x29404540738b62 0xe7c2468065035e) (w 0x1d9c3c286d903e2 0x15c31282c30ee6 0x16c2f0801d00e6 0x17bc00586190b32))) (q (q (w 0x762d881930006 0xa2039c1730af9 0x41402485e103ee 0x184c03982d30cda) (w 0x30406b8045016a 0x5cc33281390152 0x16c023402980ea 0x2c0c9801d0052)) (q (w 0x11600185ef0b62 0xe7c084812101d9 0xb0c3b986d901b6 0x11416980570c4a) (w 0x544014805b0bc2 0x2c1e28619003a 0x16c40c980030bde 0xb0c0c886ce8017)))))) (q (q (q (q (q (w 0x1ba4053803c803b 0x2e005850a8053 0x17f201ec2030401 0xc1c043400b8016) (w 0x11e0f6800a808b 0x12d4083835900a9 0x1db40a1876d0702 0x15e192800a8093)) (q (w 0xcbc19881fb0e65 0x1ce1a186ba80b7 0x3f40da81b7024d 0x3436e81650cbe) (w 0x2c3ad85ad012e 0x8bc001803305b6 0x2c2da87b10016 0x141a006c0470b46))) (q (q (w 0x2040228593001e 0x183c0018033001a 0x1b02007c00b0642 0x18dc38d801300be) (w 0x9bc0288069035a 0x204005832109f2 0xb6c02d832d0406 0x2c18380030066)) (q (w 0x3e0068047001e 0xc842ed832d0029 0x11c005800f0027 0x3e0018033001a) (w 0x1142ce813b0f6d 0xc8430b80030066 0xdcc2cb40518016 0xb0c0b881dd0076)))) (q (q (q (w 0x6a01dc0c7032a 0xafc234801b85e2 0x10a421681dd08aa 0x14202dc03b00e6) (w 0x360068047001e 0x3f425380c30371 0x25c36e81c102ca 0x16142d4812b014e)) (q (w 0x16b43ad8045064a 0x341e280030066 0x1852007c0470016 0x3419085db0092) (w 0x1c2427440498016 0x1240ca810b0882 0xc842ed82a10f36 0x126023800f0016))) (q (q (w 0x1db40ed852d0011 0x115415f801a80a3 0x182c0ca805a8037 0x4f4032806700a2) (w 0x2042c886050256 0x11400180330406 0x3c02482a1064a 0x16e006800b008e)) (q (w 0x42c220870909bd 0x4ec00582a1032a 0x166a02fc0030066 0x16c09d805f00a2) (w 0xc01982a1008a 0x11c007800b001a 0xc3c2a940458092 0x1460058381096a))))) (q (q (q (q (w 0x1cc216801b03b9 0x1440e881950076 0x80c006808105a6 0x19c032813b0bba) (w 0x4ac023800f027a 0x2c02280150092 0xbd200dc0030066 0x1ca028c7c70556)) (q (w 0x1440e881950076 0x6c23484290906 0x4f42ec806500ce 0x177400a812b0276) (w 0x3c0248203008a 0x204005800d008e 0xc01a80030066 0x1a4422a802e801b))) (q (q (w 0x119423582d505b2 0x16a410186e9095a 0xaec13180810eb6 0x1ec4005400f81d2) (w 0x12b416d800e8037 0x2c3ad801b0606 0xc01980e90576 0x15c080400b801a)) (q (w 0x11c00581950052 0x3413180e90576 0xc01a80030066 0xb5c0ae84268007) (w 0x152005c2450b8a 0x9b410e400d859e 0xa1c0d2400f853a 0x714015401b8376)))) (q (q (q (w 0xa7405c8179000a 0x1600181e104da 0x6741058071007d 0x1f40624029871e) (w 0xbe00182328057 0xc0c4809b0165 0xdac0bd843e8077 0x7f401d86a302ce)) (q (w 0x184c063826d0e96 0x16643d483770b62 0x1c017862700fe 0x34014800500ba) (w 0xa7413681e10d06 0x1fc3d483930006 0x1a0c0f0800d005e 0xc011829d04da))) (q (q (w 0x7bc22381b2800b 0x90c0cb818d091a 0x3436c821305ea 0xa840b740078556) (w 0xe427540298006 0xe616d831f0c26 0x3201dc1750052 0x1f143e380d10392)) (q (w 0xc01d80290c4e 0x8c00280350066 0x66c37b40058006 0x9b414e86f50a16) (w 0x162d88033000a 0x1400880590b61 0x1fc326400582ea 0x9b402e81e1031e))))))) (q (q (q (q (q (q (w 0xf201dc0330812 0xf612f8043024a 0x13aa01fc63b033d 0xd43dc85b1007a) (w 0x5d4313803b050a 0xe4c0154005800a 0xe400b402b8006 0xac2f78627017a)) (q (w 0xc00285990236 0x142cc802b006a 0xdb438a4005864a 0x80c063813d06d6) (w 0x3940108218802f 0x86227840f0082 0x90201cc00302f1 0x111c244800b8016))) (q (q (w 0x4940b585188077 0xaf406384eb0086 0x1ee428580050bc2 0xc942d881750b32) (w 0x10e07480328083 0x1600283250bc1 0x2ca022c0030291 0xc05f40478006)) (q (w 0x14600180f28093 0x4b202ac0030d3d 0xc09940578006 0x16e00180d080b3) (w 0x39a02fc003027d 0xc09840698006 0x13e001804e80e3 0x2ea039c0030111)))) (q (q (q (w 0xc07c40758006 0x1ee00180fe80f3 0x14a011c0030045 0xc05e40538006) (w 0x1fe00181c680fb 0x372043c00301bd 0xc01640898006 0x22e00180ae805b)) (q (w 0x17f2001c003016d 0xfa020c041064a 0x27c023403f818e 0x1f42618050808f) (w 0xc94020839300ea 0x23e0c4804480eb 0x24619280750bdd 0xb6c15d808f0d6d))) (q (q (w 0x3a41cd80410092 0x10403e8075006a 0x23e02b862680eb 0x244020800500ea) (w 0x943a84005864a 0x9b421c829d00ee 0x70c2754025800a 0x184c0fe803f087e)) (q (w 0x1a2401c800f0526 0x102402e8077004a 0xcc2cc85e10362 0x112007c02b0b62) (w 0x40c0b180d300b6 0x960b98049005a 0x101a007c00f0bdd 0x3ec045806b07fe))))) (q (q (q (q (w 0xfbc08b836d04ce 0x10640f5866b04f6 0x13aa016c48d090a 0xaf4016803f8a32) (w 0x6c400286090a16 0x1f04381402d8b32 0x121400540418386 0x104275400b8882)) (q (w 0x18240f58599005a 0x16c42fe800f000a 0x142007c5ef0056 0x2b40bf402b80c6) (w 0xbc007402d867e 0x14304400f8066 0x16c40d880608083 0x116036800f05b6))) (q (q (w 0x166400180310049 0x62012c0450046 0xb6c06981630352 0x13c00040198072) (w 0x26403d818702c6 0x22402c80310032 0x602480390006 0xd441a0807106dd)) (q (w 0x16e431f804b090a 0xaec04686410ba6 0xbf400085e104c6 0x182430c839b05b6) (w 0x9403680050b32 0x60f68045001e 0xe1c04e84ad0b21 0x12b42c94003800a)))) (q (q (q (w 0x18fa00cc0050b22 0xb6c13182bb0056 0xc241be8046804b 0xf040f2833d0502) (w 0xae1cc836303ce 0x1da416081110a69 0x78c0c486d9039e 0xd9c1b183a10056)) (q (w 0x2c31a81b105b6 0x136c01d84d88017 0x142c003800b0cee 0x186416d81b1065a) (w 0x1e002800f0c12 0x2e00283130b3d 0x16c00580d90c25 0x1664024807d0112))) (q (q (w 0x20401185b1000e 0x3c07485e10002 0xb6c3b9850a800f 0x1c2d8800f0736) (w 0x4a005c029000f 0x92014c2850086 0x134001801900aa 0xb6c01480130576)) (q (w 0x1c1908001001e 0x600380730016 0x60008011001d 0x1e2001c0690c4d) (w 0x434006800905ce 0x1892003c76d00be 0xe00085ef0006 0xa1407780070c4d)))))) (q (q (q (q (q (w 0xe31280030002 0x174341803705a1 0x121401f40098812 0x178415d81eb00a6) (w 0xc1d783130012 0x17bc31380390082 0x72004c5fd0002 0x582005c2d9040e)) (q (w 0x1294223863d0912 0xb408784a7093e 0xbf400e800b05aa 0x142c2fe80010406) (w 0x12c402080030012 0x7b40368001011e 0x2600086268007 0xe0f680030b61))) (q (q (w 0x9c31382a100fd 0xa84043400b8002 0xb0c0cd806e801b 0x8c00685fd0a16) (w 0x1e0058003000e 0x1c005800d0b61 0x28c11c8156800f 0x7c31480e306da)) (q (w 0x8405583e90036 0x106420984570d8e 0x19c25384a50d22 0x5c0e0820300ca) (w 0x17942f080870952 0x31c2ec85b70bba 0x14000800302b6 0x17842eb80150b46)))) (q (q (q (w 0x2e13c8007800e 0x109c1ce82650399 0x114424282410e26 0x66c04183f10882) (w 0x142c15e80690c4a 0x16642e586190b62 0x1c004860903d6 0x17f42f780050006)) (q (w 0x115438184ea801b 0x7ac006812f08d6 0x1c00185fd0c12 0x260048057000a) (w 0x1054300400d805e 0xc8430686170be6 0xc0038009001a 0x139a000c0050002))) (q (q (w 0xc0068033007a 0xd415d8643000a 0x1c00680430066 0x1c0c274400f8006) (w 0x7ac374846b08aa 0x17dc301870101aa 0x10c1d78321001e 0x1c0018009001a)) (q (w 0x195a005c0050016 0x142c8800f8092 0xcc01a82bb0c86 0x24000800d0086) (w 0x4600180070016 0x2c008800f0b25 0x600483210002 0x10c1d780850c85))))) (q (w 0x2419085ab0b52 0x1c000800d0b4a 0x50006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h10 h15 h28 h36 h44 h58 h59 h64 h76 h79 h80 h116 h120 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752404 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u36 Z1771 36),Z3424,(R Z4140 u112 112)⟩,⟨(R u79 Z556 79),(R (R Z2168 u74 74) u122 122),Z3756,(R u79 Z556 79)⟩,⟨(R u85 Z1109 85),Z2537,(R Z3951 u78 78),(R u85 Z1109 85)⟩,⟨(R u21 Z1458 21),(R u121 Z3026 121),Z4048,(R u21 Z1458 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 Z1889 101),Z3524,Z4160⟩,⟨Z894,(R u76 Z2265 76),Z3787,Z894⟩,⟨Z1193,(R u120 (R u116 Z2678 116) 120),Z3991,Z1193⟩,⟨Z1533,(R u57 Z3117 57),(R Z4066 u96 96),Z1533⟩⟩,⟨⟨(R u36 Z157 36),(R u101 Z1936 101),Z3615,(R u36 Z157 36)⟩,⟨Z936,Z2344,Z3866,Z936⟩,⟨(R u10 Z1294 10),Z2771,(R Z4012 u60 60),(R u10 Z1294 10)⟩,⟨(R u79 Z1595 79),(R Z3209 u122 122),(R Z4086 u112 112),(R u79 Z1595 79)⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z2064,Z3670,(R (R u10 Z481 10) u12 12)⟩,⟨Z992,Z2399,(R (R Z3903 u72 72) u96 96),Z992⟩,⟨Z1378,(R (R u120 Z2909 120) u128 128),Z4029,Z1378⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3319,(R Z4121 u60 60),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1785,Z3491,(R Z4145 u60 60)⟩,⟨(R u10 Z677 10),(R (R Z2191 u44 44) u59 59),Z3762,(R u10 Z677 10)⟩,⟨(R u21 Z1131 21),(R (R Z2563 u52 52) u58 58),(R Z3956 u78 78),(R u21 Z1131 21)⟩,⟨Z1500,(R u121 Z3036 121),Z4052,Z1500⟩⟩,⟨⟨(R Z87 u74 74),(R u101 Z1895 101),Z3563,(R Z87 u74 74)⟩,⟨Z899,Z2325,Z3810,Z899⟩,⟨Z1235,(R u120 (R u116 Z2691 116) 120),Z3997,Z1235⟩,⟨Z1553,(R u121 Z3138 121),(R Z4071 u96 96),Z1553⟩⟩,⟨⟨Z292,(R u37 Z1961 37),Z3620,Z292⟩,⟨Z946,Z2348,Z3875,Z946⟩,⟨(R (R Z1337 u74 74) u122 122),(R u120 Z2793 120),Z4016,(R (R Z1337 u74 74) u122 122)⟩,⟨(R u79 Z1599 79),(R (R Z3233 u59 59) u64 64),Z4090,(R u79 Z1599 79)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u57 Z2076 57),Z3710,(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2425,(R Z3911 u72 72),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1391,(R u57 Z2926 57),Z4034,Z1391⟩,⟨(R u36 Z1724 36),Z3325,Z4125,(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u36 Z1819 36),Z3509,Z4149⟩,⟨(R u21 (R u1 Z842 1) 21),Z2217,Z3774,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),(R Z2592 u122 122),Z3981,(R u21 Z1144 21)⟩,⟨Z1511,(R u121 Z3040 121),Z4057,Z1511⟩⟩,⟨⟨(R u1 Z104 1),Z1905,Z3572,(R u1 Z104 1)⟩,⟨Z906,Z2333,Z3820,Z906⟩,⟨Z1256,(R u37 (R u21 Z2719 21) 37),Z4001,Z1256⟩,⟨Z1560,(R (R Z3179 u58 58) u64 64),(R (R Z4076 u60 60) u96 96),Z1560⟩⟩,⟨⟨(R u10 Z465 10),(R u101 Z1995 101),Z3653,(R u10 Z465 10)⟩,⟨Z962,(R (R Z2379 u78 78) u112 112),Z3880,Z962⟩,⟨Z1341,Z2824,Z4020,Z1341⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3257,Z4100,(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R u121 Z2100 121),Z3716,(R u76 Z542 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2437,(R Z3941 u78 78),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1424,(R u121 Z2935 121),Z4039,Z1424⟩,⟨Z1729,Z3331,Z4131,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3515,(R Z4156 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2221,Z3782,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),(R (R Z2618 u52 52) u59 59),Z3985,(R u85 Z1170 85)⟩,⟨Z1515,Z3105,(R Z4062 u60 60),Z1515⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1911 37),Z3578,(R u65 Z130 65)⟩,⟨Z924,Z2340,Z3833,Z924⟩,⟨(R u121 Z1274 121),(R u101 (R u85 Z2745 85) 101),Z4006,(R u121 Z1274 121)⟩,⟨(R Z1577 u15 15),Z3204,Z4082,(R Z1577 u15 15)⟩⟩,⟨⟨(R u10 Z477 10),(R u36 Z2016 36),Z3661,(R u10 Z477 10)⟩,⟨Z980,Z2387,Z3885,Z980⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z2840 120),(R Z4025 u112 112),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3261 u128 128),Z4116,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u76 Z546 76),Z2117,Z3722,(R u76 Z546 76)⟩,⟨(R u21 Z1080 21),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3945 u78 78),(R u21 Z1080 21)⟩,⟨(R u76 Z1434 76),(R u121 Z2940 121),Z4043,(R u76 Z1434 76)⟩,⟨Z1758,Z3341,(R Z4135 u112 112),Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u36 Z1773 36),Z3427,Z4141⟩,⟨(R u80 (R u76 Z596 76) 80),(R (R Z2169 u74 74) u122 122),Z3758,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u85 Z1111 85),Z2541,(R (R Z3952 u78 78) u112 112),(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R u121 Z3027 121),Z4049,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u101 Z1890 101),Z3525,Z4161⟩,⟨Z896,Z2299,Z3789,Z896⟩,⟨Z1196,(R u120 (R u116 Z2680 116) 120),Z3992,Z1196⟩,⟨Z1544,(R u57 Z3118 57),(R Z4068 u96 96),Z1544⟩⟩,⟨⟨(R u36 Z160 36),Z1958,Z3616,(R u36 Z160 36)⟩,⟨Z941,Z2345,Z3868,Z941⟩,⟨(R u10 Z1296 10),(R Z2776 u56 56),Z4013,(R u10 Z1296 10)⟩,⟨(R u79 Z1596 79),(R (R Z3210 u122 122) u128 128),Z4087,(R u79 Z1596 79)⟩⟩,⟨⟨Z512,(R u57 Z2067 57),Z3672,Z512⟩,⟨(R (R Z1011 u28 28) u52 52),Z2420,(R Z3908 u72 72),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1388,(R u57 Z2923 57),(R Z4031 u60 60),Z1388⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3321,Z4122,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1808,Z3495,Z4146⟩,⟨(R u80 (R u79 Z760 79) 80),(R (R Z2193 u44 44) u59 59),Z3763,(R u80 (R u79 Z760 79) 80)⟩,⟨(R u21 Z1133 21),(R (R Z2565 u52 52) u58 58),(R (R Z3958 u60 60) u78 78),(R u21 Z1133 21)⟩,⟨Z1501,(R u121 Z3037 121),Z4054,Z1501⟩⟩,⟨⟨Z88,(R u101 Z1898 101),Z3564,Z88⟩,⟨Z901,Z2329,Z3813,Z901⟩,⟨(R u57 Z1239 57),(R u116 (R Z2697 u100 100) 116),Z3998,(R u57 Z1239 57)⟩,⟨Z1554,(R u121 Z3143 121),(R Z4072 u96 96),Z1554⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u37 Z1969 37),Z3635,(R u10 (R u1 Z408 1) 10)⟩,⟨Z954,Z2349,Z3876,Z954⟩,⟨(R (R Z1338 u74 74) u122 122),(R u120 Z2794 120),Z4017,(R (R Z1338 u74 74) u122 122)⟩,⟨Z1608,(R (R Z3234 u59 59) u64 64),(R Z4097 u60 60),Z1608⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u57 Z2080 57),Z3712,(R (R Z534 u12 12) u15 15)⟩,⟨(R u116 Z1022 116),(R u79 Z2426 79),(R (R Z3915 u60 60) u72 72),(R u116 Z1022 116)⟩,⟨Z1392,(R u57 Z2927 57),(R Z4035 u96 96),Z1392⟩,⟨(R u36 Z1726 36),Z3326,Z4126,(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u36 Z1822 36),Z3510,(R Z4151 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2218,Z3775,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1157 85),Z2594,Z3982,(R u85 Z1157 85)⟩,⟨Z1512,(R u121 Z3041 121),Z4058,Z1512⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1906 37),Z3574,(R u65 Z116 65)⟩,⟨Z920,Z2335,Z3823,Z920⟩,⟨(R u121 Z1265 121),(R u37 (R u21 Z2720 21) 37),Z4002,(R u121 Z1265 121)⟩,⟨Z1562,(R (R Z3180 u58 58) u64 64),(R Z4077 u96 96),Z1562⟩⟩,⟨⟨(R u10 Z466 10),(R u101 Z1996 101),Z3654,(R u10 Z466 10)⟩,⟨Z967,Z2382,Z3881,Z967⟩,⟨Z1353,(R Z2829 u56 56),Z4021,Z1353⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z3258 u128 128),Z4101,(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u121 Z2102 121),Z3718,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1076,(R (R Z2456 u44 44) u64 64),(R Z3942 u78 78),Z1076⟩,⟨(R u76 Z1428 76),(R u121 Z2936 121),Z4040,(R u76 Z1428 76)⟩,⟨Z1732,Z3333,Z4132,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3517,(R Z4157 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2252,Z3783,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1182,(R (R Z2619 u52 52) u59 59),Z3986,Z1182⟩,⟨Z1516,(R u57 Z3106 57),Z4063,Z1516⟩⟩,⟨⟨Z141,(R u37 Z1913 37),Z3579,Z141⟩,⟨Z929,Z2341,Z3835,Z929⟩,⟨(R u121 Z1277 121),(R u101 (R u85 Z2746 85) 101),Z4007,(R u121 Z1277 121)⟩,⟨(R Z1579 u15 15),(R (R Z3205 u122 122) u128 128),Z4083,(R Z1579 u15 15)⟩⟩,⟨⟨(R u10 Z478 10),(R u36 Z2022 36),Z3663,(R u10 Z478 10)⟩,⟨Z984,Z2388,Z3886,Z984⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 Z2841 120),Z4026,(R (R Z1365 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z3262 u128 128),Z4117,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z2138 u44 44) u58 58),Z3724,(R u76 Z547 76)⟩,⟨(R u21 Z1083 21),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z3946 u78 78) u96 96),(R u21 Z1083 21)⟩,⟨(R u76 Z1436 76),(R u121 Z2941 121),Z4044,(R u76 Z1436 76)⟩,⟨(R Z1761 u100 100),Z3412,(R Z4136 u112 112),(R Z1761 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1774 36),Z3428,Z4142⟩,⟨(R u76 (R Z615 u74 74) 76),Z2170,Z3759,(R u76 (R Z615 u74 74) 76)⟩,⟨Z1129,Z2560,(R Z3953 u78 78),Z1129⟩,⟨(R u85 Z1478 85),(R u121 Z3028 121),(R Z4050 u96 96),(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 Z1891 101),Z3545,(R Z4165 u60 60)⟩,⟨Z897,(R u101 Z2304 101),Z3791,Z897⟩,⟨Z1199,(R u120 (R u116 Z2684 116) 120),Z3995,Z1199⟩,⟨(R (R Z1547 u78 78) u96 96),(R u121 Z3132 121),(R Z4069 u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u76 Z181 76),(R u37 Z1959 37),Z3618,(R u76 Z181 76)⟩,⟨Z944,Z2346,Z3873,Z944⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2777 u56 56),Z4014,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1597,Z3211,Z4088,Z1597⟩⟩,⟨⟨Z528,(R u57 Z2070 57),Z3707,Z528⟩,⟨(R (R Z1013 u28 28) u52 52),(R u79 Z2421 79),(R (R Z3909 u72 72) u112 112),(R (R Z1013 u28 28) u52 52)⟩,⟨Z1389,(R u57 Z2924 57),Z4032,Z1389⟩,⟨Z1712,Z3322,Z4123,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1811,Z3501,Z4147⟩,⟨Z830,(R (R Z2194 u44 44) u59 59),Z3764,Z830⟩,⟨(R u21 Z1140 21),(R (R Z2567 u52 52) u58 58),(R Z3959 u78 78),(R u21 Z1140 21)⟩,⟨Z1503,(R u121 Z3038 121),Z4055,Z1503⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1901 101),Z3568,(R u1 Z102 1)⟩,⟨Z903,Z2330,Z3816,Z903⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2710 21) 37),(R Z3999 u112 112),(R u57 Z1248 57)⟩,⟨Z1557,(R u121 Z3144 121),(R Z4073 u96 96),Z1557⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R u37 Z1970 37),Z3639,(R u10 (R u1 Z411 1) 10)⟩,⟨Z956,Z2361,Z3878,Z956⟩,⟨(R (R Z1339 u74 74) u122 122),Z2806,Z4018,(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z3236 u59 59) u64 64),(R Z4098 u60 60),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R u121 Z2093 121),Z3713,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2427 79),(R Z3916 u72 72),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1422,(R u57 Z2928 57),Z4036,Z1422⟩,⟨(R u36 Z1727 36),Z3327,Z4128,(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u36 Z1825 36),Z3512,Z4152⟩,⟨(R u21 (R u1 Z849 1) 21),Z2219,Z3776,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1166 85),(R (R Z2615 u52 52) u59 59),Z3983,(R u85 Z1166 85)⟩,⟨Z1513,(R u116 Z3087 116),Z4059,Z1513⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1907 37),Z3575,(R u65 Z118 65)⟩,⟨Z921,Z2336,Z3825,Z921⟩,⟨(R u121 Z1268 121),(R u101 (R u85 Z2736 85) 101),Z4003,(R u121 Z1268 121)⟩,⟨Z1566,(R (R Z3181 u58 58) u64 64),(R Z4078 u96 96),Z1566⟩⟩,⟨⟨(R u10 Z469 10),(R u101 Z1998 101),Z3656,(R u10 Z469 10)⟩,⟨Z970,Z2383,Z3882,Z970⟩,⟨Z1358,(R Z2830 u56 56),Z4023,Z1358⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3259 u128 128),Z4114,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u121 Z2106 121),Z3719,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3943 u78 78),(R u21 Z1077 21)⟩,⟨Z1429,(R u121 Z2937 121),(R Z4041 u112 112),Z1429⟩,⟨Z1737,Z3337,(R Z4133 u112 112),Z1737⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3521,Z4158⟩,⟨(R u85 (R u65 Z875 65) 85),(R u76 Z2253 76),Z3784,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1187,(R u116 Z2626 116),(R Z3987 u96 96),Z1187⟩,⟨Z1518,(R u57 Z3111 57),Z4064,Z1518⟩⟩,⟨⟨(R u36 Z151 36),Z1931,Z3610,(R u36 Z151 36)⟩,⟨Z932,Z2342,Z3854,Z932⟩,⟨Z1282,Z2753,Z4008,Z1282⟩,⟨(R u79 Z1591 79),(R (R Z3206 u122 122) u128 128),Z4084,(R u79 Z1591 79)⟩⟩,⟨⟨(R u10 Z479 10),(R u36 Z2024 36),Z3665,(R u10 Z479 10)⟩,⟨Z985,Z2390,(R Z3900 u72 72),Z985⟩,⟨(R (R Z1366 u28 28) u59 59),Z2850,Z4027,(R (R Z1366 u28 28) u59 59)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3317,Z4118,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z2166 u74 74) u122 122),Z3735,(R u76 Z548 76)⟩,⟨(R u21 Z1085 21),(R u57 Z2490 57),(R Z3948 u78 78),(R u21 Z1085 21)⟩,⟨(R u76 Z1440 76),(R u121 Z2944 121),Z4045,(R u76 Z1440 76)⟩,⟨Z1765,Z3415,(R (R Z4138 u60 60) u112 112),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1782,Z3488,Z4143⟩,⟨(R u79 Z660 79),Z2188,Z3760,(R u79 Z660 79)⟩,⟨(R u21 Z1130 21),(R (R Z2562 u52 52) u58 58),(R Z3954 u78 78),(R u21 Z1130 21)⟩,⟨(R u85 Z1481 85),(R u121 Z3029 121),Z4051,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1894 101),Z3557,(R Z4166 u60 60)⟩,⟨Z898,(R u101 Z2313 101),Z3792,Z898⟩,⟨(R Z1206 u56 56),(R u120 (R u116 Z2686 116) 120),Z3996,(R Z1206 u56 56)⟩,⟨(R (R Z1550 u78 78) u96 96),(R u121 Z3137 121),(R (R Z4070 u96 96) u112 112),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨Z262,(R u37 Z1960 37),Z3619,Z262⟩,⟨Z945,Z2347,Z3874,Z945⟩,⟨(R Z1336 u122 122),(R u120 Z2790 120),Z4015,(R Z1336 u122 122)⟩,⟨(R u79 Z1598 79),(R (R Z3232 u59 59) u64 64),Z4089,(R u79 Z1598 79)⟩⟩,⟨⟨Z532,(R u57 Z2074 57),Z3708,Z532⟩,⟨(R (R Z1014 u28 28) u52 52),(R u79 Z2424 79),(R Z3910 u72 72),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1390,(R u57 Z2925 57),Z4033,Z1390⟩,⟨(R u36 Z1723 36),Z3323,(R Z4124 u112 112),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1814 u100 100),Z3508,Z4148⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2195 u44 44) u59 59),Z3769,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1142 21),(R u116 Z2583 116),(R Z3960 u78 78),(R u21 Z1142 21)⟩,⟨Z1504,(R u121 Z3039 121),(R Z4056 u112 112),Z1504⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R Z1904 u69 69) 101),Z3570,(R u1 Z103 1)⟩,⟨Z904,Z2332,Z3817,Z904⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2716 21) 37),(R Z4000 u112 112),(R u57 Z1251 57)⟩,⟨Z1558,Z3158,(R Z4074 u96 96),Z1558⟩⟩,⟨⟨(R Z455 u74 74),(R u37 Z1972 37),Z3652,(R Z455 u74 74)⟩,⟨Z959,Z2372,Z3879,Z959⟩,⟨(R (R Z1340 u74 74) u122 122),Z2823,(R Z4019 u96 96),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3237 u59 59),Z4099,(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R u121 Z2096 121),Z3715,(R u76 Z541 76)⟩,⟨(R u85 Z1068 85),(R u79 Z2428 79),(R Z3917 u72 72),(R u85 Z1068 85)⟩,⟨(R u76 Z1423 76),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4037,(R u76 Z1423 76)⟩,⟨(R u36 Z1728 36),Z3328,(R Z4130 u60 60),(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3514,Z4153⟩,⟨(R u85 (R u65 Z862 65) 85),Z2220,Z3780,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),(R (R Z2616 u52 52) u59 59),Z3984,(R u85 Z1168 85)⟩,⟨Z1514,(R (R Z3101 u122 122) u128 128),Z4060,Z1514⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1908 37),Z3577,(R u65 Z129 65)⟩,⟨Z923,Z2339,Z3830,Z923⟩,⟨(R u121 Z1271 121),(R u101 (R u85 Z2742 85) 101),Z4004,(R u121 Z1271 121)⟩,⟨Z1571,(R (R Z3184 u58 58) u64 64),Z4081,Z1571⟩⟩,⟨⟨(R u10 Z476 10),Z2011,Z3658,(R u10 Z476 10)⟩,⟨Z971,Z2385,Z3883,Z971⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2837 120),Z4024,(R (R Z1363 u28 28) u59 59)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3260 u128 128),(R Z4115 u112 112),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z2112,Z3721,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u21 Z1078 21),(R (R Z2459 u16 16) u64 64),(R Z3944 u78 78),(R u21 Z1078 21)⟩,⟨(R u76 Z1430 76),(R u121 Z2938 121),Z4042,(R u76 Z1430 76)⟩,⟨Z1756,Z3339,(R Z4134 u112 112),Z1756⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u37 (R Z1888 u5 5) 37),Z3522,Z4159⟩,⟨Z883,(R u76 Z2259 76),Z3786,Z883⟩,⟨Z1190,(R u120 (R u116 Z2674 116) 120),(R Z3988 u96 96),Z1190⟩,⟨Z1519,(R u57 Z3112 57),(R Z4065 u96 96),Z1519⟩⟩,⟨⟨Z153,(R u101 Z1933 101),Z3614,Z153⟩,⟨Z933,Z2343,Z3861,Z933⟩,⟨Z1288,Z2770,(R Z4011 u60 60),Z1288⟩,⟨Z1592,(R (R Z3207 u122 122) u128 128),(R Z4085 u112 112),Z1592⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R u36 Z2029 36),Z3668,(R (R u10 Z480 10) u12 12)⟩,⟨Z989,Z2394,(R Z3902 u72 72),Z989⟩,⟨(R Z1367 u59 59),(R u120 (R u116 Z2886 116) 120),Z4028,(R Z1367 u59 59)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3318,Z4119,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2167 u74 74) u122 122),Z3739,(R u79 Z551 79)⟩,⟨(R u85 Z1107 85),Z2511,(R Z3950 u78 78),(R u85 Z1107 85)⟩,⟨(R u21 Z1449 21),(R (R u121 Z2945 121) u122 122),(R Z4047 u60 60),(R u21 Z1449 21)⟩,⟨(R u36 Z1770 36),Z3422,(R Z4139 u112 112),(R u36 Z1770 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

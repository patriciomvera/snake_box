import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2752634 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243471) (lf 7315497029) (lf 69827243532351)) (node (lf 11745222791) (lf 34088551858198) (lf 52232641470535) (lf 3309867)) (node (lf 33537319477269) (lf 103915996946589) (lf 17114603743) (lf 3342703)) (node (lf 56628540153895) (lf 125907840344261) (lf 15906676941) (lf 123158187999296))) (node (node (lf 10000343173) (lf 35737416622097) (lf 6375989263) (lf 3318163)) (node (lf 5570207763) (lf 1116998273120780468) (lf 136903762026697) (lf 3309887)) (node (lf 999903581619568782) (lf 11732696719070832541742) (lf 6913040483) (lf 1638472)) (node (lf 1035927981531652230) (lf 47833655336967) (lf 17114718415) (lf 126458065109076))) (node (node (lf 11208302727) (lf 11879686289) (lf 12396644407632502292496) (lf 3326229)) (node (lf 10182981046450943836164) (lf 35738222026805) (lf 6107602973) (lf 3244363)) (node (lf 106113677893777) (lf 1581121) (lf 15369535652) (lf 125354795368476)) (node (lf 828759099802173576) (lf 1035941177416278150) (lf 67076786634802) (lf 136354877866086))) (node (node (lf 110512261111943) (lf 29140413874196) (lf 6107603027) (lf 3178789)) (node (lf 12282159251) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3162467)) (node (lf 99517413531813) (lf 869299194305118368) (lf 57731273498665) (lf 123157382692916)) (node (lf 7315234853) (lf 972888033719779464) (lf 8389615675) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 15906513101) (lf 69827176415294)) (node (lf 26940249612297) (lf 855785096552431766) (lf 51682885648454) (lf 3326257)) (node (lf 2213753419977885646860) (lf 7084401006900703232156) (lf 17114587343) (lf 3277179)) (node (lf 10846928735012546469894) (lf 125908377247941) (lf 139104127590605) (lf 138551351017536))) (node (node (lf 13221601413) (lf 35737416572945) (lf 14966989007) (lf 3211529)) (node (lf 10134659219) (lf 4228358203) (lf 1117015867454570696) (lf 3195205)) (node (lf 53328528777233) (lf 106115691372719) (lf 59930162520101) (lf 1867876)) (node (lf 26940786663433) (lf 12027664488512367419398) (lf 15906513073) (lf 123159664394326))) (node (node (lf 13356032135) (lf 3691421747) (lf 15101206735) (lf 3293463)) (node (lf 99516339626117) (lf 68723570860085) (lf 6510256157) (lf 3178833)) (node (lf 1351717) (lf 35738221944865) (lf 61029808365639) (lf 98967321215016)) (node (lf 483375) (lf 57729259987013) (lf 2039991) (lf 483375))) (node (node (lf 110512261177481) (lf 101716973625493) (lf 6107586579) (lf 3309861)) (node (lf 14429905047) (lf 106115557187765) (lf 69825498701903) (lf 3342691)) (node (lf 125905424130181) (lf 1613893) (lf 66527500738633) (lf 105565330604086)) (node (lf 15906250925) (lf 745549) (lf 2072701) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 1695823) (lf 3162371)) (node (lf 6493974569610265067656) (lf 106115288719529) (lf 14564384919) (lf 3326259)) (node (lf 846764701413228684) (lf 35738356211759) (lf 6510223393) (lf 125353990062096)) (node (lf 96218610196615) (lf 1026932878649892996) (lf 69826438291535) (lf 125357748158536))) (node (node (lf 1105927) (lf 97318524493969) (lf 8781650092566125265038) (lf 3244301)) (node (lf 29139004465171) (lf 4228341787) (lf 745499) (lf 3342661)) (node (lf 1297089471455658000) (lf 17114341567) (lf 59930162274341) (lf 2080894)) (node (lf 468400752277372936) (lf 127007486189767) (lf 15973613744) (lf 138552827412566))) (node (node (lf 40134925950983) (lf 3691405331) (lf 114912724066449) (lf 3277083)) (node (lf 810733704834072708) (lf 68723839311925) (lf 8389304397) (lf 3342673)) (node (lf 55528894308389) (lf 292768064666468384) (lf 495453140528414790) (lf 117659019165736)) (node (lf 1532079) (lf 360328107062231048) (lf 1892567) (lf 1532079))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 46734747664404) (lf 3227943)) (node (lf 10537361555) (lf 139100906021045) (lf 12913288357932669026382) (lf 3195245)) (node (lf 810742502202318980) (lf 46734143692805) (lf 13282128667113555558440) (lf 123157516910646)) (node (lf 15906349229) (lf 1794253) (lf 68727664902204) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 6375989319) (lf 3227907)) (node (lf 7674638256168252833928) (lf 136902151184565) (lf 123709622509769) (lf 3309885)) (node (lf 10805797007) (lf 69823216672815) (lf 123709958062240) (lf 1376296)) (node (lf 127004935774343) (lf 47834058006599) (lf 1648386740299874350) (lf 139651399532616))) (node (node (lf 2617434119) (lf 106114751766697) (lf 53331750395977) (lf 3178773)) (node (lf 46731190509573) (lf 12685107355) (lf 6510305365) (lf 3293511)) (node (lf 15100813469) (lf 12819292335) (lf 486444291670442020) (lf 109961632350236)) (node (lf 101716705222793) (lf 127007083520135) (lf 1007667) (lf 138553498501216))) (node (node (lf 9740205138888510980100) (lf 33538661834789) (lf 123709085524113) (lf 3211553)) (node (lf 47832446984199) (lf 33538661785629) (lf 12839366270349736509468) (lf 3342685)) (node (lf 55528894275589) (lf 106115691389105) (lf 495452590436827174) (lf 139649252048936)) (node (lf 4094042157) (lf 114912455614601) (lf 2039929) (lf 4094042157))) (node (node (lf 1216014783430647814) (lf 34638307680279) (lf 118761551593620) (lf 3162411)) (node (lf 1286173) (lf 139101174472885) (lf 123710025162959) (lf 3211631)) (node (lf 30239724216359) (lf 11953868503918762827780) (lf 68726792429613) (lf 139650191573046)) (node (lf 7449485359) (lf 5436448837) (lf 16980476092) (lf 7449485359))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 893005) (lf 69826438225983)) (node (lf 13892706439) (lf 30239925518358) (lf 52232641470487) (lf 3326251)) (node (lf 2214830101) (lf 139100905971885) (lf 14967070935) (lf 3252619)) (node (lf 56627600613383) (lf 125908377215173) (lf 15906676909) (lf 125357211287616))) (node (node (lf 11074084997) (lf 35737416605737) (lf 7449731087) (lf 3326211)) (node (lf 1812127763) (lf 1116994424628740264) (lf 136904298930377) (lf 3326271)) (node (lf 999903581619536014) (lf 106115691405495) (lf 194620404039779) (lf 1736788)) (node (lf 1384489) (lf 56629748359175) (lf 17114718383) (lf 136353669906516))) (node (node (lf 13355786375) (lf 12953460905) (lf 123709085573321) (lf 3211543)) (node (lf 99516339626131) (lf 35738222026781) (lf 8389353501) (lf 3260747)) (node (lf 123705863938193) (lf 35738356260913) (lf 129757741613220) (lf 126454307012636)) (node (lf 828759099802157192) (lf 1035945575865442438) (lf 2089209) (lf 138553901154406))) (node (node (lf 92918464454789) (lf 32988905898004) (lf 5704933395) (lf 3195173)) (node (lf 14429642899) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3195235)) (node (lf 125905692598437) (lf 869299194305052832) (lf 66527500755017) (lf 125356405981236)) (node (lf 4094009357) (lf 972891882211819656) (lf 8523833435) (lf 4094009357)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 15906480325) (lf 69826371108926)) (node (lf 2951623176328392572936) (lf 106115288719541) (lf 51682885648406) (lf 3227955)) (node (lf 6936696433977169445004) (lf 1564735) (lf 1843297) (lf 3309947)) (node (lf 10847144907794660253702) (lf 117111747289221) (lf 139104127590573) (lf 139650862661696))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 14027448463) (lf 3227913)) (node (lf 10403094675) (lf 4094124083) (lf 1794139) (lf 3227973)) (node (lf 53330676293661) (lf 12953575607) (lf 55531981545509) (lf 1884262)) (node (lf 26940786647049) (lf 12027736546106405347334) (lf 15973843152) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14027448465) (lf 3326231)) (node (lf 117108525670533) (lf 68723570860061) (lf 8389402701) (lf 3211601)) (node (lf 29140078370853) (lf 292768064666468384) (lf 61029808365607) (lf 100066832859176)) (node (lf 163831125229612) (lf 40136939708425) (lf 2089191) (lf 163831125229612))) (node (node (lf 900799099506311300) (lf 103366442524836) (lf 1744981) (lf 3326245)) (node (lf 1270064574820999186) (lf 106115557187741) (lf 69825364451415) (lf 3211625)) (node (lf 99517413499013) (lf 46734412161093) (lf 66527500738601) (lf 109963377180726)) (node (lf 12684992677) (lf 745551) (lf 8389615725) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 12819226767) (lf 5436465223) (lf 3187075)) (node (lf 7674566190327676371080) (lf 136902151184567) (lf 999917878962077846) (lf 3178813)) (node (lf 846763051944411276) (lf 69823350956087) (lf 53332622835744) (lf 126453501706256)) (node (lf 127005338443943) (lf 1026937276696404100) (lf 69826438291503) (lf 126457259802696))) (node (node (lf 1543577607) (lf 11879702697) (lf 1712209) (lf 3326221)) (node (lf 46731190509587) (lf 8254906427) (lf 8255168603) (lf 3162439)) (node (lf 1297089473536073756) (lf 12819325111) (lf 486445941139456068) (lf 92369446043676)) (node (lf 468400752277356552) (lf 113812943986823) (lf 15839396016) (lf 125359358771296))) (node (node (lf 40134925950981) (lf 3959840787) (lf 15101206733) (lf 3293467)) (node (lf 954848892909928580) (lf 35738221912093) (lf 5704884253) (lf 3178845)) (node (lf 55528088969221) (lf 35738289045536) (lf 495453140528414758) (lf 123156577386536)) (node (lf 12483674284) (lf 468414498119122952) (lf 1892535) (lf 12483674284))) (node (node (lf 112710479126669) (lf 846777897163456660) (lf 119311307415701) (lf 3260711)) (node (lf 12550643867) (lf 139100906021021) (lf 123710025195735) (lf 3244397)) (node (lf 1026915284316102788) (lf 55530236715013) (lf 13282196222757367775272) (lf 125356540198966)) (node (lf 1433647) (lf 1794255) (lf 2072812) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 7449731143) (lf 3252619)) (node (lf 1204243) (lf 136901614280873) (lf 136903762043081) (lf 3326269)) (node (lf 12819112091) (lf 11732417495893935570990) (lf 123709957996704) (lf 1474612)) (node (lf 127005875364007) (lf 56630151028807) (lf 17114718439) (lf 117661971955796))) (node (node (lf 4764917767) (lf 11879686313) (lf 53331750363153) (lf 3227925)) (node (lf 46732801187861) (lf 12819325083) (lf 8389402715) (lf 3342663)) (node (lf 12953329809) (lf 17114325175) (lf 486445941139210276) (lf 116558702215196)) (node (lf 828759099802173604) (lf 127008023109831) (lf 811091) (lf 126459138850916))) (node (node (lf 9740205152082650513412) (lf 33538661720085) (lf 14027399313) (lf 3244321)) (node (lf 1252030384766599174) (lf 68723570810925) (lf 12839492374438240419868) (lf 3211615)) (node (lf 10773132750418941878276) (lf 106115557171361) (lf 130857387475110) (lf 100067638165556)) (node (lf 7315267629) (lf 119311039013001) (lf 16711884985) (lf 7315267629))) (node (node (lf 9731956871) (lf 30239992635415) (lf 14295793812) (lf 3195179)) (node (lf 2214830107) (lf 106115557073053) (lf 15101321431) (lf 3244399)) (node (lf 25841275035655) (lf 11953940561512800755716) (lf 1639370194458083372) (lf 109964048269376)) (node (lf 4228243495) (lf 663629) (lf 16980476092) (lf 4228243495))))) (node (node (node (node (lf 155655) (lf 7449468943) (lf 630797) (lf 69827176546398)) (node (lf 927837190414786694) (lf 34088551759894) (lf 47834326425623) (lf 3178801)) (node (lf 4093911069) (lf 139100905971869) (lf 17114587355) (lf 3187075)) (node (lf 56628540203047) (lf 117111478853765) (lf 16980484301) (lf 126456722931776))) (node (node (lf 13221568645) (lf 26941055115281) (lf 4058707078566841466894) (lf 3350935)) (node (lf 3422740499) (lf 1116998273120780456) (lf 1117015867454570708) (lf 3350935)) (node (lf 1318945) (lf 12953575611) (lf 1876069) (lf 1753174)) (node (lf 26940786663461) (lf 56630687948871) (lf 1144045712428351662) (lf 138552693194836))) (node (node (lf 11208351879) (lf 11879653521) (lf 14027448521) (lf 3227927)) (node (lf 117108525670547) (lf 68723839311931) (lf 6510256205) (lf 3293515)) (node (lf 123708011454621) (lf 35738356260897) (lf 1892455) (lf 138548935098396)) (node (lf 385069) (lf 1646665) (lf 2040039) (lf 139653412798566))) (node (node (lf 110510650499205) (lf 103916265447589) (lf 6107619411) (lf 3227941)) (node (lf 12282159239) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3228003)) (node (lf 99517145063557) (lf 869299194036617376) (lf 66527500754985) (lf 126455917625396)) (node (lf 7315365933) (lf 972891882211803272) (lf 8523833403) (lf 7315365933)))) (node (node (node (lf 9798992004) (lf 16040468655) (lf 13758931085) (lf 572024230268092478)) (node (lf 2951695233922430500872) (lf 101717107974313) (lf 47834259308566) (lf 3277107)) (node (lf 720662262378037388) (lf 35738356244535) (lf 6510338129) (lf 3342715)) (node (lf 10847144912193109417990) (lf 125908377182341) (lf 1135037413527748780) (lf 116561655005256))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 16040714439) (lf 3326217)) (node (lf 84672462880915) (lf 8254890043) (lf 778331) (lf 3260741)) (node (lf 53330676293649) (lf 12953575599) (lf 59930430971973) (lf 2031736)) (node (lf 468400752277372964) (lf 12027736550504854511622) (lf 15973843120) (lf 126458199326806))) (node (node (lf 1122313) (lf 3557187603) (lf 123709085556937) (lf 3162395)) (node (lf 117110136348821) (lf 35738221977645) (lf 6510190621) (lf 3260753)) (node (lf 55528357437477) (lf 35738289143856) (lf 56631493189671) (lf 105564391079976)) (node (lf 1433773) (lf 57729796874311) (lf 2089175) (lf 1433773))) (node (node (lf 9887797121271134789636) (lf 103366442524820) (lf 5704933445) (lf 3162407)) (node (lf 1270064576834273307) (lf 139101174472891) (lf 69825364418639) (lf 3342697)) (node (lf 125906229502117) (lf 55530505183301) (lf 57731139051561) (lf 116560447045686)) (node (lf 11611185293) (lf 181425459019852) (lf 8389615677) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 6376005711) (lf 3195139)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 123709622509781) (lf 3244349)) (node (lf 846764701413179532) (lf 69823350956079) (lf 123709958062288) (lf 139647641436176)) (node (lf 100616656707719) (lf 1026937276964839556) (lf 69826438094895) (lf 136352864600136))) (node (node (lf 2617319431) (lf 12953460911) (lf 53331750412361) (lf 3211535)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 6376087579) (lf 3211591)) (node (lf 10805813393) (lf 140200551866551) (lf 486445941139456036) (lf 100066027552796)) (node (lf 92919941079177) (lf 127008023060679) (lf 1007715) (lf 126458870415456))) (node (node (lf 40134926016521) (lf 11289668611578937106450) (lf 14027432081) (lf 3326235)) (node (lf 1237015) (lf 68723839311917) (lf 8389304349) (lf 3244381)) (node (lf 29140078338053) (lf 35738154827808) (lf 468430992672604198) (lf 125355600674856)) (node (lf 1417261) (lf 468418346611163144) (lf 1761463) (lf 1417261))) (node (node (lf 112711552966797) (lf 1499191) (lf 14497259716) (lf 3309863)) (node (lf 14698127515) (lf 106115557138605) (lf 140202833862875) (lf 3309933)) (node (lf 1026919682631049348) (lf 55531042086981) (lf 1941613) (lf 126456051843126)) (node (lf 3288719399) (lf 14631420108) (lf 16980476092) (lf 3288719399)))) (node (node (node (lf 4630814725) (lf 35737416622121) (lf 5302181903) (lf 3260675)) (node (lf 1543675923) (lf 136902151184553) (lf 123709622493385) (lf 3211583)) (node (lf 999887088542466190) (lf 11732696719620923932726) (lf 1013431976446263456) (lf 1490998)) (node (lf 127005338427527) (lf 43435608825863) (lf 16040911055) (lf 123159530176596))) (node (node (lf 4765048839) (lf 106114751766673) (lf 12396644407632502292552) (lf 3277077)) (node (lf 46732801122309) (lf 104466222637210) (lf 6510305309) (lf 3162443)) (node (lf 15100813457) (lf 17114325167) (lf 15839568068) (lf 117658213859356)) (node (lf 792726454291169416) (lf 118211393151111) (lf 811059) (lf 136354743648356))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 15101206673) (lf 3293473)) (node (lf 1252047976952643590) (lf 68723570810909) (lf 12839492371139302883356) (lf 3318163)) (node (lf 10773348923201055662084) (lf 7121298999747529801888) (lf 66527500755045) (lf 105565196386356)) (node (lf 4094009381) (lf 972891882211819716) (lf 16711876792) (lf 4094009381))) (node (node (lf 11745239183) (lf 34638307581975) (lf 118761551593620) (lf 3244331)) (node (lf 1946378261) (lf 139101174472877) (lf 140202833862863) (lf 3285391)) (node (lf 56628003282983) (lf 11953940565911115702276) (lf 1639378441399271468) (lf 116561118134336)) (node (lf 3154436111) (lf 7315529805) (lf 2089087) (lf 3154436111))))) (node (node (node (node (lf 141838207991812) (lf 4058562945784431820814) (lf 14027432133) (lf 69827176546366)) (node (lf 1187857) (lf 12416639143) (lf 52232641372183) (lf 3244337)) (node (lf 4093878293) (lf 139100905906333) (lf 14967038159) (lf 3219847)) (node (lf 56628540137479) (lf 125907571875973) (lf 16980484269) (lf 136352327729216))) (node (node (lf 11074117765) (lf 35737416605713) (lf 14027448519) (lf 3178761)) (node (lf 3025491222364862709779) (lf 1116998273120764072) (lf 1117012018962530504) (lf 3178821)) (node (lf 35736342732817) (lf 140200686117051) (lf 59930162520133) (lf 1835104)) (node (lf 22542605918217) (lf 56630687883271) (lf 16040960209) (lf 139652204838996))) (node (node (lf 13355835527) (lf 12953460881) (lf 114912858284177) (lf 3277079)) (node (lf 117110136283283) (lf 33539064504349) (lf 8389402709) (lf 3342667)) (node (lf 123708011454609) (lf 35738356162593) (lf 61029942616135) (lf 139648446742556)) (node (lf 483373) (lf 44535120453701) (lf 2040023) (lf 139654889193596))) (node (node (lf 110512261111941) (lf 103916265447573) (lf 5839151123) (lf 3260709)) (node (lf 14429642887) (lf 95509714830349899516968988) (lf 69825498701911) (lf 3309923)) (node (lf 125906229469349) (lf 869298094524989600) (lf 57731273269289) (lf 139650057355316)) (node (lf 12685025453) (lf 647245) (lf 13946306041455445753914) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1062963875027648652) (lf 140203706269886)) (node (lf 2951695242168969052172) (lf 136901614297269) (lf 51682885550102) (lf 3309875)) (node (lf 846764701413228692) (lf 69823350956091) (lf 6510338081) (lf 1179664)) (node (lf 100617059377319) (lf 954875284611965060) (lf 1957999) (lf 117661166649416))) (node (node (lf 13221798021) (lf 106114751783081) (lf 13893165199) (lf 3178765)) (node (lf 1220629) (lf 4228341811) (lf 1007707) (lf 3293509)) (node (lf 1297071879269613584) (lf 140200686117039) (lf 57731139018789) (lf 2064508)) (node (lf 468396903785332744) (lf 118211393167559) (lf 130857723101360) (lf 136353804124246))) (node (node (lf 22541129293831) (lf 3959873587) (lf 14027432137) (lf 3195163)) (node (lf 117110136283269) (lf 35738221977629) (lf 8389402653) (lf 3293521)) (node (lf 29139809902597) (lf 35738289143840) (lf 61029808136231) (lf 109962437656616)) (node (lf 1532077) (lf 468418346611163204) (lf 2089143) (lf 1532077))) (node (node (lf 86321394720901) (lf 101167217803412) (lf 5704818709) (lf 3211559)) (node (lf 1270064576834265106) (lf 103916399665309) (lf 12913153249393756520526) (lf 3178861)) (node (lf 125906229436549) (lf 55531042054213) (lf 66527500509225) (lf 117659958689846)) (node (lf 15906218149) (lf 1695949) (lf 8389500989) (lf 15906218149)))) (node (node (node (lf 1409392645) (lf 16040452239) (lf 7449747535) (lf 3219847)) (node (lf 7674638256168252850312) (lf 106115288703145) (lf 119311441764553) (lf 3277117)) (node (lf 10805797015) (lf 69823216705591) (lf 1013431976446263456) (lf 1277980)) (node (lf 127005875314855) (lf 1630279) (lf 1648378493358686254) (lf 138551887888456))) (node (node (lf 4764803079) (lf 11879702673) (lf 53331750412305) (lf 3244303)) (node (lf 29139004465157) (lf 12819341499) (lf 14899962010) (lf 3227975)) (node (lf 12953329821) (lf 17114325179) (lf 468429893160960036) (lf 105563585773596)) (node (lf 101716168319113) (lf 118210990497927) (lf 1007699) (lf 136354475212896))) (node (node (lf 9740061023700435124228) (lf 1482805) (lf 15101206729) (lf 3178785)) (node (lf 47832446984211) (lf 68723839311901) (lf 8389238813) (lf 3277149)) (node (lf 55528894341157) (lf 106115691421857) (lf 495453140528185382) (lf 126455112319016)) (node (lf 3288703013) (lf 468418346611146760) (lf 1144050660230742198) (lf 3288703013))) (node (node (lf 918828891648401540) (lf 34638307680295) (lf 14497259668) (lf 3326247)) (node (lf 14698373275) (lf 106115557138589) (lf 15101321435) (lf 3342701)) (node (lf 1368103) (lf 55531042021381) (lf 68726792429645) (lf 138550679928886)) (node (lf 4228259887) (lf 1679437) (lf 2072764) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 26941189333009) (lf 7449862223) (lf 3293443)) (node (lf 3422724115) (lf 864792845495992488) (lf 136904298930389) (lf 3277119)) (node (lf 999903581619568790) (lf 11732696719620923899950) (lf 123709555343520) (lf 1572928)) (node (lf 819750800968704134) (lf 56630687899719) (lf 16040911023) (lf 125358553464916))) (node (node (lf 10134560903) (lf 12953460909) (lf 12396576851988690042896) (lf 3293461)) (node (lf 10182836931262867980292) (lf 1548349) (lf 8389353557) (lf 3195211)) (node (lf 15101075617) (lf 9371810785588751548590) (lf 15839568036) (lf 123155772080156)) (node (lf 828755251310133384) (lf 963883583378350214) (lf 679987) (lf 139653278580836))) (node (node (lf 110510650499207) (lf 32988906012692) (lf 5839167571) (lf 3326241)) (node (lf 1252047979033059334) (lf 68723570745373) (lf 1826911) (lf 3342687)) (node (lf 10773348927599370608644) (lf 869299194305118384) (lf 57731273498697) (lf 109963242962996)) (node (lf 3020201997) (lf 936859236700815496) (lf 8523849851) (lf 3020201997))) (node (node (lf 13892722831) (lf 34088551858214) (lf 1761367) (lf 3260715)) (node (lf 4093878299) (lf 139101174472861) (lf 15101321423) (lf 3309935)) (node (lf 30239321546759) (lf 117111747322053) (lf 16980484325) (lf 117660629778496)) (node (lf 7449468967) (lf 630853) (lf 69827243663455) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12223e4c39f0911 0x9ca3e5c3a509ca 0x5ae064816b0602 0x122a3e6c5df0c11) (w 0xcbc0e947cf88be 0x16dc3044327864e 0x1f461cf848e865f 0x72c18c817904fd)) (q (w 0x186c330867d02ba 0x1c30886190c26 0x15fc01683908fa7 0x1f562f9847508ee) (w 0xfd23ebc5b90501 0x1f6e27f87d989ee 0xa023eec5bf0915 0xebc24947df8492))) (q (q (w 0xe1423c47e189f2 0x19ce37e86728fc7 0x1f963dc813f0f11 0xcb6192832d03a5) (w 0x1c8a3f3c5210aa1 0x1fa639687210942 0x1cb439084a30e4d 0x1edc09f87868fd7)) (q (w 0x1fbe22f84888fdb 0x1afa3f8c57f0be5 0x115c28a47f38e0e 0x1fde17c85f68feb) (w 0x74a3fcc3030bed 0xa4438f47fb867a 0x1cb23fec71d0e32 0x1ffe38c871f053a)))) (q (q (q (w 0x1224400c5b70c09 0x1c6414b871e9007 0x201e1bf8474900b 0x1822404c3b70925) (w 0xa6c2ee480b8626 0x193e383864e901b 0x74a407c64301b5 0x7f413f48118472)) (q (w 0xdfc23e41fd8402 0x205612183669027 0x98240bc4570a3d 0x15fc2fd48198492) (w 0x188631086489037 0xfb434086dd0d89 0x31c00646498396 0x10742118802903b))) (q (q (w 0x200e121835e8847 0x1a0a40fc16104e5 0x1222341c1cb0c4a 0x16f429b4821865e) (w 0x209618285f69047 0x192a322c7030c89 0x16142fd464b8c4a 0x20a6182826c904f)) (q (w 0x1cba415c18f0511 0x90c0e1482d898e 0x20c62ba85fa905f 0x1822419c45f08e1) (w 0x16fc23848358bc6 0x1a0634081ca906f 0x16aa41cc42d0b49 0x5840e1483b8816))))) (q (q (q (q (w 0x8ec2d9483d8472 0xcbc245483f8b0e 0x210e12181c09083 0x98a422c2cf04bd) (w 0x33c40e484782a2 0x212e124825e9093 0xa3e38d828f0e39 0x9fa426c31306a5)) (q (w 0xe0c2a0484f8626 0xdfc22783e490a3 0x2156185827e90a7 0x1be242bc4e70911) (w 0x165c42cc3ed0fe6 0x21761b483ce90b7 0x213c42fc5b91015 0xb3c1aa486189ce))) (q (q (w 0x2196096851290c7 0x1862433c0550e1d 0x1c33e88698e06 0xbc418181d290d7) (w 0x1c43486c090db 0x15d42f8486987da 0x21c600e81ae90df 0x1c30a8617101d)) (q (w 0x203e124825c8c2f 0x14d2439c7030d81 0x117c42b48758b6a 0x21e607a84b690ef) (w 0x9fa2c4c5890a79 0xc1c0e9487b8492 0x54429b42f385e6 0x47415d833e90fb)))) (q (q (q (w 0x189431142bb8246 0x188e0f581d2867f 0x189606480c30019 0x6b243fc0c304d9) (w 0xc4c43d488182a2 0x221626387229107 0xd52443c5b904fd 0x15b429b48898436)) (q (w 0x4dc38b488b82a2 0x16c40f485aa911b 0xcb2447c5ab0b1a 0x4dc1b3836505f6) (w 0x186c30c80069123 0x16c4204858c8c33 0x1a0c38044098b5a 0x224e0c981d28c37))) (q (q (w 0x97a435c86b0395 0x19f40e548958b72 0x225e2de827e8cfb 0xfb244cc5b50a65) (w 0xba40e946c18d82 0xc0417781d29137 0x227e2828878913b 0x9b2450c57f0a7d)) (q (w 0xda423848a383d6 0x229e2dc8608914b 0x18463098611000d 0xa0a309c45f0919) (w 0x2bc23b48a98492 0x12342df82829157 0x22be1c68540915b 0x43a437c2d110dd)))))) (q (q (q (q (q (w 0x1c1432648b181e2 0x22ce2df88568c9b 0x219245ac2410129 0x139c3ac48658876) (w 0x3c405647518ea2 0x3d408748b7818a 0xb7405d825e9173 0x22f611483549177)) (q (w 0x1fce1f687f30db5 0x145a44dc2f51135 0xda423e48bf89f6 0x230e2de85349183) (w 0x16ec2a848c584c2 0x7a42fa48c7891a 0x232611a836483d3 0x74a465c07d012d))) (q (q (w 0x74a466c3230652 0x74a175c2eb05f6 0x8fc1b348cf847e 0x1aa638386a891a3) (w 0x73e0e7817304d5 0x234e2c885930c91 0xf9246ac5bb0aa9 0x128c2ee48d788ae)) (q (w 0x236e11a889a91b3 0x147a17ac2f511a1 0x8fc19648d1889a 0xcb246ec36106ce) (w 0x8f61b08367047a 0x233a46fc07d0431 0xd841b383230652 0x238646a848c919f)))) (q (q (q (w 0x14da471c0f30579 0x8c13948e586d2 0x3cc08748e78042 0x15bc2b2879291d3) (w 0x23b61cf848c91d7 0x16c2477c3271191 0xcfc00348f188ae 0x23ce02a83d6867f)) (q (w 0xd9c1b283291135 0x23de1cf855691eb 0x154a47cc07b012d 0x228c13748fb8a42) (w 0x5dc18582889147 0xa24108812291fb 0x14842aa48ff8672 0xf8a481c39f1203))) (q (q (w 0xcb41b2490588ae 0xca44644907827e 0x232617e82ed03a6 0x24262c083810a79) (w 0x242e17e82ed03a5 0x2412486c5df0c0d 0x21cc355490f8772 0x233a439c37b07da)) (q (w 0x9b247ac8f511b6 0x7b40b9491185f2 0x12643f04027804e 0x1f8614b883c83db) (w 0x7a241ec55f1205 0x4ec11e41e98606 0x108e2768422847b 0x1a30fc61f000d))))) (q (q (q (q (w 0x187400346158c2a 0x187633c81ca800f 0x72a33cc67b0395 0x1a2c12a41cb8cfe) (w 0x19fe34682548cf7 0x952345c68f04a9 0x1af41f642558d22 0x1a3e35f83ec8d1b)) (q (w 0xfb2348c6c307d9 0x1b1c1f646bd8d8a 0x1afe372852287db 0x148a361c6e90a45) (w 0x1b9c29146c58dc6 0x148e37085228d8f 0x179a370c7090bcd 0x1c2c2f346e38e1a))) (q (q (w 0x19b6382866c8bcf 0x1872359c7050d65 0x1c14346461d8e0a 0x148e38285228d1b) (w 0x1bc2331c7070cc5 0x1c1c30a46e58e0e 0x19e638386788c2b 0x1b12347c7070d1d)) (q (w 0x1c0c31546c58e0e 0x18ee381863a8c57 0x19c2332c7030cc9 0x1c0c35546718e06) (w 0x1ade38186b68d57 0x1afa33dc7030cf5 0x1bf433346bf8e06 0x1ab637e86ac8ccf)))) (q (q (q (w 0x1a366c6fd0d99 0x1bf40e540078dfa 0x1a4637e86908397 0x194a31fc6dd0c7d) (w 0x1b7432e46538dba 0x1abe36e86ae8cbb 0x1b3a35cc6dd0d71 0x1b7430f46cf8dba)) (q (w 0x1af636e86bc8c3f 0x19aa351c6a50d45 0x1a9432a466b8d4a 0x19de35286768cab) (w 0x1902316c6a50c59 0x1a9434d46418d4a 0x18ce35286328d37 0x1a2232fc6a50cbd))) (q (q (w 0x1a9412a46898d4a 0x1a961f887d484ab 0x14ea36ec1511189 0x208c12e46e782a2) (w 0xe1400646e982a2 0x15bc2b58790870b 0x934125886a8de3 0x1c0e0b3826e8dfb)) (q (w 0x76c382c4010c91 0x1862383c5350a6e 0x122c24784670742 0x1c2e0b2826e8e13) (w 0xd92386c4490a29 0xda423d43298652 0x208e015826a8fab 0x82c0e981cf839e))))))) (q (q (q (q (q (q (w 0x24441b3836103d2 0x9e013811483d3 0x1186231846110d1 0x23160be818310d5) (w 0x9b20f4c2f903d1 0x138c41a41cf839e 0x28e05180ea906b 0x21e2481c18111f5)) (q (w 0x38c05649118a06 0x191a056c0c301e2 0x9441404913800e 0x245e29385c0922b) (w 0xc7a48cc0af08e1 0x1de218ec31d0392 0xa0218fc32b0662 0x72c34b491b8b7e))) (q (q (w 0x11da48fc2e5123b 0x140c1fa4921819a 0x5fc14149238a0e 0x1bc0328098924b) (w 0x23e602f88f880cb 0x2022493c33106c5 0xa41c8480981ce 0x33408a847b081a)) (q (w 0x24a612785c08053 0x38e07180e70019 0x24ae0fb81f90c0d 0x24b60fb81f90c15) (w 0x15f2497c137124d 0xff4498c68d0dde 0x76c49843fd83b6 0x7d4443892a9267)))) (q (q (q (w 0x1874342488783ee 0x14ea49ac22d0d0b 0x1a3436449378036 0x9fa49cc43f0d93) (w 0x76c2be493b862e 0x24ee127893a927b 0x6c1bc833f0d61 0x2506145826c927f)) (q (w 0x19f246fc33911bd 0x15524a1c2af0cf6 0x7dc13f49458b7a 0x252629085c0928f) (w 0x15524a5c5290b81 0x7d447d494d8076 0x148429a494f83f2 0x254e20f855092a3))) (q (q (w 0xbdc3a249558832 0xbe44a0495785f2 0x253601c894c92b3 0x24da4adc5210a65) (w 0xbe4135493782a6 0xfa421f495d8516 0x100c29d443f87d6 0x161c196495f87fe)) (q (w 0x258e201893292c3 0x24f44b2c6830ded 0xc3c2f2860892cf 0x25ae201853292d3) (w 0x17ca4b6c5211299 0x15e429d496f8aea 0x25ce20b860492e3 0x17c24bac4e90a26))))) (q (q (q (q (w 0xd3a4bbc57903b2 0x17ac4a54979861e 0x25ee44c85f09297 0x25da4bec02f0019) (w 0x5ca4bbc57910ea 0x640d7497f8b0e 0x260e066847a9303 0x14ea013c02704e1)) (q (w 0x1bec2cb49858292 0x26262748608930f 0x10c24c5c5e50c0d 0x1fc225859d0776) (w 0x3ac15a43bb8a0e 0x1af437a857a931b 0x26463808596931f 0x23e603288f90019))) (q (q (w 0x264e1b189610b65 0x1a024bcc2c512f1 0xd4a4cac21d0446 0xcac1af4997862a) (w 0xc841a749998516 0x267634f83209337 0xd3a4cfc31106a5 0x19224d0c2c5061a)) (q (w 0x248c24949a392d2 0x217c14040e381c6 0x2696290853690bf 0x269e17b80cd1281) (w 0x264a4d4c6ff0b2d 0x264e123845b0276 0x1584481841b0aa9 0x11da4d5c1810a42)))) (q (q (q (w 0xc4c3e649ad818e 0x21b42c385f4935f 0x5344b849b183a6 0x26ce0bd81b092e3) (w 0x26d627484e30d79 0x138c36049b78c12 0x16e442744e389d2 0x26ee21a85129373)) (q (w 0x8fe11f823503a5 0xd3a1d7c3af07e9 0xc4c42f49bd85ae 0xf8c01283dc90bf) (w 0x27061ca83dc937f 0x20c2411c82304d9 0x177c30249c3857e 0x271e2d0888e938b))) (q (q (w 0x17ca4e4c0730229 0x227413649cb8b0a 0x9aa4e7c0cd139b 0x25fe2fa882312fe) (w 0x27461e784190a25 0x274e3aa828d0ee5 0xd524e8c43513a1 0x253c1a949d585aa)) (q (w 0x254e1cd895293af 0x27661b685770a65 0xf3a4edc40b0721 0x255428949dd8736) (w 0x277e35786f492ab 0x2786188818504fd 0x15424f1c1870505 0x25544f2c4170826)))))) (q (q (q (q (q (w 0x279e37c859892ab 0x7e04b801f0129 0x56a4f4c22706a9 0xb442f8415b83c2) (w 0x27b6377857a93d7 0x12842ee49ef8c3a 0x27ce221851c93e3 0x84c04249f589fe)) (q (w 0xfcc27b811f023a 0x84e46488ce810b 0x14ca464c5810b65 0xd82467c5210aea) (w 0x1d5a193c2f5064e 0xdea4fbc74f0ac6 0x1f224fcc6110d4e 0xa240bb88d591aa))) (q (q (w 0x27ee3e8830b01aa 0x27f61cf85630f9a 0x27fe2c1816d0a7d 0x32500c45f0f91) (w 0x28160708a0381ca 0x1092503c1e11261 0xdbc29b44258846 0x282e1c184749413)) (q (w 0x16ca506c49508ed 0x115c28e4a0f88ae 0x1702509c4991423 0xb423b4a158bbe) (w 0x6041414a1788ea 0x286e2d1860e9433 0x85e30782170245 0x287622b84990a29)))) (q (q (q (w 0x146a3f1c0cb0fc5 0x9242e04a1f88ba 0x288e1248a149443 0x5c2422c0bb1089) (w 0xbfc2fd41ef83de 0x289e17f85f6944b 0x183a23cc38308f1 0x14243074a298a02)) (q (w 0x26fc4e04a2b8b42 0x28b6189834c9383 0x11da517c313069d 0x8a41a94a31893e) (w 0x28d60a2851a9467 0xef607383bd0925 0x146251bc4530a3d 0x6044304a398272))) (q (q (w 0x28ee27389ae90c3 0x97a51ec497100d 0x20c0914a3f85ba 0x202627d88089483) (w 0x206a51fc249147d 0x49c1aa4a4385f2 0x291e27984b6948b 0xa02524c4f5096d)) (q (w 0xb4412e4a4b8626 0x11540398098949b 0x2946182881a949f 0x212a529c4450b61) (w 0xec41f14a55815e 0x2966095834e94af 0x7be2a081ef0a79 0x150a0cbc197037d))))) (q (q (q (q (w 0x25bc2994a5b8b06 0x297e26f851694bb 0x9b2530c6710319 0xa343814a63851a) (w 0x299e239854094cb 0xe52534c2d1069d 0x29ae1ee89bf0816 0x271e1f78449138d)) (q (w 0x238a536c7dd0505 0x29be0e9889d066e 0x21aa538c241046e 0x2784141830d013a) (w 0x59c1354a7384fe 0x2046117881094eb 0x29de0c982330381 0xf9421680430785))) (q (q (w 0x17441df442d87ba 0x12b41f64a798ab6 0x192253ec40314f7 0x5c253fc3170632) (w 0x7fc0c44a81805e 0xcfa541c5510aaa 0xfd2542c0b5017a 0x74a543c443089a)) (q (w 0x17dc2f981f1056e 0x1bf637e825e9513 0x924126801d0c2d 0x2a2e237825f04c6) (w 0x100c4a581e113dd 0x24940ae4a8d8be2 0x19f430f866501b2 0xf42464a8f8d02)))) (q (q (q (w 0xeaa548c0d90506 0x139c4204a938826 0x139c3e74a958626 0x2a66067870a952f) (w 0x122a54dc3390511 0x137c30748019002 0x102c1c74a9d8b1e 0x177c2738604953f)) (q (w 0x2a8e2bd85f09543 0x109e2ad842714f1 0xba614b82e914e9 0xc9c17a88ef1135) (w 0x226e1c1847a864f 0x294a477c2bf125d 0x5041b14a538b42 0xdec35686968283))) (q (q (w 0x2bc460469785c6 0x29e611888ca9183 0x1702214c4290a3d 0xfec26e4aa58bc6) (w 0x115c24e851e954f 0x104c2db88569553 0x10cc2894aab92ea 0x161422985b2955b)) (q (w 0x2ac617f881a955f 0x2022559c2ff104d 0xa3438548098932 0x24062ae8900956b) (w 0x25b255bc55d11f5 0x127423b496d8aba 0x2aee2ae89509573 0x240a47ac28b11e9)))))))) (q (q (q (q (q (q (q (w 0x75c4bb49038ac2 0x15942b587ba92ef 0x1c442ae8712957b 0x1c4e0a888188e23) (w 0xfb24aec16112b9 0x21f255fc4b9098a 0x23ac4fb487d8a42 0x219e433872091d7)) (q (w 0x1b9a4fbc55d10f9 0x2b062b486e91386 0xaa404e894d10d5 0x6b4130825d03ee) (w 0x604124887b0506 0x6b40ec825c9587 0x2b0e0c082491586 0x982562c94f0359))) (q (q (w 0x6bc1248ac30022 0x14840c085611587 0x1bec2cc4ac782a2 0x2b2636185c08df7) (w 0xe7c06b8279067e 0x122424587cd0742 0x2b360ac82609597 0x20f2567c40b0bf5)) (q (w 0x115c2534ad18302 0x9fa569c5190a36 0x154a56ac2a90556 0x225e0fc81f7112e) (w 0x2b5e290839f0aa1 0x145256cc7d5079d 0x147a56dc457093a 0x147e22b849d028a)))) (q (q (q (w 0x2b7634786db09e1 0x2b7e06b82510505 0x2b863088639017d 0xe643f7841507a9) (w 0x2b960eb815e95c7 0x1462573c2250881 0x36457044298852 0x114c28d4ae981ae)) (q (w 0x110c27e851a95d7 0x9fc01c80dc95db 0x13ac3024aef8502 0x1f5c3034af18bc6) (w 0x2bce35d83aa8faf 0x2bd627584ed0c91 0x144a57bc569079d 0x19d40c54af987f6))) (q (q (w 0x1a4436b4afb8c3e 0x1922553caa715fb 0x1c72113c939044e 0x18443134aff8b92) (w 0x57430f86689603 0x19f433881889607 0x2c16276860a8313 0x1b84583c4e70c15)) (q (w 0x14845044b098b82 0x161422785aa9413 0xd5418689949617 0xe641e74b0d869e) (w 0xc6443d4b0f886a 0x15fc2d94b11830a 0x2c560a882609627 0x8e0e080230375))))) (q (q (q (q (w 0x136258bc8930ab5 0x2c0a26cc68d0da6 0x2c0e12e825f0032 0x192448681ff10f5) (w 0xb2426884bf14fe 0x96c29d4b1985b6 0x2c6e1b7856908e2 0x2c7627683990911)) (q (w 0xe7c1d08a850d85 0x26760e5899c963f 0x9aa590c15704b9 0x2745704b23851a) (w 0x139427086c0964b 0x2ca60fc8596964f 0x2a62595c36b10d1 0x16f44454a99851a))) (q (q (w 0x139c3e6488b84c2 0x2cbe02183be965b 0x2cc636086b70755 0x9fa599c54b04fd) (w 0x6040d84b358302 0x2cd61248b34966f 0x35c59cc0d910d1 0x2cf60c088809677)) (q (w 0x2642579c33f15e5 0x2a0429e4b3f8d06 0x119c2e04b418a7e 0x2d1635f85c09687) (w 0x325a3c0d70915 0x1232055c02d0156 0x229c13f4b498c2e 0x19bc0ee86789697)))) (q (q (q (w 0x2396472847a969b 0x14d25a7c4870509 0x1a0a5a8c1dd03ca 0x1f225a9c2c1059a) (w 0xb445164b55865e 0x2cf62b08b3c96af 0x2d66125824d1189 0x2d6e0c08945109d)) (q (w 0x2d7616282d50c91 0x23525afc14f0365 0x2c0402c48d5873e 0xe9c06c88e09603) (w 0x2d860c088d491c3 0x9fa5b1c6650cf9 0x185a4a2c181128a 0x2d3c5a54b65816a))) (q (q (w 0x2d3e0c0831316b6 0x17c2024c0490781 0x12ec46943c18bbe 0x2da60a8825c96cf) (w 0x2dae0a983730a6d 0x97a5b6c36f08e1 0x139c4fe4b6f857e 0x2dc6125825c93fb)) (q (w 0x2dce27485910c09 0x2dd627d84950a2d 0xe7c23284eb0911 0x2de62a781ae96ef) (w 0x2dee0a682230365 0x22da364c6c90881 0xddc29b48b781c2 0xe9c4804b7d82a6)))))) (q (q (q (q (q (w 0xdb44b54b7f8306 0x2e0e187898a9703 0x243245fc499117d 0x5fc30c4b858552) (w 0xb242f84b878cfa 0x7643244b898bc2 0x2e361b488329717 0x3b25c7c29106c9)) (q (w 0x19e433742b18562 0xc3c3404b918316 0xcac5c74b93862a 0x16ec3018488971f) (w 0x2e5e42c8b28972b 0x6c406c80130c31 0xfb25cccadf035a 0xe7c4a24b9b8836))) (q (q (w 0x2e7e0eb825c973b 0x154a5d0c36f0dd1 0x1541ea4ba38b6a 0x267e110899e974b) (w 0x21ea5d3c0d90c31 0x61c4704ba9834a 0x7ec101855291c3 0x21ec0d2825c8aa7)) (q (w 0x2eb6124834d1757 0x222a489c91315dd 0x2b0a445c15106de 0x28ca561c1510a42) (w 0x2f430c4a33825a 0xdc01e81b0975f 0xb4c5c94bb18756 0xec5924bb386aa)))) (q (q (q (w 0x2ed622f87cf0912 0x2ede00881530365 0xd325dccb310919 0xcfa080c3530202) (w 0xe9c2464bbb81b2 0x2efe0198612977b 0x2f060c183a70362 0x21cc3578b931609)) (q (w 0xdd44b54bc386f6 0x2f1625785c092d7 0x12245e3c41b1389 0x1b5c26d4bc989da) (w 0x1ec1e14bcb8d22 0x10be1ef8097085e 0xf841ef84570949 0x2f3e1f584da979b))) (q (q (w 0x262a5e8c501143d 0x2f4e5c984ed1652 0x2ca44b585b50c0d 0x1a3a5eac70107da) (w 0xad437c85bd12d6 0x3ac4c585e50b2e 0x2b745ea86550d06 0x104c25c86c097ab)) (q (w 0x117c289848915f2 0x9e182802697af 0x9a5ecc4bf07d9 0x15e42f840278272) (w 0x60456f886897b7 0x1d1c2e7873497bb 0x1da42e7878a8e6b 0x2f86157868a97bf))))) (q (q (q (q (w 0x47c28d80f5150d 0x632543c13f0a02 0x2f8e0d781b303ea 0x6ba5f2c30b1219) (w 0x5145694be7807a 0x2fae36984da97d3 0x2a8a589c4591625 0x2fbe3778bed8bc2)) (q (w 0x2fc625f868d0c92 0x6325f9c5e10be1 0x2b940af81b1038a 0x19dc5f14bf597c6) (w 0x2fc45f54bf787da 0x28c15a4beb8d1a 0x2fb61628bec97f3 0x17025fdc3130c0d))) (q (q (w 0xdac57945e78bce 0x2d3c142817f07da 0x123420c84eb0626 0x2b940d84bfd88be) (w 0xf2c4fc4bff835e 0x2ecc1a94c01802a 0x25a4601c9951767 0x5441678262980b)) (q (w 0x247648e82e2980f 0x98c604c1e50af9 0x271420d86489817 0x1a2e30f868a981b) (w 0x13ac27684d107d9 0x19bc2a88be2981f 0x7d43248679083e 0x98a608c1af0366)))) (q (q (q (w 0x2e6a609c2cd02ae 0x2e6e304860b095e 0x303260ac61f1726 0x30364e287cd0406) (w 0x148460bc5d30e55 0x1c7430b80a50b82 0x122401d871f1016 0xeac35c89a89833)) (q (w 0x117c2578c189353 0x1c5a60cc3770f9e 0x30763978c1b904a 0x1641a68b7b1725) (w 0x26546028127020a 0x25a41f686bd0c5a 0x30862e9871c983f 0xe94582872b0626))) (q (q (w 0xffc60e8c1f0836 0xddc3e784890076 0x307e22f847106de 0x30345edc2d517b5) (w 0x1c7c4b48c1f0bbe 0x11c41ff84890e36 0x25241d54c1f88be 0x1b0419f86b7014a)) (q (w 0x27142ef841b07da 0x306460f49498076 0x1c6a60cc45f08e2 0x130425f8c1d983a) (w 0x308e2e7871c983f 0x172c3954c2581ae 0xcfc1f683a5184f 0x117c244803b184a))))))) (q (q (q (q (q (q (w 0xffc3e78c298e62 0x11c460c8c1f06ee 0x1fdc3974c1988be 0xcc45434c1f8e36) (w 0x1c8439387170e62 0x135425f89491857 0x1f3c06a8c19183e 0xdbc1bb83ff0912)) (q (w 0x17024a4c45f08e2 0x2bc41d58c198a92 0x162616c3eb095e 0xe946028bf5024e) (w 0x1b54616887309b6 0x19b4359866b0c5a 0x1a9c35886af0d56 0xffc4fc837b014a))) (q (q (w 0x305a359c4890076 0x1c7435986d5873e 0x2b8c36046b38912 0x186460089f9095e) (w 0xffc35980d71016 0x1f3c22f84890076 0x8a4589870e8d67 0x7439081b30436)) (q (w 0x1cbc3598371002a 0x632359c7290e4e 0x78433b81ad0a9e 0xb5420d85f107da) (w 0x26bc2ef81c50446 0x1acc25f8c0d138a 0x122401d83ff12d2 0x1cba359c7cf08be)))) (q (q (q (w 0x30163948b138fe2 0x309601d8c2513f1 0x19dc19f80d717e9 0xf2c1cf83ed0cd6) (w 0x309601d8c250732 0x1604617c4f507e9 0x50c2d98aed143e 0x86c114870f08b2)) (q (w 0x5400e87210366 0x12fc38b8c2506e2 0x1acc3988c0509aa 0x11c41ff84890f9e) (w 0x1166394872708be 0xf2c1cf8acb17e9 0x19dc33585df10e6 0x2de459846b387da))) (q (q (w 0x1acc1b88015003a 0x1cbc25f89c50836 0x122401d83ff1486 0x1ca438d87cf08be) (w 0x2a1c25385188d67 0x1c5c2808331027e 0x1cc43fb872f09aa 0x1c9c22c871f0d66)) (q (w 0x11fc23585d90e36 0x117c23887cf01aa 0x198433b8bf488b3 0x36a359c5230d86) (w 0xb145f54a878c42 0x2fca565c4bf0c92 0x2fb433c4aed858a 0x2f8c33786e58dca))))) (q (q (q (q (w 0x7d41118acb074a 0x5400e81b3035e 0x21c44fc4b7987fe 0x21c6600839f0302) (w 0x2fae1b8839910d1 0x305222cc94908b1 0x132460d4949867e 0x3056263872f17db)) (q (w 0x306e26484c71839 0x30961d2817d0c91 0x1702530ca610cf9 0xc06d4c31855a) (w 0x30ce55f88730c96 0x1ca43978a510e2d 0x294626484c70e36 0x30ce25c83ff1865))) (q (q (w 0x1c7a22ccc1b08b1 0x15d44c24c1f983e 0x21a24c2c5fb04e2 0x30d605c84c109a6) (w 0x9f44c0c0111301 0x30e605c8616986f 0x30ee00880190365 0x30ec111861b1651)) (q (w 0x106c0ff8c35176a 0x2d3c189860b1696 0x117c244803b013a 0x265261ec9690f9e) (w 0x27461d8a87950e 0x25a461e86170076 0xec22c809d0e3e 0x30f63e7845f0912)))) (q (q (q (w 0x1cc261fc5e91839 0x50c5e84c419846 0x1c9c39887170e1e 0x2ed461d81438452) (w 0x134c2608c289887 0x1c7c62187cf0172 0x1ca2614c459187a 0x261617c8a43130a)) (q (w 0x106c2a7827d17ed 0x134425f89c50f9a 0x26140d7803b0e5e 0x2bc5da80110032) (w 0x30a43e7845908de 0x290e22f848904ae 0x1cbc23780af1309 0x11646148a4309aa))) (q (q (w 0xec30b498584ae 0x18325fbc4891487 0x30a61f585e30b2e 0x1f3c5fbc45f17ed) (w 0x25664ac871c987b 0x98a621c21f0cf9 0x229a622c14b059a 0x98413181b30686)) (q (w 0x1ca2623c015003a 0x312e15f8c499036 0x934130825f02a2 0xffc6228c471292) (w 0x117c244803b08e2 0x2d92626c71b0f9e 0xec6268b65817a 0x1c6c3e7845f0912)))))) (q (q (q (q (q (w 0xffc6238948989b 0x28b24a4c471188a 0x187c33e8995059a 0x311c2384c4f8c32) (w 0x220c0bc8c4f017a 0x1c7c4b48c4d01ae 0x122401d89850e36 0x98a623c7cf08be)) (q (w 0x6ca626c14b03b2 0x1a0c5cd4c4f83b6 0x2f2a628c21d0686 0x182430585e30836) (w 0xe7c0c681b098a7 0x1abc338837b0796 0x314c18a8b930cfa 0x31464b4884518a2))) (q (q (w 0x2fac0e483171851 0x1c044fc88710fa6 0x206419f81510296 0x122401d824901ae) (w 0x117c23883ff0f9e 0x2fac58f8aa490e3 0x2d422f836f06d6 0x314e20d85969853)) (q (w 0x179413f860d0302 0x18360e48317049e 0x1b724c2c9850e35 0x1c5a605c1511816) (w 0x206c5f582ff0982 0x1bdc605872906f6 0x122401d833f0d62 0x11c41ff85e90f9e)))) (q (q (q (w 0xafc2fb4c5588be 0x3166126825f18af 0x53c1bb8c4b04c5 0x117c2388c5918aa) (w 0x20640a788709897 0x544237853a90e3 0x15d417f881b0e52 0x315605d8717144a)) (q (w 0x312a62cc32d06c1 0x23c5804c4b98aa 0x7640f181b318ab 0x2b061b78ac098b7) (w 0x1e40a58c5b04b9 0x2cd418c83170cfa 0xdec1f383f915e6 0x18dc54286b11852))) (q (q (w 0x92405a80bd0c32 0x9240a587d29853 0x26146258c4698bb 0x9841268c3c988f) (w 0x117c238815106ee 0x31760a88c5c9897 0x122401d8c510f11 0x117c23883ff0f9e)) (q (w 0xb246064c5184be 0x97c6288c5f897e 0x5440a58c3d049a 0x11c41ff8489029e) (w 0xb6c6064c5188be 0x92c4a48789097e 0x31441308263049a 0xffc3e784890076))))) (q (q (q (q (w 0x1cba3c4c45f08e2 0x1224126825f18be 0x303622f847107fe 0x30944e284c105c5) (w 0x19c43498be30a9e 0x7d4626867d0c3a 0x98c0d781b30496 0xec0a7801504c2)) (q (w 0x11c41ff87cf0912 0x52c6064c5188be 0x314461e824d04c2 0xec5b287890682) (w 0x1e263e7845f0912 0x1f3416d83190cf9 0x317412e872f181b 0x2a1430c87010c1a))) (q (q (w 0x92406b8871017a 0xec62389850f12 0x1e2622f87cf0912 0x1c6a4c2c09d1871) (w 0x106c35e495992b2 0x16e4453860517c2 0x19cc3e58be29873 0x19ce32186470d1e)) (q (w 0x19f4612867117c5 0x19cc06d4c47835e 0x4400c84b9098a 0x122401d8985176a) (w 0x19ce3e7809d08be 0x122401d84c91649 0x2e5a4c2c7cf08be 0x604262860b0836)))) (q (q (q (w 0x30ec0d784b904fa 0x19cc4c280110032 0x117c24487cf08b2 0x1f2443946738f12) (w 0xaa430449858f96 0x7fc30542a98bca 0x24b417181b11726 0x1af4324869b0796)) (q (w 0x131425c8abf1662 0x1a5a5cbc2a9098e 0x2e5c20d83991786 0x93412f89850552) (w 0xec0a7814b187a 0x11c426487cf0912 0x131c62584c50972 0x314461e469788be))) (q (q (w 0x1a5c130824d1292 0x1f3c22f84890076 0x117c244803b16ca 0x7640d646978f9e) (w 0x2526189827d05c6 0x21ec305817918a5 0x9746068949166a 0x1c0434a860d18ba)) (q (w 0x21c405e8a850c32 0x132434b824901ae 0x117c244803b0ce6 0x1eea306c7890f9e) (w 0x173c3df46738b96 0x114c1fa46958ee6 0x185a3c4c4490d2f 0x6ca438c03b029e))))))))) (q (q (q (q (q (q (q (q (w 0x92c5218015150e 0x21c601d887104c2 0x1a34356839906f5 0xffc26d86d30dae) (w 0x252635e86c68daf 0x148a521c399073e 0xdec43986a7074a 0x1b5c2f685c11486)) (q (w 0x10f40474a8787fe 0x179a5cbc1b100b2 0x179e1cc8a430d7a 0x1b025e1cc090dd1) (w 0x310a606c4d1097e 0x2c040d74225844a 0x186433e822503ea 0x2dc61648b70844b))) (q (q (w 0x8b25e7c3e7179d 0x8b621e808b8116 0x6b261ecc550361 0x2f3a462c8c5044a) (w 0x21f43748af30bde 0x2f405d846f0dce 0x185a621ca850db2 0x122401d8c4b813a)) (q (w 0x314e3068c4098a3 0xe7c1f686770319 0x1b1c5e24c558732 0x11c40a883ff17d6) (w 0xe7c22f82491032 0x317e0d383d6978b 0x5e433e4c6190f6 0x27e2632c1ad18c7)))) (q (q (q (w 0x29ca633c47107fe 0xab43714c698302 0x53c40c4c6b895e 0x2f146334c6d817a) (w 0x31b430f845f0e26 0xb044ca8c6498df 0x31c6124825d059a 0x1b8c1fd82b318c1)) (q (w 0x1b6423784af09b6 0x31ac12e4c618176 0x1704606824918c2 0xe6422f8249163e) (w 0x30344af8c08963f 0x5441b78ba10dce 0xcfc37b8399163e 0x3646378c6d0c32))) (q (q (w 0x1b645e74b1f81ae 0x1b45cb4ba1867e 0x10141fd8c3c972f 0x1b440fe8b97972e) (w 0x18a430c8631067e 0x1e45cb4c098c2a 0x18c419f86d11812 0x185431486190c6e)) (q (w 0x8b25cbcaf30302 0xfec045422d80da 0x6ac03c822d080a 0xcfc3688b97112e) (w 0x60434386370c62 0x186432d813315e6 0x80610080788117 0x9240a58c690115))))) (q (q (q (q (w 0x22e05d8ba115e6 0x9740ec8ad50449 0x2bcc0c0808b035a 0x22e05d82491742) (w 0xd3415983110cf9 0x4c436382290b82 0xb440a58b0d18d2 0x8b632d824918e2)) (q (w 0x1b42f08c631879 0x1b1c1f3841d0b82 0x1aec30f8af31526 0xf9e30c8631067e) (w 0x19f2368c6191819 0x6942f0887b03ee 0xe9436383e70b82 0x117c124814b0da2))) (q (q (w 0x2a4e05d861f0c32 0xb6c11288c507cd 0x4cc549825d0592 0x187c22f8249045a) (w 0x310c05d86190cb6 0x31b46378b1f0116 0x307a045c0d901ae 0x187c0838103161a)) (q (w 0x18340458459176a 0x35c06c845f0912 0x2ed426a8c530f9e 0x117c244808b08b2) (w 0xf9e3068c530f9e 0x11641f380b91839 0x18343e784890116 0x1a0a462c45f18a6)))) (q (q (q (w 0x170436585e115ce 0x12fc35f83ed0d1e 0xf5c1fd88c5181a 0x5e400d8c3b0732) (w 0x440d7827b0302 0x22c22c83e70032 0x314c3e7860d0912 0x30ac38f48c588be)) (q (w 0x35446281438286 0x11641f38c3b0172 0x18343e784890116 0xb9a462c45f18a6) (w 0x1b3c15a84410452 0x1bdc37a84b10d36 0x76c2be896707fa 0x192432a8bf887fb))) (q (q (w 0xff425f8bd90bde 0x50c0ed839907ae 0x2df449b895f0b6a 0x5e413e827b118a) (w 0x6461d80b9035e 0x11641f380110036 0x1f3c06a84890116 0x22e306845f18a6)) (q (w 0x9342f38c3104bd 0x50e22f8a4317d6 0x131455f8a8508e2 0xf9e1cc845f0972) (w 0x117c3e784890076 0x148c58443fd898e 0x1a9c35682c1068a 0x106c1bd825f0a26)))))) (q (q (q (q (q (w 0xc12687cb0826 0x122401d88711866 0x131425c87cf08be 0x35c63744b188de) (w 0x12243e784b10076 0x12c623783fd08be 0x179e4fc8c0116bd 0xab42e089850d8d)) (q (w 0x1abc0a5869b05c6 0xdec12f82610d62 0x311a356c003049a 0x9840d7824b03ea) (w 0x179c0a78c6d189a 0x12c435689f91802 0x122401d84c908de 0x12e41fe87cf08be))) (q (q (w 0x9f41a644b1898a 0x2c0463881b104b6 0x18645eb812d0c2e 0xec04e80bd0c3e) (w 0x179e3e7845f0912 0xd1c12e8ba90c2d 0x26545eb824b0582 0x27405e861f0c32)) (q (w 0x179c22f84890076 0x12c423883fd0f9e 0x4bc289434788be 0x21ec03681a7011a) (w 0x31ac15981c704ba 0x312c12485c10dc6 0x1f2c209841d0d8e 0x186432d86310c3e)))) (q (q (q (w 0xff6244803b013a 0x1b8c63582b31755 0x1b1c62582490b82 0xd1c55f87cb07fa) (w 0x27405e8a850c3e 0x12e426284b108e2 0x117c244803b0992 0x14241fa42b38f9e)) (q (w 0x1834159808a868f 0x22a159c08b098e 0x302a159c2b314a2 0xddc126833f0dee) (w 0x98426284c707fb 0x1b9a20ec15108e2 0x1bdc262846f1786 0x1f3c01d841d150a))) (q (q (w 0x1da20ec45f0912 0x107404544b18012 0x107604584c70566 0xad417383490a25) (w 0x1a6c0c6827d0146 0x1bbc37b864d0cda 0x24cc49e89670826 0x14840ed81f50076)) (q (w 0x24dc0d785bd0b6a 0x4400c8bb716fa 0x12e426284c9176a 0x107422c82b30116) (w 0x131c22f84890f9e 0xe840a1408b8116 0x50e2e787728147 0xace1b583a117d5))))) (q (q (q (q (w 0x2f9a173c43311e5 0xcc0d7441d806e 0x107620e848d0072 0xd341a782290261) (w 0x11660a5825b1726 0x1c9c38b813915a5 0x137c23f846b0bb2 0xfb2306c0bb0bcf)) (q (w 0x1fc4394463192be 0x9844af83fc8cdb 0x18c21fec15108e2 0x2a1462084eb09da) (w 0x30140a8841d07fa 0xcfa1fec08b08be 0x9841bb8a7d049a 0x18c60a884710dba))) (q (q (w 0x934356c4191691 0x11c4130863106ee 0x1842318c15108be 0x1b5c369848d01ae) (w 0x29a367c3ff09b6 0x155c36346d381ae 0xfb40bc85c1083e 0x317454786e1178a)) (q (w 0x1c30f8c67067e 0x31b416380ff0da6 0x92412f84ad1522 0x52c22f847107fe) (w 0x35c24646d79032 0x21cc30c80a30dc3 0x1b3c27284e7164e 0x11c425683ff0dae)))) (q (q (q (w 0x117c1248a9118da 0x1b7c5d084f08147 0x170422c84b30d9f 0x31c40a58c690d86) (w 0x186430f8a850176 0x28c05a86110cae 0x31b422f82491522 0xfac1f48a7a88b3)) (q (w 0x2d454280bb0d9e 0xc5c2f282b487d3 0x9240a5825b0fa6 0x2cd430185568967) (w 0x1e462d46d78302 0x170415682e3038a 0x97403cc6d70d86 0xfb41b583f90966))) (q (q (w 0x30a427584ed01d6 0x117c124813307d2 0x1a4c32b8a850176 0x18d400386510c22) (w 0x1b3a156c0b50c2a 0xdae05a8a850176 0xa040c086011591 0xf3c03c43e98506)) (q (w 0x12cc12e83e9090e 0xfec1b5813301d6 0xab425684db179e 0x2a1436c80bb08b2) (w 0x194430886930cae 0x2d430a8635000e 0x2a44636808b0146 0x1e61fe845f0492))))))) (q (q (q (q (q (q (w 0x1e4075c4e5157d 0x2a4404580a3150a 0x1e61fe845f0492 0x5444af84ad09b5) (w 0x3ac54286d90176 0x1e40a88819150a 0x117c1fe82491522 0x18444f640798116)) (q (w 0x934131814f188a 0x26544d940a384be 0x21cc35e864900a2 0x1bbc10e861c81d7) (w 0xcc01c857b0362 0x28c0758419091a 0x53c2dc824b0be2 0xb44622826304be))) (q (q (w 0x27e45f58b488147 0x155a075c45f049a 0x1b6c0be84f111a6 0x1b0434786490d7e) (w 0x155c0d383d4855b 0xdae35886c306f6 0x6ae0d581a7040d 0x1a9c291817d0aad)) (q (w 0xc740d583d506f6 0x13b41b586a30d06 0xab420a8421083e 0xb242f68a870b82) (w 0x3ac130825f0296 0x134405184c709aa 0x28e22f8471095a 0xf540d8821f0881)))) (q (q (q (w 0xe8402886cb02f6 0x3ae439868f0c92 0xdec35786f51545 0x1054246803307aa) (w 0x92c12c80eb0832 0x6ae20e814b0b72 0x155c1bd86af0d8d 0x107c019803907aa)) (q (w 0x3ac2e0848d082a 0x97c16485ed150e 0x28c20e814b0356 0x12b426884c709aa) (w 0x3042051c45f08e2 0x92c16d81f5188e 0x98c0d781b30b7a 0x40a7801504c2))) (q (q (w 0x11c425684d10146 0x1ab460640a388be 0x2f422f841d0c32 0x10042bd40eb816a) (w 0x173c2e587748357 0x106406d848c843f 0x1c1f6864704b3 0x2d405e845f150a)) (q (w 0x134410e8bf0800f 0xd345c984f0863b 0x1af434786db063a 0xc7626884ad098e) (w 0x197434f81311335 0x1bca1f4c6810396 0x2a8a1fec57b0d7e 0x1bd436d84f10bbe))))) (q (q (q (q (w 0x12b426386bd0d1e 0xff42f8445989a2 0x155c10f43fd8b82 0x13b424680390e62) (w 0x1c22c8419083e 0x1344075814b04b6 0x1e404580a3095a 0x3ac318400788be)) (q (w 0x117c0038151083a 0xdaa003c0790116 0x35c20a841f067e 0x2a1c2e0848d055a) (w 0x13440a582c90bda 0x2064256825f098e 0x2a4463684d508e2 0x155a051c45f0492))) (q (q (w 0x7dc61e40eb8302 0x1b4547817910f6 0x184431782490296 0xdac2f6825c86d7) (w 0x3ac36185c10bc2 0x107c1e7822d0266 0x303420c84150842 0x1354263846f09a2)) (q (w 0x195c30c861f150a 0x2a4405180b50c22 0x22c636845f0492 0x21ea051c00700f2) (w 0x1a040bc888103ee 0x2d416482db0c3e 0x28c0a8881904ba 0x1c1248c6d1522)))) (q (q (q (w 0x2fd2003c45f00f2 0x29424688ed0796 0x1c9a03cc37b067e 0x49c5d940a395a6) (w 0x1abc334422d8452 0xe41ea8bff06f6 0x106420a848d0066 0xe4246436b8002)) (q (w 0x19a41d0805117fe 0x41b586bd10e6 0x11663fb871a86d7 0x2cc61a44b38e3e) (w 0x136e2e7875a8167 0x2452278c6010b81 0x944278852381ae 0xeac13d848c89e3))) (q (q (w 0x741b88015035e 0x1b1c27885c1067e 0x6ba317c4ed08be 0x2b7c19f801d002a) (w 0x123401b8bfe8c63 0x198c30a80d902fe 0x16f442a860e8c6b 0x60407585550b1e)) (q (w 0xa140bf833e8caf 0x1a4e189852317fa 0x1be461d82230cf1 0x5e4059859715c2) (w 0xa143eb824f02fe 0xd3a351c3130502 0x2fa083c1070206 0x2ffa356cadf1302)))))) (q (q (q (q (q (w 0x1b3e24680390066 0x1c7236dc3ab0919 0x106436746df8516 0x18e431e868d0cce) (w 0x1b3e0028001017e 0x2cc45218a1515b9 0x2b84246809f0832 0x188412c47d39896)) (q (w 0x2f8c33786750d1e 0x1f4c00180110032 0x2ca430342598d9e 0x170457082771876) (w 0x1afc0bf86ff09e2 0x303432086ad0d7a 0x303c2ef84d509a2 0x22c256800708be))) (q (q (w 0x1f4e2f0892889e3 0x10745e0866715c9 0x117c05f8ae10c7a 0x4fc3934667800e) (w 0x1c5c17b894090ab 0x135438d871f0e3a 0x18ba438c0af000e 0x18be31886b70302)) (q (w 0x1c9c38b81450145 0x137c2ec847f08d6 0x1354263871f0116 0x2456336872f118b) (w 0x18ba494c0e50511 0x303c60686bd06d6 0x13b4275800708be 0x18be26885df0116)))) (q (q (q (w 0x2506246841915b9 0x131c003845f164a 0x2616268808b095a 0x1b9606d86e50c85) (w 0x88c5658419091a 0x26140018c3b043a 0x117c25684d10d9e 0x131c48a80070116)) (q (w 0x2ba44a0498589aa 0x2614263800708be 0x134404584ad09aa 0x17b45a2867c9337) (w 0x19744ca49b3858a 0xff41a785e10262 0x27b613d827d1366 0x6045658419091a))) (q (q (w 0x260410e82230452 0x1354268899b1876 0x131c48a808b08be 0x2a340d64985930a) (w 0xc3c5c9822905aa 0x2ffc4868059062a 0x23b42e0854d0a92 0x199c592809f091a)) (q (w 0x96427686bd0d9e 0x131c26a85df09a2 0x19ac22f800709d6 0x22c4c28c0f0c5a) (w 0x88c5654059922a 0x131c02c8c3b043a 0x2614268808b09da 0x13c202cc4d5122a))))) (q (q (q (q (w 0x26142768059169e 0xd4a02cc9150116 0x1540fd82598262 0x1abc0af837b035a) (w 0x1b1c10e866b0cbe 0xb5435989b30d86 0x962278c5ed0b82 0xc841ea80550352)) (q (w 0x1ac432e869f06f6 0x5f434186810396 0x185c05284f10aae 0x106420a841f091a) (w 0xb54162836b15ba 0x87411483e884b3 0x4c402a837a87d3 0x57c334865d0d5e))) (q (q (w 0x29820afc1ad0362 0xd341aa815f03f6 0x57e1fe85e107d2 0x1540d4813106a9) (w 0x197c357837b07aa 0x17c42bd86f70dea 0x57c2a885570b6a 0xdec5d2813082bf)) (q (w 0x1a7435086a90cba 0x88c1a683550642 0x2940af81c7038a 0x105420f848d0c2e) (w 0x9641b58add0832 0x22c2568471000e 0x16426884d5098e 0x1b920afc91508be)))) (q (q (q (w 0x6cc246821d0446 0xc00e801516f2 0x11c41b584d5098e 0x245402c84ad09a2) (w 0x71622f808b000e 0x96616282d50559 0x6cc156c0550261 0x17c411181e106aa)) (q (w 0x17045218259063a 0x19dc32f86ab00f2 0x303c36088730cd6 0x7140af84ed0bbe) (w 0x12b4238800706d6 0x134426a84c70116 0x1e648a845f00b2 0xb540afc3110d01))) (q (q (w 0x4c44ca8b0d06a6 0x196436380550fa6 0x319c31a861f15c6 0x3ac003836b09aa) (w 0x106424680d7083e 0x12b4238862f15ba 0x22c02c84d1098e 0x71603c845f122a)) (q (w 0x874111822913d9 0x7400a81b3035e 0x107c24680eb038a 0x11c43178add0832) (w 0x134426a84c7095a 0x16448a807908be 0x123202ccc050116 0xb8203cc1b10066)))))))) (q (q (q (q (q (q (q (w 0x309456241c596a2 0x7fc0fd890c84b3 0x177c49581ad05c3 0x2df42908be2863b) (w 0x2fc00080110032 0x94c12c86808643 0x14d42f585790b82 0x17ac48b42598a42)) (q (w 0x215417b836086d7 0x1c6c38f86df063e 0x1c26384d50e6a 0x17c42988258863f) (w 0x94c05281c5091a 0x1a020e2c5210b82 0x6b44bb8b29170a 0x17c4295831d031a))) (q (q (w 0x1234052836b0b82 0x177c00281c51662 0x9520c6c6bd0dfe 0x14c42e085f10556) (w 0x63419f841d0a56 0x177c60786770d36 0xddc1b7831f09da 0x1354268887108e2)) (q (w 0x1c045845f095a 0x5ec03c418d80b2 0x1a3430e89950832 0x2fc57086390c7e) (w 0x9644a5853280f3 0x7ec62a417b8a42 0xc820e2c1ad069a 0x2cc212ac63b0ce2)))) (q (q (q (w 0x96600286bd04b2 0x2941b58b5d0be1 0x177c18e8259091a 0x2944698bb884b3) (w 0x2e4c2e0860704a6 0xdbc12c814d0a56 0x13b435e85df08be 0x22c256805909a2)) (q (w 0x2f4c0e24253800a 0xc742bc85ef15ea 0x2cc435e86ff0a76 0xd4a0e2c4ad09da) (w 0x26540ff81b1055a 0x25ec30382c50c92 0x7140a6894b1726 0x27c246817b1662))) (q (q (w 0x141298471013a 0x1af42ef84c708be 0x12b402c84d109da 0x22c6208c0f0cbe) (w 0xb1433d417b831a 0x14ac29885c10be2 0x11c41bb8619083a 0x177c360817b04aa)) (q (w 0x117c2568c4109da 0x16426880070116 0x2b720bdc4d5031a 0xdbc4b8818d94fe) (w 0x12340c084191662 0x1406b8adf0a46 0x1640bd84d108be 0x71604584ad098e))))) (q (q (q (q (w 0x1344045818d17a9 0x3192129c05902f6 0x15e43e98225844a 0x89212ac6190a4e) (w 0x107412a42258c32 0xb5411242558a62 0x14d42da85f1058a 0xc441034225883a)) (q (w 0x2654210841f02f2 0x186430f8c0d0cfa 0x364349894084b3 0x53429587d304b2) (w 0xddc1b78255044a 0x1640bd84d108be 0x22c25684c7118a 0x263433c4225838a))) (q (q (w 0xd3c09886590c9e 0x94c20c848d04fa 0x2edc4c0821d0452 0x10742de852115c2) (w 0x131c46280070a6e 0x71426a808b095a 0x5ec22f822508e2 0x17bc02c85790bd6)) (q (w 0x252c127807884a7 0x1c2bc82530032 0x22c25688c509a2 0x89423881c509aa) (w 0x5ee02c817b08be 0x24dc16282d500f1 0x894238817b12f6 0x117c25684d5038a)))) (q (q (q (w 0x16426880070116 0x2f7436d4079918a 0x1a020bdc00501ae 0xa140a68bb103ee) (w 0x10745bf848d049e 0x186406c8a9102fe 0x2c9c35e86b702f6 0x307a0bdc4e509c2)) (q (w 0x11c20e2c079000e 0x2df45ee42258166 0x14844d58b7f12d6 0x1e4397425380b2) (w 0x22c2738c4084ab 0xddc1b7817a84b3 0x96402c808b08be 0x24f449b42ad898a))) (q (q (w 0x794172431d976e 0x148c0d3830d0a76 0xc740bd80bf07ae 0x2c3415684710d5a) (w 0x1af4320869b0dea 0x143428784c5157e 0x139427082590992 0x164003808b08be)) (q (w 0x237a0bdc1c500f2 0x9660cd82370b3e 0x1c5c1ba8919004d 0xab639385251796) (w 0x1c3c172c13d143d 0xab426986bd045a 0x16426f845f0e4e 0x13b4256817b00f2)))))) (q (q (q (q (q (w 0x71462081a30116 0x8b6003871b04aa 0x12b41298c270e61 0x1a4a129c08b045a) (w 0x1641bb83751672 0x148c04584ed09d6 0x8b40e282530626 0x2ba400c895e84ab)) (q (w 0x11c435181071796 0xc4c5a7852304aa 0x8b412984eb09da 0x22c22f81c502f6) (w 0x1e03c8059000e 0x90c5c740598e32 0x22e1248a9080f3 0xbd4483417b950a))) (q (q (w 0x4fc39f41c58486 0x58c52d422d826e 0x95601983d484a7 0xcb4156c81106b9) (w 0xd841918810863b 0x2044194431f86ce 0xc7e18f82ed1216 0x21b4190c33d1435)) (q (w 0x5ee22f817a8647 0x572194c94d1505 0x16e412e43e98a62 0x1086146805887fb) (w 0x97458181d70699 0x149e2a6818a89e3 0x17ae16082cd0d01 0x85a2f6c3a10919)))) (q (q (q (w 0x2ec38d4217867a 0x3642f6462d8e2e 0xc8e19185f68bdb 0x1cba317c1390145) (w 0xc8a2f3c5e709aa 0x179e60a85e709be 0x18b231ac1670a81 0x179c38d463f8272)) (q (w 0x190603e80908bcf 0x1c9a327c2f30bed 0x8ec0e94659898e 0x199e0de865d8466) (w 0x186429182b10da5 0x5ec1308471003a 0x195422f808b0492 0x139455f8c230563))) (q (q (w 0x12b426484c5164e 0x74a334c7270bce 0x454087807101e6 0x137c051467b85e6) (w 0x11ac38b81390a16 0x19a633485d908fe 0x1a4e569813f17bd 0x232317c62f0e2d)) (q (w 0x170234fc1df03ae 0x14ac0ae45278a4e 0x184437186610b82 0x3fc16c86d3067e) (w 0x97c238801d058e 0x19a405d84d51032 0x179c620808b0492 0x179e256800708be))))) (q (q (q (q (w 0x74a334c1671645 0x2a0a199c3390666 0x179c39846a38a42 0xab607982ac8bcf) (w 0xda41e383dd0e41 0x104c55f8a851066 0x11fc25285130866 0xe5c285846b0bb2)) (q (w 0xf82354c45f0912 0xf9a1f0c36900d2 0xf8439043e786de 0x1cba1f0c83307ce) (w 0x132438b84c7144e 0x309a356c71f07cf 0x117c0bd8abf0f96 0x1aa4096870f07c2))) (q (q (w 0x12241cb8c1b098e 0x308c35687cf01b2 0x11fc2358059094a 0x142c2f385d908be) (w 0x1aa62c385f287c3 0xcfc2958c6b0b81 0x16cc106886c8a57 0x16142278b0b0bea)) (q (w 0xd1e28283468d5b 0x98412f8acd0a55 0x204025452b88e2 0xd1c191404b8322) (w 0x122401d8b648d67 0x45411882f28d9f 0x114622880730132 0x10be0328395085d)))) (q (q (q (w 0x1c5a1a8c94f06a1 0x135431746258c4a 0x14042ec847f08d6 0x1cba317c3e10e4e) (w 0x140438d862f0646 0xc8a317c3e10e4e 0xacc11246db8a02 0x896260845f0732)) (q (w 0x1c9a260c01d18cd 0x14c463346e387c2 0x93400e82b30be2 0x97c13184710b72) (w 0x1302372c4bf08be 0x130623882610a56 0x1a02295c2cd1641 0x1a4a39acb030582))) (q (q (w 0x1764235847f0a02 0x20441b146938dc6 0x130239fc2eb01e6 0x1c5c31684d5044a) (w 0x140408f82170e7e 0x35c42a83310912 0x22c38f87cf01aa 0x179c22f86930492)) (q (w 0x1b8c317825707c2 0x11ac051421780b2 0x14041f085d908fe 0x92442287170272) (w 0x18bc10b8c230dc6 0xf860468130842f 0x1cc2260c2cf1515 0x13243a34217842e))))))) (q (q (q (q (q (q (w 0xbcc47481d28bcf 0x7ec0c542f383e6 0x1a4e56f85230c5f 0x1c7c39789570bed) (w 0x1b8e26384c90e36 0x16439388550389 0xc72371c71f0dc6 0x584135431d81e6)) (q (w 0xc7618e810e8e7f 0x2012371c6e30e35 0x1b8e371871b000e 0x149a438c1951251) (w 0xa0414186010632 0x17042a486c68a4f 0xaa45f982af06d6 0x20aa157c5df0c0a))) (q (q (w 0xc0c1b5c86d0666 0x231609f831e8607 0xcb248aca430b81 0x204448349178472) (w 0x62a494c2fd05da 0x19dc4c8493783fe 0x7fc01e893d8316 0x12343eb82850a9e)) (q (w 0x85c18984ed08be 0x441e947d7800e 0x2caa4a0c37108e2 0x7fc49e494f86e2) (w 0x182c5a5841b0a9e 0x122401d80070626 0x24f610b87cf08be 0x298c4518a0506d5)))) (q (q (q (w 0x139c393436b956a 0x1c2c0064957842e 0x1c7407280e100b2 0x56a385c71d0842) (w 0x148429b85330032 0x27320adc7290e56 0x135438b813911fe 0x1084385895709be)) (q (w 0x384006470b8e3a 0xdae1b5872e92e3 0xdaa4bdc1d706a9 0x164385871d0842) (w 0x1cac4b686a28e17 0x2ca451646a38e52 0x56c29d85450bde 0x76c516415b8e52))) (q (q (w 0x26062ef82d50be2 0x9c24c2c5931595 0x1f4c57a81f3113a 0x14940b389850d8e) (w 0x2e400c871702b6 0x164003845f0036 0xcfc335890d09ce 0x3641898523181e)) (q (w 0x134435e86ff0fae 0x1c2c4c084ed09d6 0x1ca205cc2170dc6 0xda40adc3770c6a) (w 0x303c19f80b908e2 0xc4c291805908be 0x1b8c3eb80d9042e 0xdd433640b98e16))))) (q (q (q (q (w 0x1b1e00d833f07da 0xecc030804b0575 0x1c841fa800d0106 0x43c1e780f501e2) (w 0xc141fb83fb001e 0x1c5c5e58ae90272 0xd042fe86c70166 0x13ac27384df00b2)) (q (w 0x148c13a895709da 0x36424380d50626 0x1f5c05c872f042e 0x19b2025c70b0dc6) (w 0xffc1f6833f06ee 0x2e4397804b08e2 0xc4c29187d701b2 0x13ac371845f0e16))) (q (q (w 0x1cfa025c21709da 0x4e447f8333113a 0x1c5c210887101ca 0x1354393871d0c4a) (w 0x20e10b84e709be 0xbc4436818f0ccd 0x34c0b280211046 0xfb438e833f0136)) (q (w 0x2e618186688043 0xddc06987290152 0x1caa069c46b001e 0x13ac01085d3074e) (w 0x11ac246871d09da 0x39638e80d308be 0x121c2e980b90d45 0x1cbc21080e501aa)))) (q (q (q (w 0x1af433a80070e3a 0x3e410b84ed09d6 0xffc27380831796 0x2bc23884ed09d6) (w 0xcfa041c21708be 0x1f5c29180d902b6 0xffc1f680830626 0x12c057847106d2)) (q (w 0x13ac02c86e308be 0x1dda025c21709da 0x191460640838fe2 0x117c244803b01b6) (w 0x80c2cb40b98f9e 0x177c25f891481cb 0x27405c415b88be 0x2e63e7845f08e2))) (q (q (w 0x2a9215dcc170e39 0xe7c15d42f18d86 0xc0e025845f0912 0x12244e2841b0171) (w 0xdaa05cc21708be 0xece22f8471015e 0xeca351c52112d5 0x2e402c871d0842)) (q (w 0x29461c40b98096 0x12fc59885490b82 0x177c4e284d10836 0x1f3c22f84890076) (w 0xdac02c43b3842e 0x1c7402583030766 0x34c18286688d8f 0x1c741bb872f0e52)))))) (q (q (q (q (w 0xecc5fb80590d8e 0x2e402587cf0606 0x274c210808281a7 0x1c5fb837701a6) (w 0x12c18183b30f9e 0x178c01040838172 0x19b429085c1104a 0xaec210836b074a)) (q (w 0xc052871d0e5e 0xec02c846b0106 0xecc3e7845f0912 0x85c1ff804b0606) (w 0x1b8c025893d0172 0x25f40cb40218e36 0xe9c0338bcd0e56 0x384246800d072e))) (q (q (w 0x12e018847f01aa 0x2432041c1e104b9 0x2ca41a640b99726 0x139c30640d38c0e) (w 0x117c23882170042 0x1cbc462871e81c3 0xc0e224851a832f 0x98c2f881e102b9)) (q (w 0xab408f436b85a2 0xab6195811f85d6 0xcc093844107a9 0x3bc0ef848d0212) (w 0x92c0ae894f0566 0xb3c4228263049a 0x139c010800708be 0x194434786cb08de)))) (q (q (w 0xffc1f6866b0d22 0xdc410b84ed09d6 0x24ac1a640ef86de 0x304c5c98af50213) (w 0xacc126815a83bf 0x90c448415b86de 0xcac47f811e8567 0x35438b871f0272)) (w 0xdbc0ad836b091a 0x134427584df06e2 0x19ac22f84d50bbe 0x8fc46f181e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,544992735355641897),(15,7674638256168252850309),(16,544992735355641908),(17,828759099802173573),(19,76472970819332340091953300),(20,68916630931832554942365853),(36,1035941177416278183),(37,41210368237875879346842561471136284679),(44,756671264831758421),(50,62871559003799854209179781),(60,106115154387104),(65,490925348289396781),(66,68010157747887788702957702),(69,391858251249393671),(81,9150584977339186413664),(85,108312298430598),(86,118209647976595),(89,382848851226304518),(92,14905541237436853002284),(105,906210496653136089734894305340),(112,4464580492431599509572),(113,972895730703843460),(114,1648378493358686271),(117,4058752127206894788649),(119,2454429082285221812557169916649501),(128,292768063861006357),(131,35738288889877),(132,4686022469615054454831),(143,20554418692638862208281784237940940249772042133544),(160,7121298999746992775313),(161,140203034181686),(173,21104029957141500285384804393997082677),(175,14905261980171605827628),(181,828761848849604741),(189,15089828512194930057237),(196,17531416839961858464342022),(198,237713202851774116047855476780),(203,8301863596117390753856),(213,1639370194458026028),(226,8301904129064598577312),(229,220455974060076),(231,8412562077158187901096),(239,4504923413818357405654494770868157288370577428),(244,76472970675218802156044448),(246,1013428127551529110),(247,1031432078888337540),(254,30239925592079),(256,1216014784571498502),(265,1139516820946346144),(267,567520080482197589),(271,17113595958),(274,26297272851912522580770822),(275,1825617434191872281639170223775790),(278,106113677393948),(286,106115490054289),(287,12953534641),(297,125907236135081),(298,3837283095438648598535),(300,127005875363985),(327,136901613240372),(340,69825297096763),(342,4503172832483174985225575213539478),(343,8194407954427653558041739740569659),(344,1012754941343843609981309329436),(345,106115221495965),(349,835638),(368,69827377356839),(370,15101313169),(371,7711207437308577259537),(372,1031430430090764457),(373,106115557081245),(376,123315119533109041726898226),(377,9334827208404408369199),(378,869295895300382880),(385,123709957988512),(398,477901681466855204862767112340),(399,9334921797192467685536),(400,17114579119),(401,140204712902837),(403,1148524020201070752),(404,727940178971584252433408524311),(406,12953575596),(407,69825297276990),(409,12819292332),(415,224851335888900),(419,17114587340),(424,257522661737749244834262409248),(450,959377234770149510),(471,981902929958609095),(477,127008023109777),(478,999917878962151559),(480,69827377856572),(496,5841571674519511303467430418939912),(499,12952805461),(500,88255606532848564664836100),(502,224306412503116),(510,67623992074276),(516,1135037963283333292),(526,3837314625581896466439),(529,69824827482127),(530,38387453479846891496267846),(531,8781690625512057389190),(532,123709555335328),(534,72241804197143180798927044),(535,2564896070910802830282478929205634608638599304),(543,1513259508011958288),(552,5131957245894737778965655049085064),(556,16980123700),(560,3136320334185749331972),(572,1031443076219478164),(600,918828891648401543),(601,16979066932),(608,25692219610256156664193030),(620,3542180232303420735516),(621,140199812579380),(625,1783495277937418316),(632,2028401911310838193864330094723078),(655,1013427027637182621),(657,47832917008403),(659,48851704946348715154568486831868002310),(661,454899300049502253),(681,468430992672546863),(708,139103590523076),(755,1144000075715584085),(757,1819489987679658030),(758,391858252457369607),(776,213856219611140),(777,47834460635158),(778,216055242866692),(779,243207025469734916),(780,218254266122244),(781,201764276387884),(782,213858904293420),(783,222652312633348),(784,3318039),(785,103916332499109),(786,99515802632220),(789,3252489),(790,98966516178965),(791,10847144917140509089798),(792,1012666387416795292665098059782),(793,3350797),(794,125907236200617),(797,3252501),(799,1013408883010084885),(800,6494042131851214160008),(802,3252503),(804,3320765255823988736044),(805,3350807),(806,3186971),(807,16979968157),(809,3318043),(810,3350811),(811,77077211823232327721869353),(812,15033409621),(814,12483698857),(815,3350817),(817,3219749),(818,3252517),(819,837762450564874376),(820,1031427681043259561),(821,3350821),(822,2072676),(824,3252519),(825,140203034198116),(827,3350823),(828,216057927548972),(829,9334836215603663110289),(830,217707194990636),(831,14757656497436332810258),(832,222105241501740),(833,224854020571180),(834,167679415926828),(836,3350833),(837,17531416866987303042596868),(838,213861052039244),(839,216060075294796),(840,220458121805900),(841,88859811269309687924940806),(842,125352782102582),(843,123709689569486),(845,3350845),(847,2951681734118866010120),(849,468430992874053709),(850,1139531116745236680),(852,2072749),(853,3252549),(854,139101979877557),(855,3318085),(857,140204712755381),(859,3252551),(860,3318087),(862,222657145061452),(863,218259904036963),(864,217709342736460),(865,224307217989731),(866,216060880781411),(868,3542180230654153293840),(870,3285329),(871,232759024658543927256024277013),(872,4612068867277875888132),(873,26297162090371741957390355),(874,100611153010759),(875,314468205850253729818286137385),(877,140204712927413),(878,3984965149811403989012),(879,106115288703030),(880,391858252256043027),(882,309511307094187968002403762182),(883,3984965149812410720297),(884,3837377668281373466665),(888,1026930674324283433),(893,1783494729120989230),(894,18135842856281024290144260),(897,1031425481885687956),(898,32946549349750620708782124),(899,2109620692289712716710386317246500),(900,14647138180724011745284),(902,123709958062287),(904,8486529173794392449040),(905,454893802491289620),(922,67128042189046841967775577988491526150),(936,9371909852130196578344),(964,15101280465),(996,463922444504809545),(997,463924093772251215),(998,69827377741886),(999,51682885672982),(1000,463922444504735766),(1001,563003834994483255),(1002,14295400517),(1004,123710025089228),(1005,15101321420),(1006,51682885394454),(1007,34088551882774),(1008,869294245496037512),(1009,972894630990553221),(1010,1134995625105686592),(1011,495453140528439366),(1012,119305065365576),(1013,119305065463880),(1014,1116981226327769152),(1015,51682885673030),(1016,2072805),(1017,192970331111500),(1018,123709958062281),(1019,16980123829),(1020,16980025517),(1021,140200551858348),(1022,101709120978984),(1023,101712879157288),(1024,572017632124526614),(1025,869299194305118377),(1026,101716972797992),(1027,118761551667401),(1028,123709488177287),(1029,572024229194113079),(1030,136903694655657),(1031,32989040255012),(1032,106115355779241),(1033,972894631259349140),(1034,869298094524932256),(1035,123709555286176),(1036,30240126828564),(1037,16980418748),(1038,959366236432547972),(1039,6936804533563641110676),(1040,572008835561603134),(1042,16980025501),(1043,16980222140),(1044,1139511872942481556),(1045,7010591510958125162646),(1046,16912228437),(1047,869295894495002760),(1048,16980082797),(1049,47834460618772),(1050,69825498669118),(1051,46733808001044),(1052,1144045712428294318),(1053,130855844028613),(1054,463926292795432998),(1055,139102180974761),(1056,572008835561537558),(1057,869295894495019144),(1058,382841706011574301),(1059,454896551270359060),(1060,117110136283270),(1061,32989040254996),(1062,571992890495336480),(1063,571992890495352870),(1064,125908377215140),(1065,972894631259349128),(1066,12953329760),(1067,572010484829143110),(1068,201766424133708),(1069,4095636601008770613294),(1070,887266306565939270),(1071,572008834085085206),(1072,38387195238940657437827113),(1073,292763116058705949),(1074,436900845800923153),(1075,109960826789897),(1076,3320765255821304053764),(1077,2140029502323630850052),(1078,139100905971886),(1079,1067421839351357493),(1080,855785096552456327),(1081,30226466255621554296102916),(1082,554002134774620196),(1083,572010484829167686),(1084,14899962013),(1085,34088551882790),(1086,3837386693623106936873),(1087,846777897163399315),(1088,3837377660034230853670),(1089,571992890495377446),(1090,14228103265),(1091,69822679752751),(1092,97311141625888),(1093,3726625148993387438100),(1094,12953329692),(1095,1135037963283595468),(1096,106115221553309),(1097,1040433780048076967),(1098,67623992074260),(1099,3837386668333064380454),(1100,554002134774620228),(1101,125908377215124),(1102,103915996954781),(1103,17114554525),(1104,16980418724),(1105,101167217877140),(1106,108307600261140),(1107,69825297104947),(1108,30240126844950),(1109,14497259541),(1110,391851654179504150),(1111,125908376912005),(1112,846764701413179539),(1113,572010484829044787),(1114,7674624745369370738828),(1115,117110270566547),(1116,986391683225854100),(1117,562996686222671901),(1118,292766963879641105),(1119,1013428127618637984),(1120,118761550553109),(1121,486445941139071012),(1122,9335065917328413089961),(1123,4058752127208035762198),(1124,125908041703600),(1125,7674638264415596716168),(1126,106115691372716),(1127,1067410293204492356),(1128,1013428677173125280),(1129,38387490413869084560539692),(1130,3837386689776091471910),(1131,1013428676904648840),(1132,136904298799288),(1133,106115557138609),(1134,106115490054304),(1135,8781474434586324025489),(1136,468430991934283783),(1137,104466222637213),(1138,7858979565326503264292),(1139,846777897163235461),(1140,846779545021554836),(1141,1035937876733272169),(1142,463918595878494230),(1143,1148524019664003133),(1144,130856984846512),(1145,3837283095438514528273),(1146,106115154485408),(1147,4058752127208035786790),(1148,62871559003799854209187985),(1149,495453140528439334),(1150,828762946816958503),(1151,8191183131675536392342),(1152,544992186539229222),(1153,495452590638030889),(1154,1013428676904665224),(1155,1013416031379914924),(1156,15369609417),(1157,139101174472878),(1158,69827377872958),(1159,8523409190730717003911),(1160,14698602653),(1161,25994192765705135744663556),(1163,106115691323561),(1164,81919321194564),(1165,45633893752854),(1166,37479061866046405432672284),(1167,37478951172067865758367772),(1168,118761551470749),(1169,14967038156),(1170,247725470047715335),(1171,1148524020469465248),(1172,9335065917328748642473),(1173,69827176046639),(1174,69825296998447),(1175,1148524020469465245),(1176,4575283472122610548780),(1177,4575283472122610548785),(1178,2361444477154332344336),(1179,10847185470977632165894),(1180,3320778767723590647824),(1181,69822948237350),(1182,36573843389496063555018807),(1183,25390246441303524251942918),(1184,3837305618384789487621),(1185,19042574141505591390339090),(1186,3837386676580274069545),(1187,247725470584791078),(1188,3763586205431351590988),(1189,4612176966317611827237),(1190,468430992672219143),(1191,27203967239142594794635270),(1192,486445941273698340),(1193,3837386691975651647561),(1194,3837386691975785865248),(1195,8264686337757771653205),(1196,1139516818529370164),(1197,486445941273698372),(1198,9334921796642577686697),(1199,57181383270436),(1200,139104127295679),(1201,558506283218092081),(1202,200664764760108),(1203,37480722140567033904218156),(1204,69825297129531),(1206,544992186538844167),(1207,2072685),(1208,100615448477828),(1209,572024229194244175),(1210,572024229395554336),(1211,563007134804353069),(1212,572025876515348512),(1213,292766964148117536),(1215,9335079425378516115624),(1217,117111143178397),(1219,1783486482179801134),(1220,572024229395554366),(1221,69826370846779),(1223,4021840617514677665836),(1225,1139521219596877969),(1226,1819489987478298665),(1227,571992890025566240),(1228,869298094457921712),(1230,4648863265240792809516),(1231,292764215503224849),(1232,562985691509088288),(1233,314465183056012789434441646124),(1234,468430992873914404),(1235,959372835784401053),(1236,33551454981417354465230854),(1237,463926292258414633),(1238,118761551470739),(1239,572025878461554743),(1240,139100704645294),(1242,1824027674583752780),(1243,14942434723934132338750),(1244,572024777003687974),(1245,436900846203641888),(1246,562985691710226461),(1247,972891882211819653),(1248,68916741666351189388239046),(1249,16979435581),(1250,69827377872990),(1251,1148556458747240655),(1252,7564011834922329342097),(1253,2072781),(1255,959367887847800989),(1256,3837359659931050475552),(1258,562985690770808864),(1259,31435871794158843363450912),(1260,4612154448320548937801),(1261,1067478469435760772),(1262,3837386682078973206596),(1263,2990405),(1264,463906499438460975),(1265,463901001544548359),(1266,468430992672694351),(1267,1765480330611507246),(1268,292766964148076561),(1269,563017030878896181),(1271,4021840609816753848364),(1272,136903493492920),(1273,8302034751047723458720),(1274,1013428677307343008),(1275,4464575992129231691817),(1277,3732416484562157569832648654241855),(1278,3732416491514292810961997271851081),(1279,15369412781),(1280,463922444504834121),(1281,100615448576132),(1283,4575283472122610548773),(1284,3837386693624247951396),(1285,125908578640073),(1286,123709488275604),(1287,129757473218736),(1288,1013431976446206112),(1289,1013431976379097248),(1291,14497259653),(1292,463901001544704022),(1293,140202632265903),(1294,123709958054089),(1295,123709957603473),(1296,549493036112338997),(1297,4686035998557220560949),(1298,139104060186781),(1299,16980123805),(1300,140203706294462),(1301,17114456254),(1302,571992890830938160),(1303,571992890830938144),(1304,136904298897556),(1305,436884902143926289),(1306,1013431975909269661),(1307,123709555318944),(1308,123709958062237),(1309,4686035998007800373303),(1310,118211795853513),(1311,562980193548083220),(1312,8191286718314249896071),(1314,292766964349378577),(1315,123709756727450),(1316,140202833830042),(1317,571992890495352854),(1318,562985691106394148),(1319,7563957791726800871560),(1321,140201625723056),(1322,81917643251765),(1323,8523368653936427344008),(1324,436884902144081949),(1326,1139467887108177988),(1327,1013428677374115935),(1329,846777347407683732),(1330,1031424932129874068),(1331,1031443625974988949),(1332,562985691710398496),(1333,71637267500358471861739718),(1334,423386197419933718),(1335,1148517422460141725),(1336,1148517422661345425),(1337,2089249138005804045390101610545156),(1338,1031427681110368425),(1339,1040432680737775752),(1340,7674633757517434462344),(1342,224307687710798),(1343,38386715538020300621275180),(1344,887308094182588581),(1346,1842018980395655174),(1348,16980107438),(1349,3136257273893818130438),(1351,16617114660564635238629881849370001412),(1354,4685909891719199383574),(1355,572010484829167638),(1356,959367338091946117),(1357,828762948495523990),(1358,140200484135007),(1359,1067469673342738564),(1360,572025879535558743),(1363,37480021200333676290342940),(1364,123709353959584),(1365,4685909891720273322016),(1366,114905475432480),(1367,139103322087600),(1368,139103590424733),(1369,139101979811997),(1371,544996034964398118),(1372,123709353959572),(1373,544994935452770340),(1374,1035953266741813289),(1375,224306882322510),(1376,76469022657601429519638569),(1377,31435871794153345201283110),(1379,463926290647785513),(1382,454892702778163205),(1383,139101979844796),(1384,3800484190580187258921),(1386,33539064520742),(1387,4058752127208975425609),(1388,7858979565325093773382),(1389,123709958037705),(1391,47832447107091),(1397,123709957972128),(1398,68726725025851),(1399,10256777048639016419346),(1400,69826371084375),(1402,38386900045993434027507756),(1403,4464566973385440542788),(1404,53332622811168),(1405,30829305680793252013326340),(1406,191870819483724),(1407,2039862),(1409,247606143699950350403966746630),(1410,572017631654699070),(1411,572017632325853246),(1415,3837359664329499680836),(1416,572013781216305199),(1417,1876092),(1418,454892702778335252),(1419,8781690619463803961513),(1420,38388006841631757058891829),(1421,299614134230816775455837233205),(1422,572004986935435337),(1424,454896551270432813),(1427,1783478785128718412),(1428,1648378493358686257),(1430,572025878663061566),(1431,963883583378350217),(1432,30830929165428868883472390),(1433,4095641109555126394930),(1434,463904850171043881),(1435,3837386668332997222408),(1437,27204041026120537960800260),(1438,3800484172986658979881),(1439,4095636594410358423596),(1440,1062975418221822120),(1441,549493036447842323),(1443,423386199232012307),(1445,572008833883758630),(1446,1328595429071634469),(1447,38387232159450402621153321),(1448,468429893160902701),(1449,1842007985816510510),(1450,4685936917166730846270),(1451,4686035980413466746928),(1452,31131795439656287464644612),(1453,38387232159441056772317225),(1456,31435871762645741338026025),(1457,161082346160172),(1458,3136189716049103593478),(1459,314474553005990655442641436716),(1460,454896551270432809),(1461,3837377684774920200197),(1462,454910297112125460),(1463,103907406004244),(1464,68723436593188),(1465,572024229798355023),(1466,1013428127954239648),(1467,572013783632502857),(1469,3837377666631099293704),(1471,4464575992130506661895),(1472,468429893161033801),(1473,69826370871355),(1475,143617668984422448746939432964),(1476,68726724976693),(1477,27203708975711765798461486),(1478,108307734503444),(1480,30829748429675369062522886),(1481,1819524072808636460),(1482,4685972948712528855103),(1484,982955826473883111824445194263),(1485,15053115172981817532478),(1486,31435871731112846626840617),(1487,270245118056210477),(1489,554003234286264358),(1491,14647106637931078631428),(1494,2398355985748178935849),(1495,14647097629632178044934),(1501,15089828495700107870212),(1502,463918595878076423),(1503,391859901523107847),(1507,572025878461669447),(1508,572025877991931983),(1509,4575224925327454732316),(1511,1567320846488952860),(1512,140202833346705),(1516,1837537373148790860),(1517,563017030409134125),(1520,14905252968024146075666),(1522,105011884302446),(1524,74961702850856957379092637),(1526,139100368412757),(1527,117270416639039205540323372),(1533,572024230267854903),(1537,122106193546838133239447581),(1539,3726535066004918345748),(1542,217711691604046),(1543,15053115190025522962517),(1545,454899300049461268),(1547,1499238),(1548,4501505510174121058354),(1552,1892406),(1553,2089014),(1555,2089062),(1558,6612379995066695543833024111460358),(1559,1148541615004565708),(1563,31434395847454166983286789),(1565,468400752277233669),(1567,16978968604),(1568,1032246),(1570,292763115857453076),(1572,16980082788),(1573,243207025671061508),(1575,4021858607171692167176),(1576,28412966863737468869582852),(1579,2072637),(1580,869298094524956832),(1583,31435023117832311015792677),(1587,247613700556333164107648778244),(1590,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752634,get4 s2752634 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752634 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb44390804b0dc9 0x123401085d908d6 0x1c5a025c45f01aa 0x12c26a871f0566) (w 0x85c010811f08de 0x741f4404b800e 0xb442f8826303c2 0x1c5c156871e823f)) (q (w 0x135426f804b11fe 0x303c335846f023e 0x85c01080e10bbe 0x4e439b404b800e) (w 0x1354025813f055b 0x303c335846f023e 0x8407082170bbe 0x85c2738727000e))) (q (q (w 0x1c08f87fc8097 0x177c607866b0042 0x11bc02580e1042e 0x77c1bd404b81c2) (w 0x98c2dc824b003a 0x8407782cf108a 0x1a3435386bd08de 0x85c27584ed07fe)) (q (w 0x1c9c3fe819681df 0x1c1ff8bcb01de 0x85c27684eb09ce 0x12e38e804b01c2) (w 0x139c1ff80ef1795 0x38610b84ed09d6 0x1b42025c04b00b1 0x3be23880b5017a)))) (q (q (q (w 0x1a74157811f0635 0x303434786bd0cca 0x177c268846f097e 0x271420d80ef0406) (w 0x1f3c22f84890076 0x8410b80070f9a 0x1b3c238411f8096 0x12c010845f0f9e)) (q (w 0x77e01d84c0832f 0xafc05188270fb5 0x1cbc38b8a8b0272 0x142c2ec847f08d6) (w 0x122401081df0076 0x28e02587cf08be 0x231428587e500f1 0x47c051871f0522))) (q (q (w 0x5d40dd4079832e 0x234c30540a38046 0xb3454541df9726 0xe941ff86bd03be) (w 0x1b5424441df8076 0xd1454542af88be 0x104c20d85130c16 0x1c9c25c81df1662)) (q (w 0x122401d83ff12d2 0x200a0efc7cf08be 0xa44195882b1216 0xdae06a87b90f02) (w 0x1dec12182911121 0x494556437b8e72 0x2894109857f14d6 0xdec38f872f0e2e))))) (q (q (q (q (w 0x12241cb836b0992 0x47c0ef87cf08be 0x11fc2528217055e 0x65c03c846b0bb2) (w 0x1c7c14880210096 0x840cb82af03be 0x1c7410b804b00f2 0x1e622285a48097)) (q (w 0x134407784bf02b5 0x16208fc45f163a 0x2c6c590404b8096 0x19e453e85c10d86) (w 0x19dc0fd8601062e 0x149c14182810cde 0x92422f8487073e 0xfec1e7405989da))) (q (q (w 0xcfc4a783ed02b7 0x164246894101ae 0x12c22f808b000e 0x85c27684eb0042) (w 0x17042a683aa80b3 0xa0433a86010d72 0x13b424385270506 0x7f41f08352832f)) (q (w 0x1cd20efc313110e 0x62c35184f1059a 0x189c337805b03be 0x187c1fd84050cb6) (w 0x2f2c30c86110c2a 0x220c23880ef017a 0x77e12488450626 0x77c0708b191515)))) (q (q (q (w 0x123406b84ed09d6 0x9240458059032e 0x117c0108007042e 0x7443440e18096) (w 0x77e238826107fe 0x2e6c57883190b2d 0x182a157c7011796 0x2e7a1b5c87b126e)) (q (w 0x80433e808f03b2 0x15c1b58319062e 0xabc1fd840507ae 0x196c313866f0266) (w 0x186430886150c6e 0x1c23880bd02f6 0xe7c58e893d0492 0x1fbc1128217023e))) (q (q (w 0x1f3c06b845f0116 0xbc2047c04b0042 0xdc41b7894f067e 0x85c58e839f011e) (w 0x1fbc22f808b0492 0x12c01087cf01ae 0x19f418c8b9a811f 0x740ee833f0c32)) (q (w 0x2a2c130811f8552 0x18b2099c46f07fe 0x77c100c46b17d2 0x123407080d70e3e) (w 0x13ac2768059032e 0x1c2ec847f09be 0x22c1248257042e 0x142c010804b08be)))))) (q (q (q (q (q (w 0x271420d80ee80b3 0x8041fb87da81c3 0x30b40708bcf1796 0x2ec0bd86bb0db2) (w 0x95c2ec847f08e2 0x142c22f808b0492 0x1c7c06b81330fde 0x1fbc49e87cf011e)) (q (w 0x22c124850b00b2 0x12c010821708be 0x1b02070c95700b3 0x2afc26284b90562) (w 0x22c58e8225011e 0x35c3f7821708be 0x23e02580210f9e 0x98412f83ff023d))) (q (q (w 0x23208fc24908e2 0x972099c1e303b2 0x19f409781330d3e 0x108c18c83170a26) (w 0x131455f8b9b0826 0x1c9c32d87ef0492 0x1864308862700b6 0x47c05d80bd02f6)) (q (w 0x24f43e780d7011e 0x1c02c80e10fde 0x8410b845f0116 0xc5c33e40078096) (w 0xa5c09f81c48043 0x166003872c8097 0x207c18e408f8b92 0x13fc18140e185ee)))) (q (q (q (w 0x4ce282860e823f 0x70c104886d14e9 0x137c3e4417b837e 0x71654f853e832f) (w 0x5ea0efc45f16d9 0x77c390417b82ce 0x78e13780af0e52 0x17140a48a090e55)) (q (w 0x1ca402c81e30e42 0x14fc0168a9e83c7 0x59c381802d8a82 0x9ba10bc46b0403) (w 0x85c0f14225805a 0x85e02c88d903c7 0x10242d883db0fc1 0x26bc38f8243101a))) (q (q (w 0x78c2738aa10b1e 0x1cbc047871d00b2 0x1cc2157c2170e4e 0x16415782b18b86) (w 0x13244148716855f 0x2fb415742f1815e 0x11c210bc2170e4e 0x196439742af86ee)) (q (w 0xc7602c81e311b2 0x18941bdc4c90e4d 0x5ec03088d90e06 0x1640f18217063a) (w 0x7ac1b3417b8e36 0x1cb20f1c13f120e 0x5ee003817b0536 0x1c6a10bc169071d))))) (q (q (q (q (w 0x13b4244417b82f6 0xe042a1431d874a 0xcdc32e43ab8b02 0x80614d82008767) (w 0xfa61af89610be9 0xbac17d85a30811 0xd842c5832c85f7 0x101609f89290bea)) (q (w 0x26ba210c2491495 0x364077842389da 0x422077c36f08be 0xda448c4109862a) (w 0x121e2c7855a8883 0x13c2252c3a110d1 0xc4c21080d901ae 0x1552260c24905a2))) (q (q (w 0x1922278c3d3006a 0x1302293c4d1097e 0x1c7438f842101de 0x205a077c17b0346) (w 0x3bc260c7210fd6 0x11c2077c50b000e 0x128c40b458b929e 0x1cc404780ee8b4b)) (q (w 0x23c2e18058811f 0x3be2518a10811f 0x23c26a81390e2d 0x1341cb83de811f) (w 0x23e047872e8c03 0x1962306c0f50219 0x1c5a047c72f011e 0x224438b462789aa)))) (q (q (q (w 0x172438e82491176 0x23c0bd8243053a 0x121a047c72f00b2 0x742384487872e) (w 0x198231bc26118ce 0x57425c80ed0c9a 0x35c05382cd0582 0x18dc12f82610006)) (q (w 0x193622f84c90492 0x97c13082cd02b9 0x19ae1cb87ee8ca3 0x117c55f831d06d5) (w 0x19bc54283130346 0x2f454b80d90c2a 0x5721b5c17b016a 0xc340af467596c6))) (q (q (w 0x19de14888c482bf 0x1c7234fc1dd1239 0x12c2351c5c90842 0x17dc042810d060e) (w 0x47c50f83f501ea 0xfdc39387170272 0x35406c8a8507da 0x137c05d80af0d46)) (q (w 0x172438e84eb09da 0x1640bd84e7011e 0x1714500872a810b 0x1c82086c059010a) (w 0x1c5c09c810d0b4a 0x5ec05d80590e4e 0x17241b5871c821b 0x216086808500b2))))))) (q (q (q (q (q (q (w 0x162a086c7eb0bb9 0x13ac21080d901ae 0x2140bd845f09da 0xc1e02c85c90e3a) (w 0xdc41b7833f0d85 0xdae2f184710b82 0xdac2c583990fdd 0x35c06c808508be)) (q (w 0x28040bd82490f9e 0xc1c02c85c90e3a 0x4e44228716860f 0xe52077c4df01de) (w 0x6dc0dc88a1155e 0x115c48289bf07ba 0x92407781b98cd6 0x1fac390871d0bba))) (q (q (w 0x1c23585c90e4e 0xc1c047805902f6 0xdae57f8058811f 0x215c19f84e71735) (w 0x18dc157883306ea 0x364189824908be 0xc1c1b58a9701ae 0x23e042817b011e)) (q (w 0x5ee1b7852114b9 0x23e04782b100b1 0xacc157c4c90e2d 0x68c3ff871f0567) (w 0x1ffc08643078bb2 0xe562ec81a306d7 0x1cac0bd84050e51 0x1ffc38f87270b8a)))) (q (q (q (w 0xc1c1ca85d90346 0x224448b836082f7 0x24a440a4307826e 0x2d340c54395827e) (w 0x35c06c8636880b 0x12c6389824908be 0x2b1c3168ab10e51 0x139c38c848b0962)) (q (w 0x2ef2258c25708be 0x12c4086458b81b2 0x1222258c17b0bb2 0xe7c38c85a58dae) (w 0x12c60bd845f0962 0x12c4335c5c50e55 0x17ec2ba86e68963 0x95c513862c8d47))) (q (q (w 0x1c4c12486368d73 0x117c2c586b915be 0xe7c2d246b98302 0x12c43ff866b0d72) (w 0x1ba2258c5d908be 0x12c438f45a5857e 0x17142e487748963 0x1b0e21d88f28d73)) (q (w 0x14d2258c4b115fd 0x206a363c52102a2 0x12c415846cf857e 0xbe440d897e8963) (w 0x5ec38d86d18532 0x264a0bdc71f0962 0xbf454044b19216 0x15fc40d853d0a7e))))) (q (q (q (q (w 0x98c4e186dc8dab 0x1b660348a788daf 0x17643ff82b30e31 0xace0bd866b0ac2) (w 0x1cac2af856106d5 0x17140bd85d90566 0xace36a872882f7 0x5ee38f817b0cd9)) (q (w 0x2b3a1b5c59d0b61 0xbc540838f05fa 0x1b562bf853d0a7e 0x1cb202cc17b00b1) (w 0x5bc2a0417b82f6 0x2b3c1c74387870e 0xaca372c16f0dc7 0x16b2159c7190ad6))) (q (q (w 0xcb430585870b1e 0xbfc09b83630616 0x1c0e27384c90e2e 0x167c196890b06c5) (w 0x215422b88f1107e 0x1c0e12187030e4e 0xaca385c2fd0659 0x95c39587210e06)) (q (w 0x1cc2159c05902f6 0x1cac15987038b96 0x1d4c2b587b28567 0x1cfe40881c08e6b) (w 0x11623bbc56b0e51 0xbe438d42b38566 0x14f417c86e48f03 0x1d542bf86d50a7e)))) (q (q (q (w 0x5a4371853c8dab 0x11ac39488a10afe 0xf142b785690daa 0x15fc39446e388d6) (w 0x90c485859f0b5a 0x15a436a86e30e56 0x11ac15983c50ade 0x1b4a02cc17b00b2)) (q (w 0x2ec31b825f01fe 0x312207fc24908be 0x1640bd80070aba 0x18de05d884a8567) (w 0x20442bf8a0f06f5 0x1c8438c87290e2e 0x159415982ff05da 0x1640bd80070aba))) (q (q (w 0x5ec2b180068567 0x233202cc0590566 0x14bc419417b92ba 0xdee00382b39032) (w 0x28a297c59f11e1 0x242a051c291031e 0x206a369c5ad0b3e 0x15fc29f8b4103d6)) (q (w 0x16602c871e83d7 0xdaa1c0c3810b11 0x1714396436b888a 0x1b5619b81d28b13) (w 0x1b1a371c2371195 0x15844a846c78ac2 0x1ee61898b348dcb 0x1584423846f10f9)))))) (q (q (q (q (q (w 0x162439482bf0e56 0x16263f8871b0bee 0x1c62243c177090d 0xc3c46945898b12) (w 0x1fea3ebc6090c0a 0x20c429947db866e 0x1f9619981228fc3 0x110c3f7c4ff0a29)) (q (w 0x10de21b85128887 0x19223fdc61f0bd5 0xadc184480d8496 0x20560a5825c9023) (w 0x21f240bc0510361 0x4f45e8481f8ac2 0x209e09c8b749047 0x2cda414c1db12cd))) (q (q (w 0xa4418f48458aca 0x211e2b581ac863f 0x225a070c29701c1 0x143494869830a) (w 0x21f618b898a8d27 0x9b2228c06908a1 0x177244bc305019a 0x157c56b48c5893e)) (q (w 0x38609b80e09197 0x26c217dc2ff05f5 0x1f6428a4337866e 0x115c356844311e7) (w 0x1c5c26487eb0e4e 0x110e3908589104a 0x1fc4356c1df0e51 0xacc32644438886)))) (q (q (q (w 0x2a5c06c81a3011e 0x11ac0dc42b380b2 0x1c8439380ef0e42 0x177415980590492) (w 0xac457f82b30fd6 0x2282077c71b0886 0x2fb408641b982ce 0x3be22180ef0536)) (q (w 0x1dca086c55f0d71 0x23c08687f10b92 0x2dbc40d410d80b2 0x77c38d87290492) (w 0x43622180ef021a 0xf1408682010d59 0x3be235844301de 0x28e421488d10fb1))) (q (q (w 0x10b42d5410d8272 0x77e37283690aea 0xace39088d90e4d 0x183a077c0ef0e59) (w 0xece2d08a530766 0x183a216c3210c9d 0x3dc15e44438fb6 0x16ae0958716857b)) (q (w 0x1ab63938bed0b11 0x1cac2c5831d0165 0x2bfc39885c50e2e 0x3bc057845f004e) (w 0x146a013c5890d5a 0x1fc401340b38272 0x2a2410585b0804f 0x162436d8026863b))))) (q (q (q (q (w 0x2ec3a140278d5a 0xb4c1a545898eca 0x9e013872c8697 0xd3a356c45b0db1) (w 0x114421746b9825a 0x10be22d813500d2 0x28b410d86b90e1e 0x15cc2a289e10bd6)) (q (w 0x68c057846b08fe 0x9c04283130c5a 0x187c54286ed0492 0x27406c871b017a) (w 0x3bc38e8059152e 0x1c8439382b10b92 0x11462af866a810b 0x9c3948085011e))) (q (q (w 0xe9c2ac408580b2 0x2122acc6170072 0x128c08640858fe2 0x1144390410d8c5a) (w 0x9c02c808f021a 0x21633680ef010a 0x3bc14d82f10e4d 0xaca077c027010a)) (q (w 0x3bc042829b0a16 0x157c047410d804e 0x80402c872b0e52 0x3bc2e288d908d6) (w 0x43401380850536 0x21b413640278e5a 0x23e378874e810b 0x2af43aa855d0ead)))) (q (q (q (w 0x4362b2872a81df 0x1ddc38c42018e32 0x23c2b487548567 0xacc003408f8de2) (w 0xd1444a42f1804e 0x18143058b6508a3 0xec209841b0a26 0x117c273848b10ae)) (q (w 0x131425c8b308ae7 0x15cc22f848b0076 0x15ce22f84e710ae 0x215c5a584870c15) (w 0x1b6618986b989ce 0x15ca178c7f105e1 0x12da2b9c45f0db2 0x15743e246ed81ee))) (q (q (w 0x15743b246f18f7e 0x91421747778ec6 0x7d41a9812d0e22 0x187c0af887b15f6) (w 0x162405a80bd0a56 0xdec0458249015e 0x15743ba87930f6a 0x117c235847f0ad2)) (q (w 0x1c3bb82f10346 0x2afa217c02700b2 0x1f2c045864d150a 0x1eec3d987730ac6) (w 0x68c22f85cf085e 0x1c0c3bb86f105e2 0x10be0138059000e 0x1c2c4c55d0e55)))))))) (q (q (q (q (q (q (q (w 0x2cc3a0464d804e 0x22c3c880ff08ae 0x19343dd86950ac6 0x10bc378845f0a02) (w 0x9c00387030eee 0xdd453e853881ff 0x181c12d83ed0b6a 0x28b4578860b160a)) (q (w 0x2a1457d888703fe 0xdec0458523017a 0x15cc3b883131106 0x1c2b4854508be) (w 0x1d6c36c876084b7 0x1ecc36c8772885f 0x174c22f842f04b6 0x16407f82f10346))) (q (q (w 0x4e4179425b804e 0x2bc05e862d15f6 0x220c1bd808b0a46 0x68c22f871d0626) (w 0x20fc013805905e2 0x151439082f108ae 0x174c003856904b6 0x1ca438d802701fe)) (q (w 0x1ca401380070b12 0x151c244408b8fe2 0x96e2c4872881ff 0xbce01380070e06) (w 0x1c9c22f86d90e39 0x1662e9805905e6 0x164013825b000d 0x16604582f10372)))) (q (q (q (w 0x1e4a179c86d0bed 0x1eea1bdc5690aba 0xdee1bd87910ac6 0xbcc217c2330a5d) (w 0xbcc21787208a5f 0xbc400387290ad2 0x96c01380590116 0x2c5a02cc027000e)) (q (w 0x7442cf8a77165e 0x1663f880588117 0x1bf2178c1510dad 0x10be609826302b2) (w 0x1cc229cc0c508ed 0x15ce27385478b9e 0x265a2c4c59f0b61 0x82c0e9464d843a))) (q (q (w 0x5a60b488ae8417 0x1a5618a8345085d 0xb4e16182d30d01 0x1b5e16382d90d01) (w 0xe42378c24d014d 0x5429b4407880e 0x287c093870e8e23 0x1dc616787168ec3)) (q (w 0x20023bbc24b04bd 0x3144584487890e 0xb344bd82628f27 0x1ed6176823e8f67) (w 0xc4c273832f0db1 0x225662b884a8f77 0xfd2458c71b1842 0xcbc35c48d191a2))))) (q (q (q (q (w 0xf424746b989ce 0x156a01ec0d90506 0x16a42d381bd165e 0xfd247fc51b0606) (w 0xdb425249058712 0xf4a252c3d707aa 0x106c4c349158faa 0x245e24788010e12)) (q (w 0x20042458203065d 0xdfc23d4801922e 0xcc1d08914922f 0xfb4360833f0e12) (w 0x13fc27b83f507ee 0x52c33e43f789be 0x1194245470984ba 0x1d860928760922b))) (q (q (w 0x13ac2328c511001 0x2b642db89729003 0x24662768399163a 0x97444381a50315) (w 0x19bc06082cf0202 0x92430886150c72 0x972080c8830626 0x40400c891d98ae)) (q (w 0x92421080d901ae 0x22c42a285d30e3a 0x1292080c71b00b2 0x287c28d88670866) (w 0xf1402c872307ee 0x15bc39488011232 0x1c640f580b70162 0x9d451386770e2e)))) (q (q (q (w 0x1c6c45880af0a8a 0xfde09f80590e46 0xbc151889311fd 0x16a44ed832d06ca) (w 0x1fc423d80f705fa 0xfd425b85f70be6 0x4fc08f851b08a6 0x12964e583f4805f)) (q (w 0x47c1fb802f09ee 0xf14080871f027e 0x1c8c45880af08fe 0x1c82017c72d00b2) (w 0x22c4057802f1572 0x16439187270e62 0x184431c80c0805f 0x40400c825c8203))) (q (q (w 0x544428872887ef 0x119c5a346398292 0x19ee09a867a9003 0x2bc02c84770e45) (w 0x142c23f83c50952 0x156c1ec866691ff 0x224c2cf81490b62 0xbf4176890b04ba)) (q (w 0xf6612185f7057e 0xf6438c86391239 0x1c8435c83130e3e 0x174c38e824911fe) (w 0x16439188b1005e 0x122a017c71b0e62 0xf660808c4b08ce 0xba31cc051035d)))))) (q (q (q (q (q (w 0x5e443d402f8b8a 0x296438b46678632 0x22c62e5802e8d73 0x2492049c07b0125) (w 0x230c5b448ff81b2 0x1ba405787d49187 0x2304131491985e2 0x187a460c1510dd2)) (q (w 0x11d248ec0b1016e 0x247436b49258722 0x24761248b688daf 0x24fa494c0b71599) (w 0x286249bc263049a 0x242c2fb493d8492 0x183a4a8c5a31283 0x272c1988951068e))) (q (q (w 0x17dc07b830892a3 0xfd4184c4b70d52 0xd1c190864f1456 0x54455d49579396) (w 0x25862dd848892bb 0x18c62cc86310e01 0x23924b3c56716c1 0xa5c1f448e58b76)) (q (w 0x1cc21f4c2f90486 0x272c359496b92a2 0x25ee19e8a8892e7 0x17cc50b89db08e9) (w 0x1fe419945db8bb6 0x1b46368871e92fb 0x2462373c3690dcd 0xc74307491998ae)))) (q (q (q (w 0xc7622484fd0b42 0x47a4bfc5090641 0x215408f4981827e 0x1b6e36d8730930b) (w 0x1c1a4c3c5d30f89 0x11943e4498b834a 0x26461988a2a931b 0xefc2eb81930ab5)) (q (w 0x2bc23d83910012 0xfc42fb82bf04be 0x161422985ae877f 0x90c47883bf07ea) (w 0x1cac4658720877f 0xefc2cf85d687e3 0x17f44a0847f0492 0x19dc38e871b04ea))) (q (q (w 0x129635284a4877f 0x292415c832103a5 0x17dc35483f509ea 0x1cc215cc7311396) (w 0x285c492431d863a 0x19de54e88c68b5f 0x1452068c0a901a1 0x1b92226c49d089a)) (q (w 0x176c46249258aea 0x264e43381b28bb7 0x12943f7c4490fdd 0x266e4828474894b) (w 0x2aec1b68b511261 0x15a40a8881f16d2 0x60456149b38a42 0x270e18b8680937f))))) (q (q (q (q (w 0x254c37d49cd8c3e 0x232c41e87c903fe 0x27c00d893f0c32 0xafc5b482630b7e) (w 0x274e2e787688df7 0x14ca4edc5cb0f09 0x2bc2f985750faa 0x1b523eac2bf1096)) (q (w 0x17da36aca2b12fe 0x151447585210faa 0x23541858a9c8fab 0xe7c0c08b3501d6) (w 0x23ac3ea87910eaa 0x1bec2fa47558a8a 0x27dc55d84010aea 0x17f402c815116fe))) (q (q (w 0x173c3a545f58a42 0x151447585f50df7 0x2da22fac7550286 0x172c3ab874b98ae) (w 0x187a339c2490ce6 0x93400d8995083a 0x1ba413185bf0496 0x1d562b5815116d2)) (q (w 0x87e2fa8673043d 0x1d344e98ad113b5 0x17d64a887830ef6 0x1be434784e11319) (w 0x4ac4aa8b810b32 0x232c41281850e66 0x14843a78749107a 0x183c19083368e9b)))) (q (q (q (w 0xcde1a3858f0643 0x1d3456889030ebe 0x1d364e585fd0aba 0x1d5e4e586b30ec9) (w 0x1d363a6877b8b96 0x272c3a686b30ec5 0xc861a383208d67 0xfd43b583350579)) (q (w 0x168446589b110da 0x136c190858f0b46 0x87c39386b31396 0x50c10f877b0bea) (w 0x87c39385f50d66 0x1f2413e832e8287 0x26ca10fc8d50fa2 0x232c2df84650b22))) (q (q (w 0x1cc427387210f92 0x1caa15ec7190bd2 0xaf615e8257005e 0xaf43a987351231) (w 0x1d6215ec7290286 0x622190c2490e96 0x218a0c4c5bf0a56 0xcd609582cf0eaa)) (q (w 0x1c821a3c96b0f15 0x1fdc38f45f595a2 0x1cd615e84b28d67 0x1d2e25e86bd1805) (w 0x14d41e385bb10ad 0xd5441481d70a76 0xbcc0f9864905a6 0x133428984350d7a))))))) (q (q (q (q (q (q (w 0x1ccc4b4812b097a 0x11fc2f487590ea2 0x1d2c38b43c78ad2 0x209457c8513086a) (w 0x139c4b485ab09ce 0x1c6c41283c70e62 0xf1e0a182bd0e6a 0x2be42898aab0e95)) (q (w 0x139c4b487390256 0x1d3c3af8799104a 0x1cd415e8143078e 0x19e40298b7a8287) (w 0x7fc2cb86f90c2a 0xcbc3058b4b163a 0x217c189880101b2 0x1c9a15ec96915a2))) (q (q (w 0x1a8a0a1c7290286 0xf1e02c8af9127e 0x230a351c8b10e55 0x17dc2f982bf0aea) (w 0x1692399c56b02a2 0x107404e83c7127e 0xbc405788e50916 0x5442b5805915f2)) (q (w 0xd1c4a8875c85e3 0xd1a1e3c7190e66 0x1b921a3c3c712e6 0xbc39583c792de) (w 0x12cc0a882570bfa 0x33438b44b38e32 0x12cc1a345a58e36 0x26fc38c43478e52)))) (q (q (q (w 0xc8619086730aba 0x1ccc259c6fb0eb1 0x25cc3a443218642 0x163c09946738eb2) (w 0x1d94515890307ea 0x1d9c4e585cb12f6 0x26ac31885328267 0x14845bf81811206)) (q (w 0x15ac18885cb0eae 0x17dc2ba82bf0d72 0x1cc409988250be6 0xcdc47d41338ce6) (w 0x172c3ab86e5034a 0x17cc2ba856b06aa 0x272c2fb84db057e 0xcde26d88250b56))) (q (q (w 0x105c20987e7130d 0x24e416988bc89b7 0x2be425e84db0d7a 0x7cc095856b0a26) (w 0x6960d28ab689b7 0x16243e246318dca 0x24cc38a845b0c62 0x16641aa821b0452)) (q (w 0x1a3c35e86f905a6 0x139427084cd03e6 0xbcc09583c509b6 0x1de43b388250e8e) (w 0xc8409984b3066e 0x4ce1a381430bd2 0x153c0ff841b1351 0x182c453827f10ae))))) (q (q (q (q (w 0x2a5418980d9065e 0xd243aa432189ce 0xd2661d83d8866f 0xd2458a8695114d) (w 0xcdc44081b3006a 0x15ac0a8833505e2 0xc8427380590e32 0x1c445bd42f1878a)) (q (w 0x2944a1868b029a 0x174c3b285210b82 0xec38b88250eb6 0x20d442b848b062a) (w 0x1d2c55384650bc6 0x17a42898af91556 0x15ac273896900b2 0xf1419082f10e32))) (q (q (w 0xcde412871a866b 0xbc419a812b187d 0x1ca41a381430266 0x69438341338e4e) (w 0xd541a7830f0c06 0x1fc409941438a42 0x69611b81d28267 0xbc638b81290e1d)) (q (w 0x232a19ac8010201 0x2bf426e43478b1e 0x2da449b86e88693 0x20045dd44b382a2) (w 0x136c3ee803c89b7 0x144a26dc801067e 0x139c39844dd9556 0x18c628581328b33)))) (q (q (q (w 0x1812339c4e709b9 0x16dc19780e581ca 0x122c01d8b308d17 0x93406d46958912) (w 0x16ec194848e81b7 0x212a194c7c9073e 0x212a082c1050206 0x20444ab43f787ee)) (q (w 0x97400c810101f2 0x1aa42fb82bf1096 0x1ae6124825700b2 0x11943388b730d81) (w 0xca63e483290b6e 0x218c1a781f7044d 0x10fa37dc4bd059e 0x19e436685eb13d2))) (q (q (w 0x10fe32186470c42 0x191e16780b71095 0x279a366c0d7174d 0x232c41e868f03fe) (w 0xf3c00a837c8e0f 0x1aac593471187aa 0x119c37047158e22 0x5402b86290c2a)) (q (w 0xe7c47083cf07aa 0x111e2238a5680af 0x21aa314c9510e3d 0xc4418681d711c2) (w 0xd3c12e872b0162 0x218c32382cf1096 0x10b2323c2490256 0xd0435c442d89be)))))) (q (q (q (q (q (w 0x95c458872b11c2 0x9241fb46b98c52 0x10b440086b887ef 0x95c45886470e2e) (w 0x25cc38d442d8c52 0x24a4394442d885a 0x12f41f684db0fe2 0x1cc42738af909ba)) (q (w 0x122226dc249085a 0x11942578af11832 0xbc39584db0692 0x1642f482570492) (w 0x1cc42738af909ba 0xfa438d4349885a 0x1c7c318834909b7 0xbc435684b08693))) (q (q (w 0x1c84258c125144e 0x95c017872b043e 0x10b439884e70c62 0x1c7c1a4863109b6) (w 0x38606680e0805f 0x12242a786d90e55 0xc4c5a5832f0c16 0xbc216873109ce)) (q (w 0x250441f80a2805f 0x144c21987f10486 0x18c438f857304ae 0x210a051c02f0e3a) (w 0x340ca8289007e 0x25640bd8a99018e 0x68c3fe871f0e36 0x5ee017871d0c62)))) (q (q (q (w 0x5ec05181250425 0x18c40d187fd0e3e 0x308a051c02f0e3a 0x36c2e0417b805e) (w 0xc542a4803b087e 0x20d4578848b0912 0x1bec5538465095e 0x25a426e8af90a26)) (q (w 0x2be40bd87310652 0x17a412b88b10e56 0xbc31881a300b2 0x133419440db8146) (w 0x65440e8084843f 0x2a6414682891056 0x2144388970810b 0x234a042ca99051a))) (q (q (w 0x144c57c82270696 0xcbc30587cb0b26 0x87c042830b106a 0x1c5c05181a312d2) (w 0x1c74318828d112e 0x1c6c0bd8731005e 0xbc38e8c1701b6 0x139c0bd873081b7)) (q (w 0x641ec40db81b6 0x87e1a2825f04ba 0x1f742478841074e 0xf8c239867a844f) (w 0x1a4356845b07be 0xca61cb839f0e42 0x16ec197894d043d 0x122210fc2270b7e))))) (q (q (q (q (w 0x5ec398821f0652 0x164458871b0e56 0x1c3c092802f0c62 0x36c0958717025a) (w 0xa3444b417b8146 0x87c2b9817a843f 0x28c06d812b0e2e 0xbe01786310e3a)) (q (w 0x28e017855d0cd9 0x75c58140db8d46 0x144c1e6882082f7 0x1f1427383210626) (w 0x6e4394421f8eea 0x1fc41f487828373 0x89e017855d0c62 0x36c31883e90e3d))) (q (q (w 0xca61f487848643 0x1cc21a4c2570ef5 0xbc1a4821f0f76 0x1c7419080a301b6) (w 0x1e142ae87828147 0x87e2b1872081b7 0x12c438f4321805e 0x18c435183210693)) (q (w 0xc8411383288643 0x1c82113c0a30c62 0x22c40dc85690692 0x89c051802f0c62) (w 0xbc3f8825a8147 0x1cc43dd871c805f 0x28e051802f0b96 0x6e617982330b11)))) (q (q (q (w 0x89e3e285630f31 0xba10fc21f0e55 0x1c6a017c0a30ba6 0x28e38c87291232) (w 0x1c743958ad10e51 0x1c7a190c7210e32 0x4cc5548329827e 0x3bc05143498642)) (q (w 0x16c42d185d68697 0x17dc15f888908ae 0x4cc55482f3024a 0x11fc19083490696) (w 0x146a099c7f10bb2 0x119c30b43218d2e 0x1c9a1a4c7c90fa2 0x1fc4051434b805e))) (q (q (w 0xf3635980a391d6 0x137c27587610285 0xd4c161898a8287 0x13ac30181430ec2) (w 0x16445b5834909be 0x2dfc1f8883d03e6 0x310438b82f30a42 0x9d4390872b0e52)) (q (w 0x4cc0518825079a 0x1fc438c88eb0696 0x4ce24e88068147 0x115c09987ef11e5) (w 0xd2c0518143893a 0xb0e2de85528147 0x10e1f2804307b9 0x272c1988c2f0c1d))))))))) (q (q (q (q (q (q (q (q (w 0xefa1a4c31d0e62 0xbc2ec8349130a 0x1c84465858f0096 0x2aa2017c7290e3e) (w 0x1c7c017804b827e 0x1f42017c34b0146 0x17021a4c8cb0c06 0x232c5aa85ff0906)) (q (w 0x246c47643bf8a42 0xf3413d83be879b 0x1b344f1427b907a 0xc340af867d0c3e) (w 0xae618e82b8861b 0xefc18ec1430e41 0x92415c83130842 0x9ec18e43bf8e52))) (q (q (w 0xefc38d86db0626 0x9ee017834b0e52 0x25b43e481890e35 0xc3c1a48603010a) (w 0x20f438e81a30616 0x21e418441898b26 0x47e08f83208613 0x49409c8771069d)) (q (w 0xd0412b8309023e 0x2164be8084823f 0x47a0c4c1891195 0x1c840c48b5509be) (w 0x1c74042871b0286 0xbc05182b90e52 0x155a017c27b0696 0xba042c8c704fa)))) (q (q (q (w 0x22c4017c72b0fe2 0x1d8208fc6b30147 0x1c8438b82bd09be 0xc4c1a787190e52) (w 0x62436d834a8313 0xd2c41285f7057e 0xbc610811f0146 0x47c0a1834a823f)) (q (w 0x6260e882f2823f 0x22c59782650379 0x19742cf84490ab6 0x224c2fb82f30372) (w 0xbc23f87f90312 0x47c045c0a30696 0xbc051811f0a5e 0x22c047411f8696))) (q (q (w 0xee4424408b823e 0x2ae42d882090ab6 0x28c22b82f30b3e 0xbe017834b0116) (w 0xba045c09d0201 0xc4c5aa402f8fe2 0x47e017872c8147 0xf1a0c4c6850455)) (q (w 0x1c64395872902a2 0x218457f41b98e36 0x1b4439382b103a3 0x1cac0dc8719023e) (w 0x47c24f84a48373 0x4a428941b98372 0x96433d41298876 0x96612b88b08413))))) (q (q (q (q (w 0x99608f85c50371 0x9ee2f283170c11 0x1542051c4e70145 0x4b445e42b98aca) (w 0xbce00981ac857b 0x402184c179170d 0x18643608c0d0986 0xd2627b85168643)) (q (w 0xd2e4f2841512c1 0x241a1dfc18511f5 0xf1e17a88dd11b6 0x1a921f1c37108e1) (w 0x233a1f2c7a308ae 0x17cc3e0836f0abe 0x1e543f885d10f7a 0xf9402c87af0fea))) (q (q (w 0x157c4ad43e58a2a 0x1eb43d583e986de 0x17143f885c70f1e 0x1e6a1f8c5f30aea) (w 0x115c1f885c70d4a 0x115c352872287e3 0x14541f283f1004e 0xf960178722804f)) (q (w 0x8640e943f180b2 0xfcc24985d10092 0x1fd42d485a70e4a 0x3dc08b811b0232) (w 0x145428c802707e2 0x1262f985f703e2 0xfc40248a470e49 0xf943924027804e)))) (q (q (q (w 0x12424a87228093 0x23143914049804e 0x12627b8048822f 0x1c9208cc5d50e49) (w 0xa2c0f443f380b2 0x2aa40dc41e9863e 0x1e8c14982128373 0x7a445881b907ca)) (q (w 0x46409f87f1063e 0xd5c415890a8373 0xdbc4ad41e98522 0x6e61f981b886af) (w 0x6e2216c5c70e59 0x13e44f941b98baa 0x13cc013443f8932 0x13ec09f8a12804f))) (q (q (w 0x124e11189d488e3 0x129616a82c515e9 0xf62257c2db1029 0x5bc4574335866a) (w 0x12c60ee81ac87b3 0x283226dc4bb07d9 0xc2c5aa44dd819a 0x16e443785428a2f)) (q (w 0xb44131825f0292 0x164017879c8a5f 0x1b940ed81ac8aa3 0x254c3e44573829a) (w 0x175e168880e8b4f 0x17ce23284ad0911 0x13620adc3ff02b5 0x1fcc27745ff8806)))))) (q (q (q (q (q (w 0x18a64f289dc89df 0x244a318c59109dd 0x191e12480b5017a 0x2eba32ec4190c91) (w 0xe8c2ab467b816a 0xa7446c4685830e 0xafc2dd87e08d2f 0x1c408546a596da)) (q (w 0x12362db848c8217 0xd46290855306a1 0x1ab6290855313ad 0x24202fc05f0125) (w 0xd52048c0990856 0x210a049c1e503b6 0x109c2d840998522 0x73e0e7823e884f))) (q (q (w 0x29121fcc3f906f9 0x85c29e442b85ae 0x140c48242179142 0xa5c12181ba8a07) (w 0x1ae616b8a2e8d67 0x74a368c58f1451 0x16cc2d881f1042a 0xbac1b141f1856e)) (q (w 0x1b6e2c789c48db3 0x4dc46e823505d5 0x113c46446e19122 0x8d4485881a8df7) (w 0x24142c0853c8e67 0x1d262c1853c8e6b 0x24c42be859512c9 0x14de299853703c2)))) (q (q (q (w 0x18223a5c94d13c5 0x91c0a0474d9132 0x39607286088283 0x10d4302841b079d) (w 0xdc1d6474f89d2 0x14ea1d6c3cf07ae 0x154c303475183ba 0x192416a831a8ea7)) (q (w 0x18244e282030552 0x1a8635e86a10bbe 0x2ae23a80ab096d 0x12de5c9892d06a5) (w 0x2523aac1d906a5 0xe3423d409580f6 0x1d5e1898a32871b 0x82a1a5c4130695))) (q (q (w 0xfe20f3c2b703ce 0x78429881ab13be 0x80c30d41ab803a 0x2bc43e680e50552) (w 0xde2105c5df09d6 0xfcc3914015802a 0xde60ed834c8553 0x1a34486841f0c11)) (q (w 0x177c1bc857b0dde 0xf0426884bf05a2 0x12b442d437985a2 0x182430381f9083e) (w 0x177c4f58403069a 0x8a421543f385a2 0x104e1c1874887f3 0xd601b80351159))))) (q (q (q (q (w 0x17c4069840310b1 0x1f3420f84ad0bbe 0x16fc2f6442b921a 0xa0431782828c37) (w 0x1d260ad88d28c5f 0xb541a681db0be1 0x93c59987d28eb3 0xf3427587490906)) (q (w 0x1d221e6c39f0f9a 0xc5c30187c908ca 0xf3a1e6c39f079a 0x1af420b857b06e6) (w 0x105c12a86188e93 0x119423386490e92 0x1bdc4e2848f0912 0x1a04341867d15ea))) (q (q (w 0x1f3410189c484ab 0x114108819e8913 0x1162ad84310ba6 0x7c20cfc29d105d) (w 0x15842b941f183ce 0x85e2bf82168423 0x1f0a1f1c0bd07c5 0x1cba218c7970ac6)) (q (w 0x2e34297457380b2 0xba444986b28def 0xf02174c9ff02ce 0x20cc0578271057e) (w 0xda42ba87030e5e 0x1640b386350a7e 0x1c74511871a8d67 0x174c22f80590e5e)))) (q (q (q (w 0x68c2b886eb0d8a 0xf1435985450a4a 0x146a2b8c703000e 0x1c6a116c50b045a) (w 0x146c156863f0dee 0x1a52156c457045a 0x117c5e48545097e 0x137c26a82ac8c7f)) (q (w 0xab626883c50c7e 0x8b626f84d50459 0xab602c82ad0e5d 0x1da022c3b10089) (w 0xafc0988111010e 0x1be459480d306a6 0x3d41898bfb0cbe 0x1c7c1f6868f0272))) (q (q (w 0x13442a2850b0e2e 0x12ac22f8bc90bbe 0x27c439883280ef 0xaac06940878006) (w 0x1704043867f17c2 0x1a3c35e86bf0df2 0x1dc3b486c10d22 0x2f2425584d50a8a)) (q (w 0x117c1e285df09a2 0xf142558695045a 0x2f24268854508ae 0x1674022407788be) (w 0xf1434a84df07ea 0x2f24268854508ae 0x15cc03b84bf08be 0x95c4ff83871212))))))) (q (q (q (q (q (q (w 0x15c429285d3055a 0x13dc05940458e06 0x21e313872e80ef 0x115c26a80770e2d) (w 0x25c203bc0590e5e 0x12945f7409f80c2 0x2e42c9868d11a6 0x11042a140b38d7a)) (q (w 0xf0205cc16714ca 0x19a405c82bf0aea 0x34e07f89c48173 0x1c7438d85d70e3d) (w 0xeac0b381490486 0x1cc452983f481ff 0xeca088c0770df6 0x3fc39883f509fa))) (q (q (w 0x1c642b980770222 0x8b436d88f080ef 0x2ca07fc4570486 0x1c7c4d783130eb2) (w 0x1c74395871901fe 0x177c25f84d11792 0x114292845f00ee 0x114003810d0ae6)) (q (w 0x156207fc54700ef 0xe9c52686130b7a 0x2a1405e80b503c2 0xde437b89eb0c06) (w 0xfb438f871b0166 0x13445e4827501a6 0x1dc05c8525097e 0x3fc2ef845f000e)))) (q (q (q (w 0x804022872b0ae6 0x1a52022c045000e 0x2f24022822d01a6 0x1c07f84bf09a2) (w 0x15cc22b83c508be 0x1de003825b008b 0xfcc4f585791725 0x42ef80bf0167)) (q (w 0x1cc438f863b000a 0x28d460686bd1662 0x1f3c26f84190b96 0x1dc2a284570c26) (w 0x11439484d1097e 0xf1438b80590e5e 0x2ce2ef80b2800b 0x165c1a9820507c1))) (q (q (w 0x1c741898bfb1652 0x2fc2e98011002e 0x28d421e871f0166 0x197c26f86cb0df2) (w 0x1a5434786bd0c76 0x177c5e48c0d07da 0x151422b845f0a16 0x1ca426884bf00ee)) (q (w 0x1c5c02c872f008a 0x16002809d078a 0x23402d8037177d 0x24341a982050262) (w 0x12940368b931256 0x28d41e0871f05aa 0x20cc31583770a5a 0x68c22b8005181a))))) (q (q (q (q (w 0x197c31986bd0bbe 0x151434a84df07da 0x12fc34786cb087a 0x2f24022872909a2) (w 0x1cbc03b85cb0e62 0x1c5c285845f00b2 0x1cbc26a8007078a 0x11400382b300b2)) (q (w 0x5e41d888e800b 0x6f40e182870341 0x114c1c78009004a 0x160c12981630b66) (w 0x172c475837b0476 0x14042214025839a 0x1c002846b004a 0x74c07b8a48808b))) (q (q (w 0x1142d083f50b46 0x1c002846b004a 0x17642538514804b 0x1404012845308fe) (w 0x1702012c00508d6 0x59c0e240459292 0x13ac1f6405b8c6a 0x1ca2036c70101ca)) (q (w 0x1439040778ad2 0x2f405a8320811b 0x1c03b808c8167 0x114052894e80ef) (w 0x20cc1e484bf0c26 0x1c2b484d108be 0x117c2f68c20811b 0x23205cc0050e42)))) (q (q (q (w 0x23622f8bc90bbe 0x16a012c0250e61 0x148c38d833f001e 0x1c7c189806d07e6) (w 0x117c5e4854508d6 0x15bc38c85df09a2 0x1c6a02dcc21000e 0x1514174808d0166)) (q (w 0x16c268845f1792 0x9400280770172 0x1c84003856f0e32 0x1cac02c872f000a) (w 0x1439080070ac6 0xf040f0880e804b 0x90c047405b85b6 0x1de22483f480db))) (q (q (w 0x6b2046c0590f3d 0x13ec28c408f928e 0x10a43ec85188167 0x2fe27c870c8173) (w 0x271207bc419178d 0x155a07fc417082a 0xc32086c1fb0406 0x11c10c411193c2)) (q (w 0xd2023c19d0ab6 0x1b5c40c40338066 0x27ec5aa4035901e 0xf52098c39f09ce) (w 0x15744ad419d8836 0x2db42018460838b 0x12fc26886c883f7 0x15e45a883c0840b)))))) (q (q (q (q (q (w 0x8b627384888433 0x94e1b683fb07ad 0xa1e2c785df17f5 0x26ea0d2c2410349) (w 0x24c1e0424189ca 0x1af437f80e48557 0x1c603888b4855b 0x1f5a159c5ff0781)) (q (w 0xd2c1f642e995ea 0xde64da89c4861b 0x216c108c1810421 0x1040d0438794fe) (w 0xe3e22988c88343 0xd921d3c58f17c9 0x73a1d5c36111b6 0x73e12182f90e66))) (q (q (w 0xc0a047c179011d 0x26e4303430389fa 0xad21d8c3130302 0xece2f2824f062e) (w 0x9ca1e4c61b11fd 0x13243d243e194ce 0x236017808c87f7 0x103e22a8585081d)) (q (w 0x3220ac73507e9 0xcb41d54417942e 0xbd638d829905ea 0x210c0cf820f0c45) (w 0xd9c15b81f107b6 0xa7412185dd06ca 0x7c602c882c833f 0x11e4428802b03dd)))) (q (q (q (w 0x1e2107c4a10706 0xd642d685b3042a 0x86c15f836300f3 0x1b1c59e891d0aea) (w 0x1c642e285c30e56 0x172438e85dd033e 0x2f445281ee842b 0x12bc33e86cd001e)) (q (w 0x1824588848b062e 0x1cbc2ef84e708be 0x7ac39587310e4a 0x95c2e285c30b8e) (w 0x172438e82490e32 0x7be154882c83d7 0x67c17a81eb0e51 0x83c39141eb8e42))) (q (q (w 0xbd412b872903d6 0x8520cfc721033e 0x7ae39085d90fd2 0x117c39785211445) (w 0x1c94154872b0e62 0x11ac2e385c50b86 0x67c0f585c90e3a 0x22ec38b419f85ea)) (q (w 0x8564fa83f483d7 0x67c2ec84c10e4d 0x1c9c0f78722833f 0x1a5c14e89f10b8e) (w 0x126c0f787ea856f 0x17644f885dd0e46 0x5140f541ef8e42 0xa4c38e82490cb2))))) (q (q (q (q (w 0x22320f5c19f03de 0x83c394891d05ba 0x1c6412b81eb0e46 0xadc0f782930e3a) (w 0x1b1a0f5c19f0e42 0x1a8c40d87291062 0x1c6412b81eb0e5e 0x1c8415b81ef06b6)) (q (w 0x171c392419f833e 0x7ba0cfc19f03d7 0x67e0cf871b0532 0x29fa0f7c4f710f1) (w 0x83e02d87cd0996 0x164c0c28869040d 0x81a149c31903fa 0x7f42c98185110e))) (q (q (w 0x1b9c23e41858632 0x2dcc32441fd8bde 0x9345a14207830a 0xbd616e8716856f) (w 0x1c921acc2dd0781 0x11c4002c723000a 0x23d438d435b8096 0x10401f82888757)) (q (w 0xf6e24e8812807f 0x1c6a1adc35b0e41 0xa444014419934e 0xc6e34e831a8853) (w 0xb6c1e081e104c5 0x8fc17588e8887b 0x96a220c137046a 0x1c08c44438ba6)))) (q (q (q (w 0x1c6c38b89a70e46 0x174c33482008893 0x1c5c17b84490886 0x1cea221c4cf0e36) (w 0x1cba224c4c7099e 0x110e1ad87270886 0x110c17c81cf1331 0x1ea2145c71b0516)) (q (w 0xfc439242f98aa2 0x1ca44ae872a87e3 0x17ec2ba84438e32 0xa2c214881b0ba6) (w 0xed439244298656 0x167c0cd88b10ab6 0x242c221819b84ae 0x20a40c181ac876b))) (q (q (w 0x100412580bb0966 0x5443748b6904c6 0x1c6439487170e56 0x2343d540bb81de) (w 0x66c05d83b481df 0xbfc15f85e90e42 0xa2c214890b03e6 0x2ec2bf8b408177)) (q (w 0x10a417e828b04ae 0x1cfc011809e8177 0xa4418f81e9031e 0x242c17682350176) (w 0x2d9a011c7210852 0x19e418d409f8996 0x1b7405781fc8177 0x7a616a86828337)))))))) (q (q (q (q (q (q (q (w 0x23020fec4cf1119 0xb44425423585a2 0xbf6270891485db 0x1d408a811b0225) (w 0x44e267871680eb 0x46e06c83a1091d 0x1c9218dca3b0e3d 0x6430f431f8ba2)) (q (w 0x97c295815f01b2 0x21ec1418adf04ba 0xe432340d98492 0x108444182610743) (w 0x9fa1dac2490626 0xe8612482810742 0x2eb2200c1ef07e9 0x12d415a442985a2))) (q (q (w 0xad620f8b3f10b6 0x27aa214c3130851 0x9943cf444390ea 0xcf4090447980b2) (w 0x2274085407d80fa 0x30c078807d14de 0x1dfc16b873c80fb 0x3c620f84ee8187)) (q (w 0x1643bf410b97f6 0x4fc05941218efa 0xb6c04185f0867b 0xa6e14d871a8107) (w 0x92435c810304bd 0x1634507448b85ae 0x223c41c820d039a 0x11da106c4571382)))) (q (q (q (w 0xbdc38d449b8156 0xa6614c871a8943 0x129e2ec83410ffd 0xbde17b832511c5) (w 0xc9623b89170951 0x288211fc23f125d 0x1ed41b0446588ca 0x201438d44ab86ca)) (q (w 0x1f3453f86a0896b 0x10d428682ac8983 0xaae1558b92855b 0x11ec1c5860d07e9) (w 0x1c6a1c5c13500de 0x33438d44dd89ba 0x114e2298514819b 0x7dc3d9880d04bd))) (q (q (w 0x20a0fbc34f06aa 0x153c42b44fd8b7e 0xff228acb07065e 0x24c1aa89eb03ae) (w 0xc0438d4093859a 0x5860b0871a8603 0x1c6a135c26b0e35 0x5ac38d426f84de)) (q (w 0x9b6136871a82d7 0x1c6a138c2710e35 0x32438d427384e6 0x31e063871a8193) (w 0x1c6a133c2670e35 0x9a438d40cf819e 0xa5e14b871a84d3 0x1c6a0b2c1650e35))))) (q (q (q (q (w 0xbbc38d428d851a 0x59e0b3871a85df 0x1c6a0b6c16d0e35 0x95c153416f82de) (w 0xa8e12b82a2854f 0xa8214fc257053d 0x95c0b842a184ae 0x5d612b817482e3)) (q (w 0x1c6a182c3050e35 0x239c38d43fd913a 0x14ae451871a8a33 0x1c6a296c9210e35) (w 0x260c38d40ad815a 0xa6014871a8aa3 0x1c6a2abc9ad0e35 0x212438d4559939e))) (q (q (w 0xc9e193871a8ae3 0x1c6a2c6ca650e35 0x298c38d459d94e2 0x168e54c871a8b43) (w 0x1c6a2f6c6df0e35 0x95c31643238646 0x17fe312871a8bdf 0x1c6a301c87f0e35)) (q (w 0x89438d460d8cd2 0x184e44b871a844b 0x1c6a30dc2570d45 0xf1c38d43d987b2) (w 0x34612b80d0878f 0x1c6a070c0e10e35 0x73c38d425787c2 0xf864ff871a839f)))) (q (q (q (w 0x1c6a03ec07d0e35 0x20dc56642f785ee 0x3c43e6437786ee 0xf1a078c5df0c0e) (w 0x3dc1ea43c7827e 0x52c131462381fe 0x18ae17782708c4b 0x7a2316c4951335)) (q (w 0x13ec22641e9858a 0x7b405583f4889b 0x113424c8a1701a2 0x2a40f683f509e6) (w 0x113424c800b0aae 0x202424c84168017 0x115c413400b8016 0x2e24c84770016))) (q (q (w 0x18c2055c2291099 0x135c48687cd0986 0x7b609c8aea81a3 0x105e5368487091d) (w 0x177c3e6875915e9 0x121e53f890c889b 0x2dcc26584bb131d 0x1c72247c5df0be2)) (q (w 0x52c62746318372 0xe3e121838e8c67 0x23722bdc4030af5 0x21ea255c4ab0e16) (w 0xa2231ac1ff0406 0x94406e43338666 0x251442782850076 0x2cfc32281810aca)))))) (q (q (q (q (q (w 0x15ea01dc3130cfa 0x71c5b88b8902a2 0xbc4066889a8af7 0x10f4260848e8c7f) (w 0x227c39885df16e6 0x132c25d889b015e 0x1cbc1fa872b05e2 0x1114292850f0c7e)) (q (w 0x1cc2178c45b089e 0x1c5c28984e7113e 0x1c9439783f5099e 0x10cc227844505e2) (w 0x1c92178ca0b092e 0x125c1788445805e 0x33439e42f19416 0xac289817109ce))) (q (q (w 0x113e24b84cf1136 0x226c31f802b02e1 0x1cc42bf872f089e 0x21442e5853d0826) (w 0x116c219838305e2 0xc1c3bf42f19416 0x1c7a183c4e70e7a 0xc1c289812506ce)) (q (w 0x177c4f585a90866 0x15d41e082bf099e 0x226c05788190ffa 0x282c24b81a313d6) (w 0x177c17881670292 0xc1e1c1853d0aea 0x14bc1b3c0af1135 0x206461144138706)))) (q (q (q (w 0x59c0a4889b015e 0x1504183873105e2 0x111439742f18706 0x1c9c505849705e2) (w 0x1c9a178ca0b093a 0x12c2183ca0b093a 0x11160c088d303b2 0x6b404481d91269)) (q (w 0x19cc0a4827d035e 0x1cac42d8851082e 0x226273827b088a 0x226c05782610199) (w 0x214420b814904f2 0x1f3455080890402 0x12ec38b83c1045a 0x1c6451d84cf0996))) (q (q (w 0x15d418384e70e5e 0x282c24b87250afe 0x16c5c482068113 0x12ec26585df0492) (w 0x282c24b872483b3 0x341dc83de840f 0x1e4c4288169036e 0x76415f872b06ba)) (q (w 0x38419681370782 0x133c38f87170486 0x160c2ba82f10706 0xc1c1038a3b0112) (w 0x2062044c57f0e5e 0x18042aa40e186ce 0x14f20b4c181035e 0x5a2044c3830112))))) (q (q (q (q (w 0xe0c38c872b0402 0x2b545c5416985e2 0x17c40d684cb0976 0x1cbc0c087cb011e) (w 0x15d438c872b0402 0x16f42da85bb0a7a 0xbc183838302d2 0x5a40a4885082d3)) (q (w 0x22610380890e06 0x21440a480e102cd 0xfd2044c71d0112 0x14bc44f871f1322) (w 0xe0c39784cf0e2e 0x24243f880af060e 0x5a6459826081c3 0xcca0ecc725072e))) (q (q (w 0x7641ef81b7036a 0x125c05782f10152 0x38439881491416 0x14f42c18171060e) (w 0x224428802b0706 0x2a6428802b001a 0x1ec420980990efd 0x1841ef839702d2)) (q (w 0x160c0b880a9032a 0x52401587310afe 0xbc41c188510a7a 0x3840578089060e) (w 0xae44d8a0b092e 0x139c5b982d51345 0x30c3a18737045a 0xf0425d84cf0996)))) (q (q (q (w 0x14f439885750bbe 0x125c2e983830b9e 0xa2c183889b019a 0x282c04483c50056) (w 0x1fa2015c7f10e5e 0x282c015846b078a 0x266155834e8113 0x9c201bc037067d)) (q (w 0x7a44f440a982da 0x38631a86068187 0x4520b4c2c10eed 0x203a064c06f0192) (w 0x1d541a7411583ae 0x27bc20f8b8282db 0x7d45d14171931e 0x164c48641b59256))) (q (q (w 0x7665c98681036f 0x7d643d80390fbd 0x8061a9888705a5 0x1d42103c0bd06ed) (w 0xab41d6427983ca 0xd5c29986b50b6a 0xaae26289310d1e 0xe742be867b0de5)) (q (w 0x10d42da83cf0a66 0xaae26282ab0e9e 0x1cb2156c56f102d 0x1c94154802f033e) (w 0x10fc46842d3878a 0xb4c42a8499004e 0x1a9431b42d38a16 0xbc61b787170bde))))))) (q (q (q (q (q (w 0x266c1fa806d155d 0x1c82036c495004e 0xe3c10b430785a6 0x1c642b482d30e52) (w 0x3ba10bc3070ade 0x15a410b806d0fe2 0x1b6183898105a6 0xa741ca40ef885a)) (q (w 0x157c12c87c0842f 0x1fc410b87af0f7a 0x1b6183806d01de 0x1c642b684790f55) (w 0xc1c07787f100da 0x1fc4132406d85a6 0x3be16987250552 0xd0439687ff022d))) (q (q (w 0x1c9402c80ef0346 0x17bc3914059885a 0x2acc2fd82bf1096 0x1241fa40ef8b0a) (w 0x1ca451382f08093 0x1b416987210fe2 0x1644c080ef0092 0x1b624a833c8093)) (q (w 0x164024802f0e4a 0xbc154404988b2 0x1cb41e285da80b3 0x119c47640ef8552) (w 0x8aa088c11104fa 0x3ba08bc687024e 0xe7c07540ef87e2 0x38618c80e081d7)))) (q (q (q (w 0xfd210bc0cb0715 0x99624e83db0692 0xb1410e83430899 0x5f40f486b0853b) (w 0xa740d981ad002a 0x52438c89a507fe 0x1c5c06682710b42 0xb4e23582bf05ae)) (q (w 0x115c06689f504c9 0x130c3938717093a 0x2bd44e287d7013e 0xd541a68125061e) (w 0x9962ef871f0212 0xbc645b813511f1 0x1f5c24e813d14bd 0x1c5c26784c30e4e))) (q (q (w 0xbc62ef845b05e2 0x49c261897905d1 0xce443842e98bbe 0x1c5c45b8559001a) (w 0x1c6414685a305d2 0x86c178870f0452 0xf04084857704ca 0x96c290821905a6)) (q (w 0x1c7c1e2802b0e52 0xae395872f0bbe 0x16443eb84e709b1 0x9962ef88cb17b6) (w 0x6cc1ea81ab07a5 0x163438c822910ce 0xf042f982650e52 0x158c38f839f02b6))))) (q (q (w 0x1c3c2e9872b0e42 0x1c6414e89928357 0xafc13885a10292 0x1c7c1cf815b0356) (w 0x174c39587210ac6 0x10442f986bc8357 0x22e44e481d907ea 0x56c15f82c505aa)) (w 0x158c09a80cd073e 0x1d98e3e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1013427578131259513),(3,66527433515093),(5,123709488275657),(10,11953868503918762827785),(11,1135037963283595461),(15,7674638256168252850309),(16,14610393298168948572204),(17,1139516820878729288),(18,123703179010133),(19,1139534415481471191),(20,68916630931832553533055028),(21,41875347348856902223049015353068412980),(22,1031440876323504277),(23,139102516093015),(25,47832446869511),(26,2029380564179484909574),(27,1842011281465352196),(29,172883549220833401560516293576421726847017),(30,423386197420032007),(31,855785096552194183),(33,972891882211803271),(34,302088200883787143912926838834),(35,8781690615065086386311),(36,139103321989175),(37,123709353959617),(43,257522661221307970811783872528),(44,139102583201879),(45,572025875844210733),(47,7674750846158937096327),(50,62871559003799854209179781),(54,123709488275649),(56,7674624745370176069774),(58,7564025361115448058004),(59,123709689569484),(60,76775497444670171669586105),(62,77077212075463598836686900),(65,563017027187785773),(66,33249297426088228964261943),(67,16912711765),(68,15369674953),(69,3099179117818564100100),(70,1139536058171293783),(71,3837170492802037260324),(72,7637744768020833730696),(73,562985691106353184),(74,7674638256168252833927),(76,14905541237433833062432),(79,38388006958739093681815596),(81,38387195238940657974779959),(84,1031427680371900468),(85,4685765758937326682129),(86,118208037281844),(89,123709555400864),(92,123709555310752),(93,2361467000100808409132),(95,123709555400911),(97,123617277034373528068292625),(99,117107988783156),(100,6936696433976565342260),(102,117108525670452),(103,117107988668468),(104,38388006922706447633989661),(105,38388006931717495716503634),(108,30528586971505176942649382),(109,8486529200182671515712),(112,572024226576769071),(113,972895730703843460),(114,13503588686185123004494),(117,33249297426088229165522985),(119,1139536065151549513),(120,38388006891177951707627582),(123,69827377619015),(127,69827377635407),(128,3099179116718851145732),(130,30240126803997),(131,35738288889877),(132,572024227247915055),(133,2576168106051072734124731871535159),(134,468430990793498671),(136,17115575196125202663735135928985116676),(137,10470006881),(138,270246217769164845),(139,980468157966578024442530897949),(140,1499222),(141,423386198628032519),(143,139104865656919),(144,1139528367697559616),(148,436900845800628241),(152,455617247499208736162452267081),(153,123709353992393),(160,869299194304897169),(161,15101239497),(173,57179772624966),(175,1819489987813892140),(176,95119098552372),(178,92919806599220),(179,125905424130100),(180,35738087759892),(181,828757449729155124),(182,35738289020960),(183,125905155432500),(184,2576135920818977133846715372519468),(186,1026915284114505781),(189,2028389529189993293027295000412166),(194,572013781216280623),(196,2140043014223769698320),(198,237713202851774116047855476780),(203,1004359347591594057),(205,4381527874628413211676686955225129),(206,4095645602710534299656),(207,16711688264),(208,1035927981531652233),(210,12483698833),(213,2230335887119950151659922060053959909625462812),(218,4685968447862754123823),(219,572025879065509935),(220,139103321989303),(226,544994935452770372),(229,220455974060076),(231,1139516820946296884),(232,75260318207929482123681833),(236,2375290726590347326459550740609775426884575284),(239,38219686409191928479613787886074535972),(241,1013416031379914917),(243,12819341489),(244,1842040971433844782),(245,2039894),(246,123709957972125),(247,15101288605),(248,6510272597),(250,34088551882759),(251,222852783929048800919285923860),(253,269901457077455982749745725444),(254,106113677631585),(256,1000293937535716012892723871773),(258,4612118410726296109072),(259,55531041890309),(260,9335092933426806947985),(261,314474552673895213422917165100),(262,5152356030628971475908617729310921),(263,314474552489441285133971152949),(264,463926290647719977),(265,1139516820946346144),(266,8302016736649012650144),(267,959379980864856197),(268,4686036001857030864941),(271,126457259958377),(274,8449563658843489337396),(275,9371981927318366920809),(278,572025878663061551),(282,534854476883333206078308917289),(286,106115490054289),(287,1148524020469547165),(288,436896997912944672),(297,468429891751714824),(298,172884213794311043373052668386732539232300),(299,69219010019235597269631028),(300,139103723774005),(301,126459139006569),(306,172884213672609159018007176184888570683420),(307,103916265185332),(308,101715899752500),(309,103366442385460),(310,103366442254388),(311,101166076821556),(312,103365100077108),(313,846777896022474804),(316,468429891147636781),(317,69825297080375),(323,1076430138319052855),(325,869295341517209652),(326,101717107875892),(327,136901613240372),(329,4685941425712012869679),(331,106115288604724),(332,136902151184436),(333,136901614182452),(335,864792845495894069),(336,1116998273120780341),(337,1116994424628641845),(339,1116998273120665653),(340,16980295892),(341,11602052034090598922050295694202444502266798243861),(342,4464440855001540378631),(343,10469777493),(344,2039934),(345,314474552452529779289507725340),(346,20272978535754455203817894705942085676),(347,549493036447866899),(348,4464607518428148318249),(349,835638),(350,436884902009708561),(353,468430990323638319),(368,69827377356839),(370,15101313169),(371,7711207437308577259537),(373,106115557081245),(374,562985691240636436),(375,103916399468596),(377,3837138962656239099909),(378,85770296074293),(379,106115422724148),(380,1139533865389334624),(381,9408866404422468894877),(382,53332421566486),(384,103915459944500),(385,140202833731744),(386,139100905775156),(388,17531453724441157293981700),(390,123314270987379752888311884),(397,7084121750183130882103),(398,15101239368),(399,1892438),(400,37781809897317778159878148),(401,140204712902708),(402,9150593984538508632212),(403,1148524020200898612),(404,15100813376),(406,12953575596),(407,69825297276990),(410,28412966872730374338822148),(411,16979828788),(415,224851335888900),(419,1076416942569087049),(420,1013430327178821792),(421,468430991934496847),(424,31435871794158843229233184),(428,572025879400980509),(429,123708011126856),(437,127007486189744),(444,14942434725584272367692),(445,1035953272043544681),(448,139103590523081),(450,959377234770149510),(451,21103746030642636462387523621575049257),(454,125908376780933),(464,3173222820734921252885),(467,131404458352765),(469,106115154313268),(470,807168341448901064183173947460),(471,981902929958609095),(472,4685968447310448222249),(473,571990141984759834),(474,38386567995586860485615652),(477,127008023109777),(478,999917878962151559),(479,4058752127208975163439),(480,69827377856572),(483,123708011642932),(484,391853303446970375),(486,2576175538225112369901912153579564),(492,125908376657972),(493,1013427027905683604),(496,15369347124),(497,382851053202612229),(498,139096341798996),(499,12952805461),(500,486445391383535689),(502,224306412503116),(505,4686036000755103023157),(507,25389656068923176257732614),(508,562985690300915729),(509,1135023662652203037),(510,103915527053364),(512,123708884222109),(514,252558206272996199300352745478),(515,1026935627428962436),(516,1135037963283333292),(519,1139523418821107852),(522,125908712857806),(523,8522967770889374326806),(524,959372835784204340),(526,3837314625581896466439),(528,571992890495377430),(529,4686035992509705363511),(530,38387453479846891496267846),(531,8781690620562644451462),(532,4686035980413466746921),(533,4686036000755103023164),(534,1761400),(535,30527775292244086690578438),(536,9298194951023394496617),(539,436900846203306001),(542,572025875709927444),(544,106114751635604),(545,37782916828106973918961700),(547,8523368653386268418184),(548,116558702551137),(552,4538191810746502094868),(553,123709958062285),(556,16980123700),(560,3136320334185749331972),(562,4501446956782230888501),(568,123709488177345),(579,314474552969038610054706028588),(580,69827377741871),(581,4686035980413466746909),(582,67625804152854),(585,562985690569449504),(589,999919528296751238),(592,106115556941876),(594,314474552415622775944287592494),(595,136902151184424),(597,139101174431904),(599,562979093835259945),(601,2109620688057955812204622354128902),(602,101709120962600),(603,122106193677446371126640672),(620,3542180232303420735516),(621,1837537373954097228),(622,1013428127953821748),(625,1783495277937418316),(631,3542202753600629358668),(632,31435871780652443064893447),(638,563017029201076269),(641,8449613206687674122437),(650,38387195238944507204976679),(651,7047228249940882546761),(652,846777894210412596),(655,1013427027637182621),(657,47832917008403),(659,4612068867280560570412),(661,101166680801332),(662,118761551274036),(667,21104009726730516808828613063193690170),(668,118761551274131),(675,1499262),(680,117111142981684),(681,468430992672546863),(683,118761551192116),(684,959367887377899572),(696,117107988676660),(697,8322211925),(701,1639378987799453737),(708,127007553093807),(709,463918595878346759),(710,1031424931324395572),(716,139644487065687),(718,1148515222295814196),(722,117107988004892),(723,31435871780660140451684425),(725,85768417058849),(727,1026939476592132296),(747,562985691240636452),(755,1144000075715584085),(757,1819489987679658030),(758,106115287662644),(761,6107619398),(762,7379161555776615931945),(767,81922609283100),(769,846777895552704564),(774,1031427681043161140),(776,213856219611140),(777,1139527816062410804),(778,216055242866692),(779,243207025469734916),(780,218254266122244),(781,139095066730549),(782,213858904293420),(783,222652312633348),(784,3318039),(785,4686036001855554265096),(786,270245117720600596),(787,10470006869),(788,3837386691974577856580),(789,842263300809064500),(790,8449622215536330580174),(791,88859811125191751070040070),(792,139103321989174),(793,4021858611570007154696),(794,61026586763311),(795,382838957366747165),(796,3837251552646923583495),(797,3252501),(800,6494042131851214160008),(802,3252503),(803,25995041347460474903633926),(804,3320765255823988736044),(805,3350807),(806,571992889958408224),(807,16979968157),(808,722987208486467894123423760388),(809,3318043),(810,3350811),(811,77077211823232327721869353),(812,15033409621),(814,28715308972093318854197292),(817,3219749),(818,3252517),(819,571987392802971689),(821,2039910),(822,2072676),(824,3252519),(826,30225285519868054475153412),(827,631406847849362325410199158806),(828,216057927548972),(829,1787975784867209222),(830,217707194990636),(832,222105241501740),(833,224854020571180),(834,4058752127207096115207),(836,3350833),(837,13503588675189469765710),(838,213861052039244),(839,216060075294796),(841,10847144930335655264275),(842,252568181091784311385539313736),(845,3350845),(847,37479061866046405432614940),(852,2072749),(853,3252549),(854,3837386693622905561120),(855,3318085),(859,3252551),(860,4686035980413466574877),(862,222657145061452),(863,218259904036963),(864,217709342736460),(865,3837359656632179826705),(868,3542180230654153293840),(870,1787976884513071108),(871,16980418621),(872,140202833592431),(873,9335115477815639122096),(874,17114456236),(875,2250741493063529701382),(876,7121298993149788815517),(880,12953518237),(881,936844940499099784),(882,486445391383175204),(884,3837377668281373466665),(886,14899962043),(888,3025504733163744821267),(894,18135842856281024290144260),(897,1892478),(898,32946549349750620708782124),(899,311992023466418580665611681865),(900,119685870012375052243550249),(901,139101174489277),(904,802216581217963559589350285382),(905,454893802491289620),(906,17281992426353354334483322461829537862),(921,139103590424753),(933,3837386691972967055367),(934,38387379737914290452594750),(935,38387896246746154290192452),(937,38387896273771601955930159),(939,4685909879623900274705),(940,563017027993190445),(944,1013431966311391261),(955,32989308690452),(960,139101174472756),(964,15101280465),(969,959370085461631123),(985,292763115857379348),(988,4685936901221664596009),(989,8522967772538641850423),(996,463922444504809545),(998,69827377741886),(1000,463922444504735766),(1003,314473646016437503046470606892),(1005,17114325164),(1009,972894630990553221),(1010,8191178622027588354190),(1011,495453140528439366),(1012,119305065365576),(1013,119305065463880),(1014,1116981226327769152),(1016,2072805),(1021,19647295310230786880356356),(1022,101709120978984),(1023,101712879157288),(1024,51682885427219),(1029,572024229194113079),(1031,32989040255012),(1036,30240126828564),(1037,16980418748),(1039,463926291520200745),(1041,17114603665),(1046,16912228437),(1050,69825498669118),(1054,463926292795432998),(1058,4464575966839121977352),(1059,4464566955791106752548),(1061,32989040254996),(1063,571992890495352870),(1064,125908377215140),(1065,972894631259349128),(1066,12953329760),(1067,572010484829143110),(1069,4095636601008770613294),(1070,887266306565939270),(1074,436900845800923153),(1075,109960826789897),(1083,572010484829167686),(1086,69826370822199),(1088,3837377660034230853670),(1089,571992890495377446),(1090,14228103265),(1091,69822679752751),(1093,3726625148993387438100),(1095,1135037963283595468),(1096,106115221553309),(1098,139091912335380),(1103,17114554525),(1104,16980418724),(1108,30240126844950),(1109,14497259541),(1115,117110270566547),(1116,986391683225854100),(1119,1013428127618637984),(1120,65289853040595266313822249),(1126,106115691372716),(1129,38387490413869084560539692),(1131,1013428676904648840),(1132,136904298799288),(1135,8781474434586324025489),(1136,468430991934283783),(1137,104466222637213),(1142,463918595878494230),(1143,1148524019664003133),(1147,4058752127208035786790),(1150,828762946816958503),(1151,391843407506776071),(1152,544992186539229222),(1154,1031444175731146949),(1155,1013416031379914924),(1156,15369609417),(1157,139101174472878),(1158,69827377872958),(1159,8523409190730717003911),(1160,14698602653),(1161,25994192765705135744663556),(1166,454896551404675113),(1167,37478951172067865758367772),(1169,14967038156),(1170,1067409743313969188),(1171,1148524020469465248),(1172,454892702778236933),(1173,69827176046639),(1175,1148524020469465245),(1176,4575283472122610548780),(1178,2361444477154332344336),(1181,69822948237350),(1182,463901001746030614),(1186,3837386676580274069545),(1189,4612176966317611827237),(1190,468430992672219143),(1191,27203967239142594794635270),(1194,3837386691975785865248),(1197,486445941273698372),(1199,57181383270436),(1201,558506283218092081),(1203,3800452665382795665449),(1204,69825297129531),(1210,572024229395554336),(1211,563007134804353069),(1212,572025876515348512),(1220,572024229395554366),(1222,463922444773285961),(1223,4021840617514677665836),(1226,1819489987478298665),(1227,571992890025566240),(1230,4648863265240792809516),(1231,292764215503224849),(1232,562985691509088288),(1233,314465183056012789434441646124),(1234,468430992873914404),(1239,572025878461554743),(1242,1824027674583752780),(1243,14942434723934132338750),(1245,436900846203641888),(1246,562985691710226461),(1249,14905541203348301398060),(1250,69827377872990),(1251,1148556458747240655),(1252,7564011834922329342097),(1253,2072781),(1254,314455812589494558115252715524),(1256,3837359659931050475552),(1260,4612154448320548937801),(1264,463906499438460975),(1269,563017030878896181),(1272,136903493492920),(1274,1013428677307343008),(1278,3732416491514292810961997271851081),(1281,100615448576132),(1283,4575283472122610548773),(1291,14497259653),(1293,140202632265903),(1294,123709958054089),(1296,549493036112338997),(1298,139104060186781),(1299,16980123805),(1300,140203706294462),(1302,571992890830938160),(1303,571992890830938144),(1304,136904298897556),(1305,436884902143926289),(1307,123709555318944),(1309,4686035998007800373303),(1310,118211795853513),(1311,562980193548083220),(1312,8191286718314249896071),(1317,571992890495352854),(1319,7563957791726800871560),(1322,81917643251765),(1324,436884902144081949),(1332,562985691710398496),(1337,2089249138005804045390101610545156),(1342,224307687710798),(1343,38386715538020300621275180),(1346,1842018980395655174),(1351,16617114660564635238629881849370001412),(1357,828762948495523990),(1360,572025879535558743),(1364,123709353959584),(1368,139103590424733),(1369,139101979811997),(1371,544996034964398118),(1372,123709353959572),(1373,544994935452770340),(1374,1035953266741813289),(1375,224306882322510),(1376,76469022657601429519638569),(1379,463926290647785513),(1384,3800484190580187258921),(1386,33539064520742),(1388,7858979565325093773382),(1389,123709958037705),(1391,47832447107091),(1398,68726725025851),(1399,10256777048639016419346),(1402,38386900045993434027507756),(1403,4464566973385440542788),(1407,2039862),(1409,247606143699950350403966746630),(1415,3837359664329499680836),(1416,572013781216305199),(1417,1876092),(1418,454892702778335252),(1422,572004986935435337),(1430,572025878663061566),(1434,463904850171043881),(1437,27204041026120537960800260),(1439,4095636594410358423596),(1445,572008833883758630),(1447,38387232159450402621153321),(1449,1842007985816510510),(1450,4685936917166730846270),(1451,4686035980413466746928),(1452,31131795439656287464644612),(1453,38387232159441056772317225),(1460,454896551270432809),(1462,454910297112125460),(1464,68723436593188),(1465,572024229798355023),(1467,572013783632502857),(1471,4464575992130506661895),(1476,68726724976693),(1480,30829748429675369062522886),(1481,1819524072808636460),(1482,4685972948712528855103),(1484,982955826473883111824445194263),(1485,15053115172981817532478),(1486,31435871731112846626840617),(1489,554003234286264358),(1494,2398355985748178935849),(1508,572025877991931983),(1516,1837537373148790860),(1517,563017030409134125),(1533,572024230267854903),(1539,3726535066004918345748),(1542,217711691604046),(1547,1499238),(1552,1892406),(1553,2089014),(1555,2089062),(1563,31434395847454166983286789),(1565,468400752277233669),(1570,292763115857453076),(1579,2072637),(1580,869298094524956832),(1583,31435023117832311015792677),(1590,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752634 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc22581a5012d 0x272408783f501e6 0x1c9a079c1351172 0x237c22e858f1542) (w 0x3cc1fe86e3046e 0x6cc0d6804d02ee 0xd34187825503c2 0x177c0848135019a)) (q (w 0x88c0b887d681e7 0x1ca42c6871901e6 0xf0408485f304ca 0x3e406681ab03b2) (w 0xe7c0ad846b0bbe 0x1c7c2e9872b0ac6 0x6a411540f38e42 0x1b24480868907aa))) (q (q (w 0x1f5c276817114fa 0x5c61cf856303b6 0x1b0436486ab0e21 0x16442768424834b) (w 0x2f6c5c941a981fe 0x49c0b881a5069a 0x133c0d486bd0132 0xb5c1e081090be6)) (q (w 0xe7c0ad80f30e2e 0x11ac01587210ac6 0x174c39585df0e3e 0x9432c402b8e5e) (w 0x1cc4397802b0e46 0x1c82015c47f00b2 0x96c2b180598112 0x1c9c01280f081e7)))) (q (q (q (w 0xc2c26384d1097e 0x6ae576852682e3 0x6ac25684d1131d 0x182430385910b26) (w 0x151407941ab8eb2 0x1c9426e872681e7 0xb1438b802b013e 0x17f438f82d705a2)) (q (w 0x8ac603802a83b3 0x1364093810701a2 0x29f44c7850f0d12 0xd3c1e0834d0806) (w 0x1d642c884ad03b2 0xc2c3e6890d0b26 0x177c2fe832b0e3e 0x1c820b8c1710e46))) (q (q (w 0x305a0ecc7290ad2 0x183438c417182e2 0x5c419d873083b7 0xf3c008803682e3) (w 0xc4c1f9403787ae 0xc6402d89c283c3 0x11241fd87448457 0xc842c586be846f)) (q (w 0x27ac25f86c10a52 0x177c2688a21101e 0x2d405e845f05a2 0x2f6168884b0846) (w 0x95602481b90edd 0x2640f4892b132d 0x132c25d86bd07da 0x1c6204cc5df025a))))) (q (q (q (q (w 0x128413941c38386 0x90e121871883d3 0x1ce20b3c1670e31 0x2b62132c78d0992) (w 0x1594003429d81fe 0xb56273896685a7 0x110a0dfc1bf0e31 0x126c1d742e982a2)) (q (w 0x1a0a178c3b7147a 0xd3c1aa830f0446 0x2cfa183c64d16a6 0x640454333883e) (w 0x1f8a19cc1f50117 0x16ac393433b893a 0x173c1a0802a867b 0x1c9a015c5d50e4a))) (q (q (w 0x17243964343825a 0x712015c02b06af 0xa720e2c57707fe 0x7ec1f4429d8732) (w 0xdde28383bc86cf 0x11a1a1c3430e1d 0x164c1df40478b3e 0xe2e25f85728707)) (q (w 0x8120dac1f90369 0x177c0844205898e 0x6a61d281a88213 0x94a1c7c5630799) (w 0xfac10542538ad2 0x66e0cd88c08417 0x1c6211cc2390e31 0x58438c423b8476)))) (q (q (q (w 0x8be117871882c3 0x1c6214ac2950e31 0xa5c38c42918522 0x9161228718852f) (w 0x1c62119c2330e31 0x1a438c42318462 0x18e031871880d3 0x1c6202ec05d0e31)) (q (w 0x59438c406180c2 0xa36146871882cb 0x1c620c7c18f0e31 0x64c38c41918322) (w 0x6660cc87188327 0x1c620b1c1630e31 0x65438c406780ce 0xa6e14d8718832b))) (q (q (w 0x1c620ddc1bb0e31 0x6f438c41c18382 0x5ce0d18172837b 0xa9a152c1a30549) (w 0x68c15142a78346 0x68e0d1829e8547 0x182c2da84c50a6d 0xc4c1b7880b12d2)) (q (w 0xb6c31983c0853f 0xe5e2c98752872b 0xa241ae818f05d5 0xe6614880e90656) (w 0xe96121829106c9 0x97425985bf0839 0x6264958188875f 0xede11d823303a5)))))) (q (q (q (q (q (w 0x374330800302b9 0xb0416686210c3a 0x61c12f82610bd6 0x92413f83a10502) (w 0x16041c48542830f 0xef612185b284ff 0x1cba0f4c0cd03d1 0x640ae43bf87ca)) (q (w 0xb241258b7104be 0x8d20aec6630cf2 0xe2423e42358ad6 0xee40cc855a8713) (w 0x2f605e85728333 0x3021dcc16704dd 0xc4c21543cd856e 0xf962b5888087bf))) (q (q (w 0x6e00e801b1031 0x44200ec2c90eed 0xc540db411184ee 0x27142a9865c836f) (w 0x148446986070fce 0x55c29a42778bbe 0x13c49a43eb8af2 0x2c41848881035e)) (q (w 0x23c16c82c7006a 0x24a448e8151162a 0x18a4503404f8492 0xc2629083e9134a) (w 0xfc632b84df12cd 0xfc21f9c90508f5 0x1b4c40d43f1873e 0x15ac02743fb8afe)))) (q (q (q (w 0xbfc31b8746809f 0x1ccc1fd43ff857e 0x1240dc876c87f7 0x8ec2d941b98efa) (w 0x51436c423b8b06 0x1ae0c8806a8827 0x3ae39580eb0e41 0x2ca20ec6270e45)) (q (w 0x11c213441f892a 0x14fa023c59f0326 0x104a0c9c1630b06 0xd9a023c243008e) (w 0x14841b782070c52 0xe8412489e1030e 0x2d42378036830f 0xd9e2e68724806f))) (q (q (w 0xfd2211c02b0e39 0xc0c1fa442580fe 0x7b609c81ed03de 0x21618586d10109) (w 0x22fa181c6310e5d 0x7c4392442788ae 0x1c9221fc5cd0e4e 0x1c8c2e6843f004a)) (q (w 0x97c161899c887f 0xb6c33a425f803a 0xb0e4258819003a 0x32221c6590ae5) (w 0x1862033c06100ce 0x317a222c6710d26 0x2a2226c25d08de 0x118c2e040a98602))))) (q (q (q (q (w 0x23c01a430184a2 0xbcc0d840358492 0x9f613e8b98811f 0xa0e128809d0505) (w 0xeba179c249095d 0x139421b43af82a2 0x19f413e82fd0d7a 0x132c162831102be)) (q (w 0x124c11482bd1466 0xcc4514415f825a 0xafc2fc427d8b36 0x11d4057840b1096) (w 0x1abc38842fd88ee 0x102e0b381bc8623 0x246031806f0121 0x2e22065c0cb0719))) (q (q (w 0xbb21c6c1c7131e 0x179c3d3444f9156 0xd4c0da8b5288bb 0x118e3d98b93069e) (w 0x1cc2180c54b0601 0x16e40c444678b9a 0xdbc1a982210ca2 0x2e4c16085eb06e2)) (q (w 0x118c3d981f7075a 0x131425c83ed006e 0x7d4180818a8313 0x179456a887d15de) (w 0x7741718a7f0392 0x62e12488191096 0x13a423f850d0311 0x138c35b8665136a)))) (q (q (q (w 0x131c0c54189898a 0x131425c83ed006e 0x4dc1cc871d0a1a 0x1a640c4871f0486) (w 0x138c4da86450ce2 0x131407c847f09d2 0x12dc4d1418988ce 0xe8c278418b8d7a)) (q (w 0x9742dc85bd01ca 0xd54542846f03ae 0xfb40c582cd0f66 0x144c21a86bd0dfe) (w 0x212a0c5c4c50972 0x1d320e4c8190d3e 0x15d4394830b06de 0xbfc512881b0282))) (q (q (w 0x62c38f870f0e5e 0x144c21d8435040a 0x25a0c4c4670312 0x6243914097884a) (w 0x4d452780968313 0xabc0c48720812f 0x112c1fa41898e46 0x25e1228a4f012e)) (q (w 0x61c31a84051095 0xc4c01c860b0742 0x92452583b51106 0x175438e403992d2) (w 0x11fc2878039030f 0xb8a01cc18908ce 0xdc425881903ba 0x18d430541d78d36))))))) (q (q (q (q (q (q (w 0x2acc1fa41f78632 0x2bc208810f01ea 0x7dc0eb81c9157e 0x1cbc17f818704f6) (w 0x494288850f098e 0x119c01c871f01f2 0x72201cc7210312 0x143c263827b03ee)) (q (w 0xe601c8722821f 0x182a0ebc18f1215 0x1c7a0fbc60508a2 0x1ff438e80870426) (w 0x62401c81250b56 0x8140828716840b 0xe639181890072 0xe42e685d1044d))) (q (q (w 0xdec4508430820b 0xd4c28781f68313 0x15145c8888703fe 0x5240ee82c10312) (w 0x7d41d083b51096 0x41418984c71106 0x1c7c0c3803908fe 0x7641fd872e820b)) (q (w 0xe4082821f098e 0xdc62240398e46 0x1c428387e4820b 0x4d4074844b00fe) (w 0x143c1838abe80e3 0x41455f418989d2 0x131425c859111a6 0x16e42268ba2820b)))) (q (q (q (w 0x182c30281f7068a 0x62c4b48511020a 0x37c05341058312 0x7fc2dc82ad129e) (w 0x39434583ad0c92 0x1ad40768c4503ee 0x192c01b86ff132a 0x2afc35e868f0caa)) (q (w 0x14444b484c50972 0x1bc2053c1890316 0x194c30c80df01da 0xdc423680510c42) (w 0xf3c1ea86810cfa 0x31140fb841b0b2a 0xd1433d870881bf 0x2e6c1ce85b9062a))) (q (q (w 0x11bc01b83cf0e9e 0x25a428880a701be 0x12e426281890316 0xe6c2da82b8806f) (w 0x6ba053cb730b22 0x1ba206fc0510306 0xdbc44582ab04f2 0x1c7a076c4b9098e)) (q (w 0x60e39787291562 0x60a0fbc4c7020a 0x131c07681f7006e 0x11fc01c846701f2) (w 0x67201bc2af0e42 0x69c0c5885b0a22 0x6241da81050c16 0x119c33383131106))))) (q (q (q (q (w 0x12e401b803908fe 0x11840224105898a 0xc5c4ba8b3503ea 0x9240e4810f0bca) (w 0x131425c84c718da 0x206c3df40458cce 0x1f1c3c58ac107fe 0xcfc0bf8638821f)) (q (w 0x12e453f8abf0296 0x19ec32d417f898a 0x27441eb812f00a2 0x11bc361817f086a) (w 0x3b402280b50742 0x414087804598da 0xe42e6847f098e 0x1fea028c0f9006e))) (q (q (w 0x199c1898bad03ea 0x146028872081db 0xa7c0a488a10e81 0x12e423f8189076a) (w 0x112426480450992 0x173423f845d046e 0x9940288039006e 0xdf43a7403780a2)) (q (w 0x1bd40a7898f0d5e 0xb242bd8b7116d2 0x177c0e3824b1712 0x25a01cc4bb0996) (w 0x7e459f4045826a 0x248c17880e280a3 0x25e24b8a3d142e 0x1cb2071c5070a05)))) (q (q (q (w 0x17400641058cd6 0x9c05f83f4821f 0x2fe27d802788a6 0x1902097c4a70bb9) (w 0xb6c312414f8462 0x13cc27c862c82ff 0xa240eb835e8313 0xa44074832b0317)) (q (w 0x62e148818a833b 0x69e16482db0cf9 0x9e24a8189004d 0x244a0c4c495017d) (w 0x71e12480b1016e 0x72609582cf145d 0x224409b823918b1 0x5f40da81b083af))) (q (q (w 0x6d61bb800c82fb 0x6860dd81a10385 0xd720fbc06d0e4d 0x104a0fcc13705d6) (w 0x216c4e241ff8b12 0xcec45b800c840b 0x75c11782ea8427 0x8bc48541d79122)) (q (w 0x249a113c36106ca 0x53c0e9422f8882 0x8c6045880e829f 0x982093c1270d71) (w 0x8f211bc25d0dae 0x89e25382270e16 0x8e639886b90e39 0x78c48381cd0341)))))) (q (q (q (q (q (w 0x4ec11341e384ea 0x89e25386e08277 0x6f211ec063021d 0x734119819102ea) (w 0x14e43278067001a 0x2e20bac0890fc6 0x4e405cc49f146e 0x77e0ef86e88497)) (q (w 0x139c09d81290e1d 0x133c39782270e2e 0x1cc438f82270e2e 0x4a621687250e5a) (w 0x1cc42e480a30e39 0x1c9409481050e5a 0x259c38e40a3885a 0x1cc4273866b0b92))) (q (q (w 0x28c21687250e5a 0x4160e8872a8147 0x1cb2094c50d0e29 0x21742a1413b8b86) (w 0x8ec0b185830866 0x170c0514163873e 0x139438340a38e5a 0x67c38f41d189c2)) (q (w 0x1c9211dc72d044f 0x1ca212ec42d0b32 0x1c5a130c7210112 0x1c8439881c902ea) (w 0x1cb457f823b0e5e 0x8ec4d7873082eb 0x28c3f4825d02ea 0x170c391872d15fe)))) (q (q (q (w 0x17240d141758e5a 0x1fa4396819f0bba 0x3ba051c1750146 0x1c5c35c872f0fe2) (w 0x1c7405c824b024a 0x1c7c2e185c90e62 0x10b4393849f025e 0xca405c40ef8e5a)) (q (w 0x68c2ee412f8e5a 0x9d409783410e5a 0x1cb2097c72d093e 0x1c9c077812f15fe) (w 0xd1c51440ef8146 0x315c52a8a30825f 0x113c39741758e5a 0x1c9c24f871f02ea))) (q (q (w 0x23620bac72d033e 0x1cb40cf87210346 0x3bc05181748347 0x28e391872d15fe) (w 0x3be216872503e2 0x1c7c12181e315fd 0x171407787270ffe 0x2f415841758e5a)) (q (w 0x1c9405181750e5a 0x2f63968aff085a 0x15cc60684ed0f91 0x1cb4335893d0d9a) (w 0x1c94051845f07c6 0x1cb415880bd085a 0x28a0bac72d15fe 0x78e21687250886))))) (q (q (q (q (w 0x2d5c05a858b02f5 0x1c74176880f0492 0x117c0f188d9052a 0xb4439085c50e56) (w 0x1cb40ba819f0e3e 0x10b439280a30ae6 0x68a0bdc72d0562 0x5ec32c872d0b92)) (q (w 0x1c94051857302ea 0x10b40ef417b885a 0x15840a8872d0b8a 0x3bc39387eb08ae) (w 0x1c7c168817b017a 0x15cc2e2872b0e42 0x67c21687250146 0xf0a051c72d02ea))) (q (q (w 0x26d2021c3dd0086 0xdc39140bd82b6 0x19dc3e840378146 0x9543bf40ef873e) (w 0x5ee0dc87a482eb 0x13620bac1750f61 0xccc48641a38be6 0x24320dcc0bb0f9a)) (q (w 0x10f44698649021a 0x158c0d48b7702b6 0x77e051801d073e 0x12618180490e5d) (w 0x1704317848507a5 0x1afc000801b0026 0x19c440c82490586 0x3920d3c84b034e)))) (q (q (q (w 0x15e41e041e381fe 0xe9c0ff41f185b6 0xbec49741ff8b62 0x62e466818a8477) (w 0x107a125c46904ed 0x26ec35e4255828a 0x97626684bd136a 0x2062132c31f0e55)) (q (w 0x9720eec84b03ba 0x1744395425d8256 0xa2618983a084f3 0x45616681151459) (w 0x94c27684e70319 0x1114019811b03ea 0x69c0ac867d0416 0x38440c801d1096))) (q (q (w 0x2c3a019c0a30bbe 0xf459f81010036 0x133c550880104f6 0x384124800709ce) (w 0xf3a080c0a30bbe 0x252c29889c50902 0x16cc394858f0866 0x5242ba853f0b5a)) (q (w 0x186c397880f0782 0x1da08dc24904ca 0xcb40ff88b900ea 0xafc16e83630e2e) (w 0x40439388550236 0x1cbc3958033015e 0xce13282430c36 0x121424181e307a1)))))))) (q (q (q (q (q (q (q (w 0x6c00985c10c5e 0x19f454786bf0002 0x1be41248819003a 0x3840ae866f0d26) (w 0x441e840758bbe 0x1b3407b80ff0036 0x9ec20b80e50cfa 0x1c5a03bc5df01c2)) (q (w 0x2bd4185804709ae 0x165c393887d121a 0x1d403b84ed09ce 0x15a4070815d0df2) (w 0x186c39785df0066 0xf143958c210e3e 0x1cc402d80a304ca 0x1cbc3958c21184e))) (q (q (w 0x3082019c2650c36 0x186c397872b03c2 0x1cac38182650066 0x11e44a872e8067) (w 0x2c405b89cd038d 0x17343988a270e2e 0x19b4290874b0e4a 0x1cbc1248185008e)) (q (w 0x1cc438f80330ac6 0x11e05187250b9a 0x1cbc023819d0e39 0x11e38f82430e4a) (w 0x22a42a7843906f1 0x1d606e83d307ae 0xc000801b0026 0x187a009c0a30ac6)))) (q (q (q (w 0x1d2c4ec85c10496 0x190c00982c30a42 0x206400e86790d02 0x158c2ef8b110492) (w 0x4403a40138146 0x28c2b180030036 0x153405e89c48023 0xa0c05085c10a96)) (q (w 0x28c2b182490bbe 0x30400080108037 0x72c340863d0036 0xa02000c4cf1622) (w 0x92418b8b710672 0x19e432180008023 0x133c23580130022 0x1cc458883c5006e))) (q (q (w 0xcc2b187250b9a 0x164429340118146 0xd8c391830b121a 0x1c5c15f8255028a) (w 0x2c4400e8a3f1096 0x2f62009c5cd0e62 0xe8c342815b0b22 0x1a0c03687230cf6)) (q (w 0x17343988b110cfa 0x22a00dc0a30ac6 0xa040fa80fd0c8e 0xc5c1648b710766) (w 0x4439380130036 0x90c39285cd0e62 0xcc12480470e3e 0x1bf2008c725030e))))) (q (q (q (q (w 0x2bbc001809d18ae 0x9244f086790c86 0xcc18981f50842 0x4439285cd0e62) (w 0xb0411881688007 0x7d421081c90006 0x1c942e687310626 0x16ba001c46b0022)) (q (w 0x4e013849505fa 0xf1400980030e4d 0xa240fd40038e4a 0xfa4103836f0c52) (w 0x1c8c3f887290a42 0x1cc418981f50006 0x158c00887250b9a 0x1cbc0c380a30066))) (q (q (w 0xa2404540038e4a 0x122c176880f03ea 0x4e16883130842 0x268c324850f12f1) (w 0x6e2ef8b730976 0xc009c013030d 0x1c942e687310022 0x460ab866c8007)) (q (w 0x7943f88abb0e51 0xc0518033101e 0x1c74074818a804f 0x1c943978011004e) (w 0x1c7c121800303aa 0x9e29083ea8023 0x1cc4008805b030d 0x4600187250b9a)))) (q (q (q (w 0xc0088115030d 0xe39285cd0e62 0x56c0d4838f090d 0x28c2b18b77073e) (w 0x4c442a83a48023 0x4438e87fd0656 0x158c0018007077e 0x4638f80a30066)) (q (w 0xde38b88ef07ed 0x133c581812f0e4d 0x3bc06b803705ba 0xefc12488e10662) (w 0xcc2b18003000e 0x1cc461182430146 0xef2008c71f0022 0x15d435387110866))) (q (q (w 0x56c5bb83c10d1a 0x1c7c1cf81a903e2 0x1c1df801105b6 0xc05180330ac6) (w 0x16dc2d38320806f 0x20c0aa815b0b6a 0x23840ee880f01ae 0x28c2b1839f0492)) (q (w 0x3bc611804785b6 0x4401b87310662 0x158c00383bf0e3e 0x4600180a30066) (w 0xd341fb8619022d 0x29cc088852314d2 0x278417685d70032 0x158c003824911c2)))))) (q (q (q (q (q (w 0xaca01bc2d10146 0x1af400d8b93020e 0x56c5bb81b703be 0x158c003839f0352) (w 0x1c742a382d10146 0xc00383bf006e 0x4405180330ac6 0x177c27e8856806f)) (q (w 0x13428883d480eb 0x1d4398889f008a 0xe7c28581130686 0x1c1df80370126) (w 0x4400180330ac6 0x40c159404d8146 0x1c0d48b7703be 0x1de16880a30ac6))) (q (q (w 0x924023848d0105 0x1dc3988c23073e 0x4401b8093009a 0x158c0018007077e) (w 0xf92001c0a30066 0x177c051892b05c2 0x9d415186e08023 0x17a400180870bb2)) (q (w 0x93411b40338146 0x178c38b8611072e 0x15f44988a250dde 0x1b941b683730aea) (w 0x54440f852101be 0x1c9c05387f10e52 0x15bc2e687310092 0x1c9413c80a30006)))) (q (q (q (w 0x1ee40c340378e5e 0x17343988279008f 0x1c9401b871f0006 0x91c4338844806f) (w 0x212c15f835d0436 0x8ac31081370002 0x2cd4151830b062e 0x9e41e285d904ea)) (q (w 0xc01b84cf0e2e 0x28c39285cd0e62 0x28c2b780388003 0x1c9400081868073) (w 0x1c9423581f70e3e 0xcc0c340018e3e 0x1c9438f80010e46 0x1cc401b8013006e))) (q (q (w 0x61a000c7250b9a 0x40a580df006a 0x1c9405180030ade 0x289449281828027) (w 0x52c38f80130e2e 0x1cac39780030002 0x11c3984013863e 0x4c00187250b9a)) (q (w 0x61a009c31f0e56 0x1c94000801305e6 0x52429f40018006 0xd6401a87290aea) (w 0xa8c3708717009e 0xefc2ec82750792 0xc2b78001000e 0x1cac610871f0146))))) (q (q (q (q (w 0x4e39585cb0e62 0x309c39884291841 0x1c1df872b0026 0x28c001856f0002) (w 0x8b401c86808027 0xce051856f000e 0xe3402a817d0c91 0x28c2b7815b034a)) (q (w 0x5445b88276806b 0x56c35e8033006a 0x15bc0038b770352 0xc32019c39f0146) (w 0x28c00387110be6 0xd634186b1073e 0x263c37a834b0621 0x2e240ad85f30af6))) (q (q (w 0xe7c051856f000e 0x16ec0cb860e806f 0xe7c47b85550b1e 0xe40c08c228073) (w 0xc2b780010662 0x69201cc0130146 0x9c1ca807500aa 0x2ddc0d4815b0066)) (q (w 0xe7c051856f000e 0x874086834c804f 0xdc0ad80348067 0xd61cf80a30ade) (w 0x20f45b4837316b1 0x23b201ac035103e 0x16fc1268c3b0c2e 0xbcc257822301be)))) (q (q (q (w 0xcc01a814b02fe 0x1cc401c871f05a2 0xefc009839f004e 0xc2b78001000e) (w 0x5d43d440018146 0x4e03480448007 0x17ac32489b5086d 0x14e40da83f4804f)) (q (w 0x244451e84970fc6 0xd609b84aa8067 0xc012802f02f5 0x16441d4400385f2) (w 0x19c0c781c0806f 0xa4419588b703f2 0x10fc3d340398486 0x13626584da808f))) (q (q (w 0x13e272834b0a25 0x12741ed89f50801 0x13d41bf83f480ab 0x4e402a40758086) (w 0x1de28081ec80ab 0x26da041c5d11579 0x2dc405d86810aee 0x1dcc0a880110336)) (q (w 0x20c24b85df0baa 0x20d438240838146 0x2ec5b9881f0dca 0x440f88b710372) (w 0xeba008c5df02a2 0x28c2b582e90806 0x257c1d7408785a2 0x22e051856b02a2))))))) (q (q (q (q (q (q (w 0x1072049c8e3047d 0x2e00087210016 0x1c840058139084d 0x2841fb400b8002) (w 0x1484425874b0b82 0x2242e8872b04b6 0x924263872304c2 0x44c07c85d50e3a)) (q (w 0x1cc42ef80010e42 0x2c39380a30b9a 0x1a0c5b9804c813b 0x1c74395825b0706) (w 0x1cc42ef85d50ba2 0xb6c05187250b9a 0x1c8404482610592 0x27444287270002))) (q (q (w 0x2e392800b0e4e 0x43908499017d 0x28bc38e409d8e5e 0x173439880a18baa) (w 0x2ee2648722814f 0x282053c33d014d 0x29c48880130686 0x439085cd0e62)) (q (w 0x286392800b013a 0x18640e381570041 0x2c43a5880f0526 0x96c290884b016e) (w 0x98404485d10e56 0x28c39285cd0e62 0x2ec12480010e42 0x1c7404e87270e2e)))) (q (q (q (w 0x1cbc050871f0046 0x28c00087250016 0xcb42c380788043 0x75c1fa836306d6) (w 0x2acc17f8911026e 0x1c8439285cd0042 0x28438f82430002 0x2402010c00b0e5e)) (q (w 0x6f40bb8ab7006e 0x1ad430c809b00ce 0x8dc33c867d0292 0x14843a589290526) (w 0x1cc42e8872b04b6 0x1c8405187250b9a 0x92439482430002 0xafc40d82d9058e))) (q (q (w 0xb3c38f80230e3a 0x2c39780210e2e 0x9a01bc0a30002 0xc4c1a984c50442) (w 0xb041a184b9030e 0x1c3c3918021059a 0x173439889110026 0x439080370066)) (q (w 0x1c94005809d0e4e 0x84513871e8043 0x86005872f006e 0xfd2013c0bb0e2d) (w 0x243c1c240378702 0x1e624e806711ae 0x1a4223885307e9 0x49c092870f0692))))) (q (q (q (q (w 0x127422b85fd0472 0x11fc00285d30e3a 0x96439780010e42 0x2aa2034c0a30042) (w 0x31402a409d90aa 0x27438f80690e2e 0x11fc051800500f2 0x439087270042)) (q (w 0xafc09b879280d3 0x21dc006872307ee 0x2cfc30f80f7001e 0xf413d822b0e3e) (w 0x92451d880100b6 0x163c0cc85d30e3a 0x1c5c1168aa10c12 0x177c03484e7099e))) (q (q (w 0x1cbc2a280010e42 0x3e381802104b2 0x9dc00e810312f1 0x2bc217401d8986) (w 0x1c5c10980550062 0x4244f58577003a 0x141ad871f05a2 0xfac000872108fe)) (q (w 0x941df85df0a42 0x122c1fb401d8146 0x1d2c04e871f05a2 0xadc00e871d0492) (w 0x148401283bf0bbe 0x1c9c00280f304c2 0x28c000872108fe 0x2b6c4e38074803b)))) (q (q (q (w 0xbc044801d0e62 0x1c9c0028457093a 0x1c84010847f0146 0x76007872b0002) (w 0x1c5c00d80390e3d 0x864267822d0996 0x98407983bf0a42 0x1cac000872108d6)) (q (w 0x7401080a3001e 0x1c22f80d28037 0x119410740318ae6 0x177c0d485210e3a) (w 0x1c8c1df82610036 0x1cac00084e70062 0x28c010801d001e 0x18ec00c83cc8037))) (q (q (w 0x26743608b710bc2 0x12ec1a884cb04be 0x4c1a1804f069e 0xfac2858721113e) (w 0x3cc00082610a42 0xb44089800f0e56 0x11ac1df871f099e 0x7400d8731087e)) (q (w 0xd9200cc0a30042 0x64121829103fa 0xefc00e827502e2 0x6c398843f08d6) (w 0x6fa00cc0210146 0x52404d817700ce 0xb442eb83f701b2 0x1c842ec871f0542)))))) (q (q (q (q (q (w 0xefc267800104c2 0x6438e88e108d6 0x10fc0798021003a 0x1cac051801b0e62) (w 0x90c11d400f801e 0xefc2678717001e 0x1cc421f846b0112 0x4390801d0036)) (q (w 0xefa007c0a30042 0x2b1c13c40198ae6 0x1ee4238871e8037 0x439085d10e56) (w 0x1c742e68731001e 0x230200ec7270baa 0x8d438f851f05ea 0x6400782610ad6))) (q (q (w 0x74002849d0e4a 0x1c9c00087210146 0x125c11a8082800b 0x7c400280010e42) (w 0x1734398800f0e52 0x1444282750146 0x7400d871c803b 0x6e392800f0e52)) (q (w 0x175438e88ab1031 0x5440008721092e 0x2bc104401d801e 0x3c15e82630e1e) (w 0xd438f4021800a 0xa8c40c80b501da 0x81c38b85d50e3a 0x1cbc00e87230992)))) (q (q (q (w 0x176439481510036 0x17343988005001e 0x8200dc0a30e4a 0x22840a4881b057e) (w 0x22439184c90e2e 0x760008721000a 0x864888071006d 0x8a451988fd0359)) (q (w 0x1cac2b280210e1e 0x1c5c4508149003a 0x1c7c15384c901d2 0x22439185d90046) (w 0x1400087210036 0x1cbc0518725001e 0x1b3c5d6401d8016 0x1734398800f0626))) (q (q (w 0x206c17f80268043 0x7438e80210e3e 0x6c044800b0e5e 0x1400087210e4a) (w 0x1c04380108017 0x400780050ad6 0x46051800b0032 0x5c400880930e61)) (q (w 0x21c38f82bf04ea 0x1c04582dd0e2e 0x64000800f0ad6 0xcd2008c0a30016) (w 0x139c5968417186e 0x1c4c3958703000e 0x1c7412488ff158e 0x1c04582dd0022))))) (q (q (q (q (w 0x1400c80010ad6 0x46051800f0016 0x15945e484d10d29 0xe2c003845f09ce) (w 0x98421f87230e62 0x400580190022 0x600280a3001e 0x1607b80ff15ed)) (q (w 0x188a005c5151695 0x27241fa400f80a6 0x23c30a40119172 0x37401d86430446) (w 0xa141d1824f014a 0x6045ad8593109e 0xc4c2b783b10b22 0x64402e840a8037))) (q (q (w 0x14b200ec0010466 0x59c42840218002 0xafc00840238002 0x4d42ba844b0782) (w 0xedc38785ad0b62 0x1644066862b0132 0x133c48687170b1e 0x2c4c2e880010e56)) (q (w 0x46189800102ce 0x1cac26e80d10e2d 0x1c9458985d10e4e 0x1c7c18980110002) (w 0x133c58940118e4a 0x70c0a3806a804f 0x107c1ec81bb0342 0x2240b385d10486)))) (q (q (q (w 0x9c3938001052e 0x4414b81e90e2e 0x40b382750e4a 0x33431581d28023) (w 0xb5c59f871703e6 0x64c2ba83c115da 0x1f341c784ed0a7e 0x1494130890d0eb2)) (q (w 0xc4c58981670bbe 0x44396871f0002 0x9e00083c68023 0x7a438b84cf0e4e) (w 0x2c4c0b38011052e 0xa7442d40118002 0x52413840318976 0x14459f8179035a))) (q (q (w 0x10ac3ac82bf058a 0xc4c2ef890d169e 0x6c13c40358002 0xb5c21540378e4a) (w 0x149401b82608073 0xb5c2d280348077 0x2d3c3e6842b09da 0x2c4c29282610ade)) (q (w 0x1c7c000803b0626 0x74a01dc0110e5a 0xbdc091800d0102 0x2a4138832d02de) (w 0x1f3414284df01aa 0x4dc25080cd1626 0xf60008181015a 0x38c00684911481))))))))) (q (q (q (q (q (q (q (w 0x1544065847707e6 0x33445c80ad0616 0xf413c404f8002 0x42508137009e) (w 0x2c4c39287270226 0x155201ec72500da 0xe7c0c08945172a 0x13e2b7872b01d6)) (q (w 0x132c38b80cd0061 0x4267822d1542 0xda4173870e8063 0x15bc23d82e50a36) (w 0x13fc27b841480a3 0x16a4239851c80a7 0x9a41b1853f0a82 0x9c029805104ce))) (q (q (w 0xcb4018872710aa 0x15bc027854507c2 0x2c4c292808904c2 0xec3968001007a) (w 0x15c413740118022 0x90c0dd81c30082 0x4a201dc00102ce 0x43a01ec8650996)) (q (w 0x1fc03e844b003e 0xf43878045026a 0xedc395821f073e 0x2c4c23585250b96) (w 0xf142e687250e4e 0x59c066862b113e 0xe241fa80010a12 0x133c38b80cd113e)))) (q (q (q (w 0x1641e284a91626 0x4439885cd0e4e 0xea00fc0010e5a 0x7c01dc71f096a) (w 0x1bb40e9401f8002 0x1b542808a1b07ea 0x1cac10f81630fb6 0xf140b3827f0b96)) (q (w 0x42e6872500b2 0x1cb4008801f0e62 0x172c1f8872a803f 0x7c02c856f0e4a) (w 0x4439687310b9a 0x4063826e8023 0xf60c38724803f 0x1c7a020c0110e39))) (q (q (w 0x44c00084190846 0x2c4c00880410e4e 0xae000802a8023 0xac38f88550755) (w 0x10400880010a16 0x6fc0f3803e8023 0x40ca828d0376 0x1c942e38010807f)) (q (w 0x4414d85dc8083 0x741fe404f8002 0x296443287170e1e 0x7c006831309ce) (w 0x59c12b82bf07b2 0x1c9c01187210536 0xac40008011093e 0x4402780410e3a))))) (q (q (q (q (w 0x4f4055870e803b 0x28ec39380b9024a 0x44589801d0082 0x741588010803b) (w 0x401d401d8e3a 0x7c16a82b0803f 0x19ac02080890e42 0x1c7a00fc011003a)) (q (w 0x1c9c24f85dd0532 0x7400f80010022 0x1724008401d8e3a 0x10fc3964011803a) (w 0x37432586ba803b 0x1524128894d0752 0x2d6c42782850b22 0xc4c0c083b10036))) (q (q (w 0x180c28c800c8037 0xb200fc0010942 0x9cc0e1801f00c2 0x442508243052e) (w 0x1c8a00fc00102ce 0x2c4c26380238022 0x4177826a805b 0x1062b987248077)) (q (w 0x5aa027c00104dd 0x413640518002 0x166000829880a7 0x99a02dc0010199) (w 0x406740618002 0x1ae000878080d3 0x12d2036c0010609 0x414740718002)))) (q (q (q (w 0x1f6000852a80eb 0x154203fc0010159 0x401440818002 0x20e00085568053) (w 0x1562043c001123d 0x419340898002 0x23e00084588117 0xcda049c0010b39)) (q (w 0x42f6409b8002 0x2860008322813b 0x892051c0010bfd 0x426e40a58002) (w 0x2a6000828a814f 0x184a055c001039d 0x425040ad8002 0x2c600080c8815f))) (q (q (w 0x59a05ac0010535 0x414b40b78002 0x2ee00081648173 0x58205ec0010519) (w 0x40ed40bf8002 0x600083b88183 0x1cc42ef85250355 0x1cc41898011087e)) (q (w 0x442e3872d087e 0x1072062c0231626 0x44062871f003e 0x2364052401f9626) (w 0x1c94012872d016a 0x4405b8727003e 0x2e7200fc023005a 0x93c29340a58ace)))))) (q (q (q (q (q (w 0x213c0db80f70eb2 0x177c0c08b5b0626 0x215405940c58aca 0x12fc07840b38e4e) (w 0x86c0d840c789a2 0x2bc0a0836310ce 0x31c185841d028a 0x31438f80b30932)) (q (w 0x1cb421f85650e62 0x2c4c008847f0b8e 0xb439381810046 0x4e410a40b3803e) (w 0x44484841d03de 0x4405287208023 0x164398871f0626 0x9439685dd0b86))) (q (q (w 0x159c1cf8b5a8023 0x1c7c02c8026814b 0x1fac2e18731014a 0x1c94012872d0022) (w 0xb400f87270166 0x1c9a008cb130046 0x9418f401f805a 0x8c39585c50e5a)) (q (w 0x1822008c01f0022 0x236200fc5e3095a 0x2e4013402d816a 0x12fc27782048167) (w 0x4438e40c589a2 0x32605780528023 0x28a023c0470f45 0x2dc011803f09aa)))) (q (q (q (w 0x4405e80010182 0xb4c39640019626 0x400885d30e56 0x172400881190046) (w 0x3d402240018022 0x39c03d805d023a 0x24410b4011826a 0x91409a8011001a)) (q (w 0x262426f80990e1e 0x133c38b807f135e 0xa9439785df0626 0x9741008a588047) (w 0xc4c38b85ab007f 0x258c4ad827880bb 0xda409289d106a6 0x17403680810052))) (q (q (w 0x25c0ec8721106a 0xc4c01185e90e52 0x17439040238002 0x53a02ec0ad012e) (w 0x144031806f0076 0x4d4008800d0176 0x137c27480990e1e 0xcc39087cd006e)) (q (w 0x1cbc267871700fe 0x1c74189802300ba 0xc4c095803e8023 0x1cb400887228047) (w 0x46393871f0e4a 0xde03480bb009d 0x4639285d50021 0xc24043885b10f9))))) (q (q (q (q (w 0x5b426289d1110e 0xc4c41a8353069e 0x24c2011c36f0046 0x5244d28abb06ea) (w 0x5dc2e881bd0e56 0x21c2f28ad51312 0xd3c0b6821b110e 0x19c009834306a6)) (q (w 0x1c5c03f8313106a 0xee00087290992 0x8c1a1823d0089 0x17a4488803b0e42) (w 0x132438b807f105a 0x1c7400080110e52 0x3402f83928047 0x115403980b1081e))) (q (q (w 0x244409a83bb07ea 0x1c3c395807f00da 0x6c263872f055e 0x8c008846b0eae) (w 0x96a008c71d0002 0x4600080110ba2 0x2db42db810b065d 0xc4c269801f020e)) (q (w 0x1cb400887268037 0x439440118e3e 0x1c942ea8010803f 0x2e402d80c88023) (w 0xee05f81a08047 0x2bc09b80330051 0x252019c0010e2e 0x241c88407081a)))) (q (q (q (w 0xc6459f40098002 0x1cba01fc7cd138a 0x44019808f099e 0x441f387270e46) (w 0x84406240118e4e 0x4439240338a4e 0x28ec397401183d6 0x43de8783011a)) (q (w 0x484189800a808b 0x47c00884e708fe 0x42005c0110e5e 0x86404f40519476) (w 0x1f344e2831700bb 0x44273878701b6 0x14400085210a8a 0x2e00880450016))) (q (q (w 0x11fc09087bb0f41 0x1cbc005811f0022 0x4418d80110ae6 0x11600c872c8017) (w 0xc3c02e405f8022 0x157429087cd138a 0xaec000872909ce 0x4402f872d0e3e)) (q (w 0x63c54d400b8016 0x2d42ee405d817a 0x1fa45aa872a80c7 0x139c38f80630626) (w 0x10400885d90b8a 0x2bfc008847f0016 0x14438f40678016 0x2bfc005405180ce))))))) (q (q (q (q (q (q (w 0x1f40b9405180a2 0x27c403085f680cf 0x144082801080c3 0x2e38f800b0b8a) (w 0x17c011c0230225 0x15a401840518016 0x1ca438e80a913fa 0xe1a018c0010e5a)) (q (w 0xc941fa40698406 0x22e425d80690822 0x4dc057805b0996 0x1f3426789c50e2e) (w 0x2c273847f0e52 0x4028805f0022 0x14404e803080a3 0xc6008800b00be))) (q (q (w 0xc6018888500bd 0x1ac055851706bd 0x146335805909ce 0x90c20481cd0075) (w 0x1cbc550858f15a2 0x1642e2827500a2 0x2bfc00087290cd6 0x440058031033e)) (q (w 0x15945a7400b8e4e 0xc602d80548023 0x22445b8a0300b9 0x6243924037806e) (w 0x14605387248077 0x2c28580d10e2e 0xe438b40558626 0xec397805500a2)))) (q (q (q (w 0xe601e800b0626 0x13ec50e801b0e41 0x142c391809b0e2e 0x1cbc01c801f0016) (w 0x6e39281870e4a 0x2c2858313018d 0x61c01c801b0e46 0x10b4392401b8e4a)) (q (w 0xee059800a8073 0x1418c83170065 0x1c8c390836f018e 0xec42a841f08e2) (w 0x12400f87250a16 0x61c005801b0e3e 0x16392842d0e4a 0x409f80af0051))) (q (q (w 0xacc15f80288037 0x142c07c81390062 0x6400580250e46 0x3ec1d940298002) (w 0xd3c21582770067 0xa438b82d709ae 0x1f3427684eb0eb2 0x2f438e8313003e)) (q (w 0x1400c85df00e2 0x127404180788053 0xa401dc1d904b6 0x1400580250e46) (w 0xafc02940298002 0xa744d784eb0566 0xc401b87210e3a 0x1c8c28580f900b6))))) (q (q (q (q (w 0xde00c800b004a 0x26bc1a7803315e9 0xb5c08484d70626 0xcc015871c8067) (w 0x177c5ed80370e2e 0x1400f80290032 0xa4059871e8053 0xec39140298016)) (q (w 0x2c0148001004a 0x1cba014c72d000a 0xe23f850b0006 0xd200cc0190009) (w 0x7c2b589af09da 0xce02d871d000a 0x1c5c00882d707bd 0xac00280330e3a))) (q (q (w 0x9439180290032 0x2a008c0050016 0xe00880050006 0x54c0d780151349) (w 0x1a0c34086b10c3e 0x60410c8adf1276 0x2b445bf8383038a 0x15ac00580250a42)) (q (w 0x1c7a00ac005003e 0x6600580310036 0x6e152804b0e41 0x200401f800f0c3d) (w 0x7c2b5868115ea 0xb2c15a400f800a 0xc5c127827b10fa 0x3e26b85df001e)))) (q (q (q (w 0x13b427581531675 0x24ac2448285108e 0xf24007831902f2 0x1426b80150bbe) (w 0x9c38f400f803e 0x3c38b40158036 0x2c740d1400f8032 0x6cc2dd82df0796)) (q (w 0x8641e0853b12be 0x3c2bc814d12ee 0x94285871d002a 0x7c014856b0016) (w 0xe0088003000a 0x9d438f809d004d 0x440058003001f 0x1400580250e46))) (q (q (w 0x19c02740038e5a 0x1f342b940118002 0x144d78572802b 0x64252834e8033) (w 0x142b983830626 0x1e2200cc01f0abe 0x137c20e851b03de 0x134400c8125002a)) (q (w 0x15cc059871f0626 0x1cac39187210e3a 0x127c01685c5000a 0xc00585c900c6) (w 0x660308a30802b 0x643978287111d 0x236422b80750266 0x66000800b0006)))))) (q (q (q (q (q (w 0x1c843958ad10e39 0x1714002801f0032 0x5a00cc0150006 0xfbc5fd80430b1e) (w 0xaa42b9820d0bbe 0x128c22b80750e46 0x1423f85fd11b2 0x400580030b8a)) (q (w 0x14052872a8017 0xc00587210b8a 0x2e00c871d002a 0x1c742fa83c5044d) (w 0x1400f800b0cd6 0xa002c0150006 0x1c92001c0050b92 0x114002c00308ce))) (q (q (w 0xfd428280a08017 0x564e586a90daa 0x192200bc0030e61 0x6625d804d0186) (w 0x268435689550996 0xd0c00dc55d0a42 0x142c44f80130e1e 0x2ae43934013802e)) (q (w 0x11c02d800b0026 0x1400f855d000e 0x4b400d40138006 0x4e00987208037) (w 0x10d438381d11319 0x14844ec801b00ae 0x1cc200dc0030aba 0x4c00d872700ee)))) (q (q (q (w 0xc00f80050016 0x2143b089bc8027 0xe7c39887170a02 0x44c39381430e42) (w 0x1c023800b0026 0xc00f855d000a 0x151a003c72d0e3a 0x309c003800b8006)) (q (w 0x267c00c4007802e 0xd0c26582411342 0x5a009c50b0e1e 0x1e00380198b86) (w 0x285c23e80090019 0x1c38f40098106 0x34011872e801b 0x5c2e68725005e))) (q (q (w 0x6e00180470e5a 0x6c00680b30e4d 0x6e3f6808a801b 0x1eda011c5cd002d) (w 0x5c235843f098e 0x340118041001a 0x8c285801a8047 0x10fc00387870172)) (q (w 0x6400b800d08d6 0x5c00a872e800f 0x4d40328010801b 0x57c387809308b6) (w 0xa9439087250ad6 0x16c00f872d0e3e 0x44c00387230b9a 0x463938017001a))))) (q (q (q (q (w 0x2bc02d8137045d 0x340088113002b 0x1c7439380170e46 0x5c2e780170b86) (w 0x1cba006c723063a 0x4601787270026 0x4d404984a90011 0x17641e2805b0022)) (q (w 0x1cbc26787170b9a 0x5c3938367005e 0xe2004c71d001a 0x1cb42e2872b15a2) (w 0x400387290e3a 0x82004c00d0012 0x17641e285cd0952 0x1408983be8023))) (q (q (w 0x241ab87270022 0x1c7a004c017001a 0xbc3978113002a 0x4ec2e687270e4a) (w 0x263918009002e 0x1c5c1fc88230e1d 0xd9c017872f00ee 0x2b443954011800e)) (q (w 0x1ca438e872d0b8a 0x5c39183670022 0x40038009001a 0x9f4395400b8016) (w 0x1c7c002800715a2 0x400b87290e3a 0x24006800b001e 0x7400b400188d6)))) (w 0x182b10002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752634 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1143 21),(R u37 Z1911 37),Z3227⟩,⟨(R u79 Z343 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2181,Z3524⟩,⟨Z683,Z1543,(R u79 Z2418 79),Z3825⟩,⟨Z945,Z1750,(R u120 Z2791 120),Z4070⟩⟩,⟨⟨(R u65 Z63 65),Z1190,(R u37 Z1973 37),Z3326⟩,⟨(R u1 Z415 1),(R Z1443 u76 76),Z2263,Z3611⟩,⟨(R u79 Z774 79),(R Z1579 u15 15),(R u57 Z2490 57),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z988 u81 81),Z1774,(R u120 Z2840 120),Z4117⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),(R Z2035 u56 56),Z3420⟩,⟨(R Z481 u12 12),Z1501,(R u46 Z2336 46),Z3665⟩,⟨Z817,Z1606,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3953⟩,⟨(R Z1040 u116 116),(R Z1814 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4151⟩⟩,⟨⟨Z177,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2070 57),Z3488⟩,⟨(R u79 Z550 79),Z1521,Z2383,Z3765⟩,⟨Z920,(R Z1655 u128 128),Z2651,Z4041⟩,⟨(R u21 Z1083 21),(R Z1868 u116 116),(R u57 Z3112 57),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u101 Z1934 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z370,(R Z1388 u89 89),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3551⟩,⟨(R Z692 u142 142),Z1547,(R u79 Z2428 79),Z3870⟩,⟨(R Z957 u17 17),Z1755,Z2796,Z4077⟩⟩,⟨⟨(R u65 Z68 65),Z1199,(R u101 Z1986 101),Z3352⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R Z2274 u76 76),Z3633⟩,⟨Z792,Z1584,Z2548,(R (R Z3932 u12 12) u76 76)⟩,⟨Z995,(R Z1787 u33 33),(R u120 Z2901 120),Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R u120 Z2045 120),Z3428⟩,⟨Z502,Z1507,(R u46 Z2342 46),Z3689⟩,⟨Z883,Z1620,Z2606,Z4017⟩,⟨(R u21 Z1050 21),Z1821,(R u123 (R u121 Z3029 121) 123),(R u21 Z1050 21)⟩⟩,⟨⟨Z186,Z1328,(R u57 Z2083 57),Z3495⟩,⟨(R u79 Z557 79),Z1527,Z2390,Z3774⟩,⟨Z925,Z1712,Z2661,Z4050⟩,⟨(R u85 Z1106 85),(R u37 Z1875 37),Z3158,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),Z1958,Z3317⟩,⟨Z400,Z1425,(R u123 Z2206 123),Z3561⟩,⟨(R Z721 u110 110),Z1558,(R u46 Z2450 46),Z3910⟩,⟨Z968,(R Z1761 u97 97),Z2823,Z4106⟩⟩,⟨⟨Z88,Z1214,Z2009,Z3375⟩,⟨Z465,(R u21 Z1461 21),(R u46 (R u37 Z2285 37) 46),Z3641⟩,⟨(R (R Z799 u12 12) u15 15),(R u79 Z1589 79),Z2560,(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R Z1014 u28 28) u148 148),Z1797,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4131⟩⟩,⟨⟨Z151,(R u57 Z1251 57),Z2050,Z3446⟩,⟨(R Z506 u76 76),Z1513,(R u46 Z2346 46),Z3696⟩,⟨Z898,(R (R Z1630 u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4024⟩,⟨(R u85 Z1066 85),(R (R Z1840 u44 44) u164 164),(R u123 (R u121 Z3039 121) 123),(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R (R Z1339 u89 89) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3501⟩,⟨(R u79 Z645 79),Z1533,(R Z2406 u15 15),Z3811⟩,⟨(R Z930 u81 81),Z1727,(R Z2670 u56 56),Z4056⟩,⟨(R u85 Z1111 85),(R u101 Z1891 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1180,(R u37 Z1969 37),Z3321⟩,⟨Z405,Z1433,Z2254,Z3603⟩,⟨(R u79 Z752 79),Z1571,(R (R Z2484 u110 110) u128 128),(R (R Z3922 u12 12) u76 76)⟩,⟨Z972,Z1770,(R (R Z2830 u53 53) u56 56),Z4113⟩⟩,⟨⟨(R u1 Z102 1),Z1219,Z2022,Z3412⟩,⟨Z477,(R u85 Z1481 85),(R u46 Z2330 46),Z3649⟩,⟨(R u79 Z807 79),(R u79 Z1596 79),(R (R Z2566 u58 58) u178 178),Z3949⟩,⟨Z1032,Z1801,(R u57 Z2925 57),Z4139⟩⟩,⟨⟨(R Z163 u12 12),Z1293,Z2055,Z3470⟩,⟨Z532,Z1517,(R u46 Z2351 46),Z3749⟩,⟨Z903,Z1637,(R (R Z2620 u59 59) u179 179),Z4033⟩,⟨(R u21 Z1078 21),Z1851,Z3052,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1353,(R (R Z2167 u105 105) u122 122),Z3517⟩,⟨Z671,Z1539,Z2413,Z3820⟩,⟨Z941,(R Z1734 u33 33),Z2771,Z4064⟩,⟨(R u21 Z1133 21),(R u37 Z1906 37),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),(R u46 (R u37 Z1913 37) 46),Z3231⟩,⟨(R u79 Z344 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2183,Z3525⟩,⟨(R u46 Z684 46),Z1544,(R u79 Z2421 79),Z3854⟩,⟨Z946,Z1752,(R u120 Z2792 120),Z4071⟩⟩,⟨⟨(R u65 Z64 65),Z1193,(R u37 Z1974 37),Z3327⟩,⟨(R u1 Z417 1),(R Z1444 u76 76),Z2266,Z3612⟩,⟨(R u79 Z775 79),Z1580,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3929 u12 12) u76 76)⟩,⟨Z989,Z1775,(R u120 Z2841 120),Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1226 120),Z2042,Z3424⟩,⟨Z491,Z1503,(R u46 Z2339 46),Z3666⟩,⟨Z818,Z1608,(R (R Z2593 u116 116) u122 122),Z3954⟩,⟨(R Z1041 u116 116),(R Z1817 u97 97),(R u123 (R u121 Z3026 121) 123),Z4152⟩⟩,⟨⟨Z179,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2074 57),Z3489⟩,⟨(R u79 Z551 79),Z1524,Z2385,Z3767⟩,⟨Z922,(R Z1656 u128 128),Z2655,Z4042⟩,⟨(R u21 Z1084 21),(R Z1869 u116 116),(R u57 Z3117 57),(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u101 Z1937 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z375 u136 136),Z1421,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3557⟩,⟨Z718,Z1553,Z2435,Z3871⟩,⟨(R Z959 u17 17),Z1756,Z2797,Z4078⟩⟩,⟨⟨(R u65 Z69 65),(R Z1205 u56 56),(R u101 Z1988 101),Z3353⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2276,Z3635⟩,⟨Z793,(R u79 Z1585 79),Z2551,(R (R Z3933 u12 12) u76 76)⟩,⟨Z1001,(R Z1788 u33 33),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4125⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u120 Z2047 120),Z3430⟩,⟨Z503,Z1510,(R u46 Z2343 46),Z3690⟩,⟨Z894,(R (R Z1627 u28 28) u160 160),Z2607,Z4018⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1822,(R u123 (R u121 Z3036 121) 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1336 u89 89) u122 122),Z2117,Z3496⟩,⟨(R (R Z640 u5 5) u15 15),Z1529,Z2394,Z3794⟩,⟨Z926,Z1723,Z2662,Z4053⟩,⟨(R u85 Z1107 85),(R u37 Z1879 37),(R u46 Z3166 46),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1169 85),(R u37 Z1959 37),Z3318⟩,⟨Z401,Z1427,(R Z2218 u105 105),Z3598⟩,⟨(R Z722 u110 110),Z1560,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨Z969,(R Z1762 u97 97),Z2824,Z4107⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1215 120),Z2011,Z3380⟩,⟨Z466,(R u21 Z1462 21),(R u37 Z2290 37),Z3642⟩,⟨(R (R Z800 u12 12) u15 15),(R u79 Z1591 79),(R (R Z2562 u58 58) u178 178),Z3943⟩,⟨(R (R Z1015 u28 28) u148 148),Z1798,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4133⟩⟩,⟨⟨Z157,(R u57 Z1254 57),(R u120 Z2051 120),Z3447⟩,⟨(R Z507 u76 76),Z1514,(R u46 Z2347 46),Z3742⟩,⟨Z899,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4025⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1842 u44 44) u164 164),(R u123 (R u121 Z3040 121) 123),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z288,(R Z1340 u122 122),Z2158,Z3503⟩,⟨(R u79 Z647 79),Z1536,Z2409,Z3813⟩,⟨(R Z932 u81 81),Z1728,(R Z2672 u56 56),Z4057⟩,⟨Z1129,(R u101 Z1895 101),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,(R u37 Z1970 37),Z3322⟩,⟨Z406,Z1435,Z2257,Z3604⟩,⟨(R u79 Z753 79),(R Z1574 u15 15),(R (R Z2485 u110 110) u128 128),(R (R Z3923 u12 12) u76 76)⟩,⟨Z980,Z1771,(R u120 Z2837 120),Z4114⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),Z2029,Z3415⟩,⟨Z478,(R u85 Z1487 85),(R u46 Z2332 46),Z3651⟩,⟨(R u79 Z811 79),(R u79 Z1598 79),(R (R Z2567 u58 58) u178 178),Z3950⟩,⟨(R Z1037 u116 116),Z1808,(R u57 Z2926 57),Z4141⟩⟩,⟨⟨(R Z165 u12 12),Z1305,(R u120 Z2056 120),Z3471⟩,⟨(R (R Z533 u12 12) u15 15),Z1518,(R u46 Z2353 46),Z3752⟩,⟨(R Z904 u17 17),Z1644,(R (R Z2643 u113 113) u116 116),Z4034⟩,⟨(R u21 Z1080 21),Z1862,(R u123 Z3088 123),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1355,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3519⟩,⟨(R u46 Z675 46),Z1540,(R u79 Z2415 79),Z3821⟩,⟨Z942,(R Z1735 u33 33),(R (R Z2776 u53 53) u56 56),Z4067⟩,⟨(R u21 Z1140 21),(R u46 (R u37 Z1907 37) 46),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1145 21),(R u46 (R u37 Z1914 37) 46),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2185,Z3545⟩,⟨(R u46 Z687 46),Z1545,(R u79 Z2424 79),Z3866⟩,⟨Z954,Z1753,(R u120 Z2793 120),Z4072⟩⟩,⟨⟨(R u65 Z65 65),Z1194,(R Z1983 u167 167),Z3328⟩,⟨(R u1 Z420 1),(R Z1445 u76 76),(R Z2272 u76 76),Z3613⟩,⟨Z777,(R u79 Z1582 79),Z2541,(R (R Z3930 u12 12) u76 76)⟩,⟨Z990,Z1782,(R Z2858 u117 117),Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1227 120),(R u120 Z2043 120),Z3425⟩,⟨Z492,Z1504,(R u46 Z2340 46),Z3668⟩,⟨Z819,Z1609,Z2594,Z3959⟩,⟨(R u21 Z1044 21),Z1818,(R u123 (R u121 Z3027 121) 123),Z4153⟩⟩,⟨⟨Z180,Z1325,(R u57 Z2076 57),Z3491⟩,⟨(R u79 Z555 79),Z1525,Z2387,Z3769⟩,⟨Z923,(R Z1657 u128 128),Z2656,Z4043⟩,⟨(R u21 Z1085 21),(R Z1870 u116 116),(R u57 Z3118 57),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1159 85),(R u101 Z1938 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z376 u136 136),Z1422,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3559⟩,⟨(R Z719 u110 110),Z1554,(R u46 Z2437 46),Z3872⟩,⟨(R Z962 u17 17),Z1758,(R Z2804 u117 117),Z4103⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u56 56),(R u101 Z1996 101),Z3359⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1456 21),(R u46 (R u37 Z2278 37) 46),Z3637⟩,⟨Z797,(R u79 Z1587 79),Z2553,(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1791 u33 33),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4126⟩⟩,⟨⟨Z141,(R u57 Z1245 57),Z2048,Z3441⟩,⟨Z504,Z1511,(R u46 Z2344 46),Z3692⟩,⟨Z896,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z4019⟩,⟨(R u85 Z1060 85),Z1824,(R u123 (R u121 Z3037 121) 123),(R u85 Z1060 85)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1337 u89 89) u122 122),(R u46 Z2122 46),Z3498⟩,⟨(R (R Z642 u5 5) u15 15),Z1530,Z2399,Z3800⟩,⟨Z927,Z1724,Z2663,Z4054⟩,⟨(R u85 Z1108 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u46 Z3168 46),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),(R u37 Z1960 37),Z3319⟩,⟨Z403,Z1429,Z2250,Z3601⟩,⟨(R Z723 u110 110),Z1562,(R (R Z2482 u110 110) u128 128),Z3917⟩,⟨Z970,(R Z1763 u97 97),Z2826,Z4111⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1217 120),Z2016,Z3384⟩,⟨Z469,(R Z1470 u157 157),(R u37 Z2291 37),Z3644⟩,⟨(R u79 Z805 79),Z1592,(R (R Z2563 u58 58) u178 178),Z3945⟩,⟨Z1018,Z1799,(R u57 Z2923 57),Z4134⟩⟩,⟨⟨Z160,(R Z1256 u17 17),(R u120 Z2053 120),Z3449⟩,⟨Z512,Z1515,(R u46 Z2348 46),Z3745⟩,⟨Z900,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4026⟩,⟨Z1076,(R (R Z1843 u44 44) u164 164),(R u123 (R u121 Z3041 121) 123),Z1076⟩⟩,⟨⟨Z293,Z1341,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3505⟩,⟨(R u79 Z648 79),Z1537,Z2411,Z3816⟩,⟨(R Z934 u81 81),Z1729,Z2753,Z4058⟩,⟨(R u21 Z1130 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1187,(R u37 Z1971 37),Z3323⟩,⟨(R u1 Z408 1),Z1438,Z2260,Z3608⟩,⟨(R u79 Z772 79),(R Z1576 u15 15),(R Z2486 u128 128),(R (R Z3924 u12 12) u76 76)⟩,⟨Z981,Z1772,(R u120 Z2838 120),Z4115⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R Z2032 u56 56),Z3417⟩,⟨Z479,(R (R Z1496 u89 89) u125 125),(R u46 Z2333 46),Z3661⟩,⟨(R u79 Z812 79),(R u79 Z1599 79),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3951⟩,⟨(R Z1038 u116 116),Z1809,(R u57 Z2927 57),Z4145⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2057 120),Z3473⟩,⟨(R (R Z534 u12 12) u15 15),Z1519,(R u46 Z2354 46),Z3756⟩,⟨(R Z906 u17 17),Z1653,Z2649,Z4035⟩,⟨(R u21 Z1081 21),(R Z1865 u116 116),(R (R (R Z3104 u116 116) u122 122) u128 128),(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1358,(R (R Z2169 u110 110) u122 122),Z3521⟩,⟨(R u46 Z678 46),Z1541,Z2416,Z3823⟩,⟨Z943,(R Z1737 u33 33),(R (R Z2777 u53 53) u56 56),Z4068⟩,⟨(R u21 Z1141 21),(R u37 Z1908 37),Z3211,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1154 u151 151),(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z353,(R u123 Z1376 123),Z2188,Z3547⟩,⟨(R u46 Z690 46),Z1546,(R u79 Z2426 79),Z3868⟩,⟨Z956,Z1754,(R u120 Z2794 120),Z4076⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R u101 Z1985 101),Z3351⟩,⟨(R Z429 u137 137),(R Z1446 u76 76),(R Z2273 u76 76),Z3632⟩,⟨Z791,Z1583,Z2547,(R (R Z3931 u12 12) u76 76)⟩,⟨Z992,Z1785,(R u120 Z2888 120),Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1228 120),Z2044,Z3427⟩,⟨Z495,Z1506,(R u46 Z2341 46),Z3670⟩,⟨Z823,Z1614,Z2600,Z3960⟩,⟨(R u21 Z1046 21),Z1819,(R u123 (R u121 Z3028 121) 123),Z4167⟩⟩,⟨⟨Z183,Z1326,(R u57 Z2080 57),Z3493⟩,⟨(R u79 Z556 79),Z1526,Z2388,Z3773⟩,⟨Z924,(R Z1658 u128 128),Z2657,Z4049⟩,⟨(R u85 Z1104 85),(R u37 Z1873 37),(R Z3129 u53 53),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),(R Z1957 u110 110),(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z377 u136 136),Z1424,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3560⟩,⟨(R Z720 u110 110),Z1557,(R u46 Z2439 46),(R (R Z3895 u12 12) u76 76)⟩,⟨Z967,(R Z1760 u97 97),Z2806,Z4104⟩⟩,⟨⟨(R u65 Z71 65),Z1213,(R u101 Z1997 101),Z3372⟩,⟨Z459,(R u21 Z1458 21),(R u46 (R u37 Z2284 37) 46),Z3639⟩,⟨(R (R Z798 u12 12) u15 15),Z1588,Z2557,(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R Z1013 u28 28) u148 148),Z1796,(R (R u120 Z2909 120) u128 128),Z4130⟩⟩,⟨⟨Z147,(R u57 Z1248 57),(R u120 Z2049 120),Z3443⟩,⟨Z505,Z1512,(R u46 Z2345 46),Z3694⟩,⟨Z897,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z4022⟩,⟨(R u85 Z1062 85),(R (R Z1839 u44 44) u164 164),(R u123 (R u121 Z3038 121) 123),(R u85 Z1062 85)⟩⟩,⟨⟨Z284,(R (R Z1338 u89 89) u122 122),(R u46 Z2135 46),Z3500⟩,⟨(R (R Z644 u5 5) u15 15),Z1532,(R Z2404 u15 15),Z3810⟩,⟨Z929,Z1726,Z2667,Z4055⟩,⟨(R u85 Z1109 85),(R u101 Z1889 101),(R u46 Z3178 46),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1171 85),(R u37 Z1961 37),Z3320⟩,⟨Z404,Z1431,Z2251,Z3602⟩,⟨(R u79 Z751 79),Z1566,(R Z2483 u110 110),(R (R Z3918 u12 12) u76 76)⟩,⟨Z971,Z1765,(R (R Z2829 u53 53) u56 56),Z4112⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),Z2020,Z3385⟩,⟨Z476,(R u85 Z1475 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3645⟩,⟨(R u79 Z806 79),(R u79 Z1595 79),(R (R Z2565 u58 58) u178 178),Z3946⟩,⟨Z1029,Z1800,(R u57 Z2924 57),Z4138⟩⟩,⟨⟨(R Z162 u12 12),Z1288,(R u120 Z2054 120),Z3469⟩,⟨Z528,Z1516,(R u46 Z2349 46),Z3746⟩,⟨Z901,Z1635,(R (R Z2619 u59 59) u179 179),Z4027⟩,⟨(R u21 Z1077 21),(R (R Z1844 u44 44) u164 164),(R u123 Z3050 123),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1352,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3506⟩,⟨(R u79 Z660 79),Z1538,(R u79 Z2412 79),Z3817⟩,⟨Z936,Z1732,Z2770,Z4063⟩,⟨(R u21 Z1131 21),Z1905,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1188,(R u37 Z1972 37),Z3325⟩,⟨(R u1 Z414 1),(R Z1441 u76 76),Z2261,Z3610⟩,⟨(R u79 Z773 79),(R Z1578 u15 15),(R (R Z2487 u110 110) u128 128),(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z983 u81 81),Z1773,(R u120 Z2839 120),Z4116⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1223 120),(R Z2034 u56 56),Z3418⟩,⟨(R Z480 u12 12),Z1500,(R u46 Z2335 46),Z3663⟩,⟨(R u79 Z813 79),Z1601,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3952⟩,⟨(R Z1039 u116 116),(R Z1813 u97 97),(R u57 Z2928 57),Z4147⟩⟩,⟨⟨Z174,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z3475⟩,⟨(R (R Z537 u12 12) u15 15),Z1520,Z2382,Z3757⟩,⟨(R Z908 u17 17),(R Z1654 u128 128),Z2650,Z4038⟩,⟨(R u21 Z1082 21),(R Z1867 u116 116),(R u57 Z3106 57),(R u21 Z1082 21)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2170,Z3522⟩,⟨(R u46 Z681 46),Z1542,(R u79 Z2417 79),Z3824⟩,⟨Z944,Z1749,(R u120 Z2790 120),Z4069⟩,⟨(R u21 Z1142 21),(R u46 (R u37 Z1910 37) 46),Z3225,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

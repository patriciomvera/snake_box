import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2697951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (lf 1368103) (lf 1026932878448541828) (lf 16980484269)) (node (node (lf 42333143965709) (lf 98967321215016) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 6375989319) (lf 139105067180253)) (node (node (lf 47830433718291) (lf 16913031292) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 6376104027) (lf 3457321)) (node (lf 51131384569883) (lf 139100905971885) (lf 57731139018789) (lf 3244381))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 5436399685) (lf 16040960233)) (node (node (lf 113810124972175) (lf 12080144436) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 1513254010252525584) (lf 8389599297)) (node (node (lf 87421443301523) (lf 14362329174) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036613654) (lf 68725718556701) (lf 3522869)) (node (lf 86441664369572064459407374) (lf 69823216672799) (lf 57731273482279) (lf 3506533))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 1679555) (lf 203417839222834)) (node (node (lf 936845489248256136) (lf 125356540198966) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416622097) (lf 186923151433796) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 1032299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325083) (lf 9298154428528259072156) (lf 3506497)) (node (lf 18143888220177) (lf 4362575921) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 126454441230366) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 7315496973) (lf 2056315)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 12953460905) (lf 1540282755446259734) (lf 3408159)) (node (lf 17044376608787) (lf 68723570810909) (lf 14967087313) (lf 3293515)) (node (lf 55528894275589) (lf 1728707) (lf 893035) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 6912925767) (lf 139104127393965)) (node (node (lf 112709673787525) (lf 13087604776) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 14027448519) (lf 139105000063164)) (node (node (lf 30238247673863) (lf 125358553464916) (lf 30238247673863) (lf 30238247673863)) (lf 169328817643556) (lf 14832853147) (lf 3260715)) (node (lf 10478164998020239958028) (lf 9298023808194401632412) (lf 13134550210374361710628) (lf 3244383))) (node (node (node (lf 11074117765) (lf 10201423896) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1477237857751449668) (lf 15906709713)) (node (node (lf 113811198828687) (lf 125356405981236) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 1712333) (lf 3195139)) (node (node (lf 100615985504407) (lf 15301804132) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161190) (lf 14832853149) (lf 3506487)) (node (lf 122608365592727) (lf 106115691405495) (lf 13208364209916567371814) (lf 3457383))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 1794255) (lf 2023603)) (node (node (lf 1234013787435221011) (lf 12214796342) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 11215908654132681342992) (lf 186923151433796) (lf 3211543)) (node (node (lf 1261025489527685128) (lf 16912466044) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3293509)) (node (lf 10625612834976808796176) (lf 106115624304816) (lf 66527500754985) (lf 3506547))) (node (node (node (lf 1677860873) (lf 138549069316126) (lf 1677860873) (lf 1677860873)) (lf 128655344124076) (lf 14027432077) (lf 8523833403)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 122609976533143) (lf 3178789)) (node (lf 10404369013426366930962) (lf 106115557187741) (lf 14899970264) (lf 3375445)) (node (lf 95119098552453) (lf 6778626117) (lf 1941739) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 56630687883271) (lf 69826438291503)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14966972615) (lf 8523735103)) (node (node (lf 47830836371475) (lf 14228062292) (lf 47830836371475) (lf 47830836371475)) (lf 99517749035156) (lf 16846119067) (lf 3178801)) (node (lf 990878240020267148) (lf 35738356211759) (lf 130307497435301) (lf 3162467))) (node (node (node (lf 13221798021) (lf 10201579544) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 1477237857751449608) (lf 130857723297968)) (node (node (lf 1187857) (lf 12080578612) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14430150867) (lf 3293443)) (node (node (lf 118209782161559) (lf 15772467302) (lf 118209782161559) (lf 118209782161559)) (lf 9076653868811560468630) (lf 14832804045) (lf 3277117)) (node (lf 999903581552427150) (lf 106115691307167) (lf 131407143297191) (lf 3195245))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 12953460911) (lf 972894631594852500) (lf 3473689)) (node (lf 153933775577096) (lf 33539064504349) (lf 14967070935) (lf 3408201)) (node (lf 811043) (lf 12953567408) (lf 7047258153) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 15906611405) (lf 16846119099)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 9076770979996205891734) (lf 3211559)) (node (lf 120407194837147) (lf 139100906021021) (lf 1859683) (lf 3490133)) (node (lf 125905424130181) (lf 55531042086981) (lf 1941613) (lf 3178881)))) (node (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (lf 96218610196615) (lf 127008023044231) (lf 16040911023)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 14966972559) (lf 14093884496544365527102)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 51133398294557) (lf 3391797)) (node (lf 1302559) (lf 69823350956063) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 10920940888539839889416) (lf 745551) (lf 129757943038128)) (node (node (lf 82209907429028706310520840) (lf 12214362166) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8781505959783715618958) (lf 14430134419) (lf 3522821)) (node (node (lf 100615985488007) (lf 983147) (lf 100615985488007) (lf 100615985488007)) (lf 94905178124558541550665754) (lf 14832738461) (lf 3375425)) (node (lf 35736342749213) (lf 860289795624386718) (lf 9076843046387410583718) (lf 3162479))) (node (node (node (lf 22541666164743) (lf 13087522846) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 7315529805) (lf 16577781975)) (node (node (lf 117108257235091) (lf 126456722931776) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 52232641372183) (lf 3326235)) (node (lf 118757524684948) (lf 68723839311925) (lf 14966972575) (lf 3162443)) (node (lf 29139809902597) (lf 581699) (lf 15638257833) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 1925155) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 1695823) (lf 68727731888189)) (node (node (lf 7822230220957683957892) (lf 1925315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170899) (lf 119311441764505) (lf 3326247)) (node (lf 981886983952629915) (lf 106115557073053) (lf 1053968771944571074) (lf 3473751)) (node (lf 810742502202318980) (lf 117111747289221) (lf 16980484325) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 1630279) (lf 139104127590605)) (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 7449731143) (lf 139105067049149)) (node (node (lf 17044108140551) (lf 1032259) (lf 17044108140551) (lf 17044108140551)) (lf 169328817643570) (lf 8255152219) (lf 3522857)) (node (lf 51131384602653) (lf 139100905971869) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 4765294601) (lf 16040960209)) (node (node (lf 113811198713999) (lf 13087703092) (lf 113811198713999) (lf 113811198713999)) (lf 7449468943) (lf 1712335) (lf 211114689265728)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 12839492372788972978204) (lf 3359031)) (node (lf 87421577519247) (lf 69823216607263) (lf 61029808365607) (lf 3539301))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 128104447385737) (lf 1794253) (lf 2056439)) (node (node (lf 936845489248239752) (lf 126456051843126) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416605737) (lf 22817767509) (lf 3522833)) (node (node (lf 7895918115861830975622) (lf 1925246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 1826911) (lf 3522881)) (node (lf 35736342732825) (lf 4362477601) (lf 7047274597) (lf 3482023))) (node (node (node (lf 1677795333) (lf 10604077086) (lf 1677795333) (lf 1677795333)) (lf 1925293) (lf 14027432133) (lf 8523849851)) (node (node (lf 99516339658901) (lf 12885934144) (lf 99516339658901) (lf 99516339658901)) (lf 11879653521) (lf 122610110882003) (lf 3490079)) (node (lf 32437673631771) (lf 68723570745373) (lf 14967054545) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 909419) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 9664659472) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 5839052807) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 14966989007) (lf 139104999932092)) (node (node (lf 47830433718279) (lf 126458065109076) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 14967070931) (lf 3309867)) (node (lf 86322065875085) (lf 9298010295745849426076) (lf 13134568226422339960868) (lf 3277151))) (node (node (node (lf 13221601413) (lf 15771828248) (lf 13221601413) (lf 13221601413)) (lf 819750800968704134) (lf 1477224662940811272) (lf 15906709681)) (node (node (lf 927828394321764486) (lf 126455917625396) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702671) (lf 14027432081) (lf 3227907)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220161174) (lf 139103053766869) (lf 3522871)) (node (lf 855771350710796430) (lf 106115691405471) (lf 13208337187768711561254) (lf 3506535))) (node (node (node (lf 10134610055) (lf 10469965852) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 1925327) (lf 2056419)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 119311307415701) (lf 3277079)) (node (lf 153933775577110) (lf 1548349) (lf 52232641437727) (lf 3342661)) (node (lf 303139) (lf 106115624304816) (lf 7047274537) (lf 3539315))) (node (node (node (lf 2751602697) (lf 10604232734) (lf 2751602697) (lf 2751602697)) (lf 1417261) (lf 14832738501) (lf 114248139091603012690067514)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 9076798002144061571270) (lf 3227941)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 14899970256) (lf 3391829)) (node (lf 125905692598437) (lf 6778691653) (lf 1958123) (lf 3383707)))) (node (node (node (node (lf 106662426886276) (lf 86871619387416) (lf 106662426886276) (lf 106662426886276)) (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 13503516619794991923246)) (node (node (lf 112711552966797) (lf 11275165736) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 16040714439) (lf 8523604031)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3277107)) (node (lf 990895282651873428) (lf 35738356211743) (lf 1062977070778040516) (lf 3228003))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 1477237857751433224) (lf 1071986469257216176)) (node (node (lf 26939175837705) (lf 138550545711156) (lf 26939175837705) (lf 26939175837705)) (lf 12819226767) (lf 14698586323) (lf 3326211)) (node (node (lf 100615985488019) (lf 15436021862) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 16980353237) (lf 3211583)) (node (lf 8191210140077751713934) (lf 105015911309471) (lf 9076870068535266394310) (lf 3244397))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 1679437) (lf 1859763)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (lf 11879702673) (lf 990909030104334484) (lf 3490073)) (node (lf 84122774184073) (lf 68723570860085) (lf 14967070879) (lf 3457353)) (node (lf 1351717) (lf 12953551024) (lf 8121032745) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 12885426211) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 14832738445) (lf 1135045110511911098)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 92484965266054652776169490) (lf 9076798002144061472918) (lf 3227943)) (node (lf 120407194820755) (lf 106115557138605) (lf 6913040483) (lf 3539285)) (node (lf 99517413499013) (lf 55531042021381) (lf 68726792429613) (lf 83572547584016)))) (node (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 963883583311200390) (lf 16040714415)) (node (node (lf 1171471) (lf 11275321384) (lf 1171471) (lf 1171471)) (lf 3154436111) (lf 16040714383) (lf 8523849849)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711974) (lf 68725718605853) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 10920940892388331929608) (lf 876635) (lf 1007715)) (node (node (lf 792713258540826760) (lf 13087719478) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 118208171532423) (lf 1925240) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 16980353181) (lf 3408193)) (node (lf 18144022437905) (lf 1581121) (lf 9076870068535266164902) (lf 3211631))) (node (node (node (lf 1677795335) (lf 116558836432926) (lf 1677795335) (lf 1677795335)) (lf 876603) (lf 6241755205) (lf 16577781943)) (node (node (lf 99516339626131) (lf 12885778496) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 188022797295686) (lf 3391773)) (node (lf 118757524684936) (lf 35738221912093) (lf 122610245099679) (lf 3195211)) (node (lf 55528894308389) (lf 811075) (lf 15638241449) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 983075) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315234829) (lf 5436465223) (lf 8389501021)) (node (node (lf 1237015) (lf 983107) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 14564384921) (lf 3375401)) (node (lf 981886983818403986) (lf 139101174472877) (lf 1876069) (lf 3490135)) (node (lf 1026919682631073957) (lf 125907840311429) (lf 15906676941) (lf 100065222246416))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 5839118407) (lf 139104127590573)) (node (node (lf 9887797121271134789636) (lf 105564391079976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11611185293) (lf 5302181903) (lf 139104127525053)) (node (node (lf 30238650343447) (lf 1597566) (lf 30238650343447) (lf 30238650343447)) (lf 169328347856932) (lf 14967087323) (lf 3162411)) (node (lf 10478020867438799962124) (lf 139100905906333) (lf 13134568226422340206660) (lf 3342685))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 7047012361) (lf 16040960177)) (node (node (lf 96217938911367) (lf 116560312827956) (lf 96217938911367) (lf 96217938911367)) (lf 91277957943850287122137102) (lf 14027448465) (lf 3162371)) (node (node (lf 118207768879251) (lf 15301697636) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 14832853205) (lf 3408183)) (node (lf 122606218076311) (lf 96111964126363120197550110) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 128104984289417) (lf 1925325) (lf 2023651)) (node (node (lf 1204243) (lf 12214689846) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 22817710148) (lf 3490067)) (node (node (lf 7896026205551422750854) (lf 16912449656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824091) (lf 69825364451415) (lf 3547567)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 57731273498665) (lf 3359091))) (node (node (node (lf 2751537157) (lf 15771877406) (lf 2751537157) (lf 2751537157)) (lf 1532079) (lf 14832771277) (lf 8389615707)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 12953460881) (lf 135804653084887) (lf 3522847)) (node (lf 50029859676187) (lf 95509714830349899919622172) (lf 122060556402896) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 876643) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 6912794631) (lf 1957999)) (node (node (lf 112710479126669) (lf 117659019165736) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 16040730831) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 14227955796) (lf 47832447000599) (lf 47832447000599)) (lf 103366241173668) (lf 14967070875) (lf 3326251)) (node (lf 103914386137229) (lf 1564735) (lf 125909316706469) (lf 3318163))) (node (node (node (lf 11074183301) (lf 10201530392) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487942) (lf 12101532530699875680264) (lf 15906513073)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 14027432081) (lf 3252619)) (node (node (lf 100615582834823) (lf 15301853284) (lf 100615582834823) (lf 100615582834823)) (lf 1107986125593821334) (lf 121510733455517) (lf 3391803)) (node (lf 999886538786652302) (lf 106115691372719) (lf 13208364209916567142438) (lf 3539303))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 1794243) (lf 2056403)) (node (node (lf 10403094675) (lf 12214845494) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 990910679573217476) (lf 3375385)) (node (lf 153933305790472) (lf 35738222026805) (lf 69825364418591) (lf 3227975)) (node (lf 319523) (lf 12953567420) (lf 8121032805) (lf 3252619))) (node (node (node (lf 2751668233) (lf 11274616867) (lf 2751668233) (lf 2751668233)) (lf 3288703013) (lf 15906480325) (lf 16980599003)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 8191327264458147414166) (lf 3309861)) (node (lf 87421711769747) (lf 103916399665309) (lf 14899937488) (lf 3424597)) (node (lf 99517145063557) (lf 5704818693) (lf 1925347) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 127008023109831) (lf 13503584176538449985582)) (node (node (lf 774704907479523460) (lf 15771959336) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228259887) (lf 13893165199) (lf 69827243532351)) (node (node (lf 30238650327047) (lf 14228111444) (lf 30238650327047) (lf 30238650327047)) (lf 103366241058964) (lf 1810525) (lf 3309875)) (node (lf 990895282651873420) (lf 69823350956087) (lf 1062977070778040484) (lf 3309923))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 647245) (lf 130857723101360)) (node (node (lf 44533509529617) (lf 12080627764) (lf 44533509529617) (lf 44533509529617)) (lf 16040583343) (lf 14295916691) (lf 3350935)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 4094124083) (lf 14832803997) (lf 3277119)) (node (lf 18144022470681) (lf 105015642808479) (lf 9076870068535266394278) (lf 3309933))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 5436448837) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 990910679573102740) (lf 3522841)) (node (lf 119307280490633) (lf 35738221977645) (lf 14967038159) (lf 3490121)) (node (lf 29140078370853) (lf 1597507) (lf 15638257893) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 3020201997) (lf 15906480269) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 1925187) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 9076798001593970114710) (lf 3260711)) (node (lf 120409073901723) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 125906229502117) (lf 97926681115943859833552900) (lf 13429720636300764741676) (lf 85771570872336)))) (node (node (node (node (lf 9592613182895642705925) (lf 10201096216) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 100616656707719) (lf 1035941177349128326) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 100067638165556) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 8781650092566125265038) (lf 8523849793)) (node (node (lf 84022336846697872777953286) (lf 14362280022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036711958) (lf 68725718556749) (lf 3473717)) (node (lf 86441664369572614550798350) (lf 69823216705591) (lf 1892455) (lf 3424613))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 1007667)) (node (node (lf 936828446616682632) (lf 116560447045686) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737416622121) (lf 1744981) (lf 3383707)) (node (node (lf 118209782210711) (lf 16912449643) (lf 118209782210711) (lf 118209782210711)) (lf 12685107355) (lf 139103053717661) (lf 3440961)) (node (lf 35736342749209) (lf 35738356260897) (lf 9076870067985174806694) (lf 3244399))) (node (node (node (lf 2751537159) (lf 117658348077086) (lf 2751537159) (lf 2751537159)) (lf 10994736881380318609442) (lf 7315497029) (lf 16577650871)) (node (node (lf 117108525670547) (lf 15772155968) (lf 117108525670547) (lf 117108525670547)) (lf 11879686289) (lf 188022797295638) (lf 3440925)) (node (lf 118757524668552) (lf 33538661785629) (lf 1004422578034032798) (lf 3244363)) (node (lf 55528088969221) (lf 1614019) (lf 128108541542568) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 16912449571) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 6376005711) (lf 8389369917)) (node (node (lf 17044108140563) (lf 1597560) (lf 17044108140563) (lf 17044108140563)) (lf 12282388627) (lf 14564368537) (lf 3408169)) (node (lf 1286173) (lf 139101174472861) (lf 59930162520101) (lf 3539287)) (node (lf 1026915284316102788) (lf 125908377182341) (lf 15906676909) (lf 105562780467216))))) (node (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 6912860231) (lf 130307497500845)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 7449862223) (lf 139105000063196)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125476) (lf 16846135515) (lf 3244331)) (node (lf 10478164998020239958042) (lf 7084401006900703232156) (lf 13134568226422340206628) (lf 3211615))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 7046995977) (lf 16040730801)) (node (node (lf 113810124955783) (lf 117659824472116) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 14027448465) (lf 3187075)) (node (node (lf 87421443301511) (lf 15772450916) (lf 87421443301511) (lf 87421443301511)) (lf 855784546461073558) (lf 16980353243) (lf 3473719)) (node (lf 122606218076303) (lf 96114251527134608856825886) (lf 13208364209916567371846) (lf 3408231))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 1695939) (lf 2023635)) (node (node (lf 3422740499) (lf 15772074038) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 186923151433796) (lf 3522835)) (node (node (lf 1253401) (lf 1032312) (lf 1253401) (lf 1253401)) (lf 16845856923) (lf 52232909938719) (lf 3227973)) (node (lf 35736342700049) (lf 106115691421873) (lf 8121032807) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 10604183582) (lf 22541666230281) (lf 22541666230281)) (lf 1925295) (lf 15906513101) (lf 8523833435)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 122610110881943) (lf 3211553)) (node (lf 10404369013426501156891) (lf 106115557187765) (lf 122060556402896) (lf 3293521)) (node (lf 99517413531813) (lf 5704884293) (lf 1007723) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 9664708624) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 56630687948871) (lf 69826438291535)) (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 14027448463) (lf 8523735135)) (node (node (lf 30238650327059) (lf 15772319828) (lf 30238650327059) (lf 30238650327059)) (lf 103366241173652) (lf 14698569883) (lf 3457327)) (node (lf 846763051944411276) (lf 69823350956091) (lf 128108474179749) (lf 3514795))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 1035927981531652230) (lf 1477237857080344584) (lf 130857723298000)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 1712273) (lf 3260675)) (node (node (lf 118207768879239) (lf 15435915366) (lf 118207768879239) (lf 118207768879239)) (lf 1107989974220062870) (lf 139103053766813) (lf 3178813)) (node (lf 999903581552459926) (lf 106115691372703) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 13355835527) (lf 10470015004) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 1925339) (lf 2056371)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 990910679573217428) (lf 3408153)) (node (lf 1261025489527685128) (lf 35738222026781) (lf 12913288357382577569822) (lf 3375433)) (node (lf 417827) (lf 106115624304816) (lf 66527500738601) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 13758931085) (lf 16980598971)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 9076798002144061571222) (lf 3162407)) (node (lf 102815008792731) (lf 139100906021045) (lf 14765719760) (lf 3473749)) (node (lf 125906229469349) (lf 6778560517) (lf 2056427) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 118211393151111) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 11275272232) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 16040845519) (lf 69826438225983)) (node (node (lf 47830836371463) (lf 125358687682646) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 68725718605909) (lf 3375413)) (node (lf 990895282651824268) (lf 69823350956079) (lf 1044961022799544484) (lf 3342691))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929636) (lf 745549) (lf 130857454665904)) (node (node (lf 82209907356971112272592904) (lf 105565330604086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 16040452239) (lf 14698602707) (lf 3416479)) (node (node (lf 118209782145171) (lf 15436071014) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 16980353229) (lf 3350935)) (node (lf 18144022470673) (lf 864796144299262110) (lf 8781695141208057757862) (lf 3342701))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 483375) (lf 6241787981) (lf 1126035161941164210)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 1761367) (lf 3244315)) (node (lf 84122707067016) (lf 35738221977629) (lf 14967038111) (lf 3539273)) (node (lf 55528357437477) (lf 565315) (lf 128108608659625) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 15435874339) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 8707854109071898083468) (lf 8389615677)) (node (node (lf 7822122132367603810436) (lf 1597547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 14564384981) (lf 3309863)) (node (lf 837756402579759250) (lf 139101174472885) (lf 15504023779) (lf 3408215)) (node (lf 125906229436549) (lf 125908377247941) (lf 13429788191944845393964) (lf 86871082516496)))) (node (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 1035945575395639430) (lf 1076488969238724782)) (node (node (lf 96217938927759) (lf 105565196386356) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 1712209) (lf 8523817025)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396146124410372118) (lf 51132995575837) (lf 3506485)) (node (lf 86441664369572614550765582) (lf 69823216672815) (lf 61029942616163) (lf 3457381))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 1695949) (lf 811059)) (node (node (lf 936845489248256140) (lf 117659958689846) (lf 936845489248256140) (lf 936845489248256140)) (lf 26941189333009) (lf 186923151433796) (lf 3178765)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 16845873339) (lf 139103053652125) (lf 3473729)) (node (lf 35736342749201) (lf 35738221944865) (lf 1908841) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 125354929586206) (lf 13745036271621) (lf 13745036271621)) (lf 1433773) (lf 7315628109) (lf 25233924200)) (node (node (lf 117110136283283) (lf 12885884992) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 188022327394326) (lf 3522845)) (node (lf 1269787) (lf 68723570810925) (lf 14967087321) (lf 3260747)) (node (lf 55528894341157) (lf 1630403) (lf 1925227) (lf 3277179))) (node (node (node (lf 756688309476966532) (lf 1032227) (lf 756688309476966532) (lf 756688309476966532)) (lf 12685025453) (lf 7449747535) (lf 14020088513050138345532)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 119311374647448) (lf 3424553)) (node (lf 51129237069837) (lf 103915996946589) (lf 55531981545509) (lf 3178845)) (node (lf 1026919682631049348) (lf 954875284410613892) (lf 16980484301) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a335c5e70cd5 0x1924197494b8812 0xdfc18a4327864e 0xcaa0f9c0ed03e6) (w 0x1f8c3cd432f85ea 0x253617483028f37 0x1dd24a7c375061d 0x1fac39149518fd6)) (q (w 0xc744aac6cd12a7 0x1f824abc2e90296 0x80c18d47e18fc6 0x1c1c0f1825d073e) (w 0x1aac35386ad0dd2 0x16d24acc0050d4a 0x52a4adc6490ca6 0xbc200495d821a))) (q (q (w 0x1a1c26684cf0bf2 0x1b324afc4b30cda 0x258e26e896192a2 0x133a4b2c069029e) (w 0xc724b3c6870c9a 0x25ae08c896985d2 0x63a3f4c7eb0fd1 0x13ca4b6c16d01b6)) (q (w 0x5ea276c4ed0c8e 0x1bd2279c2fd05f6 0x17e445446f58f7e 0x17e4484496f9166) (w 0x190c34349719226 0xeac1d8826892e7 0x25d62b985a68757 0x133a36dc7e30db5)))) (q (q (q (w 0x1fac3b4497781d6 0x136c26089798eea 0x25ee4bc84c48983 0x1f14320497d89b6) (w 0x1f4c38d47c58d7a 0x1ea43e187788e37 0x26064a9871692ff 0x1f8c3b549838636)) (q (w 0x261e32e832a930b 0x262635b87190609 0x1b743b6c7d30ed9 0x13ba36ec189098e) (w 0x1b2408e498b8aae 0x26364a987388d93 0xc6a4c7c2d504d1 0xf4a14fc29f0536))) (q (q (w 0x1c8c18d499185c2 0x264e17483048e47 0x265645880eb1221 0x24524cbc5f90d19) (w 0x1d824ccc8b501d6 0x97421e870b0f1a 0x267610e832c9337 0x37c4cfc2f9061d)) (q (w 0x268e17083ca9343 0x1c324d2c3770d15 0x264a386c25d0d6a 0x1f8c3e849839306) (w 0x12c426749a78e32 0x260e17489829353 0xebc4d5c21d064d 0x26be31f8588935b))))) (q (q (q (q (w 0x9a24d8c3830d15 0x14f426749b38cde 0x26de13e8268936b 0x4a4dcc7e30e31) (w 0x17fc34648fd91fa 0x1c7a4dec53f1377 0xc144dfc7710f1e 0x270e17489c1898a)) (q (w 0x27163cf87c30edd 0x27262c489c7898a 0x272e10f865b0b75 0xc9a4e6c383061d) (w 0x1e3c3b849cf842e 0x274e2f8868c93a3 0x13144eac9850fa1 0x27662ab84ec93af))) (q (q (w 0xcb23d2c7eb0f49 0x15924edc6470caa 0x1c2c12e49dd8a6e 0xcec15683b88e17) (w 0x278629d89b093bf 0x18e24f1c2e107a1 0x1c924f2c60105ae 0xba438c831d0d6e)) (q (w 0x216400946b79326 0x4ac097812510b3 0x27a632e832c93cf 0x4a4e6c2f51399) (w 0x2414466812d0246 0x27b61be83d293d7 0x1f9238dc71b0fc9 0xe5418d49ef8fa6)))) (q (q (q (w 0xab415383c893e3 0x1c643f186fc93e7 0x1cf24fbc23713eb 0x195a37fc6ff0fa6) (w 0xa9c31b473d8ce2 0x1fce03587f28fa7 0x1438387cd0d55 0xdbc1c0826893f3)) (q (w 0x27f6174830093f7 0x1d424ffc2f50621 0x144a500c76b0fc6 0xc6a501c1710a5e) (w 0xe141344a0585d2 0x1ad43594a0786e2 0x1ad617c80d48d67 0xc3c1d9828304d1))) (q (q (w 0x282617a832f0622 0x1dea505c2fb0cad 0x283e3948a0d8f1e 0x27324cfc0db133d) (w 0xbec1344a1181b6 0x285607689cc9427 0x18c250bc66d0cad 0x17442c44a198be2)) (q (w 0xea41e64a1b83b6 0x287e1f588d6943b 0xf3a510c5fb0b25 0x283c2704a238696) (w 0x289e507831e944b 0x1b523aac78f0ea9 0xde41d546d58d76 0x12fa514c3d307a2)))))) (q (q (q (q (q (w 0x1db43f24a2b87d6 0x1ab435580048edb 0x1ab635e87228d57 0x18c431b84670c15) (w 0x1c8e2e8842e8d7b 0x1cf23f2c16f035d 0x1b4391473d896e 0x28b61f588a88e47)) (q (w 0xcaa517c3eb1181 0xc32509c2251426 0x1aec3814a3185ea 0x1caa519c23b0e07) (w 0x86c134472b8d76 0x1aee35d8720946b 0x972390c2df0791 0x7d451849f993f2))) (q (q (w 0x1c1e383825c946f 0x10ba51cc63f0635 0x1d7421e4a3b80da 0x28f61b382688ebb) (w 0x28fe1bf836d04d1 0x542520c1710a25 0x17e42ca4a4380ae 0x1c643f186ce948b)) (q (w 0x291e3cd87508e33 0x255a524c283061d 0x1d4a4abc1050742 0x292e36887538f86) (w 0x1652526ca010989 0x4141904a4f8c0a 0x294e4aa814e94a3 0x1252ac9850d9d)))) (q (q (q (w 0x2942352c6a70d4a 0x1f0c38046a78742 0x137a52bc6d10e03 0xebc1e64a5992c2) (w 0x297635d830494b7 0x297e2618a550295 0xc82530ca550985 0x1c641824a638726)) (q (w 0x299e174831e94cb 0x8e2534c3fd0b2d 0x2fa535c1db0ba2 0x1b6c3674a6d8116) (w 0x292c0a74a6f830e 0x29c6173832a9497 0x1352539c2dd017d 0x1b45354a7587fa))) (q (q (w 0x29e617e865694ef 0x29ee06e816d01a9 0x29f645b821f1109 0xc8a03cc0790181) (w 0x12c42774a7f8e56 0xd1c1a286569503 0xd1e15780ac868b 0x137a541c0fb09bd)) (q (w 0x28f2507c323141e 0xa0c1c44a3d86e6 0x1e617180788713 0x8da542c9810605) (w 0x12c42684a878e06 0x1fae3f587989513 0x2a2e182863f0b0d 0x2a3631b84670c61))))) (q (q (q (q (w 0x1a62547c06d0475 0x1382548c5a70c76 0x28f2549c4090a9a 0x2a561e883cd059e) (w 0xc3254bc5210985 0xa04344864f04fa 0x2a4c4b081489533 0x2a7616883d09537)) (q (w 0x2a7e0b181651335 0x2a8612f8261076d 0x50e00480070285 0x1e72500ca010865) (w 0x1554275479d93de 0x2a2627b8a8893df 0x2a8e25b855109d5 0x1312552c4b909e1))) (q (q (w 0x4dc47e4aa787d6 0x2aae2a689469553 0x2ab626e89790985 0x2abe1bb893f1479) (w 0xda61b4837904d1 0xf4a1bcc2db04d1 0x29840a44ab185b6 0x2ad650f84c49567)) (q (w 0x98417b81fd0619 0x2ae63f187a6956f 0x2aee02980550659 0x266a55eca47085d) (w 0x16d255fc60f0c22 0x11c0ad4ac18aee 0x130c4bc84de9587 0x8c18849798812)))) (q (q (q (w 0x16aa562c0e702ba 0x1dec31f878f0f56 0x131e29084c68ef7 0xf441e983ad06d1) (w 0x9a41b48a1c8f57 0x28763d582db05a2 0x283a563c2d11479 0x2ac23bdc4df0ef6)) (q (w 0x1db433f4a0f86e6 0x19fc3ce85868edb 0x1e822f9c5f303ae 0x27142c2479d8f1e) (w 0x2b262f886889563 0xf341e982db0755 0x1ea63e187a89597 0x15b23b5cab90ed5))) (q (q (w 0x155c2b64ab98946 0xd8e1b185f2959b 0x17ce25185550ad9 0x1544567c5290ad1) (w 0xa9c096822c95a3 0x21a2569c3290656 0x2b5648f89490a9a 0x1e7a263c76f098d)) (q (w 0x840ac4ad78f86 0xcec1c44ad982b6 0xf421c4c311061e 0x28f41d58adb854e) (w 0xb641d54add86e6 0xae256fc3cd07a6 0x2b741d582cf013e 0x2b7656f8373147a))))))) (q (q (q (q (q (q (w 0x162a570c64f061d 0xc3c0e9864f1592 0xeb41bc4ac9862a 0xde61e683d30752) (w 0x1e3c31f871f060d 0x12fc3cf87711436 0xfac26385210f86 0x89419444c783b6)) (q (w 0x1e7e1d482688ee3 0xc5250dc4f71501 0x64a571c0210046 0x17e43444ae582de) (w 0x2ba634d891295cf 0x137c2c487eb0ee9 0x1dd62b9840907d6 0x212a3f5c2a9136d))) (q (q (w 0x16e24dbc0e3152e 0xbdc3f54aeb8092 0x2bb61e9830f062a 0xf22577c0eb09a1) (w 0x194c1864af18772 0x2bd6329831095e7 0x15ba57bc4b115dd 0x1acc0024af988ce)) (q (w 0x2bee2a884ec8d67 0xb441e882b50c69 0x175432c85b895fb 0x1ac2194aff8aee) (w 0x2c0e1c683cc9603 0xcb2582c69b1199 0xeb451e4b07808e 0x1dea584c3d307a2)))) (q (q (q (w 0x27c0d84b0b8812 0x2c3e19d83b6961b 0x1372588c1f70621 0x2c561f58b1392f6) (w 0xcb258bc2b10651 0x2c6617a832f055a 0x9a258dc4a30c6d 0x2c76321866f1632)) (q (w 0x1dc258fc5730b51 0x196c1974b218cb6 0xcbc58c8b0e9647 0x29265248310961f) (w 0x1d0a526ca4d085d 0xabc0d847438e8a 0xc9a592c3b5064e 0xa40cb4b27854e))) (q (q (w 0x10242b985aa9653 0x2c645048b0e9657 0x2fa504c2f5061e 0x1e743694b0f895e) (w 0x11c02680ba8f3b 0x2cbe1d583d0965b 0x2a72598c533099d 0xdec1b58269075a)) (q (w 0xdec1b582689667 0x97c132838a966b 0x2ce62bb85b2966f 0x2cee1d68b2707a1) (w 0x134259ec4091265 0x2d060ae8b3f804a 0xc9a5a1c64701d2 0x1d143724b45875e))))) (q (q (q (q (w 0x2d1e09481588dcb 0x232a5a4c5d30cbd 0xde25a5c8690232 0x1662563cb09158e) (w 0x2d363438b098c96 0x2bb432785e90d11 0x2bb61bb83cd061e 0x5125a7c3eb1255)) (q (w 0x7f25a8c2f505f2 0xd1a5a9c029050a 0x17bc3394347809a 0x187e2f5861e8ce7) (w 0x15e220ec3df0839 0xf7c20d457987c6 0x12ee1f084ba8837 0x10021ffc3dd07fd))) (q (q (w 0xf7c20f440187ba 0x182e2f4860a883f 0x253a57bc4f915ed 0x17842fb494f81c6) (w 0x17d62f085f48bef 0x852108c1cd0421 0x7341094215839a 0xbce0e782f28427)) (q (w 0x104a1fac3d707e9 0x178c30a441387b2 0x184e2f186128c2b 0x78a2bac5e50ae9) (w 0x72c0f241e38396 0x26b609c89ac83cb 0x2a4a595c5c31655 0x4645314a93820e)))) (q (q (q (w 0x2a661c08a9896ab 0x257a509c65b1425 0x178c55f495f889a 0x25660e58958957f) (w 0x12358c6b10009 0x1abc00246a98d52 0x7635c801c800b 0x322357c6c50191)) (q (w 0x1c1412e40c98d8e 0x976384825c8d73 0xbca152c70f0549 0x1c5417946c58e26) (w 0xce6396833885e7 0x10f2363c7590879 0x1d7c21e47058eb6 0x1c3e3b0843c8e13))) (q (q (w 0x15d221ec7630879 0x1e5c2ba47138f26 0x1cb63ca85748e2b 0x19022bac7910ae9) (w 0x1f2c32047598f8e 0x19063e486408eb7 0xce2335c7df0cd5 0x1f8c3ac43398fc6)) (q (w 0xa963e182a48eb3 0x1b8a369c78f0da5 0x1e3c35746e38f1e 0x1b7e3a286de8d5f) (w 0x72361c7450d85 0x1d14064401d8e8a 0x1bbe3ed86ee8193 0x1ae23a2c7db0f71)))))) (q (q (q (q (q (w 0x1f6c36346b98fb6 0x15d63ed85748d8f 0x1aa23afc7dd0f61 0x1f7438246a98fba) (w 0x1bae3e686ea8e0b 0x1d1a379c7cd0de5 0x1f343a647478f9a 0x1c4e3e687128e9b)) (q (w 0x972002c7bf0009 0x1efc384425d8f7e 0x1d263c687488e13 0x1ac23b0c78d0ecd) (w 0x1e3438746b18f1a 0x1b6639b86d88e1f 0x4a37cc7370df1 0x111c009473791f2))) (q (q (w 0xf861f08012888f 0x4a1eec3dd0025 0xf54009476391ee 0xf7e1ef801287ab) (w 0x4a1f1c3e30025 0x113400944418882 0x1d9e4448012889b 0x4a3c6c8ef0025)) (q (w 0x2344009478f91ce 0x1e4e48080128f23 0x4a3cac9050025 0x22ec009479791d6) (w 0x1ee647980128f63 0x4a3dfc81f0025 0x200400947c39146 0x4e41e80128f8f)))) (q (q (q (w 0x1142008c01108a1 0x3c228400b8016 0x11460e88714801f 0x15d238ac1d10e59) (w 0x744389457583a2 0x1c4e509832683a3 0x131a396c44312bd 0x170c3ba44c786c2)) (q (w 0x1f260ed8a8a8eeb 0x1f2e09681230f21 0xc023e6c1db0b15 0x27e23edc1db135e) (w 0x7643eec2ed05d6 0x7f23efc3090606 0x1f8e1888a490046 0x1f6e4dc879b0fb5))) (q (q (w 0x2c007801111f9 0x48c47e48019276 0x46418e481f825a 0x196c2dc483d8726) (w 0xc72451c21f1113 0xb5c1c348bb8e56 0x1a3434386390cde 0xc0a468c5db0bf2)) (q (w 0xbe418848e7934e 0x275c32f48eb83de 0x9c422e899a91df 0x23ce2c385890bc2) (w 0xc4247bc3eb1259 0x240617a88f983da 0x2302482c5cd1259 0x1734484495f8b9a))))) (q (q (q (q (w 0x1a8434f8948934f 0x276c10e83e093af 0x2a2e25185649427 0x25dc5abc4b507b9) (w 0x17344544b5989aa 0x2d762e6892a96b7 0x2d7e1748a8512d5 0xf3416782d90f3d)) (q (w 0xeb41e8479f87a6 0x1e7c59a82cf16c3 0x4fc596832c96c7 0xacc05d4b2d8cba) (w 0xb41864b658552 0x2ade55b82f716cf 0xf3454c82a904d2 0x65a5b4caed07a6))) (q (q (w 0x29542644b6b96a6 0x13125b7c15116db 0xa044d94b71930a 0x27e2140c68d0d16) (w 0x2da2105c2050416 0xa1c0fe49b386ee 0x193c186830f005a 0xc3a4fcc68d0d16)) (q (w 0x9a255bc2f7156e 0x1aaa16cc2d9059e 0x36c3c74b6981fe 0x2dd632684f096e7) (w 0x8da5bbc209163d 0x280a5bcc1cd0396 0x280e336855b096e 0xbe425c813501a9)))) (q (q (q (w 0xb620b6c0db02da 0x1b2a3fdc7fb118e 0xc7208fc11f000a 0x2df607f8b7b85e2) (w 0xbd409e83af0655 0x2dfe46488670cba 0x274a5c0c7010fa9 0x6c2644b838a2a)) (q (w 0x23341d7886a970b 0x2e264c284c2970f 0x1a2a5c5c10514bd 0x11bc04c4b8d8cde) (w 0x2e46082814e971f 0x133a5c9c2090b55 0x443c84b9581e6 0x10ca5cbc00b001e))) (q (q (w 0xc7a5ccc06d07d6 0x3c3ca4b9b840e 0xf225cec9430016 0x4245b44b9f875e) (w 0x2e86082831c96d3 0xccc1d3825d0e69 0x1cd61c683ce874f 0x134c237802b0801)) (q (w 0x23f25d1c0f1032e 0x2aa25d2c1350276 0xf5c25f4aa9827e 0x1b1c3d785f6974f) (w 0x2eae47b84be9753 0xf3a5d4c5e11751 0x74c11c4bad8756 0xb2435c8710975f)))))))) (q (q (q (q (q (q (q (w 0x1c4636387648593 0xc3a138c2710bed 0xac44fd476585ea 0x18fc2d54bb18bd6) (w 0x4fc09b87929767 0x2e1c1ba83c8976b 0x2ee601f85aa976f 0x2eee14b8293163d)) (q (w 0x1f525dec06102a1 0xdd44264bbf95ae 0xf45dc4bc186ee 0x2f0e36a87d89773) (w 0x16125e2c65f029e 0xddc5184bc78ae6 0x116c22f858a9793 0xc4c327868a88bf))) (q (q (w 0x2ee62b98bb89797 0x6125e6c4b109a5 0x1b4218434f869e 0x2f4601883dc979f) (w 0x1e325e9c06d02a1 0x2f560058011001e 0x1e4a5ebc6d30295 0x1d543eb4bd981e6)) (q (w 0x2f76168826897b7 0x2e5a5efc13d0661 0x1f5432f4b9791ba 0x2f8e172880e97c3) (w 0x17862f085e50b09 0x1f525f2c105063d 0x2fa5f3c65f0f52 0x1c2a253c0a1094e)))) (q (q (q (w 0x16d25f4c2bd0586 0x1e5a5f5c619044a 0x246c008800b001e 0x2fbe1d683ca97db) (w 0x2fc636887530865 0x1d925f9c3ef085d 0x8e25fac37501e2 0x294c1904bf78412)) (q (w 0x2fe6336880094a7 0x16aa5fdc2e50791 0x15cc2e28b770906 0x185c4004bfd8412) (w 0x30064de880097ff 0x133c268846b0801 0x301600480df1807 0x16ea603c66f0d11))) (q (q (w 0x18043444c098c32 0x2f42605c26913f6 0x2c2004c0d801e 0x133c268846b181f) (w 0x304e39587ac9823 0xf12356c6ad0df5 0x445ce46ff8dfe 0x295c0a74b9d9286)) (q (w 0x2a5415a8a3c94af 0x2f7256ecadf15ba 0x19442dc4bdd85b6 0xb944044c1589ea) (w 0x16cc158822a982f 0x17b42bc4c198b72 0x306e06f84d08af3 0xc825b3cb67061d))))) (q (q (q (q (w 0x19ca60ec4ed01f6 0x12e41f045078a0e 0x1eb636a87ac983f 0x3086169809f017d) (w 0xc3a3b8c3b50ee1 0x2392611c0f1147e 0x100c2754ba7974e 0x309e2368400984b)) (q (w 0x1ed2614c4030855 0x274425f47498e92 0x83418d4c2b8f42 0x83c18f43918722) (w 0x1c2c38386b116d2 0x11fc23d85a6985b 0xf641eb842888ff 0x30400f80be985f))) (q (q (w 0x298e0828a629863 0x2fc060801f0131 0x30ce07d8326803f 0x2b261ac0e3061d) (w 0x154c0d781ad0566 0x12c0574c378892 0x30ee29984d49873 0x19b461ec5f90d0d)) (q (w 0x3e4006807c987f 0x310656c815902b6 0x562599cb3306f1 0x122420d4c438262) (w 0x311e1f5842e988b 0x262e27d812b1315 0x12a4007800b00f9 0x11c5754c49895e)))) (q (q (q (w 0x74c35d830695d7 0x31362f885849897 0xc9a627c13109dd 0x18043464c518446) (w 0x3156039815c98a7 0x276e09889db09e1 0x13bc62bc4910839 0x46426e4c5989e2)) (q (w 0x22462e3889098b7 0x3176018858f03f9 0x317e0ac804502b9 0x7f2630caf50b2d) (w 0x8b2631c3111492 0x6c2632c2af0cb6 0x7d42ca4c67815a 0x254426e4c698bfa))) (q (q (w 0x31b62bb859498d7 0x1d9a58bc2b5162d 0x9dc5d440db81b6 0x40408586b29753) (w 0x169a637c43d09ba 0x2722638c4e112fe 0x57c0c34c7387d6 0x31de27b89a898eb)) (q (w 0x31e651883a90fd5 0x131263dc5330d19 0xdfc51b4ab19562 0x31fe0768b1098fb) (w 0x64206dc0ed01b5 0x140426141a5834a 0x7340e7831a9903 0x321608684de9907)))))) (q (q (q (q (q (w 0x12bc21580690ffd 0x10ae1eb83d9093e 0xf4c1e683410fd5 0x32264a987ce990f) (w 0x1c7a645c5770cad 0xbc2674bd797ae 0x2db40a54c8d899a 0xc3c17c8bd0991f)) (q (w 0x324e2698c91862a 0x15aa64ac0f106ea 0xf5c2624c97893e 0x326e26288e49933) (w 0x25da64ec9bf0605 0x1a6c481497789fa 0x2e2a650c8ff193f 0x1f3c32f4b8b836a))) (q (q (w 0xc0a652c9511947 0x32a63458ca78696 0x17e447685cd0b09 0x32ae1ed83d70be2) (w 0x15aa656c69f1205 0x32b44674caf895e 0x32ce0f783149963 0xf56008800b07a9)) (q (w 0x123c0d84cb58946 0x2b9c4764cb78ada 0x321e64383149973 0xf5c1ec85d3085d) (w 0x32f632c84f09977 0x1a3265fc7d10cbd 0xf5c64d4cc186fa 0x13f43e889851937)))) (q (q (q (w 0xf6c1ec8b929987 0x331e1be868a998b 0x32d24d4c4f91351 0x32946424cb58952) (w 0x306620a8c189993 0x26143e885cd0cbd 0x1df2666c4c51997 0x19843e248bb9176)) (q (w 0x193c4f04ccf87b6 0x334e252856c99a3 0x13c266ac6bb0f45 0x2e8266bc4ef0922) (w 0x11ac2684cd985d2 0x23d465a4cdb899e 0x33763a9842e996b 0x1d6266fc38d07a1))) (q (q (w 0xe8466c4ce185d2 0x339629884d499c7 0x339e275805309dd 0x1ca220bc41709d9) (w 0x4ec27a4ce98dc6 0x33b602884f099d7 0x1a1a677c4a90add 0x33c6321840108da)) (q (w 0x1002330c6610eb1 0x53a679c5f90bfe 0x1c41274cf580d2 0x33e61b0830299ef) (w 0x33ee321864d19cd 0x33a60cd8ce90639 0x32ea57ccaf90d19 0x2f6e2e9865f17b6))))) (q (q (q (q (w 0x18e265dc3750325 0x174c4438cab05c2 0x10ae215865f0b7e 0x26143a98ad70fa2) (w 0x1f3c2154cab8ede 0x1de44a8879b0ea6 0x13dc4748c850eee 0x22e41ec8cab1936)) (q (w 0x10ae6508cad119e 0x264264dc377132d 0xad459a4cab86ee 0xb8431883d307a2) (w 0x174c47688870bf2 0x23d432f85bf0b9a 0x20746588ca11986 0x1ac5ed442b8856))) (q (q (w 0x2f6e0078cb4903b 0x23fc2fc86870cda 0x15bc25484a3193e 0x15ba64fc42b11ea) (w 0x1d546178cb5893e 0xbe425c80d4985f 0x331206ac12501ae 0x173c32f4cc397ce)) (q (w 0x197c61787d6998b 0x10ac64f88ed0b9a 0x327e34d88fe985f 0x2b9c64f4cfd8cde) (w 0x2f741688a3d19fa 0xf5264fc90311ea 0x11c424b83d5801e 0x141447a86390c6e)))) (q (q (q (w 0x23c466188868a0b 0x23c62df85d50bb6 0x23c42b08c9f0a09 0xf42282c8b9185e) (w 0x327e1668249055a 0x221c0f78991147a 0x15b425787ff103a 0x23c421588f50a0a)) (q (w 0x17e460345059172 0x128c47a8bda8fff 0x1414658481d88ca 0x26441bb8ca08a0b) (w 0x23a42f983d491e3 0x20742b6854309b6 0x25445d385250a62 0x33143e887cf130a))) (q (q (w 0x32b446788f1110e 0x23d41ec850511da 0xf5661785150856 0x105e2aa812f082d) (w 0x197a215c5770b2d 0x173465c450593aa 0x26143e8865f199e 0xba41eb84c50ed2)) (q (w 0x22e41ea88e51142 0x23b664e84c4903b 0xba440e834b07ae 0x23941ea88a11172) (w 0x14cc65043d59942 0x1a1a1eac3d5185e 0xc7240ec4cd0c9a 0xf5447d48a1872a))))))) (q (q (q (q (q (q (w 0x22e604680c287ab 0x29540a648e5895a 0x27561c1899691e3 0x123631c848d0c61) (w 0x17725d3c61b0c61 0x10742754bdb8462 0x32b60718192985f 0x8ea4d4c0eb1351)) (q (w 0x12dc2774cb98402 0x23d45998ca09987 0x166a650ccb107aa 0x19741984cb18bfa) (w 0x33f632a832a999f 0x1332650cca111f5 0x87c1964cff8a66 0x340e07583109a03))) (q (q (w 0x1974023804913b5 0x3416329832c93b7 0xc42540c65d1501 0x7e2683c1ef01ae) (w 0x17f42ca4d09850a 0x27fe0f789fe9a17 0x3c00580110f1d 0x39c3c74d0d921e)) (q (w 0x106460f4d0f81ae 0x307e32c84ed09de 0x34460f782f70619 0x18c24c7c2cb131d) (w 0x1a345038619059a 0x86c166824e9a27 0x345e32d83289a2b 0x16d42db86590835)))) (q (q (q (w 0x102411a842e9a33 0x196c5054d1b9656 0xe741cf899a9417 0x347e01881f89a3b) (w 0x20ea690c5930506 0xa741084d238706 0x228a692c5a70b56 0x443df4d278aee)) (q (w 0x34a6415800b001e 0x1ad625a80df0d69 0x1372695c34102f5 0x9a2696c951021a) (w 0x1a1c1458d2f8676 0x6d40a54d318d16 0x12c09480aa9a67 0x91a025c347064e))) (q (q (w 0xc0a055c02d0042 0x34ac0d647dd8fba 0x4c427d84ec9a57 0x349e2eb8d269a6b) (w 0x1bac08d8b9b03c5 0x2e6e38587070d62 0x254418f804109bd 0x46c3ec87cf0e56)) (q (w 0x1ca450684dc9a6f 0x197a69cc96b0232 0x34f60a58d3b9786 0x1024595897f09c1) (w 0x35060738b109a7f 0x91a6a1cc7907a5 0x4c42784d4584fe 0x23e607988f89a8f))))) (q (q (q (q (w 0x21ea4cec13f1339 0xfac2c44d498d36 0x35366a4887e9a97 0x2f8243cc8791665) (w 0x21e443e4be18e02 0x1a7c43f4d4d9a9a 0x3546439887b1a9f 0x39c4804d4d9a9a)) (q (w 0x21f434d887e9aa7 0x355e5e181509aab 0x2b026acc3ad139d 0x17c42c34ac1844a) (w 0x357628284c29ab7 0x31b24edc9db02b5 0x21d443b81ef0bf2 0x21d62df85cd0b8e))) (q (q (w 0xc4243bc9531945 0x322418f4d5f8caa 0x174c4364d618cbe 0x2c0c641487590ea) (w 0x21c432f87d90e56 0x353c43983771a9a 0x1372439c87b10ea 0x7d45274875944e)) (q (w 0x2c0e23683fe944f 0x8e2641c2bb07a1 0x21cc6aa4d4d9702 0x86c604487390f6) (w 0x16dc2448d189813 0x353e1b38d109a33 0x106a6aac1c102a1 0x358e45185b50926)))) (q (q (q (w 0x28aa6b2c34b13a5 0x193426949c5938a 0x26264c486fc9acf 0xaec18089f516f1) (w 0x73c1e683d10696 0x73e439886f0396 0x15ba5bcc9b9197d 0x1d62245c5690916)) (q (w 0x196c5604cbf8cce 0x35a64df84c29583 0x2e0a6b5c07702b9 0x174c43d4b838696) (w 0x260c1c681ce90f7 0x21cc43781cb039a 0x73e43c887110f6 0x21b41708cdf1305))) (q (q (w 0x21bc0e581cd039e 0x354443c887110e6 0x73601883fe8397 0x73e2ff84a90c71) (w 0x15b2436c53715f1 0xdf44de486f895e 0x21ce29b8cee90e3 0x21fc6a481cb10f9)) (q (w 0x1c561ed87148397 0x11420e8c3db03a1 0xf6c2ba445187b6 0x15d60758d0e87b7) (w 0x1dc22e0c5c11771 0x19744ce47718cb6 0x21ee2ec8d1490f3 0x302243ec3751959)))))) (q (q (q (q (q (w 0x14ac396487f8bb2 0x260e0758b588e5b 0x31224cec5d11731 0x17646894af98946) (w 0x16dc32285ba96b3 0x16ee17c8d068b6f 0x30125bbc5c516ed 0x32c5524b99896a)) (q (w 0x11ac2378194954b 0x30160f38bc89773 0x30324eac53b13a9 0x2b844d84c098022) (w 0x303629e80f10706 0x1fca448c5d31121 0x2e0c3e647f380da 0x26143cd87db1456))) (q (q (w 0x239e473865e9707 0x8da52ec2e914b9 0x17145dd82a10d5a 0x2622150cb770412) (w 0x1d6a356c1db05d2 0x23cc22e82710cca 0x29743d185890b0e 0x1ae43d786ad046e)) (q (w 0x17145fe831707aa 0xba415085730412 0x72c5bb85e303b6 0xa860f0830484e3) (w 0xfac332ca01097d 0x180416e86388d5b 0x130c4df830885bb 0x1a1c34485150696)))) (q (q (q (w 0x19b429789b08eb7 0x1e8e2bc86568a5f 0x16223b5c76b1655 0x1e943a98ad71a36) (w 0x15cc51587690ede 0x262629b8b968f5f 0x32124dfc46d0d19 0x1b4204814d12c2)) (q (w 0x11ac0e64961821a 0x102408084de9403 0x2eee27f856894bb 0x16a25fec9630295) (w 0xa5c14a8a399472 0x32b620485a69893 0x4340a64d078ae6 0x2f564938bd49a1f))) (q (q (w 0x344e30083810d19 0x226a68ac10109b9 0x1c07c4d1b8b9e 0x1e1c2a74d49801a) (w 0x240c4a08d518e0a 0x35be20484de9adb 0x304e5958c13063d 0x35c608982f1063d)) (q (w 0x31526b9c26d03c9 0x35c0ac4c5581ce 0x31ac3e74d75824a 0x13726bbc10d198a) (w 0x13f40ae4d79994a 0x35f620084d29af7 0x1f1a6bfc219048d 0x2024007800b0022))))) (q (q (q (q (w 0x12a429c856a8f8f 0x360e27b8cfe9b03 0x34ba6c2c79b0f91 0x6440c982b30512) (w 0x2e620c8c1af035a 0x13b25ccc0df11d6 0x1372697c0450092 0xc0a6c3c1070a8e)) (q (w 0x12940054d8985d6 0x19442694d8b8956 0x41c0de814e9b1b 0x2a7e0e58a9e9b1f) (w 0x1f7a55fc1cb157d 0x72c10547df8396 0x23ce0e588f28417 0x12352c1cb0d49))) (q (q (w 0x72c35440058396 0x1ace0e586b28d53 0x1ac2355c1cb0d55 0x72c38546b18396) (w 0x1c360e5870c8e17 0x1ae2383c1cb0e0d 0x72c12e46b98396 0x47e0e5811e84bb)) (q (w 0x2fa24cdc1cb1335 0x72c1644be98396 0xe9e0e583a68593 0x30b25b4c1cb16d1) (w 0x72c6374c2d8396 0x34760e58d1c98df 0x2e6a3eec1cb0fb9 0x127c31c41cb8396)))) (q (q (q (w 0x8741274b9b8576 0x17644e54d9180e2 0x364e08b84dc9397 0x15dc10f85d70b69) (w 0xcb410b82689b2b 0x365e321864f0cde 0x366638386f30421 0x2ff26cdc57318e5)) (q (w 0x1acc21e4d9d821a 0x36861b483d29b3f 0x1e9418f863f0b51 0x368e3ec87cf0e56) (w 0xc124dfc46b137d 0x8c1244da583b6 0x193c3434da7849e 0x36ae27d856e9b53))) (q (q (w 0x16126d6ca350b6d 0x143c0bd4abd957a 0x4c4195417b81a6 0x2a026d7c6550c8e) (w 0x10742764a818262 0x101426d4db1983e 0x1aa43644db38a92 0x6f40838bfc8d93)) (q (w 0x97c13283869b6b 0x36e61ab83029b6f 0x34026ddc3e71b3d 0x3cc2694d018cb6) (w 0x192c32983489b7b 0xba4086831c9b7f 0x153408384dc9b83 0x371617088949b87))))))))) (q (q (q (q (q (q (q (q (w 0x250c6e3c69b127d 0x37262f485ef0d12 0x372e2f485ef0d11 0x36526e6c5d31b89) (w 0x12420d4d958cb6 0x37460ed823c9b9f 0xc3c648865515dd 0x16ca577c0eb18be)) (q (w 0xc6a6e9c5b500aa 0x10646754dd590ee 0x331454387d899d7 0x375e3248b66950f) (w 0x2a5a6ecc1310659 0x243c4248ddb8a0a 0x37226eec0eb01c6 0x2e0411d43c7878e))) (q (q (w 0x8246ea4b818cbe 0x32c0ae4dc985d2 0x27dc1824dd582b6 0x28124fbc2e90412) (w 0x17246e24ddf8412 0x29461048a509b8b 0x24ea60bc067182d 0x6ec0a743c7878e)) (q (w 0x4c44328d291bc3 0x3ec2048bed027a 0x231c1f28327085e 0x74c10082090b32) (w 0x1c0c3aa823d0476 0x197c3ec87d70daa 0x17a4227844b088a 0xf1c15d806b0bda)))) (q (q (q (w 0x112c17287c7112a 0x24ec6e28445089e 0x378e07d814c9b8b 0x8041048329118d) (w 0x56c09787369bcb 0x1b540a647379baa 0x37166e289269bcf 0x8f26f4c2090475)) (q (w 0xbd46f24deb982e 0x37a44634de58cba 0x8ec0ed88af1bca 0x22526f2c5c5047a) (w 0x76c4fb4c17982e 0x4c407388c7115e 0x13ec0ad815d0e6e 0xaec02b8c171056))) (q (q (w 0x1cde6e288950b8a 0xaec39b8be11bc9 0x2fb444a85c5078e 0x3714222844b089e) (w 0xe7413c82708e6f 0x26e41748ddf0602 0x161c37d87a512a6 0x15cc0ed86fd0f36)) (q (w 0x1cdc49d42718b8a 0x24fc5578dca8e6f 0xbbc3ac49f784ce 0x104435587070cd2) (w 0x35c458f85ab0c22 0x7740eb872b0f4a 0x2a1c3ec87d10f9e 0x23d42ef8209198a))))) (q (q (q (q (w 0x24fa543c5c50ae6 0xbd45e483111bba 0x375c34d8aae9b97 0xbd45698dcb03fa) (w 0x98c15d8a87118e 0x15ec2ce83c704ce 0x250c44a8dc50b8a 0x37aa133c93b0e6e)) (q (w 0x197c3ec87030576 0x2a1e44a8dc50b8a 0x74c34d8bc9127d 0x113c1338d29150e) (w 0x24ec4a184450896 0x2a1e34b8320927f 0x8246bb810d16ee 0x1cac3d2893f118e))) (q (q (w 0x34a432f87d90f9e 0x113c225844504ce 0x1cdc4a188950b8a 0x1372133cdc51276) (w 0x20ac09488650a9a 0x80419380fb182e 0x1c0c4a88237047a 0xaec32f87d90f9e)) (q (w 0x1cdc4a185c5078e 0x22bc44a8dc503b6 0x3a46bd43c784ce 0x24fe3698d328e6f) (w 0xf1c49d4ad38e3e 0x8241388236878f 0x22bc0ed83c7118e 0x37142e282bb04ce)))) (q (q (q (w 0x57211bc943112a 0xb8411b426781d2 0x80420185b6846f 0xf1e0368b8084e3) (w 0x1a1a2e2c02f07fd 0x197a5bbc5e90bde 0x374260bc93b1b9a 0x16fc2ea8bd500d6)) (q (w 0x35de227844b088a 0x1ac11d82710861 0x35dc317849f1b9a 0x1f1c44a89f7115e) (w 0x24ec34d82e505c2 0x11142f582bb1286 0x24c42f4844f0896 0x1d543ec8703046e))) (q (q (w 0x164a11bcc170fae 0x562138c5951a3e 0x15042b4444581b2 0x113e0288ac28897) (w 0x24ec46e869f1285 0x14d42b54237846e 0x305e2588d829587 0x35de29984b11919)) (q (w 0xc9a6c1c69f1275 0xbb41054dc58252 0x2ecc18d4dcb85d6 0xc325d9c72b0f4a) (w 0x1b411e4dcd8c92 0x37766c188dc9baf 0x1f02676c05519d9 0x23726f2c6150e1a)))))) (q (q (q (q (q (w 0x17ac3184deb8d3e 0x35ba6f6c2370bd2 0x74c1844def92a2 0x37ce1ba88489be3) (w 0x291e2c28a470851 0x37d60958ad9183d 0x10726fbc1db0601 0x7046f94df9809e)) (q (w 0x37ce11b814f07a6 0x21942ab84f709d9 0x3ec08681051236 0x1f6436a814d09db) (w 0x100c493899d121e 0x197c3eb8755179e 0x20ac036849f1276 0x18d431885bf112a))) (q (q (w 0x37ee11b85e90bd6 0x22bc6fec69b13ed 0x196c2de820114d6 0x2f3c2018dfb118e) (w 0x1f643eb87030eaa 0x249c44a806d0cbe 0x250c2f685d50bb2 0x16fc46e893b1056)) (q (w 0x17ac31a849f0c62 0x243a535c2370bd2 0x249c6f983eb09da 0x10cc3ec86d50bb6) (w 0x1f5c3aa84310806 0x1a424f893b0cbe 0x16fc31a84af1012 0x17a42f582370c62)))) (q (q (q (w 0x8e40e9859889db 0x13b444a85dd0412 0x1f6438189310bda 0x1f5c3aa843307ca) (w 0x1a424f893b0cbe 0x18c42df84af1012 0x8dc2f485eb0c6a 0x243c60b8dc689db)) (q (w 0xf9449d8df387d6 0x1c1a6fdc4091236 0xe740ec8b6996d2 0x8e418f8c49058a) (w 0x22541048de91bbe 0xba46fd89270bb6 0x10c421984ed115e 0x1cac38187a50eaa))) (q (q (w 0x197c3ec87cf0fae 0x16fc4a188f50bbe 0x24ec498849f0c62 0x18d4257880900d2) (w 0xb1611b85e90bd6 0x13b649d8dfd1285 0x24ec2ed8df3124d 0x8dc2f485eb0c62)) (q (w 0xb40fc489587ca 0x12c42cc84d1124f 0x17b42f4826309ee 0xbb465383ce84c7) (w 0x6ec432811f075e 0x243c1f6814d02a2 0x246c44a85dd04c6 0x10cc206840907ca))))) (q (q (q (q (w 0x1b5435d87550862 0x22bc32f87d90fae 0x1a416288c709da 0x29ac49884af1012) (w 0x18c431a85bf093e 0x8dc47a85e90bd6 0x24ec41588dd1286 0xb1607f814a84c7)) (q (w 0x47a206c3eb16e1 0x82c2d5411f85da 0x75c161823c89db 0x1c4638884a08bd7) (w 0x170426c810d1a49 0x4cc53d45c18ae6 0x1622404c4b505fa 0x250a415c1dd07e6))) (q (q (w 0x2e7a131c2631b06 0x1b4219489586ea 0x1c1c10386aa91bb 0x40408586b2840f) (w 0x29ae2998b769263 0x1aca53dc0530835 0xcdc0b34b778082 0xe5c1c7870a82cf)) (q (w 0xe3e1d783d0866f 0x1a6c49d89f71bd5 0x7543ef49f79276 0x360e01284d49a4b) (w 0x1a6435984830879 0x18f400d845b0a32 0xc0c18484c309b6 0x1aec4c289510fd2)))) (q (q (q (w 0x1f3c5b881170222 0x197c6bc87d90fa2 0x24ec47a85df0a9a 0x3e425c8a788907) (w 0x19740988ad902b2 0x2194241891b09f6 0xe341d788490696 0x17bc1e889ed07a6)) (q (w 0x27dc45782370bda 0x8de535890f04c6 0x24ea131c53b1981 0x27dc45782e911ce) (w 0x120c1a586888907 0x17a42f78237118e 0x120e0778a74846f 0x24ec6ee82371b8d))) (q (q (w 0x177e24f8664846f 0x250a2f4c4af0c69 0x16fc6f64237846e 0x1ac2184237846e) (w 0x8040e982468bdb 0x19962ed81fe8bdf 0x1c2a424c1ff0495 0x42c0a6486583ae)) (q (w 0x41c69e48af80b2 0x1b143e248c7837a 0x1f1212dc5e704b6 0x1a7c44d46c58a06) (w 0x1c243c1852291eb 0x32043c285228f07 0x254426f84db1262 0x131422d83d70f9e))))))) (q (q (q (q (q (q (w 0x243e3e889850986 0x15ba48dc4390a45 0x10343e8493b895e 0x96a4fbc65f1287) (w 0xaec65c425b8bca 0x2f045cf83af064e 0x29ae46588e110d2 0x348a53ac559172d)) (q (w 0x2c8c4664a7986ee 0x348e4718b87126e 0x238a6e3c37713f1 0x24da6eec8e10d36) (w 0xa4c10a4deb8cb6 0x1ff26f6c239047a 0x12043634df3995e 0x3204291890f0efe))) (q (q (w 0x261426184c508b6 0x1640a6490f8fa2 0x37ee49886b300b3 0x348a6fec54911c5) (w 0x15242a584df01f6 0x1a6c4a04d238902 0x380602082389bff 0x22622f0c3eb0bc1)) (q (w 0x14ec5dd4e03934a 0x381e34d889a9c0b 0x9560f2825505e5 0x1bb42818ded0f8a) (w 0x1b42028c6f0de2 0x24c435486b108a2 0xf640858101021a 0xbce22d895109b6)))) (q (q (q (w 0x1c0c20488db07da 0x136c26182ff0fb2 0x261426287cf12a2 0x38266bc865f0fa2) (w 0x8f2705c69b11c1 0x5c00d8bbd0786 0x1412d82f29c1b 0xf640858101021a)) (q (w 0x3834179c95109b6 0x130c2628e090812 0x1f6438186d505fe 0x254426d87d1130a) (w 0x38266bc865f0f9e 0x37b2706c515132d 0x94c10a4e0f8812 0x37b46b981e50476))) (q (q (w 0x8564fb8e0883cb 0xaec129c37707a5 0x382600b801b047a 0x1f3c708c9511295) (w 0xbca70ac65f1c27 0x1c0c17f8e151c12 0x13143e78d790fb2 0x197c3e889850986)) (q (w 0x136c20482f29c13 0x2edc42742f392a2 0xeec535869b176f 0x232c5a2886894d7) (w 0x385454b8a6a9c2b 0x8e411e82010576 0x382417980170036 0x1c0c17f84c3098a))))) (q (q (q (q (w 0x3ec3e889850fb2 0x1f3c6bc8107021a 0x8564fb82150cbe 0x96c5e7847d0879) (w 0x4341eb8931000a 0x1b1a12dc4d90202 0x1dfc1e188db1bfa 0xf0c6ee86750a46)) (q (w 0x37ce0e08df294d7 0x14542a18a6b0386 0x1c0c00d823d07ae 0x116c12d8bbd002e) (w 0x1d542628c81115e 0x1b5417f87cf0fae 0x1f444c284c30fb2 0x153a535c2150cbe))) (q (q (w 0x1c26384878b0d36 0x2314423889510c5 0x38545db85490e12 0xaec11c820104a6) (w 0x197c3ec8703047a 0x2a5c1298e148e13 0x80415d8a6b0e12 0x5c00d8239047a)) (q (w 0x3ec086810704b6 0x1d5438187cf05fe 0x22bc10a8c810fae 0x116c1eb87d90daa) (w 0x1f444c284c3098a 0x1b40a642158cbe 0x1f6436a821504b7 0x1a8447142158cbe)))) (q (q (q (w 0x1e2e35088da8e13 0x22564cb8383109d 0x1ac437886ed03c9 0x35cc11c48af8d52) (w 0x159a535c2091bd2 0x8ea2b3c4ff093e 0x23d25dbc2391ae6 0x108c0a64d73842a)) (q (w 0x5bc0d54e0989be 0x36c153804d04d2 0xebc5cf832718fa 0x41c44188510eca) (w 0x8dc1ba80fb021a 0x382670484c481b7 0xcbc54b86431c05 0x214406d83af106a))) (q (q (w 0x3ec08681071106 0x14546b988851c12 0x1b544fb888f0986 0x25443e889850fb2) (w 0x36e10a865f0f9e 0x2eea10ac8f51109 0x1a6c45a48f58a2a 0x380e14e823a9ae7)) (q (w 0x235c4708a071c19 0xcb2706c2370522 0x17e45a64deb9bd6 0x37ac46088cb1c2f) (w 0x2fa454782010d3e 0xb9c175870b1c1a 0x148c21d85030f8a 0x1e141f2851501f6)))))) (q (q (q (q (q (w 0x1c5436a817d1bf6 0x37b40ea81d30d62 0x108c35486f10812 0x136c1ec810b0202) (w 0xbcc086845b12a2 0x1f444c284c50986 0x197c3e787d90e06 0x1e2c6374deb9af2)) (q (w 0x27dc2028deb0a2e 0x1f3c4a884db07b2 0x261426184c508b6 0x213a3c5c65f0fa2) (w 0x37ee41d8deb8d3e 0x14640e188db18dd 0x37ec26d840507b2 0x1b543c5842302a2))) (q (q (w 0x1f3c4a884db0fb2 0x261426184c508b6 0x1cc23c5c65f0fa2 0x9bc12ec36504ba) (w 0x227c182830905d6 0x60c184473191b6 0x1aec1e1889f0e62 0x1f444c284c30fb2)) (q (w 0xc22398c2930cbe 0x22d26fdc89f0cfa 0x37ec1df869b0612 0x2ef411c823d0e62) (w 0x13143c580170036 0x1aec38186d50986 0x197c3e889850fb2 0x1cc634f88b4877f)))) (q (q (q (w 0x36c1df478b913e 0xc2413c85f6877f 0x8ec14d80b884f3 0x1f14175870b057e) (w 0x2140e4843b0a06 0x1a644a040858a46 0x179c12c85e3074a 0x14640c18c6f1b12)) (q (w 0x1c546f681d5010a 0x5442048421080a 0x1b544fb82f30846 0x1f6436186bb0e06) (w 0xeec083810d0fd2 0x1b9c49887850d62 0x1afc35487330de2 0x136c1ec81010d4a))) (q (q (w 0x35e408587cf12a2 0x261426184c508b6 0x31ba042c65f0fa2 0x21428b84051bfe) (w 0x261426184c508b6 0x254426d83d90fa2 0x1312042c65f0f9e 0xefc04280b987da)) (q (w 0x21632f87d1130a 0x135c26c8567179d 0x12f47048543028e 0x1d54261851512a2) (w 0x1b543e889850fae 0x21432f87cf0fb2 0x7266b988b2810b 0xf6449884050879))))) (q (q (q (q (w 0xd540ef830884b3 0x85604282148537 0x20d444c85f904c5 0x224c12c85190a2e) (w 0xcc215fc88f08b6 0xf3c321828113e6 0x2262179c2370d16 0xb9c1a582f30cfa)) (q (w 0xafc00d83050612 0x214410a83af13ee 0x3ec08681071106 0x1f6435d8d7909b6) (w 0x131428a87cf12a2 0x1f444c288810986 0x36e04280db0cbe 0x12f406d85431775))) (q (q (w 0x2614261851509ae 0x36e0a3865f0fa2 0x79210ac69f113d 0x1b1c3ae86e90de6) (w 0xbce34f8830857f 0x2eda1d2c0e31399 0x79218cc7c50632 0xf6c22886e90df2)) (q (w 0x1f1428182be877f 0xafe45780c7077e 0x114437685030631 0x44c35986b1087a) (w 0x10142118409057e 0xfb401f845b1942 0x136c3ec87031af2 0xafe32f87cf12a2)))) (q (q (q (w 0xc661f684051b3d 0x261426182bf0989 0xafe4fb865f0fa2 0xcb44a486431349) (w 0xefe45a88cd05ea 0x38c43e8375190d 0xf6e45a8237109e 0x1faa210c69f1281)) (q (w 0x94c18683cd0cde 0x24f421dc377134a 0x236c4a78847152e 0x22b43e282e70842) (w 0xafc2f385e51052 0x2614261851501b6 0x8dc32f87cf0fa2 0x103c102899a857f))) (q (q (w 0x213c1d288cc8acf 0x1afe11b8b1c8bc7 0x9a2373c2290b71 0x8dc19583a9075a) (w 0x15ac24f84328e67 0x179c2f287c4908f 0x179e3788dec8bcb 0x1a62457c2ff057d)) (q (w 0x10e621c86670c26 0x24f2333c69f1c15 0xd5418449cd8d36 0x22bc10a4b1d83aa) (w 0x7541378308842b 0x37b40e98b4c84df 0x2ad421184090bf2 0x1f64381869f07ca)))))))) (q (q (q (q (q (q (q (w 0x261426184c50a2a 0xfc35486f10fa2 0x197c3e7895109b6 0x1a7c46d4bbd9af2) (w 0x2ef66508bbc98df 0xd2c34f899711ad 0xbb4182830303b6 0x14543ec86bb177a)) (q (w 0x197c3e889850986 0x95c1ce8438977b 0x1f0420489590632 0x264c35981db03aa) (w 0x1aec39582e90226 0x136c01f87e90fb2 0x116c6bc87cf12a2 0x1f444c284c3098a))) (q (q (w 0x32845de84398cbe 0xd2c4cb47c198de 0xfcc34f830911ae 0x131428a87c103b2) (w 0x26143ec86bb0986 0x85610a865f0fa2 0x9e60ed82790f91 0x264c21cc1d90871)) (q (w 0x1a6414b8e028f83 0x1f1417587070746 0x37b4228850303aa 0x9e421184090632) (w 0x1e6c3ec86bb0e06 0x130c262845b0fd2 0x1edc35587d1130a 0xfc35486f10d66)))) (q (q (q (w 0x197c3e7895109b6 0x2ccc46242979af2 0xa5c3644503846e 0x254426d803f1942) (w 0xa5e6bc865f0f9e 0x265c11b83791181 0xc0c0ed8bbd8696 0x1aec14b82ed060a)) (q (w 0x130c28a86750fb2 0x197c28187d1130a 0xfcc5de83088a07 0x1f6435d850303b2) (w 0x26142618515098a 0x10e2281c65f0fa2 0x140c17489930bca 0x1f6435d87cf1942))) (q (q (w 0x2ccc46044398cbe 0x108c7074503846e 0xba40ea8958977b 0x85406d843892b3) (w 0x18142cc4215857e 0x25660ed89588873 0x22bc637c69b1165 0x1a6c14b48af842a)) (q (w 0x232c52d8868852f 0x444181834b0d36 0x14641b24a5b85da 0x37b42b3869b06cb) (w 0x1c1c35c86f30e5e 0x8f4175829304de 0x5c18283090472 0x1f6435d870303b2))))) (q (q (q (q (w 0x1f3c4a884db007e 0x130c262845b1af2 0x35ce32f87d1130a 0xeec6b98a5b052d) (w 0x1aec6bc8ca10cce 0xa5e32f89cd0fb2 0x197c3ec86bb0f81 0x85445789cd052e)) (q (w 0x37b210ac0db1942 0x8e438385670de6 0xf9470b892c852f 0x76c18c85171292) (w 0x2ef422d851503a6 0x1c0c65086a90de2 0x261426184c50fb2 0x254426d803f0fa2))) (q (q (w 0x159e6bc865f0f9e 0x2b23e0c9971259 0x128c25784a9001e 0x22be11b856b0362) (w 0xd2c33e87c11291 0xbb4182830303b6 0x1cbc1b247c18a2a 0xa4c1e086b9052e)) (q (w 0x8f4175867d04de 0x5c18283090472 0x116c650856703b2 0x254426d87c1007e) (w 0x261426184c50f9e 0x1f6438186bb0fa2 0x9be4a08d790cbe 0x148c3bf84050d8d)))) (q (q (q (w 0x1c3c38a429388b6 0x1f1414bc4050812 0xd9622d82930cf2 0x85610a826f057d) (w 0x9be41c837d116d 0xf6e28a83db1061 0x12822b3c4351235 0x1c5436244a18ec2)) (q (w 0x13140ed845b0632 0xba42f289930986 0x1f444c286b98812 0x1f6435d86b10f9e) (w 0x46c0898ca10cbe 0x1b1e0ec89928d8b 0x197c3ec86bb0d8a 0x1f3c4a884db057e))) (q (q (w 0x85610a865f1af2 0x9e215fc50311ad 0xfcc17686b30f6e 0x213c50e88cc84f3) (w 0x1b164718503846e 0x15ac406849f0bd9 0x37c45a645ed995e 0x1cbe2fc89970696)) (q (w 0xf944a48761925a 0x1f0626184c50a2a 0x1f444c287d90d76 0x102c18c491b8cbe) (w 0xe4700431987ce 0x35ce01a823894b7 0x2e0e2bd88f71705 0x296c26f803d1ae5)))))) (q (q (q (q (q (w 0x246c5c1894894b7 0x246e34f865f0fa2 0x6c25c1c72f057d 0x4a425784a30096) (w 0x232c434856b075e 0xf945c188e1105e 0x153426184c50a2a 0x9e2025c5430f82)) (q (w 0x130c262830508be 0x12c0ed8a5b03b6 0x85406d8ca11236 0x26143ec86bb0e06) (w 0x1f3c4a887d10f36 0xa4684404b8cbe 0x117e02e843084f3 0x1f060ea835d0611))) (q (q (w 0x1a9248dc2ed0d65 0xa4c3bf84df0226 0x1aba291c45b0a46 0x16b438a477f8226) (w 0x10f410187c5090e 0x25640e5866b0d72 0x1dfc00286b10d66 0x1cac3eb83510302)) (q (w 0x1f3c2f286c70f4a 0xba41818c811a6e 0x261426184c508b6 0x1aec4c981d50fa2) (w 0x3204291865f0fb2 0x1f444c284c3098a 0x1f6435d86c712a2 0xba469b87cf0bca)))) (q (q (q (w 0x1a5c2d640058cbe 0x8520e5c2091bbe 0x16650804b000a 0x14291c1db1325) (w 0x197c3ec86bb0096 0x153c55f85ac800b 0x7443c38111040a 0x1d74382899b0d66)) (q (w 0x8d4218404b887a 0x1f3c3d284510b5a 0x17d20e8c7d70eaa 0x1a84362445d88ba) (w 0x1f444c28a970d36 0x10ba2fac0050cbe 0x742335c40b00ba 0x44c23e84870d66))) (q (q (w 0xd943e284df0096 0x14740ea83530cf2 0x13144c98c810606 0x2a5c3d289510986) (w 0x1aec36387d1130a 0x34dc3e785e50fb2 0x16b2025c65f05d2 0x11f421441d18412)) (q (w 0x328402543658902 0x148c2fa8005042a 0x197c3ec86bb0bea 0x35bc21181e4800b) (w 0x12e35980c709be 0x238c41889eb077d 0x1bdc1f6804a83cb 0x3284387843d0dda))))) (q (q (q (q (w 0x32043ec870312a2 0x261426184c508b6 0x37b2025c65f0fa2 0x1b2c00d80170dea) (w 0x169c063811d0d92 0x1204243854b09be 0x254431f8ca10096 0x13143ec87030f4a)) (q (w 0x12e32f87d1130a 0x117a063c6ed04a9 0x31c387848108fa 0x12c001800114b6) (w 0x130c2628c8108b6 0x1f5c38189850eaa 0x328432f87d90fa2 0x1410a80db12a2))) (q (q (w 0x1afc09488628007 0x25041c086870a9a 0x130c28a89970bf2 0x24f446287d1130a) (w 0x22b4492865f1052 0x12e002821501b6 0xe02580031945 0x12e0b081110d5d)) (q (w 0xb0c5f48a9f069d 0x37b411c823d040a 0x1acc00d80170032 0x1e1c2a781b90096) (w 0x1c1421e87830dee 0x233200cc45b0e1e 0x24b46898c3d0d7e 0x137c45a894901f6)))) (q (q (q (w 0x145465080190902 0x1afc5de8a828033 0x344c61e8b4d03a6 0x62063c3e50bf2) (w 0x1c0c3eb80050d3e 0x17944a887d90dbe 0x85464080030f9e 0x1f444c284c3098a)) (q (w 0xd421840198cbe 0x476240847d09be 0x1745db803d09bd 0x47438786ed0816) (w 0x8040f2411d8002 0x5400d80170472 0x32842a7804b0d66 0x36a4321832a83cb))) (q (q (w 0x227c34383af0252 0x205c44e896f10a6 0x31e06388d684ab 0x31c1bb8d430799) (w 0x326c45b40c7846e 0x1bdc12a80c71182 0x1e1c0f2854d0e1e 0x47421e87830e0a)) (q (w 0x25442f2875508b6 0x130c28a8ca10f9e 0x1f444c284c51902 0x197c3eb87d90e06) (w 0x9560268c64818f 0x4a40d88e15065e 0x232c43488e1075e 0x153406388b3105e))))))) (q (q (q (q (q (q (w 0x10f43c1878703ca 0x6428a85430e0a 0x3204261845b023a 0x1d543e88985098a) (w 0x254400185e50fae 0x197c3ec87030f9e 0x36c6508215000a 0x16b410083be818f)) (q (w 0x22d407d8d231bfa 0x1204243854909be 0x116c08e8019018e 0x130c2628c810a2a) (w 0x25443d285e50eaa 0x1f3c3eb8703130a 0x328432f87d90fa2 0xe0018005042a))) (q (q (w 0x151c2a5811d1b3d 0x31e32585928033 0x1d5400c82f10095 0x12e34a87c48033) (w 0xbc426f831d052e 0x152421e86b30226 0x22b408e83ed116a 0x1f64381872b1942)) (q (w 0x1f5c3aa87cf12a2 0x130c262845b1902 0x79632f87d1130a 0x25043c183ed0031) (w 0x1f64381854d0a96 0x32043eb87cf12a2 0x261426184c508b6 0x164a00cc65f0fa2)))) (q (q (q (w 0x15dc2fc82978baa 0x121c0e8892d126e 0x15aa1a7cd6d0902 0x44c5bd43bf8952) (w 0x1e9434f834e88bf 0x117a2a3c3e50f9e 0x1aca025c2f10096 0x12e38a804b07da)) (q (w 0x1acc00d80170471 0x82402545f59ae2 0x12e387843d0bea 0x15244a88ca1023a) (w 0x236c173843a8beb 0x151c1a785f50bca 0x1f64381872b03ca 0x1f5c3aa87cf0f4a))) (q (q (w 0x116c1f285151902 0x1f444c284c3098a 0x8dc65080190cbe 0x354424085ec83cb) (w 0x24f43eb87550a86 0xd3c2a4804a869f 0x640f2893d023a 0x1314640851508b6)) (q (w 0x1c0c3958ca10986 0x25443e889850fb2 0x197c3eb87550f9e 0x85400280038006) (w 0x12e2bb82968033 0xeaa08ec23704d1 0x8dc38941e5846e 0xa5e11b8a2884d3))))) (q (q (q (q (w 0x281a1a7c2370d79 0x8dc51f43ab846e 0x151e11b8a3c8877 0x1eaa1b4c23706d1) (w 0x8dc56545ed846e 0x19e611b8ac68beb 0xde234ac2370fd5 0x8dc56f4379846e)) (q (w 0x1abe11b8b2e8d2f 0x27ea35cc2371669 0x8dc50446bd846e 0x1b1e11b8a948d8b) (w 0x26ca005c2370015 0x8dc3cf46c9846e 0xa0611b82808d97 0x3a16cc23705b1))) (q (q (w 0x8dc008400f846e 0x1bd611b8c0a8023 0x303a382c2371821 0x8dc6114713846e) (w 0x1e1e11b8af88e2b 0x2f723cfc23715b9 0x8dc59947ab846e 0x26ce11b8a1c8fd7)) (q (w 0x2d8a4fdc237190d 0x8dc63c4a07846e 0x287611b8d309413 0x2d624c7c237131d) (w 0x8dc6c54a29846e 0x64611b8190947b 0x302251fc2371759 0x8dc6d04a83846e)))) (q (q (q (w 0x2b1e11b8dac952b 0x365a51ac2371469 0x19d400c4237846e 0x102c26f4acb8462) (w 0x1e4a56ec11b0817 0x2b2c6ee4adf8242 0x130c54b83da95f3 0x21432f87d1130a)) (q (w 0x21657c8231000a 0x25221edc00b0f85 0x6c2042cacb010a 0xebc193832b04aa) (w 0xc9a12ac2f50252 0x1a6c0424acb8272 0x8c400282150006 0xe11880190d42))) (q (q (w 0x1f44002c9851455 0xe6c6a840198cbe 0xa042cd1d1336 0x1f444c284c507d6) (w 0xf32001c003198a 0x443d842158d72 0x443c9439b8016 0x2196358886495f3)) (q (w 0x2c008800f0f71 0xc06d88148f73 0x2cbe170838e81b7 0x2642064c1610191) (w 0xb2c1b44b3386ea 0x2d661748d36966b 0x2d8e1708a0f0d5d 0x2dee0f785db18c1)))))) (q (q (q (q (q (w 0xf6e008800f07b5 0x2e0e2ed81eb1a15 0x2eb62ed81eb1961 0x2ede0f78c9f0a8d) (w 0x18e41f280570bbd 0x9422efcbad04a2 0x153a5dec3ff00ee 0xf3221ac435086e)) (q (w 0xdac4c74437970e 0x2c00887668a9f 0xf341d4898e8ecf 0x263c5b04bdd87a6) (w 0x2f745b0c36b0d72 0x29c69581b097d3 0x2ddc26f40a7824e 0xe4c08c8b5508be))) (q (q (w 0x10aa1c9cd51087a 0x3c57c442b8bae 0xa4435e4af98016 0x2dde2fc859a96ab) (w 0x15cc2c44c098bb6 0x26144a88e089817 0x1f643e887cf0daa 0x27ea607c1190cbe)) (q (w 0x21f6071887d06ea 0x3542215c1ef0855 0x3574280851d181e 0x2ea4fdccc90902) (w 0x2e41c94c0f813e 0x35421c9c51f0a02 0x30466ae8501118e 0x4724d5c12d1355)))) (q (q (q (w 0x1dfa611c2cd05ae 0x6c355845f02ce 0x2d641748305098a 0x1f6435d872b0fae) (w 0x59e36c87d1130a 0x131236cc10d1c11 0x14046a8877f88b6 0x1e140b3878098c3)) (q (w 0x26142808c610ace 0x6d469e41678fa2 0x31823c0c1070acf 0x1d543e8898506ca) (w 0x45c20547858fae 0xc0c1f6891a8817 0x152c21e840b098a 0x19f4181491b9942))) (q (q (w 0x197c3ec86bb05d2 0x31960f78a3098c3 0x31e61da83b30239 0x804496832718fa) (w 0x340449b85ad12ea 0x152c26f886b01f6 0x321e17a8481090e 0x100c64dcd27126d)) (q (w 0x1aac08884df1ade 0x102c48183ed11ee 0x357429085028817 0x318445a47098e12) (w 0x213c28a88e310fa 0x27ec4188d5d0a42 0x1c2635089030e12 0xe3a43ec37d17b9))))) (q (q (q (q (w 0x21ac21b854f8a9e 0x238c43e884f0f02 0x1c244a480031136 0x1e0a21bc831119a) (w 0x5f4643877f8efe 0xc44d8d5d0a02 0x31924fdc7091206 0x16b4496821116aa)) (q (w 0x1aa449b86f10b82 0x42c08080171a02 0x544240848701f6 0x70c60884c51a7a) (w 0xbd44fd884f0a3e 0x1c244a480031136 0x26143ec86d5119a 0x1f3c3d289510fa2))) (q (q (w 0x240c41884370cbe 0xfcc3b042119aba 0x1c244a48515121e 0x357448187d90d76) (w 0x1f444c284c507ca 0x2cc04145c18cbe 0xe340c283c504ea 0x1b0436b833102d6)) (q (w 0x24dc355865b043e 0x54418485a7002e 0xd5c173863f05d6 0x4042e08db90386) (w 0x121c26f80fb0216 0x131422d8c110902 0x1e9410888b5118e 0x1aec36f898512a2)))) (q (q (q (w 0x1f443e787430daa 0x20c421b865f0fb2 0xc44d8d5d0a02 0x238a00bc8cd1206) (w 0x1312059c8cd17d2 0x226c3e889850816 0x354432f88cd0006 0x147c48185010eba)) (q (w 0x1c244a48d5d0bc6 0xed435e416b802e 0x24b41008c651b8a 0x21ac5f389750b5a) (w 0x24dc24084870a96 0xbd46a989eb1a02 0x61646680031136 0x5c0c28ca502d5))) (q (q (w 0x246a00bc7091292 0x1e120b5c51f06ae 0x240c2808d6d08b6 0x5ac481877e830b) (w 0x1f6435d8501030a 0x1f3c4a887d1130a 0x2cc00b88b50cbe 0xc44d87091292)) (q (w 0xf9439740b39aba 0x240c28a878511ee 0x2cc2a587d90d76 0x252400b88b50cbe) (w 0x1b6200bcd5d0e12 0x1f3c36a898512a2 0x2ce32f87d90fa2 0x30d20b5c0171062)))))))))) (q (q (q (q (w 0x238a0c2c38319a2 0x240c1c942119956 0x1cac6ae8185109e 0x25443e889850fb2) (w 0x5ac108865f0f9e 0xc44d87091292 0x7bc604416b802e 0xd941f288f70423)) (q (w 0x197c3eb875502d6 0x1c244a480031136 0x238c65383cc82d7 0xba44b5883d071a) (w 0xd961a585f484eb 0x59c6dc830311c6 0x1cac35d827510d6 0x22d432f82e90fb2))) (q (q (w 0x240c384801702d6 0x4346bc40179aba 0x44007801282cf 0xa0c346416b8016) (w 0x2dec51588d684eb 0x91a1c9c4bf07ca 0x1af41858219059a 0x1d444c28ab48433)) (q (w 0x1e442dd8a1f108e 0x55c02b807700e2 0x146418c84c48817 0x32617680c8886f) (w 0x121e5a78d271269 0x1e4446c82fd1a01 0x152e00787668a03 0x232a1cdc00f0735)))) (q (q (q (w 0xea408e4487890e 0x178e54b884e8b83 0x340432985d91145 0x2f7459d86b88db3) (w 0x102464d88f68e13 0xbd468047438806 0x1d9e70887988ec3 0x102447b842b126d)) (q (w 0x254426284db07ca 0x197c3e887cf130a 0x1dfe001889b002e 0x15dc4c981d30b2d) (w 0x23dc49b88cd0bae 0x13141f284090e86 0x1aec4c2895109b6 0x197c3ec87d10f9e))) (q (q (w 0x5c44d877f116a 0xa6410940178006 0x35bc6b8845f0e87 0x220c56e86b30226) (w 0x1c3c21e82550dee 0x150c2a6854510a2 0x38c5764255910e 0x10dc28b88351132)) (q (w 0x19e444181130632 0xfb412a8d7909b6 0x36cc26284c308b6 0x1f3c395898512a2) (w 0x220432f87d90fa2 0xc44380db110a 0x255802e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,229254953140309),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,4649124500410815144021),(12,544992736295223381),(14,15975186632399147565061),(15,62871669684270893469147278),(37,129757876101316),(44,1261030437330010119),(60,936841641494454414),(66,17614197995915266153719024705901805612),(83,549711271537546043973914738823),(85,792726454291046533),(89,4464580488033418534937),(92,22817710085),(99,1130533264413204676),(100,15975119075657098903571),(106,968373436022988947),(109,6198790622437203173461),(142,12483674284),(143,1744450650321683476025132579864580),(161,963857191877664901),(179,4464580491881843449881),(181,981897982155915292),(182,968373436358566035),(189,116010960257179),(194,139100368904345),(200,67103500272163014149587092),(210,67405731727066671241920652),(228,138550545686580),(229,59489240672820323180530519413730222121),(230,116561924366501),(231,139103791849648),(232,108202919607636518030991401),(241,10773348923201055662084),(242,106115691282591),(249,99517413433477),(259,17613609726801645310645872814238875652),(261,2150190453584585897409895756611588),(264,1139536612960936105),(265,10847144907794660253702),(266,139101174481070),(268,76471531775129608797618311),(283,9335183005420361162902),(297,139101174407344),(298,415984427117109280720772661300),(300,262470492369517728866528059396),(301,153934379556886),(302,307041168638452088749129302044),(305,139104060186781),(307,972894627769155717),(308,1040435979809554582),(311,9334903781686459678748),(312,71335183677961894102401192),(314,1139540462862180517),(316,98967322140813),(320,1139531664621707438),(329,2515281262251981745013338680082460),(331,106114684543133),(333,1387164214929825837),(335,1396146124410445839),(336,1387164214124494853),(338,128452426897000134244352014),(351,1139536056761712694),(354,1261038134381191187),(356,32038895664264827462058000),(364,106115355779217),(366,1139538263033618577),(377,83571004416024),(396,262470492369558261266127536146),(403,104465886920854),(407,1107989974220185750),(411,14905541226988472623148),(412,126035017979635242799349786),(418,1108009767241474203),(419,113260906021007),(423,9298230997419579277484),(433,2535603289261842429467073706270749),(434,12953313341),(436,106115557081245),(444,12953551031),(452,76169411045732989051043988),(455,106115154444447),(456,11437445232199360462895),(457,841857261831882633521708834880),(461,981897982156128310),(466,1139511323186667673),(467,311992928795602618697247981598),(469,139100905914525),(479,14899970253),(483,4464580466589988864025),(490,1491011),(493,981897982156111924),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,124804368744580),(506,11953940565911115702276),(511,116561924366468),(512,125358017388676),(517,302207299490348270020084793176906311311424),(518,27985223765),(521,12027736550504854511622),(523,972895730904801415),(525,117661570228358),(526,126457663250566),(527,126458200121478),(528,8121049153),(533,1040457421158785193),(538,1576329145188196382),(539,6896281736640631867114303244181522),(540,9335083949869669654692),(541,103915996954781),(542,15053020595190753755202),(544,112709740839044),(546,972894627769270419),(547,113809252466820),(549,76170517971993845298725020),(550,120406322233476),(551,118758464233607),(552,224307217989731),(558,1639370194458026028),(559,1396163717401862163),(575,13208337187768711651407),(577,8449599696438547423365),(579,623981627863460582041726787638),(581,14765719759),(582,129757943029936),(592,1824002384541089808),(595,932341890560434316),(605,981902380739747986),(608,3468402264857574424644),(611,4612140928722553610269),(630,3991977687542609296293890848450006720660520964),(633,981885336094474395),(640,475424289677508505380078796864),(641,106111328239644),(642,22885113960),(643,138555311235258),(657,1387164214258737193),(663,139102919237789),(675,106115557138606),(677,981897982156013608),(679,9334921799941246754975),(691,4464580457243334615062),(698,815235655193903188),(700,15436906723),(731,1071984270166769830),(733,1031423831812808851),(736,869299743725306028),(738,116561924366485),(751,39216931961712802550302521635518513237),(752,1603340298196131925),(753,1531309643669676117),(754,27716837426),(755,7951437456570546440298380358909958),(756,130857722839185),(757,89464348029149190027550728),(758,106115154444445),(759,792726452276879397),(761,14497276111),(762,12953551007),(763,1639378441399271468),(773,1135037413527748780),(777,1648378493358686254),(778,1648386740299874350),(783,131407076245678),(800,235303676428338),(816,229265019519026),(818,8596993480850920480900),(819,138551351042169),(821,12101532534548031938567),(825,138555311210682),(828,12953510069),(842,105015844151461),(843,106115489849489),(850,1751936540138848260),(851,11437553313091718209561),(852,1769950938648330244),(853,1787965337157812228),(854,3837377681477190942728),(855,106114684649631),(856,1823994134176776196),(857,1842008532686258180),(858,959366236768223379),(859,279253417023799318),(860,139101174472878),(861,3547445),(862,139100905971886),(863,9335183005420965167254),(865,3547409),(866,9076662876011016405140),(867,106115624247441),(868,1139536063003795624),(869,106115490046097),(873,3514649),(874,3547417),(876,1040440377856041110),(877,3416349),(878,27808430103906763799765004),(879,3547421),(881,3514655),(882,3547423),(883,74357498236005667501957255),(885,3252517),(887,3186983),(889,3252519),(890,1139548157161939118),(892,3350823),(895,10957658747848140128288),(896,3481897),(897,3547433),(898,68916815471344631917691028),(899,1783483730447679532),(900,1139516820879122582),(901,1819512527466643500),(902,1842030525603495980),(903,14942340130748496445506),(904,32039854998555396720312336),(905,1026940575633998021),(906,959366238379032733),(908,2531609),(909,3121461),(912,869299194304995473),(913,12101519014403300991001),(917,3547447),(918,139102919524565),(919,11364333886019655467061),(920,98964167204916),(921,9076667379610442629270),(922,106115489988671),(923,117108257128581),(926,9076816018191838306482),(929,10847144917140509089798),(930,3187055),(931,3252549),(932,2990405),(934,3252551),(937,3481929),(938,3514697),(940,229256362475570),(941,9335178530951952506916),(942,14610298737421724516418),(943,3219821),(944,1040432131384615062),(945,80273342496875),(946,103366375415956),(947,196269738541143),(949,1535784104560877606),(950,12581242475300793319484),(952,1040432131183337631),(954,3800484190580992409622),(957,257522661221262928768196198422),(960,4464580488029794443289),(961,307041169708493860410606764060),(963,119860794556553),(965,105565196853300),(966,1026900988382969956),(967,954843394345042004),(968,864771401797632064),(969,1134987379439861884),(970,80273342496894),(971,963850593599782998),(973,3416421),(974,2924825),(975,106115020087441),(977,9224480048822248685746),(978,3383655),(980,3481959),(981,12953534641),(982,2941209),(983,257522661737870855769774653481),(984,819735405523927094),(988,1035947774888738918),(991,684627416702812184),(992,1387137825308483613),(993,810728206269186100),(994,227057339220018),(995,981897982155816976),(996,107605761626497342771732521),(997,7084373967159050666048),(998,107598382910851808959569961),(1001,1071984268623077543),(1005,126034354072493372836585513),(1006,6247244621162532862840330510188548),(1007,6247244621162532862840330510475270),(1008,3416445),(1009,8412530547011919970441),(1010,8191210155471250104470),(1012,3383679),(1013,16980123831),(1017,83572547723273),(1021,7121280982050014674960),(1023,139103590383803),(1024,119860593524856),(1028,959367336615452819),(1038,9335115471769868869828),(1039,824242854582845560),(1045,107598235323386772274356229),(1059,12102064032424001044488),(1060,4706083583113257583045430704406660),(1068,711649014467035166),(1074,17614319630945720442027993338986151940),(1078,139102718107836),(1079,14899937425),(1080,139101979811997),(1081,16980312269),(1082,3468379729264902455318),(1083,20871848040),(1084,968374537145360519),(1085,127005338443912),(1086,1139516820879122589),(1087,1108012515215138985),(1092,8560329705973257527462),(1096,126455112474729),(1098,9335083946570127753244),(1104,11437553318590417354774),(1111,67103500537893535448555670),(1116,7674768869354344947848),(1117,1544768760739938326),(1128,626466878999079603339101806748),(1134,12101532530699741241369),(1138,923334691171475592),(1139,544992733543440434),(1141,1031423831812767891),(1142,382843355748802610),(1143,66527433498692),(1144,187468410437640),(1145,484579372508127609298420768501293839138852),(1146,999916779248746589),(1147,125352781979717),(1148,959366238378991749),(1150,80273342496888),(1152,824258248953725061),(1154,125352782274665),(1171,810742502202318997),(1176,15089828501747556081668),(1181,14765719697),(1183,1932061284518535190),(1185,25300869205),(1189,188023401332823),(1190,169328817659957),(1191,869294245831483545),(1192,3383639),(1193,3383607),(1194,2547993),(1195,4685720721840937361433),(1196,3456788386828252150479121295447848218536230916),(1197,1071984270166614182),(1198,1261055728110796825),(1199,1026920778719633462),(1200,463918594066292761),(1201,154487692648470),(1202,3468379716618840883217),(1203,9335115471769868869780),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,6936791010669057171596),(1207,1067452076055625780),(1208,1067469668241670228),(1209,139104798736604),(1210,13208364209916567396422),(1211,990909030104211609),(1212,463921344993206294),(1213,23019036740),(1214,423386199433461828),(1215,2941271),(1216,2548021),(1217,66498890031610683836121220),(1218,3416405),(1219,968378385771675798),(1220,9335047916675275423808),(1221,1108003719927292057),(1222,2629943),(1223,106115355779241),(1224,12953551017),(1225,169328482099236),(1226,689132664657707060),(1227,139103590645948),(1228,689132665060360244),(1229,262470492037476332793191841836),(1230,12101519022650443505689),(1231,103366241001619),(1232,117110606307475),(1233,106115624304809),(1234,1139548159443738805),(1235,1026937271394050132),(1236,990910129817165977),(1237,855784545856987271),(1238,869295344739147911),(1239,13134550210372348305444),(1240,1139548159443640477),(1241,12953510045),(1242,9335025395928627650708),(1243,102765373077730827701256277),(1244,3416373),(1245,139102986543292),(1246,139101979771037),(1247,139101979844796),(1248,382843355279015972),(1249,382843355413258276),(1250,196269604307029),(1251,23958560836),(1252,3837377684775725727780),(1253,1071983718196240553),(1254,138546988916843),(1255,855784546259771542),(1256,3514709),(1257,139102986403949),(1258,139103590326429),(1259,16912425025),(1260,972895730300870806),(1261,7969961814377993781383),(1262,1139532766012637389),(1263,860291444891771038),(1264,139104999612573),(1265,12953567401),(1266,1139538263033618601),(1267,968358042658701342),(1268,968374537145335958),(1269,689133764974985270),(1270,139101174366365),(1271,9076770979996205965510),(1272,11437553318590417354790),(1273,106115489980583),(1274,2531625),(1275,66527433629781),(1276,9335079442970970595496),(1278,1387141674270367780),(1279,1031424932129874068),(1280,121510263562405),(1281,1139531116677685405),(1282,1396149973036736550),(1283,139101174423697),(1284,7121303503347090104497),(1285,9224412492627606724791),(1286,3514711),(1287,12953493677),(1288,1139511323186667667),(1289,7785350250756039655556),(1290,1139511323186667653),(1291,9335160511064878760114),(1292,130857454403693),(1293,1108007568553975958),(1294,1139548159443722414),(1295,1026926273861558336),(1296,1044961022799618244),(1297,106115624206397),(1298,1400671166997774358),(1299,9335097462319832539309),(1300,9335115477817450897565),(1301,186923755470933),(1302,1026919676791791668),(1303,1026920776303419446),(1304,103366375415972),(1305,15975348768584749072392),(1306,1040433780048076967),(1307,1031427681043259565),(1308,886458763938104537795170590758),(1309,12101532525202183102489),(1310,119860794368133),(1311,869298093988085919),(1312,75566055071195379098968221),(1313,153940822065177),(1314,1139538264443338916),(1315,32644834507279763107266628),(1316,99517749108884),(1317,1481701871268839432),(1318,468421095188889608),(1319,9335097462319832473764),(1320,93695551328666361425813529),(1321,18740379517029239962648584),(1322,2793753),(1323,1337586683192983560),(1324,154487222747158),(1325,103374078517964623246032903),(1326,1540287703248216083),(1327,414377897109954582),(1328,18858344533),(1329,11437274089914821238809),(1330,154484940881956),(1331,1396146124611698710),(1332,8560320698775009263749),(1333,49187358565168815286015369019484340228),(1334,7674638263315883761806),(1335,10367484533577982648346),(1336,1107989974219931699),(1337,936843839980814476),(1338,8228229753756299026496),(1339,10920927384338228887577),(1340,1139514621720789020),(1341,117661570228375),(1342,8523260544995784310824),(1343,15975159621249294188566),(1344,8191327264458348617881),(1345,981897982156251301),(1346,170978085085234),(1347,93696436993080272397582358),(1348,118211795779732),(1349,122060556402895),(1350,130857454641328),(1351,10920940892388331929625),(1352,7748766872050519959116362566647870),(1353,12618144960200696913945),(1354,106114684666013),(1355,186925366026269),(1356,139100369068205),(1357,314467903028219267583272206344),(1358,12953567407),(1359,2150128559605231334346751075393563),(1360,105565935476894),(1361,1108005919353659590),(1362,9076770979995400183955),(1363,22817841237),(1364,968374535333118072),(1365,65977073721375),(1366,423388948346871830),(1367,869298644079460476),(1368,3984965149814424248388),(1369,3394583733124747935752),(1370,1531349230517133376),(1371,1026924081684324520),(1372,14899937487),(1373,1107994922022486151),(1374,32644834507279762436161544),(1375,314470321470415540720478142508),(1376,8781695141208258961583),(1377,122060086575261),(1378,972877037260972165),(1379,71939646596761015184359593),(1380,881489779466072385641662685252),(1381,855784545655709831),(1382,118761685909663),(1383,122060489293981),(1384,120411020517533),(1385,1391629329234075670),(1386,1135024764445753439),(1387,3481957),(1388,118757524684933),(1389,106115624198311),(1390,188022327271431),(1391,76168193389470842753155196),(1392,138001327235220),(1393,103366240837765),(1394,8117414171977157157012),(1395,139105000005820),(1396,1135023662853726292),(1397,9076843046387410083975),(1398,139101174407316),(1399,972894630118334617),(1400,58337607609947170532606110),(1401,124807187701924),(1402,124806717800596),(1403,968391031027835033),(1404,1135026966690889852),(1405,986407080079966358),(1406,129756332302511),(1407,1040457422433992870),(1408,12101532530699741241361),(1409,130306356584580),(1410,100063947726902),(1411,9076622340863510519943),(1412,1130533264211607716),(1413,31435871731106798842986518),(1414,8191210148874180280465),(1415,96766755192972),(1416,1031423832416747653),(1417,423386199433445398),(1418,454915245250093078),(1419,1108016912255041711),(1420,1107986125795221654),(1421,130857454657712),(1422,1387144422915153961),(1423,13208364209916567396390),(1424,1040435979809603759),(1425,1040435979809628310),(1426,999899734335545494),(1427,855784546394038422),(1428,8117414159882394960005),(1429,1612345298226176038),(1430,64986515114354796263473287),(1431,106115154387103),(1432,1139529467276443796),(1433,106115020169373),(1434,869298643810984093),(1435,1135011022027219100),(1436,9076870068535266418886),(1437,106115154436246),(1438,126451890970695),(1439,7969952822021810364549),(1440,7969952822022145998981),(1441,1112507869511753861),(1442,869295344537821334),(1443,972878135497531540),(1444,25233924137),(1445,9297978755151536250903),(1446,9335115476717939490980),(1447,1135032458745126981),(1448,7896021713497137275014),(1449,125355601207437),(1451,959382732328190084),(1452,1697904891965906951),(1453,1026919679208005684),(1454,1135032458745421929),(1455,3210012724991399206943),(1456,1139516821281890473),(1457,106115020169375),(1458,860283745827127432),(1459,103366241173637),(1460,2150098843603716468584700197396484),(1461,68916889132195395157598356),(1462,154487558414404),(1463,3394583752916427022344),(1464,27985092676),(1465,64079746868077093224218708),(1466,9261373529272213880982),(1467,1139538264443093156),(1468,20737630312),(1470,1396149973036507155),(1471,7932969245937045520414),(1472,4464580466589988864008),(1473,125909249401001),(1474,1531274456545402885),(1475,869299739899117598),(1476,27985150037),(1477,3394583745769534365721),(1478,139102986404027),(1479,887303695062114436),(1480,10330424396851120906248),(1481,108202698242201285109932073),(1482,8117540287063797440645),(1483,981897982156210240),(1484,972894629648474259),(1485,129757941997617),(1486,119860593524862),(1487,869298094457880735),(1488,11437260579116744433689),(1489,68916889244808477129744541),(1490,968361341193584760),(1491,1062977069301235887),(1492,37480722203628425615786021),(1493,1531349226088005717),(1494,125907236135081),(1495,10921215642751927107592),(1496,1139542110049312935),(1497,1072180899449401205105204060198),(1498,9298127387684947132540),(1499,8560320680631456932009),(1500,923346238124040346),(1501,999920077918339224),(1502,574468258824014910867908100249),(1503,3088741),(1504,869298644079050780),(1505,3088665),(1506,4464580457792821968904),(1507,13134568226422474448964),(1508,1139516820879220900),(1509,9335043396581295685780),(1510,990910129817288852),(1511,12101532530699875459097),(1512,108312969494662),(1513,153934379614233),(1514,1026940575633997924),(1515,169876694179862),(1516,76170185763930494244798588),(1517,128108541542441),(1518,106115490046121),(1519,74356870862035935812698271),(1520,19932323944),(1521,106114751381520),(1522,11437229051169768464409),(1523,24093073512),(1524,139101174423721),(1525,9076843046387410460847),(1526,981902380337037398),(1527,869298094457880751),(1528,1265568675265019912),(1529,12101532542244747280389),(1530,959372835784401053),(1531,89464348038150891455676424),(1532,1139548708260118648),(1533,106115624304785),(1534,423386195876323350),(1535,1076487319165960312),(1536,9335034399278115299448),(1537,8412688192243149996164),(1538,9334921796642577686697),(1539,139104060145851),(1540,1139536612960837796),(1541,13134550211474074664996),(1542,139102516584605),(1543,6494042131301458346120),(1545,31133566489222998084861974),(1546,609136625549340423124380074134),(1547,139102651064516),(1548,4990047236500344320192460119933062),(1549,7969952822025031950483),(1550,767589927709886204974876516390),(1551,8523395679932774531204),(1552,936844940431990924),(1553,12483698857),(1554,9076798002144061571143),(1555,130307430326404),(1556,1477290084553752584),(1557,196269000269892),(1558,3456759802610970293228846808983953707041439748),(1559,609136020754362200886062203014),(1560,936845489248256133),(1561,104465886920727),(1563,8080390061297998364806),(1564,927837191354376335),(1565,1139529467276329108),(1566,139105000005852),(1567,139103590645979),(1568,534854176681308411147693768848),(1569,972895729294188692),(1570,117661771554950),(1571,12101532542245754421256),(1572,886458763716739078921877053478),(1573,1950149352387682354),(1574,13135149190774271000644),(1575,74357129233564152391721113),(1576,855784546259615879),(1577,139102986404013),(1578,972877035583185029),(1579,126458804101254),(1580,74357424381469331744276614),(1581,1540282755446136863),(1582,1049447026616762533),(1583,118757524668551),(1585,8412530547011919970436),(1586,1031427681043259561),(1587,549707644132965457223742521478),(1588,1044961022799421613),(1589,227055460081686),(1590,1062977070912282788),(1591,1135006070667681844),(1592,272378244514564324466885181462),(1593,468429893161099300),(1594,10478448742390829416477),(1595,120960709206164),(1596,105015642783903),(1597,139104060350652),(1598,1031424932129906845),(1599,1031423832416821381),(1600,186923352809557),(1601,12953567281),(1602,1540278906014588953),(1604,3088695),(1605,9224480049372071608498),(1606,990910679573217413),(1607,3394583752916427022358),(1608,887312492832915590),(1609,66498779337639292866560134),(1610,66498779337642041645703302),(1611,14899970129),(1612,22817710147),(1614,187470759501874),(1615,1044941228167471268),(1616,67),(1619,169337474687026),(1620,11364333897564526387250),(1621,139101174407337),(1622,13208364209916567371863),(1623,14899970193),(1625,1031427680908943508),(1626,14765719633),(1627,8191327260058758406294),(1628,10921224649951651635208),(1629,8117436686676624883860),(1630,8523368657784919343254),(1631,1878070870179274802),(1632,1139540462862344349),(1633,9076798003793396162710),(1634,206716307021865),(1635,1139548159443738781),(1636,4464580488032411901977),(1637,22885113957),(1638,66527232172100),(1639,7932955736241568268438),(1641,122060287893649),(1642,2924853),(1643,9076770979996205965462),(1644,11437260579116945760281),(1645,972894631594926228),(1646,1914087020935282696),(1647,12953452607),(1648,1878068121399910453),(1649,11437553313092724842521),(1650,972894631259308180),(1651,9076798002144061571207),(1652,232751467765222564116929134614),(1653,74357461301979076927676551),(1654,9076770979996205637767),(1655,14765719757),(1656,9335165015764084760708),(1657,139104127328388),(1658,1261025489527685137),(1659,8560081976655523029127),(1660,1387177408264028189),(1661,1130525566757953671),(1662,1108001519562055830),(1663,1139529467276443844),(1664,1040432131183288470),(1665,959366238378950809),(1666,1108010315185176726),(1667,13208364209916567396439),(1670,981901280825409620),(1671,1261055728110739464),(1672,1031427681311695017),(1673,139102986346669),(1674,1540282755445891091),(1675,1040435979809603750),(1676,71939646596776409890603142),(1677,756674014751826021),(1679,887308094182588581),(1680,584377824689863841435209760933),(1682,6247244621162532862840330309115910),(1683,1040457421293019305),(1684,981897982155882520),(1686,1860038328989442073),(1687,999917878961578119),(1689,1261024940040331286),(1690,999917328065290393),(1692,3468379733113528819743),(1693,18858582120),(1694,544992731664162838),(1695,3800484194429417340950),(1696,1031423832416788613),(1698,6973648475517619568776),(1699,74356907868128918665355417),(1700,954862087519248519),(1701,13134550210374361849892),(1702,13909313428480787251208),(1703,1031430430090764457),(1705,824258248953766021),(1706,1261023840260202504),(1707,207260089524232),(1708,869295345141883030),(1709,13135149190774271000612),(1710,66527433556053),(1711,116010624778388),(1712,4464580470438883541014),(1713,4990047236500344315675665480597638),(1714,139102985756733),(1715,1130524467044843668),(1716,20737392725),(1717,972870438513442949),(1719,188023401275414),(1722,972895729159970963),(1723,1139529467410686085),(1724,544992735825420310),(1725,117108257226888),(1726,68916889244808478203216004),(1727,6494042136800291520647),(1728,14899847325),(1729,8117540287059636330629),(1730,126041880375620437686001705),(1731,1540281106178498585),(1732,169328817692725),(1734,1022438075987951764),(1735,10330568530181138620424),(1736,8560113505701406646407),(1737,1540282755445940231),(1738,1071983720276615337),(1740,262460819745340580137078677510),(1741,468430992874053668),(1742,423386197419884569),(1743,262470492037476332790507159556),(1745,113945317250806005604073494),(1746,1387164214124494889),(1747,1044931881915957381),(1748,139104060407987),(1749,120960709165209),(1751,968389931113570457),(1752,67103352950438941372235908),(1753,188025011888207),(1754,423386198090965017),(1755,864795044384989340),(1756,1387144422915194909),(1757,2150158272886700103058918511525892),(1758,8117526774614708363397),(1759,1022421581635739802),(1760,11437373172956055117849),(1761,1540300897387798553),(1762,855784545655709849),(1763,9335079442971306139816),(1764,36573843430014714292641833),(1765,2150190453584401461496005454520324),(1766,135802303979684),(1767,117661570228361),(1768,89464348029142593159110664),(1769,9076870068535266394247),(1770,118757524660360),(1771,10920940892388331913241),(1772,9076766458802244731033),(1773,563016480854810653),(1775,11437445230550093045801),(1776,10330316306611169271816),(1777,153941761531912),(1778,38085258972469627871150124),(1779,238045945315336),(1780,89464348038150891925479432),(1781,85770027671580),(1782,6004321182859828938078344638955526),(1783,227056064061462),(1785,67103500420730666440957977),(1786,8523395679932774604953),(1787,11363649245956354228265),(1788,126457663250575),(1794,9335052418076281905304),(1795,92367366332456),(1796,103375702624076647056482326),(1797,1135012667737448512),(1801,207264854818903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2697951,get4 s2697951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2697951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a3bfc21f1a2d 0x32ac41747858d36 0x19e465588ca907b 0x20f405982550f0a) (w 0x1e4241ec2550f0a 0xc9c09c88878266 0x1d9435e8217076a 0xb3405548a39202)) (q (w 0xed419380cb01ee 0x2b2a463c6bd042e 0x3340d7490f843a 0x31e448787910196) (w 0xbd45188b6703ce 0x246c1c188c69237 0x215c05988b71146 0x12f441e881b11c2))) (q (q (w 0x5c2a6854304aa 0x153c5ee48c78f0a 0x214c059889d0a9f 0x231c44f88171166) (w 0x1e1400b854d04aa 0xddc57089a48167 0x1e440658236918f 0x246e17a8b670d16)) (q (w 0xb3419380ab110d 0x243c48d86bd042e 0x2ab428a8d1318f2 0xd2408e48879146) (w 0xc9c3c88217019a 0x79c63c8237121e 0x228c17a8a3116ce 0x1af463c89ce9237)))) (q (q (q (w 0x3ec48d89fb8702 0x27fc55a4887910e 0x319455a491b916e 0x2b8602b82469597) (w 0x6d410b82cd0292 0x2b2c53c86bd0616 0x1ddc36a89851236 0x215c08384dd0efa)) (q (w 0x22dc3c288e1110e 0x95441e881b02ce 0x41c4b2483d8166 0x20dc0e0854f10a6) (w 0x22cc503887d0ff2 0x205c0b3889d0f0a 0x954059883d113e 0x32ac5b18ad48167))) (q (q (w 0x9543c2883d89ae 0x1c40938156910f 0x7b417c87909237 0x162a4b2c315061e) (w 0x127c56b86390be2 0xe4e1c986ad0ede 0x3ec46c82011615 0x7b40ab887b048e)) (q (w 0x211a356c2cd00ee 0x1dbc1c987530a2a 0x2ad402b824303a6 0x55c46b8a1f0622) (w 0x1e4409085bb05f2 0x1af434982cd0d5a 0x246c45188b712ca 0x5c2a688570a86))))) (q (q (q (q (w 0x287a356c78511c2 0x472108c3e50422 0x17c443d86890cde 0x235c683858b11b2) (w 0x211e0e981e703de 0xbdc37a8c231afd 0x864423830d0c9e 0x1da43b787a515ae)) (q (w 0x1c43478211098a 0x1ab406b80e70f22 0x954443878511c2 0x79210cc0170166) (w 0xb561e683d305aa 0xdac356c98f0d5d 0x221e16a884786f6 0x86444f885318de))) (q (q (w 0x86612a80170a9a 0x24aa2e0c3ad0b81 0x74c0f789350eea 0x1e4a451c24710f6) (w 0x2c5449580770b76 0xab45a588a300e2 0x263c33c83d10d5e 0xddc1b98367155e)) (q (w 0x2cc10c87851322 0x25ec62d48a384aa 0x287c48d88b710ae 0x246e65989650eca) (w 0x10242b985f11579 0x15c12188d90c62 0xc9c0ab8761056a 0x85c18887cb11ae)))) (q (q (q (w 0x1f2e17a8d5313fe 0x1454205855314e9 0x74c1218393039e 0x16ec17c88d70622) (w 0x15c03b80710f22 0x3ec08c815710ae 0x308c3e588b71af2 0x246c1b786bd0422)) (q (w 0x864451878511c2 0x301a1c9c2550166 0x1af41278c230c4a 0x88443d85d90b6e) (w 0x25f4201840911b2 0x1e4447080710422 0xe4c06b80e70f0a 0x86405982551146))) (q (q (w 0x91c332824e8167 0x25bc2ed86308423 0xad408c8b151152 0xf4c1e8889d0d72) (w 0x221c17087eb10a6 0x2cc44f869b1166 0x2ce00b82550432 0x2c62109c29d0425)) (q (w 0xfb46dd42198cb6 0xe4e35e876484ab 0x273a205cc791b89 0xaa41234665876a) (w 0x261405c47cb8d7a 0x114465f40b98fa2 0x5c34f80b29147 0x21a43f588568167)))))) (q (q (q (q (q (w 0x259615f892a9237 0x25ee46c854f1269 0x37143278a1d0ccd 0x25ec10f8d01168a) (w 0x4a434d869f164a 0x2af625e8bba94eb 0x22da565c6230b6d 0x1b644bd4b4b910e)) (q (w 0x15aa5aac4030812 0x1f9408e4b7b8946 0x1a7c00b47e598f2 0x352463c8c66980f) (w 0x12bc218805702ae 0x2eb42b5849f0946 0x2d544b28129164a 0x349c4bd4c118252))) (q (q (w 0x2d3a61ac4030812 0x472630ca1f0a9e 0x8046e283b3175a 0x1e943478a750b5a) (w 0x4a45928c110e9e 0x301c6308c350a86 0xfac3c2878302fa 0xf9405982ff097a)) (q (w 0x15242a2845b0a2a 0x29d647783d7002e 0x15343c28c071235 0x25ea53aca75002e) (w 0x102c13482010b5a 0x1e940948bad18f2 0x31845aa84c30ed2 0x1e141f2869f0d1e)))) (q (q (q (w 0x5c4778a750252 0x25ee34f891a8b5b 0x5c2a685ad0f0a 0x29d617082968b5b) (w 0x1e14465869f1695 0x5c2a685ad10aa 0x16b447a8d5c8b5b 0x16b62a184d7097a)) (q (w 0x221459283af0429 0x226460388830252 0x16b406d88510f0a 0x5c00185430a9a) (w 0x236443e893481b7 0x21322d6c21f108a 0x301e3848b4b9366 0x8dc32d887f1439))) (q (q (w 0x1a7c33388d91542 0x16b41938c07143b 0x26ac28045ad8d3e 0x24d2280c69f143a) (w 0x5428087090db2 0x147c28c875d0d56 0x102448d81110b5a 0x328428a8b55080a)) (q (w 0xfc07d84030d3e 0x211443e88d88a03 0x2d5215fc2bf1a4e 0x10dc064897b0252) (w 0xfac2048487057e 0x326201869f07ae 0x32215fc7eb1695 0x13743be8777130a))))) (q (q (q (q (w 0x17e406340c98a02 0x2ad4063cc3d0bb6 0xe2a21bc69f0cce 0xb845d683d10752) (w 0x2f7415f817d16c2 0xf941f5843712ca 0x136c3bb89850d3e 0x2cc17f80170192)) (q (w 0x23bc28a878501b6 0xafe59788688193 0x301a21bc505086d 0x2092243cd7901f6) (w 0x136a280c82f018e 0x1f3c6bc895104b2 0x121c28c85010cbe 0x14541f683eb086e))) (q (q (w 0x32400b845b07ca 0x326477878501b6 0xf9428a80c7145d 0x1e1406488cb11de) (w 0x36e36c88d88193 0x78a064c0c91ab9 0x1fac44c425984e6 0x220c34f869b110a)) (q (w 0x32600b80030192 0xfac12a86b31145 0x115c21e443787da 0x95405c84290d66) (w 0xf545ac87d70eaa 0x117c2a48545062e 0x5c349831d09b2 0x197c3ec872b05d2)))) (q (q (q (w 0x12fa05cc0b30192 0x1a4c22f80b904aa 0xf545ac85450a92 0x1cac3e88985062e) (w 0x324059865f0fb2 0x84c34c40b9802e 0x1eac1e74213940a 0x102421b84c488af)) (q (w 0xf545ac82e91b66 0x5c3e88985062e 0x197c3e7895109b6 0x2cc05c8d790226) (w 0x32ac49e40178192 0x224c34f869b11b6 0x5c4568003002e 0x17b2001c0171282))) (q (q (w 0x1f3a059cbdd166a 0x2e6174865f0bca 0x24f2064c421002d 0x1db2210c69b0fd6) (w 0x10de54b852106c2 0x32446d84211281 0x5c00180b9118a 0x4e409988fc8007)) (q (w 0x35bc4bf8b2a802f 0x32655d85b88173 0xbd452487330d89 0x79c6a28dcc8843) (w 0x121e18587ca88b7 0x147c1f880810db9 0x1c09680f68103 0x1af41c445018196))))))) (q (q (q (q (q (q (w 0x373c1274389861e 0x16b60f58a4e8a0b 0x1796090812711f9 0x20022f6c6190b69) (w 0x360425186dd8a52 0x13123b6c56d0ad2 0x12ac400478591e2 0x29544ae47cb894a)) (q (w 0x15646004845898a 0x1af44dd48a38cda 0x15642a9809f1002 0x1e665784af00f2) (w 0x2eea456c5591001 0x25141c189e11146 0xfc61f887829147 0x24cc3ba85ef0171))) (q (q (w 0x18da05cc2cd10f6 0x24cc30c8ac7188a 0xc440e982430eea 0x1c447e82f901ae) (w 0xdbc16680b900ee 0x2dea2f7c4d70d7a 0x17fc40087758ab2 0x17bc345868d0cda)) (q (w 0x119c2b548f19a26 0xc2c6bf88fc88cf 0x246e0ab80d701ce 0x73a4b2c173186d) (w 0x259418888010486 0x1c447e82f901ae 0x1af4166891b00ee 0x17fc400491b928a)))) (q (q (q (w 0x246c345868d0cda 0xc3248dc9450eea 0x16dc2f782f7047e 0x185c4f28ac70c6e) (w 0x35bc20189330bb2 0x28ac3b4895109be 0x149c29b88010946 0x1e448d423f91e2)) (q (w 0x186c31a4079928a 0x1af434282cd1237 0x39c05388fc92cb 0x2594564897b81ae) (w 0x14dc40085590946 0x25140c280790a4e 0x212c0e18a5e830b 0x14ec451497f905a))) (q (q (w 0x287602388fc9147 0x1b4c59aca0d1c11 0x2d563928729130a 0x2d662fc85db0b29) (w 0x4725b0c6050239 0x11ac1ff4c01949e 0x34445798c00980f 0x93412882a70d7a)) (q (w 0x304609087b09803 0x1e4a61ac0710f29 0x165261bc07700e2 0x271c5644c459606) (w 0x2b266158588938f 0x932600c1ef1801 0x1c9418e4c2b8402 0x319e6f3877c98c3))))) (q (q (q (q (w 0x2c0a643c1c31089 0xbe2cb8595005e 0x2c0e32286490622 0x83e208820f0ef5) (w 0xc5417b81e70239 0xa0c1e94411861e 0x1c0ff4c9b8d5e 0x30ae0e98c2a9947)) (q (w 0x329641b837d113d 0x53a658c1711001 0x7c41ff4bf197e2 0x334634e88de997f) (w 0x148442589470166 0x1ea43f68a909a13 0x183c26d8779141a 0x2ac2207c40f0a92))) (q (q (w 0x17bc088811704aa 0x30f42f889290ae6 0x219c35f868b0d0e 0x251c20780791a26) (w 0x207c28c87611266 0x25141d28d531096 0x45e00185151a12 0xc2f7c69d128d)) (q (w 0x1de433c88de8ef3 0xfac56447a98006 0xc4449481d30ae6 0x1302548c2f513fe) (w 0x31942a6892907d6 0x116c205848710ce 0x26ac10e8071065a 0x102454880d711fa)))) (q (q (q (w 0x207c3b0893305ea 0x25144a380031aa6 0x232441681170f52 0xe4a08bcca10006) (w 0x207c47e89cf01ae 0x26ac3d489451aa6 0x23244168117071a 0x17bc46f41178006)) (q (w 0x3ec02280b88727 0x19bc35f8929023a 0x28444f089d511fa 0x1b3222dcd13142a) (w 0x52449984879bde 0x91c12480570bb2 0x15c432d85ec9357 0x366c4e482431266))) (q (q (w 0x7bc49483eb0172 0x308c10b89ab03a6 0x2e6001836f0d7a 0x1a2c07b80cb0d7d) (w 0x26ae17a876516ce 0x3ec08389fb10cd 0x26ac00180b91423 0x344c22d884b0386)) (q (w 0xc4a28147097a 0x301443e89aa8173 0x2e446f445b86ee 0x25140a384bd08b6) (w 0x15cc6ad40b98006 0x1dbc499868915ae 0x32c26187610d7e 0x24a40e981e701ee)))))) (q (q (q (q (q (w 0x31943b28a3116ce 0x259207bc2f5097a 0x200407b845b8946 0x145429d85270a6e) (w 0x23243d489450172 0x2e608b81470006 0x28ac49485db176d 0x46426e8777130a)) (q (w 0x2d8c4a388670a9a 0x2ccc42585211322 0xc05c877911be 0x23c428a823e81ef) (w 0x219c2a68b12822f 0x14544e24117822e 0x4644338079030a 0x25141f5811701f6))) (q (q (w 0x1c41f141858006 0x176c6008b5900ee 0x251a11fc1ef0b76 0x251411f8929030a) (w 0x122c40041858006 0xe0c297853b137a 0xc1f58c871096 0x192c29b8c3c8b77)) (q (w 0x30245ac802507fe 0x24a40f785db1802 0x61441684ff0b76 0xc4a284d7097a) (w 0x61465588de830b 0xc05c80f7128a 0x3de29c86dc8173 0xba0c2c2cd0c6d)))) (q (q (q (w 0x16122ddccb315e6 0xc458467b8cf6 0x1a421840b98172 0x47451a85ec8dbb) (w 0x363a3bcc64b0cde 0x14dc1ed47a980ae 0x18140f2487d8a4e 0x23f2478c689079a)) (q (w 0xb5c17e8d911b4e 0x87c094840b1a02 0x124c61185048817 0x340436c82fb12b6) (w 0x16c0a64505843e 0x49c56f495b8216 0x26ae2a4825492cb 0x254436989d11c11))) (q (q (w 0x25344e2c7170e3e 0x49c6084a15821a 0x49c09087949523 0x87c59589328243) (w 0x2f5c18441278402 0x2aee55d83de9593 0x2b7e09981390f25 0x175c18f8c2b1325)) (q (w 0xba44948b55138a 0x15fe2bf84c4938b 0xc589c69d1289 0x2cae00188df128e) (w 0x2002599c40919b9 0x15ac0b88b638946 0x20020c8cd810322 0x122c2a98bb78952))))) (q (q (q (q (w 0xcc25ebc56f0ad2 0x176c2ef4c01876a 0x1aec183857d1252 0xba43b987690f8a) (w 0xa2c54b8521086e 0x1abc64d884b1192 0xf4c1a58a75071e 0x1b64499438f85c2)) (q (w 0x177e26d84030812 0x1da4556895101f6 0x26cc4258a970a42 0x18dc2518dce8db3) (w 0x24cc2ec887b158e 0x1fb419186990b46 0x1ddc506872b0eb2 0x97c15a84dd0efa))) (q (q (w 0x23241dc82e90232 0xe3c433854d0db2 0xc26b89470cc6 0xf441c683d30676) (w 0xc4a280b905c2 0x3dc67743239656 0x1db42a985591002 0x14840da8a5e871f)) (q (w 0x1b665aa8dc08b47 0x7fa3acc2b5069d 0x1cd46e0476d9b4e 0x43450a8b550696) (w 0x2cae20589328e6b 0x78a602c01b0989 0x78e181830506aa 0x36e426283f10985)))) (q (q (q (w 0x137a1aac9b9130a 0x36e426284c30526 0x1ca44dc8985141a 0xa4e174831d0e4a) (w 0x24ca1f8c8bb09b9 0x137c6b784031a4e 0x304665881ae9813 0x102c615caab10cd)) (q (w 0x25446b789330bb2 0x102e1f584c50ed2 0x321e4e4863f060d 0x102e001840b1059) (w 0x15141ca835518c1 0x20021aac2e90a92 0x251a630c5270a6e 0x2e420588c906aa))) (q (q (w 0xc47d83230cea 0x237c4438c2a86ab 0x8dc19d86888817 0x93416b8c230c56) (w 0xd5c64381d3048e 0x15c2b5853b1096 0x10a42178327093e 0x1aec3d28753024e)) (q (w 0x13143b987690ede 0x136407d854307d6 0x10a2093c0030816 0x212c29d856b093e) (w 0x23b43b783570ea6 0xba41f5824d898a 0xd5426c81271192 0xc19180b90816)))))))) (q (q (q (q (q (q (q (w 0xba445041278a86 0x18ae20d85bc86ab 0x177a450c1271629 0xfac262876912a2) (w 0x2c5600180fb0bbf 0xe44558863b0425 0x1a3438586f10be2 0x1cac3f486a90d62)) (q (w 0x77c0f0834b069a 0x270c47687730ed2 0xfac1ca82e9098a 0x23b2109c8fb0a76) (w 0x84c425835707d6 0x2324174811b0226 0x2e41188947162a 0x228400181270646))) (q (q (w 0x84e300811c824f 0x1c2443381191191 0x3ec09388df110e 0x49e00183231142) (w 0x251c2a283950525 0xd3628a80c68527 0x1314261839187ca 0x3024378c777130a)) (q (w 0x24a400188c90006 0xa4c1918003024e 0xc8c47d86750172 0x12a45fc42938006) (w 0x15ac384c775187a 0x6c2450c0031252 0x27943178c790936 0x270e2ed85f90946)))) (q (q (q (w 0x149c29b8b159002 0x251c2a688671142 0x232400185431252 0x130a450c0fb0006) (w 0x78c38f89d1069a 0xf941f686b10dda 0xba408d8113049a 0x150c14984d91142)) (q (w 0x24a447d80b90462 0x78e0018323024e 0x93661e864b16b1 0x1312149c3e5018d) (w 0x1ddc4c28aad0722 0x7ac11b434d89ba 0xe462fc8687049a 0x185c4a8894b1265))) (q (q (w 0x128c261862f0ed2 0x145429385371002 0xc2ed85f90722 0xc464834d01f6) (w 0xfc41ca8946869b 0x19bc611439185d2 0x17e43848c3d0c72 0x35a46dc46ed8bb6)) (q (w 0x1c2628a853b1096 0xe4408c88670dda 0x2e40f1834d05d2 0xc19181271252) (w 0x24a414984c483c7 0x13743bb8985024e 0x219c5f488c90232 0x78c20588df110e))))) (q (q (q (q (w 0x2ab2093c0030646 0x232408c81270a2a 0x102c443886717d2 0xc19181e311be) (w 0xeac6118ba6824f 0x308c24641e386e2 0x176c2fc81e30ffe 0xa4e27f838e83c7)) (q (w 0x251c1a6c54d1b69 0xb041e2437190ce 0xa6c6c483370e1a 0x1b3c36989b90e82) (w 0x24c214dc1c306ae 0xa6c0a5815100be 0xd5c040843d0e1e 0x17e2a285490386))) (q (q (w 0x28436f8c750359 0x130c40080fb0ee6 0x1454293853712fe 0x150c02f880b1776) (w 0x51c47d84d7097a 0x17e42581c306ae 0x200425484ff0add 0x2065dd87750aa6)) (q (w 0x156425184ff0ad9 0x20429385371002 0x51c19184d7097a 0xc1b881270006) (w 0x17b408e4081824e 0xcc432982fb0537 0x2a0a160c65b18f2 0x31c33684a30952)))) (q (q (q (w 0xcde61e824d11a2 0x135c25e85431c09 0x1aec4a64391828e 0xfc41de877d091b) (w 0x4341748d9d09ba 0x36e438c895c877b 0xef2386c2e90386 0xe46386884b0722)) (q (w 0x20446f8be90645 0x135c55e43bd8006 0x288a386c543028e 0x253416f870f871a) (w 0x1cac35d880b1b82 0x130c42587730382 0x1c3428a853b14be 0x9cc12e470d821a))) (q (q (w 0xa640c1833304bb 0x1aec18f894d1326 0x2ab41f8877d0e56 0x4343868d9d09ba) (w 0x19d41de88c905d2 0x237c05c81270646 0x682093c0030102 0x1454397416982d2)) (q (w 0x6860f283cc8307 0x136a139c1d912b1 0x254c4a887a50396 0xf3415482808397) (w 0xfac4e0432387a6 0x7940d743bd83b6 0x25661f589c69143 0x94c1e68a9903c9)))))) (q (q (q (q (q (w 0x288e065832c938f 0xef61de863f1391 0x1372541c10d0db1 0x1be42284abd98ce) (w 0x76c1f583bc88a3 0x1be66338d6e877b 0x2eee2a4854504a9 0x2fe6083854d1579)) (q (w 0x2ff212ac3d704a9 0x41c2a68c09836a 0x15341d083f09857 0x2146615885087e3) (w 0x1f22633c7c10fbd 0x2af23e4c3091aca 0xfac5584c7580da 0x264c2c084c49563))) (q (q (w 0x1df43bb86bb130a 0x3212643c10d09ba 0x532658c14d084a 0xddc68f4cb38e32) (w 0x33762c9859506f6 0x26fa1f8c11907e1 0xc468f83ff06f6 0x17e42ea85930b2a)) (q (w 0x8a447e4d098aee 0x34463f588c89a17 0x15ec36483bd1161 0x34760018127112e) (w 0xfc2691c2ff1a11 0x12f46914d2b85d2 0x348e00181271252 0x14542a681191559)))) (q (q (q (w 0x684464828110ce 0xf3454c8a090552 0x348c458837704a6 0xc4998d1d128e) (w 0x174468489289413 0x312c3be4a99912e 0xd2c35c84dd193e 0xb8443383d30232)) (q (w 0xba454c88870816 0xbfc2df87eb1192 0x102e4998a09097a 0x7dc54cc9bf07fd) (w 0x17e42ca85931897 0x16fc2e889290aee 0x347465588969a3b 0x102c4588377097a))) (q (q (w 0x1ae2205ca091266 0x346c4964d1d8c32 0x22a42e788809a37 0x164c1bb8c4a9153) (w 0x15dc2fc8d090b2a 0x312e2df8891111e 0x17e40f88a990b25 0x241454cc57716b2)) (q (w 0x26446254d238b7e 0x12f42e985cd1a63 0x209467b841a9a6f 0x18c456385f90912) (w 0xb8435c86190c6e 0x135c1b5837b146a 0x18c415a83d09a87 0x248c17086b90bf2))))) (q (q (q (q (w 0x17346258d371a86 0x28242df84bd0ba6 0x350c54c440b8816 0x174c2e68893124a) (w 0x24e449780030b7e 0x219a205c4bd0816 0xde42fa88c91a56 0x23242a68d389127)) (q (w 0xe340f285c110ce 0x224e4498946925f 0xfac4fc85150f5d 0x1ebe2e582310af6) (w 0x28263ff87ab04a5 0x24a23d7c7af1252 0x225c05c85c3047e 0x102c44988b10f5e))) (q (q (w 0x2a7205cc82d1272 0x1ae44588947125e 0x2e605c837b06ee 0x102c05c85c70005) (w 0x219c0338bf88173 0x232436583af1016 0x102e1e6838d1506 0x321c55e80571389)) (q (w 0x24e4093810d0e1a 0x224e5f488c88f5f 0x219a47ac54311e9 0x102c458492f875e) (w 0x1984345440b8172 0x21d428a87770b42 0x4341748aad09ba 0x2e449c81271126)))) (q (q (q (w 0x219c2a788c88b43 0x2e42d0854d0e1a 0x30ac42388668b43 0x251c1be884b0172) (w 0x1c360f284568cc3 0x2532423c04500f5 0xc2212cc99304b2 0x17441de48758e32)) (q (w 0x1aec1488c66877b 0x102c3be834b0d72 0xe3c425810b09b6 0x342449984090df2) (w 0x23ec1de89290462 0x1b45fc88671272 0x135c25e84ff1162 0x4045dd80b9028e))) (q (q (w 0x1be42e58a4d0216 0x12f468489330812 0x1b411888fb1272 0x22c405c83bd1252) (w 0x1be62ac8cb68817 0x19842d087af1265 0x102c44b88930172 0x10944be440b9162)) (q (w 0x4340018abd084e 0x109434986d8884b 0x34743184425821a 0xb84330ca990b43) (w 0x19d45ad88ab12de 0x17e433046d98b7e 0x2fa417088c11186 0xc2df84bd0cc3))))))) (q (q (q (q (q (q (w 0x17342e98c4b0b8e 0x1b6421284bd0006 0x174c2e685c71896 0x2e425e840b0006) (w 0x10961f587848817 0x2d8a3c2c10d18e9 0x21b42b4856d0a4e 0x12f427f87850a86)) (q (w 0x102c1bb814709ae 0x1ffc3d547858172 0x7d42e083cb0f5f 0x23243648bc906ee) (w 0xf2e20582310f0a 0x102a2ddc1ef0b75 0xf2e1e588971956 0x174c1bb84bd1a61))) (q (q (w 0x102c1e580030b9a 0x24da205c9470797 0x174c62585c71a46 0xf2c20580030b9a) (w 0x28543304785897a 0x2e436c87850696 0x173462585c70b7e 0x12f420580030ba6)) (q (w 0xddc2dd892c8173 0x17342df8c4b0172 0xf2c20580030ba6 0x185c5cb40b9897a) (w 0x26fc57386310cda 0x9c42c9828304fa 0x23642fc85770b2a 0x8c42e785c911ae)))) (q (q (q (w 0x149c4c443cb8b7e 0x11ac51488d08817 0x164c0f883ff08c6 0x17e4330c57716b2) (w 0x17342e388d711b2 0xc1e588850b7e 0x1b6605c84bd11be 0x2e446f85cd0005)) (q (w 0x15dc2e388d88f0b 0x174c44281ef0b2a 0x16fc3c288d70bf2 0x1b6405c88df0006) (w 0x192c2d682368173 0x1b6630c811c846f 0x2e723c2c6171739 0xac43e948938bfe))) (q (q (w 0x1f4e08e8c790662 0x13b2468c61b0c5d 0x291a4b7c2ed05d6 0x25f624f85f10806) (w 0x19bc4c4cbeb0239 0x42c4d549c58c96 0xc6618c84df09b6 0x24cc3ef86111959)) (q (w 0xf942df85d50cd6 0xc240e985990b2a 0x1aec3d287530f82 0x130c3b987690ede) (w 0x251c31f884b06ae 0x192c28a87090a76 0x23ec49c8ae7132e 0xef449485f90172))))) (q (q (q (q (w 0x32042a487828cd7 0x25444e884db0986 0xf9c39787170e3e 0x1f7a3c1c67507ca) (w 0x1dcc02e86bb163a 0x2e43c184c5149a 0x16fc2ea89330812 0xa444a3864b04e2)) (q (w 0x14ec1c283ab187a 0x17e447d893902fa 0x19ac1a583bd1252 0x31b202ec8b1112e) (w 0x102427642718baa 0x1e9413889330b96 0x1da40e981d503b2 0x18fc17682eb0eb6))) (q (q (w 0x145438486830986 0x17e405c88fb1272 0x13b633583bd1252 0x16ac52680650415) (w 0x1e9c31f82ed05d6 0x16fc5b888ed0812 0x9c42ca83e51266 0xe1c1358283169a)) (q (w 0x13b461e864b0cde 0x2e447d89390776 0xd2c1de89290bf2 0x225c02e88b10cd6) (w 0x13b63378b6080bb 0x19ae301853f0d0d 0xeac34584ed0d19 0x1a0e19d838689db)))) (q (q (q (w 0x293a3adc2251801 0x36e213ac60504ea 0x34b4366478385d2 0x13b629d84ec9357) (w 0x12ea3adc65b0eb5 0x282c1a480d30a1e 0xadc31540d385f6 0x2e3a25dc0a9014a)) (q (w 0xbd447c450f8056 0x23e627c8a808c57 0x35da523c2f51a81 0x4a45484a4f89ee) (w 0x2a0e32d8bea9503 0x3052548c5c91bd1 0x155c6fa4a998cb2 0x29e00680a6953b))) (q (q (w 0x12ea107c11b041d 0x83462444bb855e 0x14162ec8504957b 0x341a4bdc44912f5) (w 0x13ec54e4b1d8b86 0x29e22480a6953b 0x343a224c0e312f5 0x1dac553497b80da)) (q (w 0x272410188648ed7 0x18ec33489f11056 0x8d44f8463b8c7a 0x1164558858b0c7e) (w 0x10a403286b3087a 0x1cac2e883eb149a 0x1dbc56b87530ee6 0x8243b54235954e)))))) (q (q (q (q (q (w 0x1a34337821288b3 0xeae1d582138d16 0x1a2c4de866d0735 0x71c03481508ed7) (w 0x272628a84c290cb 0x2936321864f0661 0xb02456c5531159 0xb740e18bfd01f6)) (q (w 0x202c425805f095e 0x1b5410f88650526 0x2a9c2e187731266 0x2042df84d7097a) (w 0x251c49c882d0172 0x200407d89c280bf 0x149c29b897f115a 0x24a414983370a2a))) (q (q (w 0xeec26b84bd00be 0x17e05c805d1162 0xdc2149c3910171 0xa4c46480b900be) (w 0x2caa02fc8b1105a 0x2c52149c5bf0b86 0x30f42938537115a 0x4a41498929046e)) (q (w 0x17404085bf00be 0x65211bc9390172 0x32bc0b880e1012e 0x22b440086010322) (w 0xd544de868d01f6 0xd5c39587751096 0x2a9c47687730696 0x2e4384805f07d6)))) (q (q (q (w 0x22c411b88c905d2 0x1bb4494405f928e 0x2324174870900be 0x2e402e88b1046e) (w 0x38607d8c6a80bf 0x64655385df0ed2 0x251c2a6805d1192 0x29ea11bc05f10ce)) (q (w 0x365469385050926 0x24cc378894a8527 0x23242a684d70526 0x34ac11b892900ba) (w 0x22c402f8867128e 0x31e4069811c80bb 0x1d6c51386bd138a 0x17e17a85770cb6))) (q (q (w 0x228a069c9330baa 0x70c433884b0cea 0x5a11bc82d037a 0x27ec10b82cd1b4e) (w 0x2f4c44b42c18d7a 0x5c1608b6685bb 0x24cc2a6876110ce 0x2042df85c30322)) (q (w 0xbd44a380b91272 0x8dc16e419180ba 0x35c6854337905a 0x1af4362832d16ce) (w 0x3ec49982190cb6 0x86617a84dd1296 0x25644fc844918c1 0x219c0948b250d7a))))) (q (q (q (q (w 0xcdc10c85430a9a 0x25440c888970ba2 0x2a9c3b987690daa 0xeec25e84d70af6) (w 0x23244a3805d0172 0x252c07d80d28323 0x34e25e84d709ba 0x172c52e8319085d)) (q (w 0x17a10cc06d0812 0x9c40fb85d5002e 0x34c2a282191266 0x1b4443389510ea6) (w 0x225c19b834d0d9a 0x23ec49c84bd09ae 0x23244a3805d0172 0x20b40c889290bf2))) (q (q (w 0x93422d8c6080bf 0x1afa069c1ef18ca 0xbd4573830d03ea 0x18d434a8b268433) (w 0x20042cc84a30c36 0x30f429b852707fe 0xe0458c86bf0c8a 0x207c10c86bd06de)) (q (w 0x17e4069805f148e 0x17425e81911252 0x2c343f2405f9192 0x8dc6ce40d398f2) (w 0x20b402e84bd09ae 0x21120c8c05f0172 0x254c4a88b7d0632 0x8dc2a2895d0d9a)))) (q (q (q (w 0x12f426b882d0322 0xe5402e88fb1272 0x6464a380b900be 0x26fc31786190d79) (w 0x164c0fb83ff0952 0x17e42ea857704e2 0x1dcc5d987688433 0x12bc580880a846f)) (q (w 0x11244004319893e 0x114c1898527115a 0xa442fb86bd0502 0x1aac38386350f6a) (w 0x74c0eb85f10d62 0xbbc2c48ab11056 0x24e433a82e70c7e 0x174418c8ad711f6))) (q (q (w 0xfac553876f0ea6 0x162c23085f68503 0x1940ee801d0bd6 0x1744381875f0d52) (w 0xa74140831a803b 0x1014306861310ce 0x137426d86990232 0x18ec3f4819100ba)) (q (w 0x743dd89390ba2 0x117c3b4895115ba 0x17c4a383950e56 0x2a9c3b9876f15ae) (w 0x19d447d80b907d6 0x149c5ff8280803b 0x13642b5831d0a6e 0x15242a28867046a))))))))) (q (q (q (q (q (q (q (q (w 0x24cc00e85430a9a 0x64402e88fb1272 0xe543b9872b08be 0x254456e89470172) (w 0x174418c805f0ed2 0xfac553876f0ea6 0x104200ec05f08b2 0x116c30b8449030a)) (q (w 0x149c45688010946 0x24cc43380790a6e 0x16fc2e180fb0232 0x7444b8081022e) (w 0x2e449c867507d6 0x64402f894700ba 0x130c28c8254803b 0x1dec11b8113098a))) (q (q (w 0x172c104820f081e 0x225c42589330812 0x24a411f89d50432 0x17449c84bd003a) (w 0x251c05c805f072a 0x70c0a5401d8322 0xe0c5b58bca80bb 0x12942b5405f8a76)) (q (w 0x8242e58b0a80f3 0x44e1ad83c48103 0x14dc63088ad1571 0x61625488ac822f) (w 0x15aa08bc11717ad 0x17fc5144191915a 0x174c2e6888e841f 0x226c2e48936846b)))) (q (q (q (w 0x8fe2e9889a846f 0xffa12ac01d0006 0x194c195428188c6 0x3484138429d8c8a) (w 0x1a7c12a43198aee 0xa12ac01d0172 0x2e434f801d120a 0x12f43304337803a)) (q (w 0x2e41dd80030b7e 0xcdc2fc8255003a 0xd6e09c879486ab 0xc1b8c5c7126d) (w 0x2e434f8355003a 0x2e3408e40b9803a 0x171c49143558d7a 0x4442c43918b9a))) (q (q (w 0x21ec6e78ac6881f 0xf8a224c2650c32 0x116c00780110016 0x149c29b864b15ce) (w 0xcdc0f7824d16b2 0x1a2a05cc2550172 0x1e6c3e4424d8c96 0x361212ac1db1372)) (q (w 0x19b434343379372 0x17e418c899687c7 0x12d44da43198baa 0x14f466040dd81ba) (w 0x116e30c863688b3 0xf3a22fc02d09a9 0x13661be83ab05a2 0x37b22c5c2d9017d))))) (q (q (q (q (w 0x28f405e45df83b2 0x6c20d1c1710346 0x34322f5c5590142 0x166231dc5270a6e) (w 0x7fa330c60307ee 0xa1e1248da7050e 0x358a376c2a90239 0x116a378c21f0cb6)) (q (w 0x116e1d582e3095e 0x26ba0d1c0870345 0x7860f082a107de 0x18da150c4630801) (w 0x373c2db470985ca 0x2dec31686230496 0x106a3afc5d90ad6 0x2b2c5bd875f1946))) (q (q (w 0xf723afc5d90ad6 0xff41fb800f0022 0x441f084d28ec3 0x1dee007800b0e26) (w 0x29022f3c6a90bcd 0x1aa629e866d0966 0x1aba3dac37d0645 0x1eee1bd836b0f56)) (q (w 0x116a3e4c1c719e9 0x1a444d880f0bb2 0xec426c445b80da 0x364c35544d98756) (w 0xe7c1018a048fcb 0x211604e80bc9057 0x33fa43dc4a90735 0x2c00883e107ba)))) (q (q (q (w 0x122c39684a9001e 0x228e27e85330ade 0x1c32134c5c104d1 0x1a2c346866f0c02) (w 0x23b62008cfe8e1b 0x15c11e89f50611 0x1c34433492382b6 0x14ac25984cc92b3)) (q (w 0xe9e1ae83a68a57 0x25fe0a587191299 0xba42e482091ac1 0x26d60838c08935f) (w 0x270e32386550651 0x28d431885f9050d 0x24fc39449f58bb2 0x25aa49fc1191b82))) (q (q (w 0x27ee1d08119144a 0x197a512c7ab07a1 0x79c1864a299b46 0x2976034880a9483) (w 0x29ee12f82610771 0x2ac6300827f0c69 0x2ae608c810d1025 0x3c1f080f509a5)) (q (w 0x180c3b080110016 0x24fe1d0893e9597 0xd5c43ac87502a1 0x14f629e8cc69617) (w 0x1d82525ca4b0861 0x2c3661e80c70cda 0x2c56427878110d5 0x14cc32f82550fa1)))))) (q (q (q (q (q (w 0x226c4968d1b164b 0x251c595c8b5164f 0x2d86451883096b3 0x1eac357886b0f02) (w 0xc641bd836b046e 0x251c427853318f6 0x8de5ac85f908b2 0x95222cc95b0fb9)) (q (w 0x1abc42847dd8a66 0xc8c1bd836b0f56 0x14cc40a87b5106a 0x335418448159146) (w 0x1a1c1f285f10f9a 0x76c299866d0a56 0x1f362e78b248a57 0x217c2a689b51085))) (q (q (w 0x1eac35787cd104a 0xdac1bd837d1146 0xb723e6c5330646 0x1abc3698867036a) (w 0xdac18487ab0e3e 0x212c191834b06f6 0x24a441687b503b6 0x228c29988150f9a)) (q (w 0x25446e188528647 0x228c40b865f0f9e 0x1eee3dd85f48f9b 0xc8c45888a90f9a) (w 0x125c31a4237846e 0x1f362518b7b0647 0x20562cc892709a5 0xdac35c87ab1235)))) (q (q (q (w 0x20543b084a3106b 0xdec325864d0cda 0x17e42998c7b0d0e 0x21dc5024237846e) (w 0x235c1e58b249087 0x2c9c34f83cb910a 0x214611b878b046e 0x22b43548b0b1095)) (q (w 0x363c11e88670786 0x1b3c37e882d00da 0x14cc295825509fa 0x225c1a585d103b6) (w 0x17fc458823711be 0x202c3d480c084ab 0x67c15d82c70136 0xe640de8107078a))) (q (q (w 0x20b40c888670a9a 0x1cec36786e11146 0x225c1a585330fba 0x174425188df1162) (w 0x8dc2ff82551002 0x18642ee4255912e 0x8f415d86350c72 0x12a41e1c89700da)) (q (w 0x14cc343866d1002 0x14ac25183c28a57 0x1a1c33781db023a 0x228c41686fd0a66) (w 0x225c45889290fba 0x212c0e182dc8787 0x228c41683c3070a 0x22c444b87dd0d9e))))) (q (q (q (q (w 0x9542e888df1252 0x214444b8929128e 0xf2c44f4255846e 0x363a1c2cb2b0d3e) (w 0x64443383c380da 0x14cc36788a3105a 0x1f721e5c4a3112e 0x237c40083cb0ba2)) (q (w 0xe1444b88b11252 0x31ec34585ff0cda 0x956299823704aa 0xf94217806d16c1) (w 0x1f5c35d87550e5e 0x24dc204865f0fb2 0xc6444888b51136 0x228c40d43858a66))) (q (q (w 0xf94217806d0797 0x1f5c35d87550e5e 0x2364204865f0fb2 0xe1434f889f110a) (w 0xe1629983191122 0x23241e2898d1bbd 0x202c1948399037e 0xa9c16982a910ce)) (q (w 0x128c31a81910576 0x4743b083f70c36 0x22c444b834b102a 0x1f3440042a991be) (w 0xaa4141827f0cc2 0x19b41c289471266 0x190c325864d0cde 0x30f44cb83191b52)))) (q (q (q (w 0x8dc29982550bf2 0x153408c8d78846f 0xaa63ba881284ab 0x216218cc5331b8d) (w 0x3c00580110e1a 0xc6618c8236870b 0xc645b0869f0795 0x2a42ac81b28797)) (q (w 0x1f6436a8bd28367 0x1b860e1852b8cbe 0x238c44d8d1b109e 0x25ec45b47a9981a) (w 0x173c32f87d90daa 0x1a1a3e6c69f110a 0x16f43258571189a 0x236411286190cb6))) (q (q (w 0xf9439184090806 0x215a3eec53309a6 0x1534201849d0152 0x205626e84df0a86) (w 0x41c42b8c790365 0x128c30d881501f6 0x5ec34385ff172e 0x994299864d0966)) (q (w 0x4e463c8326902b 0x1e043c888570446 0x20543ee80df01e6 0x1e6c4a887550f9a) (w 0x197c3e887cf0fae 0x235c41d85cf06aa 0xf2c3d4869f110a 0x8dc2998d13181a))))))) (q (q (q (q (q (q (w 0x8cc47943cb8632 0x15141e2863f05de 0x34b43a0831d0a92 0x1b34369879b12a6) (w 0x1b40a78a530d9e 0xe5408688fb0ba2 0x225c46489f90696 0x344c1aa82911252)) (q (w 0x212c41681c30a66 0x237c4518947181a 0x41c4b183c28467 0x325c5f843c38a9a) (w 0x252a2a4c06d0ba2 0x25443d28b1d0d1e 0x24cc20487230e9e 0x22b42a480fb0eb6))) (q (q (w 0x237c0e183c310ce 0x225c49483e505ea 0xf0c44b4549905a 0x1d6c2ee87d28b9f) (w 0x190c2e78867002e 0x17fc25483f90d0e 0x303442584d30a92 0x14cc689835504ca)) (q (w 0x237c4518947105a 0xc641e5823305ea 0xf0c4334549846e 0x107a1e1c8df105a) (w 0x6cc24e81390ee2 0xf0c4568c790152 0x228c4a3889709ae 0x5ec18c823305ea)))) (q (q (q (w 0x186c2518265181a 0x193434385ff1002 0xf2c1aa85490966 0x6ce11b85331a26) (w 0x17440ee83ef0b11 0x31e400b83268787 0x107c6158866883f 0x37c07988fd0446)) (q (w 0x20b44a382330366 0xf2c42583551146 0x14cc6898c0d0632 0x317418841b3846e) (w 0x1d84251861b0c5e 0x2cca111c64d09a6 0x2d34368893707ca 0x88c185815104e2))) (q (q (w 0xd540e185d300da 0x2254471889b1062 0x19b42fc8da91a26 0x19344bb899706ee) (w 0x122a119c533187a 0x19845a68b970996 0x1a7c1aa82230616 0x17e46d48d130466)) (q (w 0x265c1bb866d0c96 0x14cc11b81b3187a 0xf942df8b328467 0x2d342ca86d11266) (w 0x88c18582dd04e2 0x20b41aa81c300da 0x8cc44b88df1096 0x1934336837712ee))))) (q (q (q (q (w 0x30f44cb8da90c96 0x14cc68981b30bf2 0x84a0d9c237181a 0x2e9c08e42138d72) (w 0x192c33785ad1846 0x1ae2111c5db0bf2 0x239a119c2e1174e 0x239a11bc68b0696)) (q (w 0x21c44278781074e 0x370411b866d173a 0x14cc32f87d90e56 0x228c41889410776) (w 0x2cc58a423785d2 0xa4411b88cd0a9e 0x228c41885330426 0x31ec3368892846f))) (q (q (w 0x8dc45a8377134a 0x2c7211bc533120a 0x24b449b82dd97ce 0x185431b85bf0bb2) (w 0x8dc23c84a30c36 0x19d435187f10e8a 0x84c14882e10776 0x19b465442378a66)) (q (w 0xdf407a43198a66 0x1dec0058011070a 0x18d21d3c8a30a66 0xc641d385ff0952) (w 0x1884143431985c2 0xa1e299866d0d0e 0xe9c2ff8ca718f5 0x1aec18c82b1050e)))) (q (q (q (w 0x954174865f0fb2 0xc66299821305c2 0x214a1d3c1c119e9 0x25321e5c255110e) (w 0xc641e5441f8696 0x20e4137876a8633 0x77c0f0845884df 0x2154386834b0612)) (q (w 0x1aec3cd826f0f02 0x197c3ec87d10daa 0xeec1ea8819118a 0x14cc10982911146) (w 0x50c423821084df 0x281c2e08217139e 0x116612f82e10a9e 0xc6444e826f1181))) (q (q (w 0x228c299821308b2 0x11241c8426f89ae 0x9bc26b85bf04be 0x6cc11b85330426) (w 0x95443f839084df 0xe6c007838507be 0x19b42ff80df01e6 0x31ec5f788c70c86)) (q (w 0xb841378377134a 0x6cc11b85330426 0x370434984dc84df 0x1f3c086872b12a2) (w 0x95432f82a90fb2 0x18dc2df88a30796 0x84c30d82e10946 0x1dd442a42a98a66)))))) (q (q (q (q (q (w 0x197c3e789511526 0x116415488191186 0x17642df823709ae 0x84c30d84a30c6e) (w 0x32ac45182e10a66 0x27ea11bc1b304de 0x1b4c1d3426f8a9a 0x27c181880b0e3e)) (q (w 0xec41a5884b0572 0x9bc433895909b2 0x84c60984090402 0x2122154c2e9021a) (w 0x16dc20d8dcf000e 0xaa449985d90436 0x97c49482e109ae 0xefa18cc8b10426))) (q (q (w 0x102463888010a86 0xac449982870ae6 0xb8418c860d0c32 0x1164464810d1252) (w 0x20b426b85330426 0x15aa143c9471146 0x22b418c83858c46 0x1a1c425893f10ce)) (q (w 0x73c400866d0a7a 0xb844a382870b7e 0x84c22c88c9105a 0x22c426b88a30a66) (w 0x17641548932850f 0x128c30d8637128e 0x116445888c9050e 0x20b449482e109ae)))) (q (q (q (w 0x32ac29982131146 0x1dea11bc1b3046e 0xa1e39689670bfe 0x363a154c4a90ac9) (w 0x102449b431980d2 0x363c42784e108b6 0x154c4358781020e 0x25443ec86d50a86)) (q (w 0x203a1e5c65f0f9e 0x5c4657886b0632 0xf2c289833d070e 0x12cc343868b0c02) (w 0x1b5447185330cda 0x24da18cc65f0fb2 0x18d42ec860d163a 0x19bc61183cb839e))) (q (q (w 0x2e742ff84a90d0e 0x197c3e787a50632 0x2d84299892d120a 0x2406f8d7c8633) (w 0x3ac143445982ee 0x34f2143c53309fa 0x2b840a8445b821a 0x85c20084d30616)) (q (w 0x1a2c22d88cd0c56 0x14cc221866d0966 0x197c3ec86d5059a 0x12a41e544d9920a) (w 0x1e9426c8b9d0bfe 0x20c40e1865f0f9e 0x238c482884f050e 0xd541668c0d125a))))) (q (q (q (q (w 0xc6618c85331a26 0xf2e32f848d0fb1 0x100c1d5865b10fd 0x2a4c270883b11b2) (w 0x154c42b81071856 0x2a4c46c448d8a86 0x85c0b8875f10ae 0x144c19e811d070e)) (q (w 0xd2c1e588b7091a 0x12cc343868b0c02 0x254429984d70cda 0x173444f865f0f9e) (w 0x2c7446c448d91ae 0x73c31a85d90c1a 0x12a4343866f1846 0x1e942468b970bfe))) (q (q (w 0x228c40d865f0f9e 0x123646b85330b9a 0x15c0228a9b01b5 0xc2c3c882470092) (w 0x85c20084d301be 0x6d412a88b70c56 0x36e46b85cd020e 0x18ac63c890f0f21)) (q (w 0x5cc6f9845b116e 0x36c42b85530a26 0x110c33684b30d16 0xd541668c0d1076) (w 0x235c2e685331a26 0x183416e88d881b7 0x12a40e786350bb2 0x173406d8b970bfe)))) (q (q (q (w 0xb3446b82871036 0x14cc2468d1306aa 0x21aa06dc3190d3e 0x2dec2a185591b6a) (w 0x228c418853311c6 0x14cc64688ec850f 0x22dc4e588d885bb 0x124442b82551526)) (q (w 0x1f3c4a88559092e 0x228c40d8b7b0cbe 0x235c2e682870a66 0x5940b08d9e8617) (w 0x66c1f783e90076 0x1e6c3488585033e 0x1ddc69f8c710dca 0x2a4c08381b50efa))) (q (q (w 0xee20485730a9a 0x36c143869f0615 0x1574154880081b7 0x14cc27e81170e5a) (w 0x20b46da8866822f 0x5862a184d7022e 0x3ec0868a4d1191 0x102415a82b118e2)) (q (w 0x1764499861f0ae6 0x18d431c860d0b7e 0x12a4343866f1846 0x150c0b088ad0bfe) (w 0x45c41689290a66 0x18041c3416189ae 0x144c343868b067a 0x596299866d0966)))))))) (q (q (q (q (q (q (w 0x279455885d90c3d 0x1a1c6db866f023a 0x20042ff84a918f6 0x20020b2c53302ca) (w 0x219c0b286a91b02 0x251c46f8161069a 0x58626b8117105a 0x1024638860f0075)) (q (w 0x16fc2ec89330ae6 0x41c425893911f6 0x5962048c708077 0x186449985730b86) (w 0x17c401d86370c1a 0x19b439686870ac6 0x24a4433855d020e 0x135c08b882d128e))) (q (q (w 0x344c1aa82cd181a 0x14cc11b80db02c2 0x232201dc5430366 0x1024638810d1422) (w 0x176430689330ae6 0x73c63d86350b7e 0xec45685ff0952 0x45c41689290a86)) (q (w 0x344c1aa82cd09ae 0x14cc11b80db02c2 0x1164289403b8366 0x66e400866d0966) (w 0x1834499857302c9 0x73c31a85bf0bb2 0x41c0cd85ff0952 0x303449488670a9a)))) (q (q (q (w 0x344c1aa82cd04ca 0x43452541658a66 0x202c16080691192 0x66e24f84af0c52) (w 0x100c2048ac71265 0x170c2248932850f 0x15ac31482870336 0x344c1aa826509ae)) (q (w 0x19b4343868b070a 0x303442581c30a66 0x66c1df88008337 0x20b40b0803b02ca) (w 0x14cc26b8947022e 0x6cc06d88df1252 0x36d4416403b846e 0x150c2ac88671146))) (q (q (w 0xec2998b7b11be 0xee0d9823701b6 0x36e61e82231619 0xee0d985330076) (w 0x134a08bc4fd0915 0x32c07a41618c8e 0x66e5428dc082cb 0x20720d9ca6512f5)) (q (w 0x88e29987611596 0x1934335800f07c1 0x88c67f80dd0906 0x229206ec5330ec2) (w 0x1aec44585230d92 0x24442e6865f0fb2 0x88e01d80b91212 0x88c11bc7eb1179))))) (q (q (q (q (w 0x2452111c03b0172 0x88c143c8d30d3e 0x88e01d80b91222 0x954154c88710b5) (w 0xec48a869f11a6 0x3432158c5cd0172 0x1fac46942c18952 0xac445e89150d3e)) (q (w 0x244411180b90076 0x88e05c803b1212 0x16dc4a884031909 0x294c0a782010d9a) (w 0x344c1aa42b1821a 0x2d240e587ce8617 0x28220e5c4090ba6 0x222c0e588a506ee))) (q (q (w 0xec05c8223122a 0x86610c8d088397 0x86448581cb046d 0x2e401d89110446) (w 0x2e401d8911050e 0x18ec1f18d0c8397 0xb840e786390946 0x88c05c85f90bb6)) (q (w 0x2e4143803b0396 0xec05c89110076 0x2fc144801e8077 0x265c3258cdc8397) (w 0x7a111c5f9187a 0xf6426d43198146 0xd5653c8ca4869b 0xefe1d7812914e1)))) (q (q (q (w 0x44626e81110fc9 0xd6a030c0611261 0x171c455435b8266 0xf8e2048a3a87b3) (w 0x20c222cc3e51699 0x4e4198445b9332 0x123606c8c348907 0x2fca26ccad902b6)) (q (w 0x14cc06d44e180c6 0x41c0da814e81b7 0x120e11484828a47 0x31ca2a4c2650615) (w 0x2c422b1c1db0ba2 0x443b1458981e6 0x333a2d6c00f0016 0x33f427745cf81f6))) (q (q (w 0x1a7c3f588da8bbb 0x2c5c31a460f939a 0x18866ab865e8c2b 0x2ce2307c60f1271) (w 0x14dc2d646238c2e 0x183c4a045ad8a4e 0x26144e4460f918a 0x80e10182068c53)) (q (w 0x136a041c4610105 0x154115420788fa 0x19fa230c5b50b66 0xd8429083030e36) (w 0x136e2a68c5a88fb 0x17d435783670f55 0x174433d4661941e 0x19fa335c3eb1456)))))) (q (q (q (w 0x151c29082d11432 0x1754187884b0696 0x26dc3358929129e 0x24cc45882e70c7e) (w 0x198c0408d2b07e2 0x46434e88df0742 0x1e6c4c2801d128a 0x20626d87770fc2)) (q (w 0x7bc2cf8ce11161 0x112464f834f1266 0x18dc1dc828b0946 0xf4c2df833b0c62) (w 0x225c170812707a2 0x1fb434c860d0102 0x1a743bb8a0d11be 0x219c1d0854d09b6))) (w 0x232433184d71272 0xec01d128a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,229254953140309),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,824246153117728888),(12,544992736295223381),(14,55011954652713489697267797),(15,62871669684270893469147278),(23,8560320698774942154901),(29,2072663),(37,129757876101316),(44,1261030437330010119),(46,1261043631738003478),(47,9335079421529151479956),(48,123615875086324775648419849),(60,122060556329105),(65,9887945740058032709636),(66,17614197995915266153719024705901805612),(83,8191286701271551254663),(85,792726454291046533),(89,106115154387101),(92,16979255381),(99,1139536614571671721),(100,609136625549358419929361334407),(105,67102135271649454511538321),(106,968373436022988947),(109,139103590588585),(110,626466878925328667387899576472),(112,227059285344343),(123,121509860581496),(136,119998505593084561080967172),(137,96716463925149484414402589),(139,120960574939289),(142,12483674284),(143,1744450650321683476025132579864580),(144,716156463525953662),(161,963857191877664901),(176,1112510068535361684),(178,6641530511650326749316),(179,4464580491881843449881),(180,389329884951174371177438964367626783047694),(181,981897982155915292),(182,968373436358566035),(189,116010960257179),(193,11364333886018044010549),(194,122609573552248),(200,990906280922308728),(205,26296424243129542303432729),(208,106115489955999),(209,48060594305461619596001413),(210,67405731727066671241920652),(217,26296165957184563393626137),(228,138550545686580),(229,62871669742819887648219278),(230,116561924366501),(231,139103791849648),(232,108202919607636518030991401),(240,13135468946347813937157),(241,1139536613699035293),(242,106115691282591),(249,99517413433477),(257,2150098843603716459575852614696964),(259,1540278906752983110),(261,2150190453584585897409895756611588),(263,9335092953770993459357),(264,54408155911284314405404804),(265,139102986444974),(266,139101174481070),(268,9335092958719265743016),(273,9335097462319429984424),(281,76473265998777012165517481),(282,125355600846953),(283,1139527266909978678),(287,92367433441385),(294,139103456428220),(297,139101174407344),(298,4686017987457581506591),(300,93098061459255695694430212),(301,153934379556886),(302,307041168638452088749129244700),(305,139104060186781),(307,972894627769155717),(308,1040437629076996246),(311,4685864846376405737503),(312,129757876101284),(313,421971238626495623837783361260723659489286),(314,9335097462319832858797),(316,98967322140813),(320,116562259910788),(323,116561118437460),(329,1040457422366761129),(331,106114684543133),(333,74357498236005666696560806),(334,124807321936022),(335,1396146124410445839),(336,125358352932996),(338,128452426897000134244352014),(340,9335007370532249829406),(344,4827787959666002072814074915397640),(351,9298028308494352875550),(352,981901281026752596),(354,1261038134381191187),(356,32038895664264827462058000),(362,106115489931423),(364,106115355779217),(366,9335079440773625299148),(377,83571004416024),(389,139102986346670),(396,515045625780947563244552421521),(401,1062972121566273712),(403,104465886920854),(407,1107989974220185750),(411,15385071003414905135145),(412,126035017979635242799349786),(418,1108009767241474203),(419,113260906021007),(422,188022797295683),(423,9298230997419579277484),(426,1139514613868953628),(429,824246153117728894),(433,2535603289261842429467073706270749),(434,12953313341),(436,106115557081245),(440,126452293902441),(444,12953551031),(450,131407546138844),(452,58035486812987758201766036),(455,118757927395448),(456,126459139006569),(457,12885926008),(461,981897982156128310),(466,1139511323186667673),(467,1261023840260243473),(469,139102986289309),(478,55531041890345),(479,9076667379609167405107),(481,1603336999258103813),(483,4464580466589988864025),(485,544992733543456821),(490,1491011),(492,1035926878462746676),(493,981897982156111924),(494,108311694327940),(495,109411205955716),(496,116008275722372),(497,99135754595085518851350553),(504,572004985123258399),(506,11953940565911115702276),(511,116561924366468),(512,125358017388676),(517,1139532215585603648),(518,27985223765),(519,65894058146376852752597022),(520,846776247426293908),(521,12027736550504854511622),(523,972895730904801415),(525,117661570228358),(526,126457663250566),(527,169337474703413),(528,1107986125795016852),(530,454910293286502408),(533,1040457421158785193),(538,1576329145188196382),(539,4612235516961259692061),(540,9335083949869669654692),(541,103915996954781),(542,15053020595190753755202),(544,112709740839044),(546,972894627769270419),(547,113809252466820),(548,70126220897294127646212265),(549,76170517971993845298725020),(550,120406322233476),(551,118758464233607),(552,162184811020387),(555,106115624304826),(556,9335115476717939228741),(557,671105619348324376),(558,1639370194458026028),(559,8117540287062857785477),(560,609138438975003871658447847592),(563,130307027861709),(574,37783433354946639397535773),(575,13208337187768711651407),(577,74357461157846294518292615),(579,154488296628246),(581,14765719759),(582,64381535583108583180501118),(592,1824002384541089808),(595,932341890560434316),(605,74357461319992923332534415),(608,3468402264857574424644),(611,4612140928722553610269),(620,65289853333357835435810942),(624,12101532542244747419653),(630,139103590269085),(633,981885336094474395),(640,7822243731756700311687),(641,106111328239644),(642,1040449173949063318),(643,138555311235258),(647,108313439338637),(657,10330568511489306730504),(661,544992732268199961),(663,139102919237789),(670,1139548158973976733),(675,106115557138606),(676,139102986395829),(677,981897982156013608),(679,1139516820879122591),(689,454917444138868777),(691,4464580457243334615062),(698,815235655193903188),(700,15436906723),(703,1531279405287645221),(708,1031441424804364421),(709,7674714831655569309836),(720,76473265998790206305050800),(721,4612068841440090988566),(726,139103053660267),(731,1071984270166769830),(733,8560320691076750287017),(736,106115691372716),(738,116561924366485),(743,7932955736241568268311),(750,74357129233564151049543830),(751,49187399129987718660791845226631184389),(752,1603340298196131925),(753,1531309643669676117),(754,716156463525953656),(755,402911604467305548626650698080924291088388),(756,130857722839185),(757,932349587141869713),(758,9076843046387410395302),(759,8389591105),(761,14497276111),(762,12953551007),(763,1639378441399271468),(773,1135037413527748780),(775,876598),(777,1648378493358686254),(778,74357645706351824906617007),(783,131407076245678),(784,544992731664162824),(785,9076843046387611984070),(788,27986206805),(789,959367338091946117),(797,1139532215988371540),(800,235303676428338),(816,12953493663),(818,824254950418931862),(819,138551351042169),(821,107606942294677604379828265),(825,138555311210682),(828,12953510069),(833,7084410015749225414812),(842,105015844151461),(843,106115489849489),(850,1751936540138848260),(851,11437553313091718209561),(853,1787965337157812228),(854,869296994207998111),(855,106114684649631),(856,1823994134176776196),(857,1842008532686258180),(858,959366236768223379),(859,279253417023799318),(860,139101174472878),(861,3547445),(862,139100905971886),(863,9335183005420965167254),(865,3547409),(866,9076662876011016405140),(867,106115624247441),(868,1139536063003795624),(869,106115490046097),(873,3514649),(874,3547417),(876,131407143190700),(877,3416349),(878,12101532530699875328017),(879,3547421),(880,4464580475935837626393),(881,3514655),(882,3547423),(883,74357498236005667501957255),(885,3252517),(886,105015844151468),(887,3186983),(888,70126220951341721758015622),(889,3252519),(890,1139548157161939118),(892,972891331717488790),(895,10957658747848140128288),(896,3481897),(897,3547433),(898,68916815471344631917691028),(899,1783483730447679532),(900,1071984268623224977),(901,1819512527466643500),(903,106114683756605),(904,32039854998555396720312336),(905,1026940575633998021),(906,959366238379032733),(908,2531609),(912,869299194304995473),(917,3547447),(919,11364333886019655467061),(920,98964167204916),(921,9076667379610442629270),(922,58337164442179703958577177),(923,117108257128581),(926,9076816018191838306482),(929,10847144917140509089798),(931,3252549),(932,2990405),(934,3252551),(937,3481929),(938,3514697),(940,76170886951897569451958444),(941,8523220018653901873302),(942,14610298737421724516418),(944,1031444175731146949),(946,103366375415956),(947,196269738541143),(950,574473093641755076055350427813),(956,76473819464163364680597673),(959,1040435979809603753),(960,4464580488029794443289),(961,1387144423049437213),(962,1076487319165960318),(963,119860794556553),(965,105565196853300),(966,1026900988382969956),(967,954843394345042004),(968,864771401797632064),(969,1134987379439861884),(970,80273342496894),(971,963850593599782998),(973,3416421),(974,2924825),(975,106115020087441),(977,9224480048822248685746),(978,3383655),(981,12953534641),(982,2941209),(983,1139536612759666865),(984,819735405523927094),(986,139102986444957),(988,1035947774888738918),(989,16980123807),(991,684627416702812184),(992,1387137825308483613),(993,810728206269186100),(994,227057339220018),(995,981897982155816976),(996,1261043631469543441),(997,119860794368120),(1005,126034354072493372836585513),(1007,6247244621162532862840330510475270),(1008,3416445),(1009,8412530547011919970441),(1012,3383679),(1013,16980123831),(1017,83572547723273),(1021,7121280982050014674960),(1023,139103590383803),(1024,119860593524856),(1028,959367336615452819),(1039,824242854582845560),(1045,11437553313092724973609),(1050,9335115465172194959549),(1054,7121258456901495808087),(1057,4464580474287509905446),(1058,7674561686727914750087),(1068,711649014467035166),(1074,153935990169617),(1078,139102718107836),(1079,14899937425),(1080,139101979811997),(1081,16980312269),(1082,2213847999418753818632),(1083,20871848040),(1084,968374537145360519),(1085,981899631557787702),(1086,1139532215585505332),(1092,8560329705973257527462),(1096,126455112474729),(1104,8191223658023794983062),(1105,16980287641),(1110,122609238007928),(1111,67103500537893535448555670),(1116,7674768869354344947848),(1117,1544768760739938326),(1128,1062977069368598703),(1134,12101532530699741241369),(1138,923334691171475592),(1139,544992733543440434),(1141,1031423831812767891),(1143,66527433498692),(1144,9335178527110910673055),(1146,963886878691156061),(1147,125352781979717),(1148,999917329071923353),(1150,80273342496888),(1152,824258248953725061),(1154,125352782274665),(1159,855784545857036423),(1165,1062963875161702575),(1169,4381379329379337566497768969936932),(1175,869299743724863518),(1181,14765719697),(1185,25300869205),(1189,188023401332823),(1190,169328817659957),(1192,3383639),(1193,3383607),(1194,2547993),(1195,4685720721840937361433),(1198,1261055728110796825),(1199,1026920778719633462),(1200,463918594066292761),(1202,9297875169613139968124),(1203,9335115471769868869780),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,6936791010669057171596),(1207,3991977687542609296293890848427492571015880708),(1208,1067469668241670228),(1209,139104798736604),(1210,13208364209916567396422),(1211,990909030104211609),(1212,463921344993206294),(1213,1261055728110870553),(1214,71636566447463096424087620),(1215,2213857015963857395734),(1216,2548021),(1217,66498890031610683836121220),(1218,3416405),(1219,968378385771675798),(1220,74357498236005666696650924),(1221,1108003719927292057),(1223,106115355779241),(1224,12953551017),(1225,169328482099236),(1226,689132664657707060),(1227,139103590645948),(1229,262470492037476332793191841836),(1230,12101519022650443505689),(1231,103366241001619),(1232,117110606307475),(1233,106115624304809),(1234,1139548159443738805),(1235,1026937271394050132),(1236,990910129817165977),(1237,1265563178176536601),(1238,869295344739147911),(1239,4464575966839457521686),(1240,1139548159443640477),(1241,12953510045),(1243,102765373077730827701256277),(1244,3416373),(1245,139102986543292),(1246,139101979771037),(1247,139101979844796),(1248,382843355279015972),(1249,116011228913830),(1250,76473819464163364680687788),(1251,1139516821214765215),(1252,22818824277),(1256,3514709),(1257,139102986403949),(1258,139103590326429),(1259,16912425025),(1260,972895730300870806),(1261,7969961814377993781383),(1262,1139532766012637389),(1263,860291444891771038),(1264,139104999612573),(1265,12953567401),(1266,1139538263033618601),(1267,968358042658701342),(1268,968374537145335958),(1269,689133764974985270),(1270,139101174366365),(1271,9076770979996205965510),(1272,11437553318590417354790),(1273,106115489980583),(1274,626469599487903020087214702761),(1275,66527433629781),(1278,1387141674270367780),(1279,1031424932129874068),(1280,121510263562405),(1281,1139531116677685405),(1282,1396149973036736550),(1285,9224412492627606724791),(1286,3514711),(1287,12953493677),(1289,7785350250756039655556),(1290,3210116307782828728345),(1291,9335160511064878760114),(1293,1108007568553975958),(1294,752181411314696312),(1295,1026926273861558336),(1296,1044961022799618244),(1297,9076622340864584360083),(1298,12953567418),(1299,9335097462319832539309),(1300,36574064795469738422878230),(1301,186923755470933),(1302,1026919676791791668),(1303,1026920776303419446),(1304,103366375415972),(1305,15975348768584749072392),(1306,1040433780048076967),(1307,1031427681043259565),(1308,886458763938104537795170590758),(1310,119860794368133),(1311,869298093988085919),(1312,846776247694762153),(1313,153940822065177),(1314,1139538264443338916),(1315,1031424932129742981),(1316,99517749108884),(1319,139102651064453),(1320,93695551328666361425813529),(1322,2793753),(1323,1337586683192983560),(1324,154487222747158),(1325,103374078517964623246032903),(1326,79172890468361),(1327,414377897109954582),(1328,18858344533),(1329,11437274089914821238809),(1331,1396146124611698710),(1332,8560320698775009263749),(1333,49187358565168815286015369019484340228),(1334,7674638263315883761806),(1335,10367484533577982648346),(1337,936843839980814476),(1338,106114214781085),(1339,10920927384338228887577),(1341,105015575683230),(1342,8523260544995784310824),(1343,15975159621249294188566),(1344,716156463525953590),(1345,1044962122311065775),(1347,93696436993080272397582358),(1348,118211795779732),(1349,122060556402895),(1350,130857454641328),(1351,10920940892388331929625),(1352,89464975227449398050234376),(1353,12618144960200696913945),(1354,106114684666013),(1355,186925366026269),(1356,70126220933327874010955926),(1358,127008022716569),(1359,2150128559605231334346751075393563),(1360,105565935476894),(1361,1108005919353659590),(1362,9076770979995400183955),(1363,22817841237),(1364,968374535333118072),(1365,65977073721375),(1366,423388948346871830),(1367,869298644079460476),(1369,3394583733124747935752),(1370,1531349230517133376),(1371,1026924081684324520),(1372,711652309847171095),(1373,9076694401208206639236),(1374,108210298305266000844955695),(1375,314470321470415540720478142508),(1376,8781695141208258961583),(1377,122060086575261),(1378,972877037260972165),(1380,2213847999418753818646),(1382,118761685909663),(1383,122060489293981),(1384,120411020517533),(1385,1391629329234075670),(1386,1135024764445753439),(1387,3481957),(1388,118757524684933),(1389,106115624198311),(1390,188022327271431),(1391,9297983259302731743356),(1393,103366240837765),(1394,8117414171977157157012),(1395,139105000005820),(1396,1135023662853726292),(1397,9076843046387410083975),(1398,139101174407316),(1399,972894630118334617),(1400,58337607609947170532606110),(1401,124807187701924),(1402,124806717800596),(1403,968391031027835033),(1404,1135026966690889852),(1405,986407080079966358),(1406,129756332302511),(1407,1040457422433992870),(1408,12101532530699741241361),(1409,9113736533434378395812),(1410,100063947726902),(1411,9076622340863510519943),(1412,1130533264211607716),(1415,96766755192972),(1416,1031423832416747653),(1417,138546988908609),(1420,1107986125795221654),(1421,130857454657712),(1423,13208364209916567396390),(1424,1040435979809603759),(1425,1040435979809628310),(1428,8117414159882394960005),(1430,64986515114354796263473287),(1431,106115154387103),(1432,1139529467276443796),(1434,129669839200694831606341654),(1435,1135011022027219100),(1437,106115154436246),(1438,126451890970695),(1439,7969952822021810364549),(1440,7969952822022145998981),(1441,1112507869511753861),(1442,869295344537821334),(1443,972878135497531540),(1444,25233924137),(1445,1135013221251383324),(1447,1135032458745126981),(1448,7896021713497137275014),(1449,125355601207437),(1450,1400667318572490774),(1451,959382732328190084),(1453,1026919679208005684),(1454,1135032458745421929),(1455,3210012724991399206943),(1458,860283745827127432),(1459,103366241173637),(1460,2150098843603716468584700197396484),(1462,154487558414404),(1463,3394583752916427022344),(1464,27985092676),(1465,64079746868077093224218708),(1466,9261373529272213880982),(1467,1139538264443093156),(1468,20737630312),(1469,14899970255),(1470,1396149973036507155),(1471,7932969245937045520414),(1472,4464580466589988864008),(1473,125909249401001),(1474,1531274456545402885),(1475,869299739899117598),(1476,27985150037),(1477,3394583745769534365721),(1480,10330424396851120906248),(1481,108202698242201285109932073),(1482,8117540287063797440645),(1483,981897982156210240),(1484,972894629648474259),(1485,129757941997617),(1486,119860593524862),(1487,869298094457880735),(1488,11437260579116744433689),(1489,68916889244808477129744541),(1490,968361341193584760),(1492,37480722203628425615786021),(1493,1531349226088005717),(1494,125907236135081),(1495,10921215642751927107592),(1496,1139542110049312935),(1498,9298127387684947132540),(1499,119860794867832),(1500,923346238124040346),(1502,574468258824014910867908100249),(1503,3088741),(1504,869298644079050780),(1505,3088665),(1506,4464580457792821968904),(1507,13134568226422474448964),(1510,990910129817288852),(1511,12101532530699875459097),(1512,108312969494662),(1513,153934379614233),(1514,1026940575633997924),(1515,120960775872632),(1516,76170185763930494244798588),(1517,128108541542441),(1518,106115490046121),(1519,74356870862035935812698271),(1520,19932323944),(1521,106114751381520),(1522,11437229051169768464409),(1526,981902380337037398),(1528,31435023095294520595759112),(1530,959372835784401053),(1531,89464348038150891455676424),(1533,106115624304785),(1534,423386195876323350),(1537,8412688192243149996164),(1538,186922681278469),(1539,121510263562372),(1541,13134550211474074664996),(1542,139102516584605),(1543,6494042131301458346120),(1544,549707644649546348882117705848),(1547,139102651064516),(1548,4990047236500344320192460119933062),(1549,7969952822025031950483),(1550,767589927709886204974876516390),(1551,8523395679932774531204),(1552,936844940431990924),(1554,9076798002144061571143),(1555,130307430326404),(1556,1477290084553752584),(1557,572004983512473625),(1558,3456759802610970293228846808983953707041439748),(1559,609136020754362200886062203014),(1560,936845489248256133),(1561,104465886920727),(1563,9297920205609078169724),(1564,927837191354376335),(1565,1139529467276329108),(1566,139105000005852),(1567,139103590645979),(1568,534854176681308411147693768848),(1569,972895729294188692),(1570,70126147164364328347664516),(1571,12101532542245754421256),(1575,74357129233564152391721113),(1576,855784546259615879),(1577,139102986404013),(1578,972877035583185029),(1579,126458804101254),(1580,74357424381469331744276614),(1583,118757524668551),(1584,139103053660280),(1585,8412530547011919970436),(1586,1031427681043259561),(1587,6247244621162532862840330309050374),(1588,1044961022799421613),(1589,227055460081686),(1591,1135006070667681844),(1592,272378244514564324466885181462),(1595,120960709206164),(1596,105015642783903),(1597,139104060350652),(1598,1031424932129906845),(1599,1031423832416821381),(1601,12953567281),(1602,1540278906014588953),(1604,3088695),(1605,9224480049372071608498),(1606,990910679573217413),(1607,3394583752916427022358),(1608,887312492832915590),(1609,66498779337639292866560134),(1610,66498779337642041645703302),(1611,14899970129),(1612,22817710147),(1613,106114684592287),(1614,187470759501874),(1615,1044941228167471268),(1616,67),(1621,139101174407337),(1623,14899970193),(1624,103373488226657865107185686),(1625,169876224393224),(1626,14765719633),(1628,10921224649951651635208),(1629,8117436686676624883860),(1630,8523368657784919343254),(1631,8449563661043385049253),(1633,9076798003793396162710),(1634,206716307021865),(1636,4464580488032411901977),(1637,22885113957),(1638,66527232172100),(1639,7932955736241568268438),(1640,105561640116344),(1641,122060287893649),(1643,9076770979996205965462),(1644,11437260579116945760281),(1645,972894631594926228),(1647,12953452607),(1649,11437553313092724842521),(1650,972894631259308180),(1651,9076798002144061571207),(1652,232751467765222564116929134614),(1653,74357461301979076927676551),(1654,9076770979996205637767),(1655,14765719757),(1656,9335165015764084760708),(1657,139104127328388),(1659,8560081976655523029127),(1660,1387177408264028189),(1661,1130525566757953671),(1664,1040432131183288470),(1665,959366238378950809),(1666,1108010315185176726),(1670,981901280825409620),(1672,139101173907510),(1674,1540282755445891091),(1675,1040435979809603750),(1676,71939646596776409890603142),(1679,887308094182588581),(1682,6247244621162532862840330309115910),(1684,981897982155882520),(1685,572004985123282975),(1686,1860038328989442073),(1687,999917878961578119),(1689,1261024940040331286),(1690,999917328065290393),(1693,18858582120),(1694,544992731664162838),(1699,74356907868128918665355417),(1700,954862087519248519),(1701,13134550210374361849892),(1702,13909313428480787251208),(1703,1031430430090764457),(1706,1261023840260202504),(1708,869295345141883030),(1710,66527433556053),(1711,116010624778388),(1715,1130524467044843668),(1717,972870438513442949),(1722,972895729159970963),(1724,544992735825420310),(1725,117108257226888),(1728,14899847325),(1729,8117540287059636330629),(1731,1540281106178498585),(1732,169328817692725),(1734,1022438075987951764),(1737,1540282755445940231),(1738,1071983720276615337),(1740,262460819745340580137078677510),(1746,1387164214124494889),(1748,139104060407987),(1749,120960709165209),(1751,968389931113570457),(1752,67103352950438941372235908),(1756,1387144422915194909),(1758,8117526774614708363397),(1759,1022421581635739802),(1760,11437373172956055117849),(1761,1540300897387798553),(1764,36573843430014714292641833),(1765,2150190453584401461496005454520324),(1768,89464348029142593159110664),(1769,9076870068535266394247),(1770,118757524660360),(1771,10920940892388331913241),(1772,9076766458802244731033),(1773,563016480854810653),(1775,11437445230550093045801),(1776,10330316306611169271816),(1777,153941761531912),(1778,38085258972469627871150124),(1781,85770027671580),(1782,6004321182859828938078344638955526),(1783,227056064061462),(1787,11363649245956354228265),(1788,126457663250575),(1795,92367366332456),(1797,1135012667737448512),(1801,207264854818903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2697951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20636989d11669 0x2b6a093cc9d152d 0x149c2b442ad855a 0x167e0828d3c89b7) (w 0x241a33dc69f1241 0xec46a468f8076 0x1a2c1be82868d47 0x269a143c66d0a4e)) (q (w 0x19ec35146a9987a 0xa1c01d84f70a7a 0x309a143c4db0cda 0x2406684d3187a) (w 0x1a2c19e868702ee 0x18c174811e819b 0x34f431088e7006a 0x173461e8916806b))) (q (q (w 0x6c40368de2823f 0x20142a7809f111a 0xba40e086d5117e 0x197c47380350fb2) (w 0x3340cc83b1023e 0xcf4145811d070e 0x1a2c34385130696 0x210441188a70966)) (q (w 0x149c336890711d2 0x19ea01ac03b050e 0xd44d286a30076 0x200a01ac5270cda) (w 0x188403480cd995e 0x704066411f8d52 0x13dc410883f023e 0x149c3368287006a)))) (q (q (q (w 0x13ec347403589b6 0xd626d803509fa 0x1fda066c1c10c41 0x1ff208fc1c7037a) (w 0x47e08f88570376 0x314a02ac0550661 0xdec346417786f6 0xe1e2e98620850f)) (q (w 0x2f1a29ec55516f5 0x124c31a454f87d6 0x1aa62ab856a8cf7 0x6540c98027012d) (w 0x86610c8890832b 0x351a033c0671bc1 0x1f40ae470d8cba 0x17cc005471b81f2))) (q (q (w 0x310409781250e36 0x149c29d853709f6 0x1224007841c8e37 0x1f641d08a7e8e47) (w 0x2d2417489e70412 0x2e742a587b90736 0x14dc630887d0016 0x36aa396c0fb0a4e)) (q (w 0x15a42a8848b0582 0xfac5ea42c189f6 0x152c3e385f91602 0x1d5420f868d10da) (w 0x197c3ec87d70d76 0x8d23a2c49f0916 0x36ac5db87450432 0x13ec2b485510916))))) (q (q (q (q (w 0x122c3f5887b0582 0x13ec2b485511b56 0x1d1625483da8433 0x15a424585510432) (w 0x1c6e27d871b1b56 0x122c6d583db0956 0x1d7e27d85690aa2 0x13ec3af893b0431)) (q (w 0x19643964219897a 0xf7c1f08db109d6 0x158451e800f0022 0x149c29b84fb094a) (w 0x152c2e98d5c8e5b 0x13ec2b6855518c2 0x1d7e29385370a2a 0x12f43f5872d0e35))) (q (q (w 0x86610c875f0432 0x18ec2aa8cd30e35 0x18ee10c84fb0a66 0xb0238dc3dd182d) (w 0x86610c863b1146 0x94c36483770f5d 0x2bec00842198432 0x352407c8153083a)) (q (w 0x13ec451821113ea 0xab4132825f1956 0xb2c1e882b513da 0x12a46d541538432) (w 0x54e0a9853704cb 0xc7439289b91299 0x4943d887c305d2 0x54c0ac8c5f01f6)))) (q (q (q (w 0xd2c65584fb0fd6 0xb2c1e8838d07a6 0x2ac6b541538432 0x13ec16582ad02a6) (w 0x154426d40ab8432 0x2ac35c899082a7 0x2ae27d85f30432 0x2dd210cc5570281)) (q (w 0xd844a642c18c86 0x18ee1d7898689b7 0x336a396c5d90ef1 0x2bd4534475f8caa) (w 0x3c463b476383ee 0xf7c1f084ea8ed7 0x1dd634f87948ee3 0x2baa3bbc5530069))) (q (q (w 0x1bfc11e47799a0a 0xf3237fc2c700d6 0x15144a5477b86d2 0x66e174819a8a8b) (w 0x229a208c5470821 0x17e413847a98076 0x10063b084008f87 0x4c447c8c5709e1)) (q (w 0x1f3627c84b10cba 0x10a623f84070851 0x197a23fc6030b31 0x12540d846038b92) (w 0x1f76244841c8fa7 0x15a226ac53509a9 0x14942b447e588ca 0x1daa40ac5510fe3)))))) (q (q (q (q (q (w 0x274c2c2476b8a6a 0x4f41d78330903b 0x4ac4ec48478cba 0x1a541e9484989f6) (w 0x13dc2664851879a 0x21ee52a8aa690db 0x29a26ac4fd09a9 0x155467340a78ab2)) (q (w 0x221e2a88ce690ff 0x91a449c03b1289 0x39c3cb4895843a 0x4b43cb48a781ae) (w 0x12ac5ce48a98246 0xd8409348ab894a 0x231652b823c824f 0x6ca463c4150c45))) (q (q (w 0xc422f41b385d2 0x30c24780ba88bf 0x156e2ad8cc2891f 0x4840ad848d02b1) (w 0x3a4011815c891b 0xa0c578448d891a 0x1e5246dc25f04c2 0x2b4a474c1350276)) (q (w 0x264a476c993020a 0x1b45fb48f396f2 0x249e6ef893691f3 0x24c632c841513dd) (w 0x2e7249fc53119dd 0x24542f9893f102a 0x25664eb88e2929f 0x253e48a84f7129d)))) (q (q (q (w 0x226a26cc4d902b1 0xdc42e985770de2 0x15dc444495b8b7e 0x144029837112c7) (w 0x146482895b0b7e 0x1b5407d825b1135 0xc224adc65f0fb2 0x7a44ad498d86c2)) (q (w 0x1c2c0b78291023a 0xb40a186b1031e 0x240c4a080150052 0xbb44c6884f028e) (w 0xe4184835f05d6 0xec4a4830509be 0x1f3c4a881d30d76 0x1f6436a80fb029a))) (q (q (w 0xe649088b50cbe 0xa1405d848f1871 0x7e205dc25f04fa 0x203c05d85c10e42) (w 0xe41ad886b0376 0x3ec69e814d00ae 0x14432f87d90daa 0x2634059884e8073)) (q (w 0x74c32f87d90d76 0xfd424f88dc80a3 0x1e243a584351586 0x296c2bd86ab0d66) (w 0x150c028889b03f6 0xc0442782ed09ba 0x1aec4a88755131a 0x1f643e787d70e06))))) (q (q (q (q (w 0x25240e989030cbe 0x22d407d89210076 0x19e401c82830696 0x66400a8915128e) (w 0x1460a3894f0286 0x50c0288b2f047d 0x1464a3894f028e 0x170402889e303f1)) (q (w 0x253c33c80390506 0x5841984039928e 0x213c10082e70a6a 0x1aec11c898d0602) (w 0x174c5a487d90e06 0x7e468f802d00da 0xa0c2e089e31136 0x14645a81d30696))) (q (q (w 0x26344dc87d11691 0x226c01d894903a6 0x5340838b868167 0x1f6413e86d5079e) (w 0xb40368b4903f2 0x2cc4278535032e 0x22d418b889b04f2 0xec4a4805117ba)) (q (w 0x245401c86791242 0x213a01cc94f128e 0xb9c18780f10f02 0x197c3ec872b063a) (w 0x7944358905021a 0x24844a389a3071a 0x245401c88cd129e 0xd3a028c1e703de)))) (q (q (q (w 0xad443587810b7e 0xdd442783d103ca 0x79c02885470596 0x253c490803b03de) (w 0x12d460d4051928e 0x370438789fc8167 0x2ee170872b0d76 0xd2c1e7838d0d6d)) (q (w 0x58668c86368287 0x27f438f86d31961 0x2ec3be810d0286 0x23cc45a81d305c2) (w 0x24840e98051116a 0x251c01c88cd129e 0x2ee5a4889a80a3 0x1f6436a897b1135))) (q (q (w 0x233402889210176 0xe64a3894f0072 0x2562028c5d31bad 0x253c490803b0072) (w 0xc2422d4039928e 0x143a05dc03903a6 0xec4eb4143850a 0x7a64a3894f1242)) (q (w 0x1362016c02d1ad5 0x337c4b541fb93d6 0xd844fe871712a6 0x22d42678535109e) (w 0x9040a284b51732 0x25240e98d7b18be 0x123443589210076 0x13f401681fb062e))))))) (q (q (q (q (q (q (w 0x7ac17082108473 0x236a108c4fd005a 0x8e40ac427984fa 0x8440ff423989fa) (w 0x1e54038844f01d6 0xc5c13c823901b2 0x13f4246802d03f6 0x7a4471894f122a)) (q (w 0x1eaa016c0391062 0xb3c18c41fb956e 0x149403e8b9d1156 0xdd401189830a62) (w 0x35ec62f82830a8e 0xb445a845b15de 0x7a4471891509fa 0xee20ffc0391062))) (q (q (w 0xf2409089eb062e 0x98413e828302b2 0xbfc27e81f904be 0x4840118d7a8243) (w 0x8fc5bc80ba8243 0x484072884f06c2 0x7a4471802d03fe 0xec4a480391062)) (q (w 0x24544a3894f1242 0xe622a83f4805b 0x2ee3e18cbf0095 0x131426183e50305) (w 0x60e2a88cc28243 0x133a0f4c2e10491 0x39426a41ff8a5a 0x49c31e84368423)))) (q (q (q (w 0x9e62ab8db08473 0x574267802516ad 0x84629a821118be 0xc062fd85db0c71) (w 0xf6a18cc3f719c9 0xadc057435b8a4a 0xf2619d83b8856f 0x1dc21fac2b50239)) (q (w 0x4d660f813b026a 0x300a09dc00701e9 0x33bc1ed443582ca 0x116e0a985f310fa) (w 0x1544246c4a30e89 0x2e42247c5690ade 0xa2c1fa44d5836a 0xfd619d86390c6e))) (q (q (w 0x286a26cc7a918dd 0xd6a296c65d027a 0x13dc24785f3127e 0x18bc168861e86b7) (w 0x1ade1b483ce891f 0x18e2390c2ef0405 0x100c0e8448f891e 0xebc09e85dc83a3)) (q (w 0x17d416883688bbb 0x144433945f5852e 0x25ea288c3450cae 0x25ea339ca9714aa) (w 0x1ae43d7474594c2 0x1964463474b85a2 0x1ebe2fd804a8f13 0x197427a487d8ec2))))) (q (q (q (q (w 0x126c15b48ab827a 0x18c02d86aa856f 0x236e32e8c4e918f 0x174c2fc80bb1101) (w 0x22c24a7c3d916b6 0x27c0e547318e62 0xc9427a495b859e 0x17543c443258caa)) (q (w 0x25ae14480988f13 0xcb24ccc4191979 0x26d632e82fd026e 0x2cfa2f4c2e50bd1) (w 0x3a46c149cb81d2 0x4ee006813a939b 0xf6e2a8855507b5 0x26b410f87d30839))) (q (q (w 0xffa3e9cb45075e 0x81a015c02b08de 0x9fc376420788f6 0xd1c0d5427f8676) (w 0x11ee17d816f0662 0xe2376c3a70ff1 0x9dc2c1845d0e92 0x154c57c401b8036)) (q (w 0xfe4044847688bb 0x2b0415a83308113 0xc3a2c1c65b044a 0x2c8a3a4c2f50676) (w 0x33e067874901a2 0xd0c3b280cb1645 0x196c0678657067e 0x472067c2f50aee)))) (q (q (q (w 0x33c2bb822518d2 0x1d2417a8a228e93 0xa2c18947658cb6 0xa6c4d6c1f50b2a) (w 0x196c06787490eca 0x2c42067c2f50aee 0x252214dc1f7005e 0x301c2c947498cce)) (q (w 0x1af42fc89c50d16 0x8a444480530b06 0x15dc51382f50cb6 0x17e41ee85928b07) (w 0xbd42bb829b0b06 0x1a6c48a4583819e 0x1d9634d87948d17 0x26b24e7c69f11c1))) (q (q (w 0xbd42bb81f5005e 0x196c11480c8935b 0x23f2064c2f50aee 0x1e544e9c7930d36) (w 0xa6c2c180cf0192 0x3a064c2f50aee 0x195c25987611442 0x106c02983310686)) (q (w 0x31a408e82f50b62 0x196c06485771506 0x274c016429b8c2e 0xf722c1c22903ee) (w 0x160a2d8c59714d2 0x8a42d884bd0bf2 0x15dc067829b0b72 0x2f442c9865b0192)))))) (q (q (q (q (q (w 0xa6c2dc82290b62 0x196c06480cf0aee 0xf7c0fb85b08537 0x15dc2da85b30452) (w 0xa6c32d80c9019e 0x16cc4e987848193 0xf7c220844d138a 0x33c2d881f703ea)) (q (w 0xbd406484b10cae 0x1b9a14dc65b0aee 0x2a20cc65b0832 0x160e1ee83fb0c2e) (w 0x11043c285f913a5 0x160c2cb859303ee 0x8944d6811d0e7a 0xbd432d85b90b66))) (q (q (w 0x32420c829b019e 0x1cf44c445838aee 0x7dc2cb83fb0016 0xbd432d89ad07be) (w 0x15dc20c829b019e 0x3260648583082a 0x11fa067c4b7142d 0xa6e0fb800b07f6)) (q (w 0xc4a064c5d50191 0x120a23fc1f50702 0x151c51b44838cb6 0x2e441145838b82) (w 0x7d421c45b19042 0x195e3b085928873 0x1b9e48880b91239 0xa1a3cac377138d)))) (q (q (q (w 0x28043e142878c12 0x2572304c5f90096 0xc7a411c7d90daa 0x13c23a1c31d0e86) (w 0x21e432e8d01083a 0x1494298880090f3 0x20e13d808292bb 0x14b213dc1311151)) (q (w 0xdcc520452d8aae 0x262629d8cae9153 0x18ea3b1c0f30ec5 0x1754311463b827a) (w 0x221e25b88868c47 0x160a4d6c65d17bd 0x1fac15f4583875a 0x1ed629d87b4857f))) (q (q (w 0x1cb24e3c5cd188d 0x196409a472d8c86 0xf8e2e583e2826b 0x276a1fac27f07e9) (w 0x190c4e249d3825a 0x2ee2fc80ba938b 0x112247cc5cb11f1 0xd34088444984be)) (q (w 0x2f415580ae8223 0x171c49a42ab8186 0x7ac5de8bac869b 0x230e2e388c293b3) (w 0x7bc6a78a3503d1 0x25624edc57718d2 0x1a6c41849e78cce 0x1a4c69649eb905e))))) (q (q (q (q (w 0x232a4f7c71713db 0x17043bf49f58d36 0x16d415384608eff 0x172449a44618c66) (w 0x27e60f781e88c67 0x31124fdc5290ad5 0x10ae2bb842b03de 0x27f626b82931199)) (q (w 0x27f44fa84d70525 0x1cd441742938172 0x1a6c33382e119ee 0xc2df82210172) (w 0x1cd441849f58526 0x2e44ac82e119ee 0xa4c4fa80030b7e 0x12f421581c90442))) (q (q (w 0x1c00185bf0172 0x10ae2e988848527 0x1a6c4acc5d31131 0x8fc00180b90526) (w 0x241211fc0030526 0x8fc149cb5d0d36 0xa11fc0030172 0x22ea149c0b90526)) (q (w 0x46c56e82e9071a 0xb8446688b507a2 0x174c44d86f113b6 0x135c4eb869b11c6) (w 0x8fc00185bf0172 0x190208dc2930aee 0x20433b874308a2 0x43450a82e916aa)))) (q (q (q (w 0x1bc44ed88cd116a 0x1a6c47185d31136 0x16fc05c84d713ae 0x15ec11f859d0006) (w 0x46e08d82930aee 0x12a422489d90239 0xf441fa833b0946 0x174c44d82e107a6)) (q (w 0x275c34d88e31062 0x12f426b811b0b7e 0x46e14980b90006 0x1abc1fa84a913b1) (w 0x1cd441782d507a2 0xb844598d2b10d2 0x1bc4465866713b6 0x15dc08d894912b2))) (q (q (w 0x12f426b823f0526 0x46e00185bf0172 0x8fe1b8869b0699 0x46e00180b90236) (w 0x1ec2149c2e10469 0xb561ef83e10e1a 0x18c02d82c50d65 0x1704194405b82a2)) (q (w 0x24006807e858b 0x234c08d88d48893 0xccc18e445191be 0x2c245734333866a) (w 0x11822bdc5f9066b 0x19640fb81ef0502 0x175402582710aee 0x120414c80848503)))))))) (q (q (q (q (q (q (q (w 0x32146e0831f09ba 0x434174895312a2 0x155c3f28acc810b 0x56c024827888c3) (w 0x4ac42484fb15b2 0x120601d891884f3 0x30ba320c5551515 0x1934321843f19f6)) (q (w 0x1ace5b886ce8cef 0x194c17d8b830239 0x1c3601d884c8de3 0x247a39ac03b1131) (w 0x13ec3f2c9130236 0x154c3f848bb89fa 0x15a4232856c8fe3 0x2766034880c88cb))) (q (q (w 0x21324edc5d11ba1 0x14d42b449f58386 0x28062988af893fb 0x158e2b1863f1381) (w 0x158a4e0c5251401 0x158e4958b4f03b6 0x5c4294c5290a25 0x2806349894882e3)) (q (w 0x27e2503c3a110d1 0xb7c1e84a098bb6 0x1f9216fc9450e92 0x22ec61b8b991aea) (w 0x1f9608d89448e93 0x284607380d70f25 0x1f9448987491af5 0x22ec0ac4749928a)))) (q (q (q (w 0x16dc02782b8942b 0x2fa027c5d5044e 0x28544a2422788e6 0x129405180be88e7) (w 0xb3c28785250ec2 0x1e4c03e89830166 0x6645a887e3158a 0x317c3a4847309ae)) (q (w 0x244c5778373155e 0x2b12059c15d0fca 0x2594287c9cb0caa 0x244c0ae80b310d2) (w 0x251445d84730fca 0x11ce4eb89448167 0x1d26039806f0f25 0x1e4a4b2caaf1461))) (q (q (w 0x25da092c12f024a 0x23824bbc4b30a4a 0x844059c0b308e6 0x26a448f84fd01d6) (w 0x494059891e88e7 0x3ac0ac815d0a1e 0x2ce239853509fa 0xbd407380d71575)) (q (w 0x5746ba8c3688e7 0x2cc48987e5123e 0x244c3f2891f09f6 0x13ec0ad49838166) (w 0x35c0928c371397 0x1f9448f898301ce 0x35724c1c0b31226 0x2cc489898312b2))))) (q (q (q (q (w 0x1f944e5891e942f 0x27a24e5c0b31226 0x29ac20949e985ea 0x2c0421883eb07da) (w 0x104e3ae86eb0e9a 0x121405b817f0339 0x6dc65a84310826 0xe84426851f0a32)) (q (w 0x34bc43480e30a86 0x1b94361875502b2 0x1f5c27d88490e06 0x27a4465865f0fb2) (w 0x1d240248047101a 0x285c28a89cb00ae 0x226417f88ff127a 0x344a4898312b2))) (q (q (w 0x1f9448f812f0066 0x352a006c0b31226 0x2c44101892b03ae 0xb9c31f82f105de) (w 0x1cac3cd831d0642 0x5432f87d90fa2 0x21a407d81250742 0x24f43338661142a)) (q (w 0x244c3f2891f11fe 0x260c4ac88990166 0x2de0068a111292 0x232c09884fb02b1) (w 0x247c0068a11016e 0x251405989130fca 0x1e4c0228894801b 0x274455340b39ab2)))) (q (q (q (w 0x21ec0a840b78f42 0x52c030815081c7 0xa3423a860a80c3 0x30c02182b6824b) (w 0x174c5e7414b817e 0x6760458a7282ff 0xa3a0dbc5551a69 0x1fac0e4402b8056)) (q (w 0x726398889f1162 0x80e3d484fb08b5 0x22c2117c047045d 0x1bb441b428d8f16) (w 0x17fc438860d0bd2 0x1a6c31e88b30d32 0x214c1d081051742 0x15ac2a1855707b6))) (q (q (w 0x1f3c39586d50fd2 0x2274146865f0fb2 0x136445888b50392 0x13620e4c8b1116a) (w 0x28b21edc8b10aa2 0x22c401a866d187a 0x1f5c3aa843318de 0x1fe403483db0cbe)) (q (w 0x72424f84af091a 0xc0201ac8b51162 0x136445a41c98952 0x2ec63743019162) (w 0xb840e4830106b6 0xf645ad85d31102 0xd445a88b1051a 0x14dc4a78d5c806b)))))) (q (q (q (q (q (w 0x22c445280350a2a 0xa3645888b518de 0xd4146853318dd 0x31ba01ac8b1116a) (w 0x205c45a88b10406 0x6ec5e24035806a 0x2a1c696420380d2 0x4343ec872b0f9e)) (q (w 0xc0624a8df8851b 0x2621adc6710691 0xacc5b280c108d2 0x2662a3837304fe) (w 0x94c655874b03f5 0x151c01a41fb86ee 0x2944644860284a7 0xf6e2938c3e87b3))) (q (q (w 0x176c0e4823317da 0x7261b587ab0bf2 0x7260e485cd122d 0x197c0e485d31119) (w 0xd2c4a689b90fa2 0x24620e4c7eb117e 0x18241c685d31b92 0x1d2c4cb8c7b079e)) (q (w 0x7243f588bf0bf2 0x1f6435d8da48467 0x22341198917198a 0x26443f588bf05d2) (w 0x7ec01a41c98392 0x1a6c46a891f0392 0x153a0e4c9210d3e 0xd20fdc65f177e)))) (q (q (q (w 0x37c059423386ee 0x263c4ff862b12ca 0x280419040b39a9e 0x1f3c08682011a5a) (w 0x20bc50487d90e56 0x104e01d865f1306 0x11c3c980df11d5 0x16fc3b189f904a2)) (q (w 0x7bc6a7898f0826 0x26845ec44138076 0x232a208c5470822 0xec0f784130166) (w 0x2abc04d82b88167 0x1b944d182e1033e 0x31c43be860d0d22 0x21a456a81c11526))) (q (q (w 0xb7c07d8adf101a 0x1c344a485c1064e 0xbd43158bf51152 0xd344c1882f09ae) (w 0x2cc49585730812 0x232a04dc03b126a 0xd34204809b1992 0xec4c1882f126a)) (q (w 0x67e2eb89f88137 0x26a16fcb5d0cbd 0x86c208419f833e 0x22a43bf42218442) (w 0x20f46bc441385ea 0x434110819f16ba 0x3441784131196 0xa344a4419f8076))))) (q (q (q (q (w 0x24d45ae82df1452 0x34417810d0402 0x2cc0cf809b0076 0x85c10e84108167) (w 0x67c04d80b31196 0x160c1e6409b8076 0x2e7c43440b38a8e 0x2cc0fe878104fa)) (q (w 0x20bc4ac8bf5109a 0xbd45b38965001a 0x1f3a059c8cb0a8e 0xc9c07d865f1bde) (w 0x37c5ec419f9196 0x24d4156819e8443 0x256405983ad1642 0x2ce4a288cb05ea))) (q (q (w 0x88418880311511 0x247c17a813f176a 0x88427b8cec833f 0x19740cf832d0842) (w 0xbd4059891f0962 0x34ec4bd40b39196 0x20bc27b891f033f 0x1c0c47c428d801a)) (q (w 0x7d44958cc50fb2 0x7942a3830d03a6 0xb7e006882f0762 0x21a41d8c1050acd) (w 0x24d4006882f05be 0x67c48f84b11332 0x3c4110884d051a 0x2620cfc00d105e)))) (q (q (q (w 0x203402b8b650052 0xdd469d8067029e 0x2f040da8105155e 0x794434800d105e) (w 0x226418783111492 0x96a04cc9590166 0x67c07d814f9a76 0x20bc44c80b30132)) (q (w 0x286a04cc959001a 0x434434891f0aae 0x20bc18e8ba101f6 0xb9c43b838d001a) (w 0x2cc4ac80990c92 0x10bc2aa8c248133 0x134429283e50016 0x1b427b875f099e))) (q (q (w 0x1954324800d105e 0x1b1c1d3880c833f 0x344178535109a 0x20344ad8868851b) (w 0x1b41d3849f0a46 0xf945e08aaf11ba 0xa342698c93192a 0xa36110800d105e)) (q (w 0xa3429883f909a5 0x67c48f810d0442 0x1f5c3aa87d90daa 0x195417c87930cbe) (w 0x67e006882f0442 0x344178c8300a1 0x24ac66287d90e06 0x67c18881d30b12))))))) (q (q (q (q (q (q (w 0x2f8447c428d8442 0x19642838c8a85bf 0x2032208c30f06ce 0x3441781c10d8e) (w 0x247c0868bc51782 0x1b416f89350822 0xa343c98c63096a 0xc440e9800d105e)) (q (w 0x256404c819f061e 0xa3611088990166 0x10464628b9b17e1 0x203443482d9181d) (w 0x1d82209c1c1036a 0x21a40b986591832 0x43408286b5123e 0x24d4209841101f6))) (q (q (w 0x163c2c6814305be 0x134c22483e50b22 0xc5c2c48793096a 0xd9c5e0800d105e) (w 0x2abc18881d306ea 0x256404c819f061e 0xa3411088990166 0x2f14086891e8287)) (q (w 0x2d4c0188413179a 0x20bc0a187e318c6 0xd9c5e08311001a 0x2640cf830f155e) (w 0x88444c80b312b2 0x34417806d051a 0x21fc00741439132 0x155c0d8419f910e)))) (q (q (q (w 0x3ec0828869014a 0x74c1868aaf029e 0x192432c893505be 0x2cc006882f1132) (w 0x8860a1809912b2 0x155c4348105029d 0x226427b822119ce 0x2564059800d105e)) (q (w 0x21a20a1c4b10286 0x4345e281b50cc2 0x2264006882f00da 0x2cc0a1891f12b2) (w 0xc3c17b84568167 0x2cc5e0884d01e2 0x175463440998132 0xb9440640b38aee))) (q (q (w 0x53e27b88148287 0x19a4177839d0671 0xa362bb8b828443 0x282a16fc87d172d) (w 0x47416f84b30ce2 0x15dc541828d0aee 0xa366ca84930bae 0x244a178c2f10e41)) (q (w 0x355219cc91f0fca 0x20e2208ccf90e32 0x9cc4c944138a42 0x3fc084872b0d76) (w 0x210c4d787d9073a 0x5c2224c2090cbe 0x2af415241718aa6 0xe7c14f8611041a))))) (q (q (q (q (w 0xccc14c825c853f 0x6aa12ec31f063a 0x1a2a0d5c1af0932 0xce4152c1c90236) (w 0x248408d89148667 0x210408d883e88b7 0x11d634d884e88d3 0xc9a242c6790069)) (q (w 0x302246c047008a 0xa0c2e0449985ca 0x87c1e881e909b3 0x7a617085d917ba) (w 0xd2283cbf50069 0x1d2c31c45238dea 0x1f4a2a3c5d50bf2 0xda45724567827a))) (q (q (w 0x2622c4c2d10f56 0x26648f83390136 0x72204dc00d105d 0xec48b458d8076) (w 0xfee1fd800a8b1f 0x15ba2c8ca2f0989 0x1acc0a8462b8956 0x76c4dc83088cd3)) (q (w 0x14e404881a48cf3 0x2460b8800b1b02 0x69641f80ed16e5 0x75428e85170109) (w 0x96c0d987450d9a 0x2e43f2831707aa 0x86c2f64085821a 0x145e145860a8367)))) (q (q (q (w 0x147610d82cb0491 0xf5418e82f10641 0x12cc0ff42f1862e 0xc3e187803483ff) (w 0xf82305c3eb1115 0x117c6af468b8016 0x235222fcb9501e6 0xd6a35ac8d30172)) (q (w 0x3c345435b868a 0x83e29f820e8d17 0x14fe39486d30299 0x414671895504b5) (w 0xb2c3b6851c8d87 0x33e2165c25f0436 0x6d44bf451d9966 0x2e454b87e48dcb))) (q (q (w 0xdd61ba80348dd7 0x9e2376c2a10999 0x1d8426646f58be6 0x1c6609581588e1b) (w 0xd2390c2e51171 0x18c0a6473196ce 0x1d2608282028e8b 0x1d3666c898109b5)) (q (w 0x1aec31f857f0609 0xc163e889850fb2 0x15fe44887890469 0x1d7e0608c3100fd) (w 0xd23b5c76b0069 0x21cc2a540f181e2 0x12a44ee476d8be6 0x22640a9876c8efb)))))) (q (q (q (q (q (w 0x1db644b889b0d36 0xba447385bf039d 0xddc1b580350f56 0x14dc2ff868d0696) (w 0x2dea1bbc7eb1106 0x1f444c284c30a2a 0x15542bf877f8cbe 0xd2c3cd881c8aff)) (q (w 0xc1430588e70fa2 0x223c11a82e90cbe 0x149c4d28c3d006a 0xddc2bf854b0cda) (w 0x1a7c44287eb1106 0x225c3b684f71116 0x226401d888d1136 0xd21bbc8971c0e))) (q (q (w 0x175431c42f985f2 0xdfe1bf80348a97 0xd20f3c1e70069 0xc4401a430d861a) (w 0x7ce0f980348623 0xd2197c32f0069 0xdcc01a436786ce 0x3ae075803486e7)) (q (w 0xd2189c3130069 0x25b401a4315862a 0x3d617f80f48aff 0x3e2076c0ed0069) (w 0x35c01a40f985fe 0x37e06f803481af 0xd2073c0e70069 0x7b401a40f381e6)))) (q (q (q (w 0xbd617a803483db 0xd21c5c2ff0715 0xdb401a42f785ee 0xdbe1b7803486db) (w 0xd20f7c1ef0069 0x7dc01a41f583ea 0x7e617f81f883ef 0xd21c1c3830069)) (q (w 0x26c401a43818702 0x1db651880348c17 0xd221dc43b0069 0x2b8c01a478b941e) (w 0x1ea657b80348f43 0xd235ec6bd0069 0x2c6401a47d3936e 0x205658880348ff3))) (q (q (w 0xd2363c6c70069 0x2bd401a481795e6 0x20de17f8b36903b 0xd241ccb7f0069) (w 0x240401a416d82da 0x21065768034907b 0xd2429cb510069 0x2e8c01a47e38fc6)) (q (w 0x21fe5e0803490e7 0xd2440cbb10069 0x1e7c01a47158e2a 0x220e63e80348f3f) (w 0xd2443ccbb0069 0x324401a488b93c2 0x223e4d28034911b 0xd206ac0d50069))))) (q (q (q (q (w 0x15d401a489198fe 0x225668180348aeb 0xd244dc9a90069 0x14bc01a489d93aa) (w 0x227e6ba80348a5f 0xd2452cc550069 0x2e6401a48a9981a 0x22ce17f8d489163)) (q (w 0xd245acdbd0069 0x1afc01a48b9948e 0xe961d280348d7f 0xd2210c4210069) (w 0xe2401a48c59646 0x23564cf80348713 0xd2475cc650069 0x1b2401a49019956))) (q (q (w 0x245e58180348d93 0xd202fc05f0069 0xbfc34145bb8b76 0x37617f80dc8d07) (w 0xd22a4c5490069 0x1d8c01a430b8616 0x198633080348ec7 0x10d20b2c2ff02c9)) (q (w 0x32401a443585fe 0x160e2c180348193 0xd23cac7950069 0xa6c01a46c58d8a) (w 0x11fe23f80348537 0xd209dc2ff0275 0x25dc01a44398872 0xa0614080349233)))) (q (q (q (w 0xd2490c9e90069 0x11cc01a400d801a 0x143e287803488e7 0xd204dc09b0069) (w 0x26401a48a7914e 0x6960d280348133 0xd2059c0b30069 0xbfc165403588be)) (q (w 0xbfe1f984c48597 0x251a1f9c1c91239 0x317a00ec91d003a 0x42402c445f9166) (w 0x4e4099879680b3 0xc241488d249167 0x25560348d54929f 0xba418f882b16d1))) (q (q (w 0x25960e9857a9057 0x17ec31c84630b35 0xc7e29f831e88c7 0x754502839d1055) (w 0x254c38088f903b2 0x103a1cec7170e3a 0xc4a207c00f0016 0x5e21b6c2f706da)) (q (w 0x12c438641798a12 0x256c129470d89ee 0x84627e82109057 0x1efa4adcb13128d) (w 0x1c6c3c942d585aa 0x1efe58288ca8e37 0x1e9418d863f1725 0x25b63ec87cf0e56))))))))) (q (q (q (q (q (q (q (q (w 0x25de01d86a11225 0x11ac32785c50625 0x8cc4cb8ae70af6 0x293c6798c169303) (w 0x3643c9498398f6 0x2a041938a150452 0x2b64227822d1196 0x20bc27e8129064e)) (q (w 0xec48988691196 0x247c29688ca931f 0x1a8a4c8c91310d2 0x1fac46988570a5a) (w 0x122c4df84008a5b 0x14cc52786b902a6 0x22fc45b84f7182e 0x10064c8852d117a))) (q (q (w 0x1cd2296c2bf12b1 0x238415f898f078e 0xafe200803b1196 0x232c15f8b2f12b1) (w 0x100401d88e110d2 0x100605c87e4857f 0x2d1431d85670649 0xc962ab813d0cba)) (q (w 0x262c1e3c3c7105d 0x36bc1e345678672 0x14b419288990ace 0x238443488cb0cba) (w 0x854192c4bd0672 0xbec1954215857e 0x1ad409e865d023a 0x14b64c388b6878f)))) (q (q (q (w 0x36a427a84950815 0xf1c300852d0caa 0x4f42ab81b10cba 0x12f419288b70d6a) (w 0xa6415f821510ae 0xe5c1d1839f052a 0x2dc210ac38d0522 0x34f456486cf0b02)) (q (w 0x199a14ac1b51a66 0x286c3b880cb1662 0x196427b84b119ce 0x293c33340cb91be) (w 0x32e47188df0196 0x2e5c101862b0ff9 0x382a101c8df10ae 0x10bc1f28299982e))) (q (q (w 0x1b45a487d70eaa 0x237c47188850856 0x13dc07d84f10806 0x237a15fc6590962) (w 0x1ff214cc8e30532 0x10bc02b80690556 0xf941fc82a108de 0x197c3eb87550532)) (q (w 0xafc14688d70b9a 0x13c44cc88b70806 0x215c32c80fb020a 0x24c42a88b970aae) (w 0xa3646f84b109ee 0x2e5c29885570405 0x12c427b89310aa2 0xb7c46b4203851a))))) (q (q (q (q (w 0x154410188df0b9a 0x32c25884f71262 0xd0c61e88e08197 0x1bc419883b70d36) (w 0x15dc57f81b309d2 0x238c2ab88df0cb2 0x8c453e88b70bb2 0xb8c0e786668367)) (q (w 0x47e2ec88df023e 0xd2c34185cf0529 0x17fc346883b1b52 0x235c33389e5041e) (w 0x22dc25485d90366 0x2e5c08f895714fa 0x155c42b85550aa2 0x237c06588d311c6))) (q (q (w 0x14dc333411f8462 0x2e5c47188df023e 0x382a08fc5550aa2 0x2e5c47188df0a6e) (w 0xc2a0d9c5550aa2 0x1a6c47081cf059a 0x237c2ec811f0366 0x15542a88b9711c6)) (q (w 0x18341698634823f 0x18f434c830b0bfe 0x1fa4255831d19c6 0x1f3c20587fd0e56) (w 0x197c47080670fb2 0xe84082869b1a76 0x10ac46f41b391c6 0xaec0e788e08407)))) (q (q (q (w 0x22241008b810d36 0x40c2f3420f91be 0x17ec2cd825b03a6 0x10bc46b83e507da) (w 0x3141078403138e 0x167446784190f22 0x1d543ec87030daa 0x1b4471865f0fae)) (q (w 0x2e5c10181b3116e 0x15542ab88570aa2 0x237c06588d30a86 0x1a1a062c11f110a) (w 0x161447085f10816 0x15dc46b8a1f0d36 0x1f443cd864b0ae2 0x179a146c8df0cbe))) (q (q (w 0x96c0e9810301fa 0x235c1f285fb0b36 0x100c00a89c7085e 0x1674467820f018a) (w 0x1d543ec87030daa 0xa34036865f0fae 0x15445cb81b3116e 0x237c2a1855710ae)) (q (w 0x238c08f88850406 0x31606588d30aaa 0x261406285d51569 0x47c101865f0fa2) (w 0x31646f80cb11a6 0x32e20185a51839 0x25b207ec6490621 0x11a4425411f8412)))))) (q (q (q (q (q (w 0x18341d186988367 0xb6c44b86310fbe 0x14142f885d504d6 0x198c07d843704d2) (w 0x135c4a38aad1b26 0x1dcc35d88fb1272 0x2a5c3b487e912a2 0x24cc20083610a42)) (q (w 0x2a5c3b489511296 0x2aac20089b31096 0x7a459e4203890a 0x148426388970982) (w 0x10041f589b31096 0x24a424289470a9a 0x7a608d88c90406 0x1f4255808f0b15))) (q (q (w 0x335c05788791002 0x12e427d818302b6 0xbf4399826104be 0x664098865d11fa) (w 0x80c27d89d28407 0x4c427d8ad88407 0x12bc3af42038406 0x2324101891c841f)) (q (w 0xba409341e983d2 0x17cc630856e8407 0xa3617b885084c3 0x1a2a14ac2f9061d) (w 0x15214cc4b50966 0x37c188405380a6 0xa8646886bc80ab 0x88a155c03b1239)))) (q (q (q (w 0x27c11340c7818e 0x88e129882b059e 0x3662102c20518cd 0x32414040418082) (w 0xafe27d88da844f 0x13ac2b286770e45 0x1a7420042cf8c9a 0x281401e896885a7)) (q (w 0xbf61c1868c85bf 0x47c4c08423175d 0x12c41382091bbe 0x1f642fc872b0e06) (w 0x174c1f5865f104a 0x12f41f288190742 0xddc2e9859e864b 0x6d40368386872f))) (q (q (w 0x9ca192c377064a 0x25a416f8351021e 0x9ce1d0894d1326 0x204a16fc7eb0649) (w 0x23c2192c2df0f76 0x201c302827d1612 0x68634b81a107a6 0xdec4a687fb0d5d)) (q (w 0x1fac0d0834b06d6 0x18140fa83348343 0x1ba42248a6a84fb 0x3fc2a386a510c2) (w 0x218c42f84af00b2 0x5343f587f710aa 0x8cc13e81e480b3 0xcd64e48cae84fb))))) (q (q (q (q (w 0x201c3a5827d079d 0xfac1f28233066a 0x1aec02c85570342 0x7043ec86d50e06) (w 0xfac1f686210cbe 0xf941bb806d0ba6 0x16619282df07ae 0x9720d0c5371375)) (q (w 0x239c3ec81b50e56 0x41432f88f30b3e 0x2e40e4425d85d2 0x2e605c891d04fb) (w 0x163216fc5330915 0x13dc15582df09ee 0x2ac2c642df85be 0x204402c84c4864b))) (q (q (w 0xb7c2d888210f6a 0x20c419287d1130a 0x147c4cd4059864a 0xd441ae84c30a32) (w 0xc5c1ea8811129a 0x26143ec86bb1052 0x78c1a8c65f0fa2 0xba414f8aa7104a)) (q (w 0x26143ec872b08f2 0x1f543e787a50fa2 0x208432f883100b2 0xd420f1c32505be) (w 0x804276831b042a 0x175c2d985b90c3a 0xba433a88250aee 0x197c3ec872b08f2)))) (q (q (q (w 0x209c32c8415154e 0x261402c883103c6 0x16c4410865f0fa2 0x209a02cc2df064a) (w 0x17342e388250f12 0xb7c19285b100b2 0x2e43474059905a 0x16616f80590156)) (q (w 0x1e20f1c2df0dcd 0x6ec425880b0a76 0x219a03cc957036a 0x251c03c82158f76) (w 0x1e602c81e30aaa 0xdda0f1c2df0551 0x1aec17481e31b4a 0x1e42e6865f0fb2))) (q (q (w 0xa7e671891483c7 0x197c3ec872b03c6 0xb7c03c80590b9a 0x19d44b8826283c7) (w 0x242a131c2df03c6 0x23b42e381d30f86 0x19d4131883f04ba 0x243403c80590776)) (q (w 0x16616f81e31212 0xb7c02c87bb10b5 0x1d2c41a83d280b3 0x1dfa0f1c4a30bf2) (w 0x1e402c827d0aaa 0xa4c30b8b1a80b3 0x164131c5bf0722 0x73a02cc07903c6))))))) (q (q (q (q (q (q (w 0xb2c10940798526 0x17345ea852703c7 0x174c1bb82e1039e 0x73c05d80590b7e) (w 0x16fc2e9837705c2 0xe441ed87b88177 0x16417081cf0176 0x174c1bb85c70b7e)) (q (w 0x36e06d858e8177 0x54c06e80790e25 0x36c0558c1709ee 0x174c2e683770176) (w 0xdda03cc5bf00b2 0x174434389330e5a 0x24a461382870b86 0x13dc0a980dd1002))) (q (q (w 0x2ac2998c17149e 0x149c0f189328177 0x16403c85c31002 0xddc2df82e1039e) (w 0x36e03c89290ba2 0x19b40e783fb07fd 0x3184343874b018e 0x2ec2df80db0bf2)) (q (w 0x1e4155805900f2 0x2ee2a8880080f3 0x212c40588711312 0x1644ab81b50376) (w 0x85415580ab105a 0x107c34640c7928e 0x1f6435d85370bfe 0x36e06380790cbe)))) (q (q (q (w 0x20843bb829f10b5 0xc142c240dd9a1a 0x1f443cd885f07d6 0x84e2f0892483c7) (w 0x265c2f881e304ba 0x1e6c1dd86750d1a 0x1aec4a6834b0fa2 0x31c03c865f0fb2)) (q (w 0x16b412e840e83c7 0xeec33a81e30a4e 0x78e063807900b2 0xf941f5857b0f19) (w 0x13240058011001e 0x28fa10ac5150a4e 0x5dc346856b0c5a 0x74c0f18557042a))) (q (q (w 0x1644a689930696 0x1f444c287d90d76 0x5de06380790cbe 0x19b461e8aa71049) (w 0x1640bb8d290a4e 0x1e432f87d1130a 0x36c06e827d018e 0x16432f87d90e56)) (q (w 0x31c19280c700f2 0xdf400880f480f3 0x260c0a78b31127e 0x228c52784b109ee) (w 0x31c03c803b0392 0xfac494405980b2 0x14dc233868c80f3 0x2104075868e818f))))) (q (q (q (q (w 0x36e02c80ab0172 0xddc2df85bb134d 0x96c1bb40dd8ba6 0x36c69d89011042) (w 0x164119891101ba 0x4143ca885a81bb 0x16406d882101ba 0x260c01d83f281bb)) (q (w 0x37606e80590466 0x190c2aa8931059d 0x38c41640f58c9a 0x86416041779252) (w 0x2c00883df0ee2 0x193407a85ff033e 0xc5c447868d0c86 0x54c02c80db0466))) (q (q (w 0x24040da839681eb 0x31840b58d29081e 0x54c06d80590aaa 0x67e07a85370a76) (w 0x2c00881411b61 0x14dc0cf85f3001e 0xc5c06d815301ea 0x1fcc2e980cc8283)) (q (w 0x31840b58d290f8e 0x24042f984af06ee 0x36c02c8141159a 0x3d429b853b02a6) (w 0x5065c5886681eb 0x24020b5c82d1096 0x2e9427a419f80b2 0x193407688010912)))) (q (q (q (w 0x14bc063856b0c86 0x155c29d860b00be 0x6ec0e088671096 0x20b4036823302ee) (w 0x16444e405f86ee 0x1641198996818f 0x7dc5d2816a82ef 0x193434084f50b32)) (q (w 0x2b9c32185150c96 0x24cc4b288f882d7 0x13241f2816b082a 0x5dc28a855f18c2) (w 0x1b3c36889850e02 0x31c42581c102a2 0x20b403680f50466 0x67c405805f06ee))) (q (q (w 0x17e02c80db01ba 0x10fc00f80a30239 0x7d40158438803f 0x192c33782d9003e) (w 0x50200fc2330d12 0x7c30283cd03ca 0x15ac28a853b1096 0x12f41198555094a)) (q (w 0x17c06d882d01ba 0x31844cb401f80b2 0x1b2402c8233003e 0x1f4200fc19f00b2) (w 0x174c06e865f0c52 0xae00f819f06ee 0x265c2ff8aa717a9 0x8cc346888f0cda)))))) (q (q (q (q (q (w 0x1f444c280590056 0xddc2e980dd0cbe 0x14f200fc01f033e 0x37200fc01f0056) (w 0x134a00fc01f0172 0x1cc447e402b8532 0xbd4332843b11aa 0x3b441e4059921e)) (q (w 0x206a02cc059002e 0x23ac1bb405f85e6 0x2e62e1854e8147 0x31e07f81090d49) (w 0x299c0a680370e85 0x96437486ef018e 0x31e27d8d6a806f 0x13e40758b411805))) (q (q (w 0x35206ec3f30962 0xf741ba836702f2 0x1c643d4889b111a 0x317a06ac0eb09f2) (w 0x37207ac4f901d6 0x1ea407a80d507fa 0x9441bb40d587e6 0xc741c68a2481bb)) (q (w 0x233432f87d90e56 0x1f443f0867f0c7a 0x16645d540f58cbe 0x207434d80f50be2) (w 0x174c32f87d1130a 0x3d4290847481eb 0xd8c40a892881eb 0xc7417882e70c7e)))) (q (q (q (w 0x24a207fc939002a 0x4262df85d10b2e 0x1f7421685d500f1 0xad455186310806) (w 0x2bf41e8849f0f0e 0x1d4c33f85f10f56 0x3fc39287270fc2 0x198c1d085210212)) (q (w 0x251c433884b1192 0x9402b837701ea 0xd9c1ba834b103a 0x8c07e87a104a6) (w 0x3d634d891080f3 0x3ec03c80ff922a 0x5640ae800d0e32 0x31c42084fb1886))) (q (q (w 0x1e606a83f301ce 0x23f2063c69b0019 0x13ec44f800d0eca 0xdd418a41098156) (w 0xfcc03c81088283 0x171c08f865e80f3 0x19540e9830c8213 0x5541bb8999047a)) (q (w 0x5ae097805700e2 0xdda0bbc2e106ed 0x11c457e417983de 0x67e12987870ade) (w 0x24a20f1c2d107a5 0x16fc2e8848f15fe 0x1bf44c287d283eb 0x7d418681d3047a))))) (q (q (q (q (w 0x47415d847105ee 0x78c3c583d30ade 0x15c22789110f0e 0x3c0cf83770092) (w 0x1c469785510aaa 0x3462f812f02b6 0x24da0fac0ab09f6 0x1a6c5f08a9102d6)) (q (w 0x2334038837700ae 0xf4c15d85d30d36 0x1554007819f06ee 0x274c0388d2f0aa2) (w 0x3462f812f02b6 0x1e40fa80ab09f6 0xa5203cc3f301aa 0x4c43fc40d581ae))) (q (q (w 0xc54146830e825f 0xb444a891482d7 0x1d8425281ca833f 0x22540fe84d119b6) (w 0x67a0e5c8a51232 0x8cc006819f81ea 0x7608d801c83eb 0x1b1c15981cb03ea)) (q (w 0x214c068825305b2 0xdd403c84d7028a 0x317c0b5836706e6 0x6a41e840d182b2) (w 0x564068886f05ca 0x6a626b801c81a3 0x3d422d41cb80f2 0x13f43cf81cb1222)))) (q (q (q (w 0x3403c84d701a2 0x32068c16b0466 0x3d60b5823301fe 0x13f42878c5f00f9) (w 0x7407a41cb9af6 0x3440e5807909ae 0x1ab40d4401d8cc2 0x34603c836706e6)) (q (w 0x904129875907a1 0xdcc11981ef0486 0x72e64f825281eb 0x51442988b1033d) (w 0x8cc006807909ae 0x72c12283d103ca 0x317c0ae815901ea 0x5ac00e80d106e6))) (q (q (w 0x3d427e80fe81eb 0x5ac119800d01a2 0x31a00ec485003a 0x46c24288bd01b6) (w 0x116c00e80eb00f2 0x1e400e80eb09ae 0x1ac5198772818f 0x12140d440d18dd6)) (q (w 0x7403c89950cc2 0x1724001401d818e 0x1c603883768007 0x1f3203cc53904c9) (w 0xe845af40c793a6 0x3d6072821081b7 0x31aa07fc9e306ed 0x6e43fb41198232)))))))) (q (q (q (q (q (q (q (w 0x46c4334145838a 0x21620b5c85d10b6 0x39c06b80130372 0x6cc0dc816a833f) (w 0x1fda0b5c4fd09f6 0x20cc42c81c500e6 0x4c03987f48397 0x48c0e581b9037e)) (q (w 0x4e0ac8c5f02ba 0x248403781450365 0x67c280844f02b6 0x4e0b5801301d6) (w 0x2014405811b1005 0x3ac0d981c500e7 0x1bc24683b50712 0x29c1dd827905ea))) (q (q (w 0x46c1f9406f8026 0x251c3738b12828b 0x26520a2c14502bb 0x3ac0a2890712ee) (w 0x29c13c806f02ae 0x229a037c0130252 0x15d427d88fd0236 0x55c0ad80e701ae)) (q (w 0x46c40040a78252 0x111c16a844d114e 0x35c0aa85750882 0x5160a3831701ce) (w 0x13f40aac69f08b5 0x13ec27e815d09f6 0x1bc0538145168e 0xe944eb40138026)))) (q (q (q (w 0xe9400685ef0026 0x6f4179800d8026 0x4c34f886a8027 0x2f4409c8c508027) (w 0x202426980fd076a 0xbd429a80f10e2a 0x197400981550c8e 0x4e4583884480df)) (q (w 0xdfc045857f0f1e 0x63a053c2f503e6 0x3f604387a10346 0x51607e8c210875) (w 0x4cc0d2878f010e 0x29c63c832f0272 0x51419740a782fa 0x3b40f9808718f2))) (q (q (w 0x1e5c02388448267 0x31e421d808b11aa 0x22cc197832d0ff2 0xbd4053811b0266) (w 0x1bc0098073095e 0xeec006805f038e 0x11c45489d6808f 0x2d243f98d4c808f)) (q (w 0x74c34a8285165a 0xf843b68377046a 0x220c55d88ab1426 0x31e41d9843b03e6) (w 0x248419787f90402 0x11c09e855702da 0x3417a801300de 0x85c153820e8027))))) (q (q (q (q (w 0x2f2023c09f0272 0x3b440a80870fc6 0x5c400b87cb00b2 0x11c19489c30c86) (w 0x11e17a83b5013e 0x10ec00b80ed01f9 0x6f44164047808e 0x4c023806f90ce)) (q (w 0x344164047801a 0x71c40540738026 0x4c023808780e6 0x21e0098086808f) (w 0x1234456808d1089 0x2740ce8c7901a6 0x234400408b895e 0x191c11681711842))) (q (q (w 0xc9c2f580590c86 0x22c257832f118a 0x7cc46a88fc80b3 0x1641da8c790876) (w 0x1cc0de88670116 0x4e0098047010e 0x11e42581c31059 0x11c02f81c31bd5)) (q (w 0x3600680130776 0x4e29d860105f9 0x233402cc87719b1 0x1ce53a837680bf) (w 0x21e27e87f114f5 0x1ec2045c7750f21 0x1e4a053c7eb003e 0x1c6c3cb40bd8076)))) (q (q (q (w 0x29c04540bd817a 0x110422688010f26 0x12bc24c408b888e 0x34e21f887c814f) (w 0xbf207ec4ad0e41 0xbd4162411b8a76 0x13e30c804e8267 0x20aa09cc3750445)) (q (w 0xecc23d414586ea 0x55e339840082ab 0xdda0aec6850541 0x79c1bb416b85ae) (w 0x5c62ed837682db 0xdda0c7c5d906ed 0xb341bb419d85c6 0x1de03b8376833f))) (q (q (w 0xdda03ac07506ed 0x85c1bb41a383da 0x71610d8376834b 0xdda0e3c21f06ed) (w 0x7c41bb41cb83d6 0x7ae10e837683cf 0xdda0f6c24906ed 0x93c1bb41ef848e)) (q (w 0x7ce125837683e3 0x8b20fac2310455 0x8c40fe420f8462 0x7e611881f883fb) (w 0x1fa03ec23100f9 0x1d94045407f8462 0xbbc164408b91fa 0x1cac3a48a6317ca)))))) (q (q (q (q (q (w 0x7c2108c65f0fb2 0xcec1c5421582ee 0x8660e38326842f 0x86e15d89db02ed) (w 0x127c2b58515097d 0x1f444c283eb133a 0x87632f87d70eaa 0x1172092c1250c69)) (q (w 0x50c31b421f8ab2 0x21342518617074e 0x14c4292853515f2 0x50e29a89f511c2) (w 0x185c1728125094d 0xe9c57c85d5101a 0x213429885250286 0x532092cac30ad6))) (q (q (w 0x494257880d00d2 0x2ba449a886911c2 0x50e0868bc4824b 0x150c2a68d3b0249) (w 0x247c08689450802 0x100410f81248447 0x247a092c869123e 0x35e448f416782ce)) (q (w 0x71c0c781f2843f 0x2d744b1834c8457 0x8c60bb89ce845b 0x8a60f582290c65) (w 0x8d60b581cb03e5 0xbec02985c1139d 0x25242f68235023a 0x174c32d85770092)))) (q (q (q (w 0x8a45ae834d045a 0x47417d832c80a7 0x196c2bb85ed046a 0x79c11881f28453) (w 0x79e4a48229176a 0x942cd862503d9 0x7b2114cbb50046 0x8c60bb82690396)) (q (w 0x8d601189b50115 0x79c114823113cd 0x15dc2da84930836 0xd3411685d30cb6) (w 0x18ec4f341e796ba 0x21a44658655128a 0x8b61d789e68453 0x2382118c553035d))) (q (q (w 0x213431081c307a2 0x1d43c98809045a 0x2fc04e89450672 0x1fa03ac0c300ae) (w 0x24aa004c1470012 0x197c3e883370bf6 0x94c4e741c38be2 0x25141a489490386)) (q (w 0x14c40d3856a8387 0x2246b381c30672 0x2405e80250042 0x31e404e83390a62) (w 0x2604f811d05f6 0x154c0ba86710a25 0x2414c8af90a4a 0x28404f8339023a))))) (q (q (q (q (w 0xa6414580888013 0x27e17a88b50626 0xbac1058a5b0bcd 0x37dc53b81db05da) (w 0xa3c2cc834b1256 0x9ac48f88ff127a 0x24ac303802a817b 0x254405e85f1066e)) (q (w 0x1f443e787030d76 0x363404f865f0fb2 0x5401180250042 0x30c02b8339062e) (w 0x1d4004814700fe 0x28404e89450186 0x2fc05089c1017e 0x14c0f340098672))) (q (q (w 0x5ac0cf811c802b 0xae2aa80ba8043 0x14e2fd83f70b35 0x18e203ac4b110d9) (w 0x1a8446c807f82ee 0x34c2fd8481069a 0xfdc03a84430952 0x174c2e385bf0a62)) (q (w 0x27e22180d2813b 0x2194405819d0c71 0xc2438f86d30177 0x12a441688df06b2) (w 0x192c343894500fe 0x17ec0e981790cae 0x24cc2e584a900a6 0x10fc2df809d013e)))) (q (q (q (w 0x1fe27e85310886 0x2760bb81710c71 0x2f64a88a93128d 0x69e25485fb0139) (w 0xa40fc85070129 0x62c6df84568053 0x36340138095031a 0x9e2e080290b32)) (q (w 0x15c44aa87ad0b4d 0x18d442585990c1a 0x9c16d8093050a 0x1fc40584a908ee) (w 0x69c4b088c90812 0x247449984fd105a 0x17ec29883f700ea 0xcc441b820e804f))) (q (q (w 0x12140b283cf0276 0x19143298d8d05ca 0xa63f584fd0b32 0x170401481f90909) (w 0x22423b808d011e 0x23242fd80270956 0x1d448e81a712c2 0x13f4416853107ee)) (q (w 0xec4ad40279266 0x14c41fb8075123a 0x16f2013c02711be 0x10c05f4029855e) (w 0x27c01340438186 0x5e0778016804f 0x21a203fc0f10281 0x155c45040898d52))))))) (q (q (q (q (w 0x1de03b8736811b 0x37540ad812d0115 0x24e0918444811f 0x256047848d0115) (w 0x27e04780710115 0x44400080650bbd 0x33b462c40018de6 0x4c432e83271b5e)) (q (w 0x244c06388ca80cb 0xf42f3412d905e 0x7840a682ed1b96 0x1aec36a81db1b4a) (w 0x29dc03687d10f36 0xca201ec7d90e06 0x32340b24141841e 0x1c6038815a82cb))) (q (q (w 0xc52047c267011d 0x7c2073c0e70346 0x36220c5c1c7031e 0x9fc0f6418d86a6) (w 0x122433d41c38652 0x79e19184f483c3 0xdcc12981a50265 0x302c2148ba88267)) (q (w 0x265a105c5730172 0x17542fc85a10c12 0x10542d9422d8e96 0x79a11ecb9d0f0a) (w 0x7142f641e183c2 0x82451c41e7831e 0x1f3c3d287d90e56 0x3c008808a8483)))) (q (w 0x14dc293800b8016 0x29140e781cc801f 0xcfc32580210b26 0x5c42fc8997187a) (w 0x18241b8865e8023 0x4428a8b890fa2 0xe6c69f122a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,540425229171120850173548098840799606022175),(1,544992185599828009),(2,229254953140309),(4,343040186924387554483210459249769632825369),(5,14631420108),(6,100609676443681),(7,16980353230),(8,1139536614571802664),(9,139099832033332),(10,76170886749221838834835561),(11,64382052118968643798343800),(12,544992736295223381),(13,490938544308133925),(14,12953264180),(15,16980123703),(16,12483698728),(19,1031443625975324792),(20,74357719596934552016511119),(21,122609976574072),(22,11073994836),(23,8560320698774942154901),(26,990910679572586548),(27,3457034780173342088984608394273604441290776580),(28,11953940565911451246596),(29,2072663),(30,62642019494304203571174653939576807449),(32,262464748901864310168371920935),(33,936845489248239751),(35,702645112807104545),(37,129757876101316),(39,8523427190833897922695),(40,10921017453581997211673),(41,1044961021927202980),(42,959364588171845684),(44,36573843245363281145356313),(45,15090697696477651927065),(46,1261043631738003478),(47,450648259927776755169659969561),(48,123622995624126564679286809),(50,8486475169636157939865),(51,10330361345906179227665),(55,711652312061845537),(56,972861642218987560),(57,106113543675944),(58,120960709206212),(59,117108257103912),(60,118211258589337),(62,648593671881523241),(63,959372834509135924),(64,1932092074602209302),(65,1207024624592855044),(66,32039744336092707045056537),(67,8080633276020989206681),(68,9298149923279095169054),(69,9798992004),(70,7932969240991861260438),(71,972894629782560904),(72,619033495848994622512118792325),(73,972894629782560915),(74,7969849224387309486212),(76,9298122889581065871412),(77,138546787024920),(78,1062975420101042216),(79,7969817682696773599272),(81,1031427681042202664),(83,106112604029064),(85,139102650900633),(89,127008962355252),(91,23958691925),(92,1603340847884836949),(93,693317757183396281963602313241),(94,15237551093470061649945),(98,8523400182981101879321),(99,8486475169637701443737),(100,127008962437172),(101,6288096687799387399363561903341623),(102,4464580456143554486280),(103,9335160511064878801074),(104,257517825444098403218844000273),(105,1040457422635442381),(106,103364361871412),(107,84122639949876),(109,4685864840878847598623),(110,1044931881580167208),(111,117107988783156),(112,227059285344343),(113,454910293756289032),(115,846760851511083048),(117,117108257234996),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,14295474329),(123,121509860581496),(124,7822122130718134927413),(126,923344037020311688),(127,12953567272),(132,4464575975086398824489),(136,14648255077280829923332),(137,96716463925149484414402589),(139,120960574939289),(140,1860038328989442079),(141,139104059891764),(142,12483674284),(143,113945095885355379990126633),(144,12545173217911314751541),(146,25579088838501419901469223519719403110724597391382),(147,562996686222671901),(150,623991301004421281664473677848),(151,9076766458802043297844),(153,9076667382909312073768),(154,8523395679932774604932),(156,66800826248541567678816308),(157,702645114753835061),(160,609136019573621941037566050345),(161,36573843357953270420283400),(162,62871669760841433184608308),(165,8818480512723286368396),(167,14698602709),(169,139102919524567),(170,609128765908023778373759320208),(171,3210116305033109938201),(174,76473118375285377283366964),(176,71939646596776407676010630),(178,4462664967283387007182228157538357),(179,623986461906518564225799348249),(180,389329884951174371177438964367626783047694),(181,11879686184),(182,95118829191208),(184,15638241320),(187,12953460776),(188,125905154768936),(189,116010960257179),(191,12101609091893540757529),(193,1108005919353659542),(194,122609573552248),(197,1040432131048800296),(198,169333179768885),(199,15638257704),(200,990906280922308728),(202,66498447197157976588894352),(205,3210012724991399206937),(206,11879456808),(207,11879702568),(208,16980222140),(209,90718635196456),(210,100617059360808),(211,125907840278568),(212,819742003868393557),(213,932349587141902486),(217,117661972529180),(219,968387732627185817),(225,609136623999638260204197675048),(226,127005338427432),(227,127005875298344),(228,14362288214),(229,125905692565544),(230,9335083942168054210600),(232,108206203155103788065808425),(240,609137833884810180351634047126),(241,12953551023),(242,106115691282591),(243,1108012517094187048),(244,7121132329171276972063),(245,100616522227752),(246,1044931881714614312),(247,792724804889280552),(248,1044931881714384936),(249,8560081975006121230376),(250,819750800901324841),(251,125905155432500),(252,774709854475821097),(253,4464598511778985189461),(254,1026915284114505769),(255,986407079945412756),(257,562996686356914205),(258,51177428028172845766521490408034508806),(259,188022327484495),(261,3992318007128340062201930750295545948561506370),(263,1035923583015108649),(264,20106723629172992364101927523747880985),(265,1603406818850963541),(266,1044941227563221032),(267,9298019304593834606645),(268,1040435979809374248),(269,10921341783677694550024),(270,67099847569107649196007449),(271,76170222400698066922094614),(272,15385156547615750807578),(273,343040185281366277900021572928108706930713),(275,71939794170730649237487668),(276,9298127403076297343006),(277,8523220017553651859496),(278,1139537714687410369),(279,1035927981531652233),(280,986392782670348438),(281,139101174472756),(282,7932924201697455186054),(283,1139527266909978678),(284,563009332753899549),(286,609136625549358439173298159742),(287,138553901129833),(288,113945317250806006073974825),(294,139103456428220),(297,106115557081140),(298,4686017987457581506591),(301,153934379556886),(304,1139529467410645112),(305,1026934527446949993),(308,1040437629076996246),(311,4685864846376405737503),(312,129757876101284),(313,51513832133292223737437421685742755869),(314,9335097462319832858797),(316,118211325714585),(317,824242854582845526),(319,12819341489),(320,589330793846625478553500041268),(331,106114684543133),(332,117112150016204),(333,76473007717344430653481012),(334,124807321936022),(338,117661972275321),(341,16980295800),(342,12953444519),(344,4827787959666002072814074915397640),(347,131402243891334),(351,999917328870596761),(352,1130522268155822230),(361,69824827531329),(366,9335079440773625299148),(376,767554863178799545422083964932),(378,12282388532),(379,12550823988),(380,12013690932),(383,186923755413509),(384,15436669071),(389,139102986289204),(390,103366039732276),(392,97867541938228),(393,846774597487591476),(394,103365100077108),(396,1031443076219510932),(399,2029367048981818032136),(401,1062972121566273712),(403,104465886920854),(407,1107989974219931700),(409,138552828133497),(410,186931876077653),(412,138552828133500),(418,1108009767241474203),(419,113260906021007),(423,9298230997419579277484),(426,1139514613868953628),(429,609134811717835086471494066354),(434,12953313341),(436,106115557081245),(438,842263300809064500),(439,139100906020916),(442,106115556941876),(444,12953551031),(448,139100905906228),(449,139100905775156),(450,131407546138844),(453,9298010295745312423989),(455,118757927395448),(457,12885926008),(461,981897982156128310),(462,51344007465686459956627028833080754201),(467,1261023840260243473),(469,139102986289309),(472,4464580470437608398873),(478,55531041890345),(479,9076667379609167405107),(481,1603336999258103813),(484,860291444891828382),(485,544992733543456821),(490,1491011),(492,36573806351875132920946713),(497,12101528030948404568089),(504,572004985123258399),(505,1753174),(506,127557309030589),(511,116561924366468),(512,8322211925),(518,27985223765),(520,37780887443024900887027720),(521,6715317473097865142326),(523,972895730904801415),(524,8560329705974398378119),(526,126457663250566),(527,169337474703413),(528,1107986123714625588),(530,454910293286502408),(538,4624924244112600370573806167687221),(539,4612235516961259692061),(542,15053020595190753755202),(548,21103948867122305534606380336213729305),(549,76170517971993845298725020),(552,117661972824128),(556,9335115476717939228741),(559,7969948288735704571957),(560,118761685885087),(561,1044961021390094500),(562,14899937485),(569,9076694401206528942132),(574,37783433354946639397535773),(575,9335083923479846879284),(577,8523251546600273862791),(578,12953509940),(579,154488296628246),(581,14765719759),(583,8707908164362255843521),(592,1824002384541089808),(605,74357461319992923332534415),(611,4612140928722553610269),(618,10330424396301230874632),(620,869299744128032933),(621,1387177408398270493),(624,12101532542244747419653),(633,981885336094474395),(641,106111328239644),(648,9298267022916855414939),(651,1135037413527748797),(654,37780887443024900887068680),(657,1139548157161881652),(660,9224371956382669447322),(661,544992732268199961),(670,14765711567),(671,170975736021000),(674,1540300898462031959),(676,139102986395700),(677,1062976521022079152),(685,9076784491345179041942),(689,9298185902040080097321),(700,15436906723),(705,1031430430359216180),(708,8117436684477735870612),(712,1531349229846044726),(721,4612068841440090988566),(731,1071984270166769830),(736,106115691372716),(738,116561924366485),(750,74357129233564151250870431),(753,1531309643669676117),(754,716156463525953656),(755,402911604467305548626650698080924291088388),(756,130857722978449),(757,932349587141869713),(758,9076843046387410395302),(759,8389591105),(761,14497276111),(762,12953313437),(763,1639378441399271468),(769,206716307038249),(772,1139537714687484116),(775,876598),(777,1648378493358686254),(778,74357645706351824906617007),(783,131407076245678),(784,544992731664162824),(785,1108012517295775942),(788,27986206805),(800,120960776331471),(816,12953313332),(820,382843353869525000),(821,107606942294677604379828265),(828,1878056573977665577),(833,7084410015748688412725),(843,106115489849489),(851,11437553313091718209561),(853,1787965337157812228),(855,106114684649631),(856,1823994134176776196),(857,18858287172),(859,869299193499730077),(861,3547445),(862,139100905914420),(863,9335183005420361007156),(865,4685720721841541341209),(866,9076662876008936013876),(869,106115490046097),(873,3514649),(874,3547417),(876,131407143190700),(877,3416349),(878,12101532530699875328017),(879,3547421),(880,4464580475935837626393),(881,3514655),(882,18135916674775370298499094),(883,139102583947384),(885,186922815889437),(886,68916889258320926755922052),(890,118761685508249),(892,972891331717488790),(895,257511175503594338563137994769),(896,3481897),(897,3547433),(898,68916815471344631917691028),(899,1783483730447679532),(900,1071984268623224977),(901,1819512527466643500),(902,8449599697538193727694),(903,106114683756605),(904,32039854998555396720312336),(913,1035947775090065607),(917,3547447),(919,11364333886019655467061),(920,103366039478324),(923,117108257128581),(926,9076816018191838306482),(930,153933305790469),(931,3252549),(932,4464580470437608366097),(934,37781219506949420338094105),(937,3481929),(938,3514697),(941,8523220018653901873302),(942,14610298737421724516418),(944,1031444175731146949),(945,1044961021926613044),(947,196269738541143),(949,118211795460148),(950,103366375276596),(956,609136625549164755797656281223),(957,106115624190109),(958,139103120851149),(960,4464580488029794443289),(961,1387144423049437213),(964,127008962699471),(965,12953428020),(973,3416421),(974,2924825),(977,9224480048822248685746),(978,3383655),(981,12953534641),(983,127008962617540),(991,138550679904310),(992,1387137825308483613),(993,139103724937380),(994,227057339220018),(996,1261043631469543441),(1005,126034354072493372836585513),(1008,3416445),(1012,3383679),(1013,16980123831),(1016,120411020501151),(1020,1107986125392363572),(1023,139103590383803),(1024,119860593524856),(1028,959367336615452819),(1035,124807187562548),(1039,824242854582845560),(1041,1697904891965734937),(1051,1135011021691519029),(1052,7932969212397511671838),(1057,4464580474287509905446),(1059,7932969247040450379935),(1060,118210788843673),(1074,153935990169617),(1079,14899937425),(1081,68916889244808477129547828),(1082,2213847999418753818632),(1085,18858418261),(1087,869298640253255708),(1088,1139542110049198132),(1091,8117436673482283974708),(1093,139104999415860),(1095,1139548159443738676),(1096,1031422181739896884),(1097,8322482263),(1102,139103590129716),(1105,16980287641),(1109,8191322758108935544991),(1110,122609238007928),(1111,67103500537893535448555670),(1116,1031424930250530868),(1117,1135026413377650809),(1121,1035927977974374454),(1123,1787965337627672585),(1134,12101532530699741241369),(1138,923334691171475592),(1139,544992733543440434),(1140,968361341193584766),(1143,66527433498692),(1145,544992733207896100),(1146,963886878691156061),(1147,125352781979717),(1148,10920936392636995239961),(1150,80273342496888),(1154,125352782274665),(1163,9113736533434378256436),(1165,1062963875161702575),(1168,968374536339898420),(1169,4381379329379337566497768969936932),(1171,93700237089895309034037289),(1175,869299743724863518),(1176,1040450275608510671),(1181,14765719697),(1183,14497259725),(1185,25300869205),(1189,188023401332823),(1190,169328817659957),(1191,762623958615409403554991251462),(1192,3383639),(1193,3383607),(1194,153933574250513),(1195,4685720721840937361433),(1197,16912416833),(1198,121510330744952),(1199,1026920778719633462),(1200,463918594066292761),(1203,9335115471769868869780),(1204,1396149973036736534),(1205,918838238302544004),(1207,3991977687542609296293890848427492571015880708),(1209,139104798736604),(1210,13208364209916567396422),(1212,463921344993206294),(1213,1261055728110870553),(1214,71636566447463096424087620),(1215,2213857015963857395734),(1218,3416405),(1220,139103120367761),(1222,1387177408263913501),(1225,169328482099236),(1227,139103590645948),(1230,12101519022650443505689),(1237,1265563178176536601),(1238,7932955736241568268447),(1241,12953510045),(1242,118209782268051),(1244,3416373),(1246,139101979771037),(1250,9335183032362355581100),(1251,12101609103439419719688),(1254,8117540287059971874949),(1256,3514709),(1257,972895729294188679),(1260,1134986279256268809),(1261,10920927384338698674184),(1263,860291444891771038),(1267,16913006713),(1269,138548666638360),(1270,15237582609869749805081),(1271,11400659842538163068953),(1272,11437553318590417354790),(1273,106115489980583),(1275,66527433629781),(1277,122060489228445),(1278,122060287942813),(1281,1139531116677685405),(1283,9297870651718048931895),(1286,3514711),(1294,752181411314696312),(1295,1026926273861558336),(1301,186923755470933),(1313,153940822065177),(1314,1139538264443338916),(1319,139102651064453),(1324,154487222747158),(1326,79172890468361),(1327,414377897109954582),(1328,18858344533),(1331,1396146124611698710),(1332,8560320698775009263749),(1334,7674638263315883761806),(1335,10367484533577982648346),(1341,105015575683230),(1345,1044962122311065775),(1350,130857454641328),(1351,10920940892388331929625),(1352,89464975227449398050234376),(1354,106114684666013),(1355,186925366026269),(1356,70126220933327874010955926),(1358,127008022716569),(1359,2150128559605231334346751075393563),(1360,105565935476894),(1362,9076770979995400183955),(1364,968374535333118072),(1365,65977073721375),(1369,3394583733124747935752),(1370,1531349230517133376),(1372,711652309847171095),(1373,9076694401208206639236),(1374,108210298305266000844955695),(1375,314470321470415540720478142508),(1377,122060086575261),(1382,118761685909663),(1383,122060489293981),(1384,120411020517533),(1387,3481957),(1388,118757524684933),(1395,139105000005820),(1396,1135023662853726292),(1412,1130533264211607716),(1415,96766755192972),(1417,138546988908609),(1423,13208364209916567396390),(1428,8117414159882394960005),(1437,106115154436246),(1441,1112507869511753861),(1444,25233924137),(1445,1135013221251383324),(1447,1135032458745126981),(1454,1135032458745421929),(1462,154487558414404),(1463,3394583752916427022344),(1464,27985092676),(1467,1139538264443093156),(1469,14899970255),(1470,1396149973036507155),(1472,4464580466589988864008),(1474,1531274456545402885),(1475,869299739899117598),(1476,27985150037),(1477,3394583745769534365721),(1481,108202698242201285109932073),(1483,981897982156210240),(1486,119860593524862),(1488,11437260579116744433689),(1500,923346238124040346),(1505,3088665),(1507,13134568226422474448964),(1513,153934379614233),(1515,120960775872632),(1517,128108541542441),(1521,106114751381520),(1533,106115624304785),(1534,423386195876323350),(1538,186922681278469),(1544,549707644649546348882117705848),(1547,139102651064516),(1555,130307430326404),(1556,1477290084553752584),(1557,572004983512473625),(1558,3456759802610970293228846808983953707041439748),(1561,104465886920727),(1565,1139529467276329108),(1566,139105000005852),(1569,972895729294188692),(1584,139103053660280),(1587,6247244621162532862840330309050374),(1589,227055460081686),(1596,105015642783903),(1606,990910679573217413),(1607,3394583752916427022358),(1611,14899970129),(1612,22817710147),(1613,106114684592287),(1616,67),(1623,14899970193),(1628,10921224649951651635208),(1637,22885113957),(1638,66527232172100),(1639,7932955736241568268438),(1640,105561640116344),(1647,12953452607),(1649,11437553313092724842521),(1652,232751467765222564116929134614),(1653,74357461301979076927676551),(1655,14765719757),(1656,9335165015764084760708),(1660,1387177408264028189),(1672,139101173907510),(1674,1540282755445891091),(1675,1040435979809603750),(1676,71939646596776409890603142),(1686,1860038328989442073),(1689,1261024940040331286),(1701,13134550210374361849892),(1710,66527433556053),(1728,14899847325),(1731,1540281106178498585),(1748,139104060407987),(1749,120960709165209),(1752,67103352950438941372235908),(1756,1387144422915194909),(1760,11437373172956055117849),(1761,1540300897387798553),(1769,9076870068535266394247),(1771,10920940892388331913241),(1772,9076766458802244731033),(1773,563016480854810653),(1775,11437445230550093045801),(1777,153941761531912),(1778,38085258972469627871150124),(1782,6004321182859828938078344638955526),(1787,11363649245956354228265),(1801,207264854818903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2697951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e03582c71521 0x6f42b5855710d5 0x12a46d588310a56 0x174c01d81c9173a) (w 0x30f4336853d0d3e 0x3762121c03b0392 0x2334100865d05ea 0x1ac16381cf0476)) (q (w 0x1a7c27d886f101e 0x1b8441841cf8ba6 0x213c2aa8121039e 0x2614121853b001e) (w 0x1f643e887030d76 0xec0e489370c06 0xa020e7c69f0ba6 0x27140fc86bd0c32))) (q (q (w 0x9d40188997187a 0x15dc3e1804b0c12 0xec0e481cf0baa 0x7342fc869f122a) (w 0x82c28c84be839b 0x26143cd87a50eaa 0x73e3e887cf0fae 0x1a7c48289f71259)) (q (w 0x18c44be86368487 0x79c0cf85b70ae2 0x9160c781c50c32 0x1a7c48a81cd0485) (w 0x234c00f8236839b 0x17cc6778b96846f 0x13ec05581530487 0x91e0e6803b0392)))) (q (q (q (w 0x92639783e511dd 0x1f4435d8985156a 0x92e2e3865f0fb2 0x6d4657855710ad) (w 0x1b406686210ffa 0x7244cb801106aa 0x2e5a127c1cd0076 0x25cc6d48453019e)) (q (w 0x1edc2f882770bee 0x1e6c02d80b91a96 0x197c3ec87d10daa 0x171c4678675116e) (w 0x67c30a405b8ae6 0x33c5cb85ff0a56 0x72402d865d05ea 0x171c0e682370076))) (q (q (w 0xd540d0405b8616 0x154442b8b97036a 0x72402d856b0aae 0x2e202dc1cd0076) (w 0x10cc2f887510f36 0x1ff433680690d0e 0x127c25484af172e 0x171c0e6823700b6)) (q (w 0x18d45ed802080b7 0x17c40fd40218c5e 0x16c251861b0042 0x93c2bc88d7143e) (w 0x171c125830b0a92 0x73411b88d91036 0x9242c8405b848e 0x1f643e886bb130a))))) (q (q (q (q (w 0x14f41cd40cf8cbe 0x223c119866d0342 0x7c3f588c3019e 0x8dc01d81c900b6) (w 0x205c522405b839a 0x5760b8817902ba 0xe8408f80cb0481 0x3572065c7d90e56)) (q (w 0x73411b88d90b8e 0x357208fc05b0a2a 0x47c00f87eb1186 0x73411b805b0a2a) (w 0x54c0e6824280b7 0x47e01d81c909f6 0x12c13a803103f1 0x442ea85770f86))) (q (q (w 0x287c66640318bf2 0x8dc02d803111ae 0x17e41134031839a 0x1d5464b88dc83f3) (w 0x1734122865f0fae 0x18640fc88d7143e 0x206c06280310616 0x19640e68237023e)) (q (w 0xc601d81c900b6 0x128c20a80290939 0x18640d0839b0aaa 0xc2c119864b0cda) (w 0x8b44af80cf111e 0x8dc018801f0fd6 0x72402d8659039a 0x332c51540298076)))) (q (q (q (w 0x2302018c51511ae 0x7c3f582630032 0x145400786090062 0x73411b805b0052) (w 0x1d8449f82dc8033 0x305c29984b10c82 0x72400c84f702a6 0x5ac31c40198076)) (q (w 0x10c2014c1710bfa 0xc624f84af13b2 0x279a02dc4af1019 0x11ac2b540c58032) (w 0x232c1ec8868819f 0x244a08fc935105e 0x164434416b8ac6 0x96a02cc82f1196))) (q (q (w 0x24d441786031786 0x7e6086821e839b 0x8fa0fdc4fd0ad9 0xa9445d421f8032) (w 0x21a2113c01909f6 0x252449a88cb0196 0x2454101884e8197 0x64065869b119a)) (q (w 0x6419940cb8cbe 0x6457489148407 0x8ce1e880c4845b 0x25345c484131195) (w 0x1aec3bd83cd0696 0xb445a487d90fa2 0x31400c823302ee 0x3fc0624237845a)))))) (q (q (q (q (q (w 0x21a41d08dde847f 0x90e4a489351196 0x2c53d8acf0715 0x17cc23286f50676) (w 0x80c00c822707a6 0x30b2123c0c502ee 0x6341af867d170a 0x2df44c9894d041a)) (q (w 0x24dc41882e91086 0xf5434d8941119a 0x1641b283ca831b 0x1aec4c2818d1196) (w 0x197c3ec87d10e56 0x87c0628019048e 0x83611b838d045a 0x212409583010359))) (q (q (w 0x2c56785090196 0x89c2f9856908ca 0x32e1068203043e 0x24d44658449105d) (w 0x32c0c68949127a 0x1f4439586bb130a 0x641068b490fb2 0xe3411683d5043e)) (q (w 0x14e41c540cb846e 0x6361e98dab0676 0x197c34d89431259 0x5dc0d3818d00b2) (w 0x8b410f80c50032 0x8dc2ab8a7b071a 0x15542a8800b0952 0x23320c6c2030196)))) (q (q (q (w 0x1cac121869b124e 0x155c0c68b490fb2 0x80c11b838d0196 0x2fec40640cb8032) (w 0xba447389550696 0x64465882f109a 0x197c3ec86d5018a 0x136c427418d843e)) (q (w 0x1aec0c6869b119a 0x63610f865f0fb2 0x24d441784090061 0x203c20486dc835b) (w 0x6b434d89371062 0x32bc27b849f0392 0x63429a89fd0ad6 0x6432f87d70eaa))) (q (q (w 0x27aa0c6c0cb043e 0x24fc00541ad8032 0x13dc2aa8551041b 0x128c292800a846f) (w 0x13f40fd893f0ad2 0x90e2f9800a83f7 0x92627b84610fe2 0x16434d805f10d5)) (q (w 0x1660d6821f0032 0x3704465869b170d 0x1640cc82490392 0x6b432f87d90e56) (w 0x32c10f80c50032 0x643df4059871a 0x7ec02c818c8497 0x252c49a40598196))))) (q (q (q (q (w 0x1a6c4a58936831b 0x197c3e78951031a 0x7220c6c21f0032 0x150c065818d046e) (w 0x1d24406405980b2 0x4e465740cb90d2 0x21fc066880d095e 0x1a9c15d8869079e)) (q (w 0x252449a82091522 0x197c3ec87030e56 0x92c11f806d0032 0x16400e81ad043e) (w 0xdd42f1418d818a 0x24dc54882bb079e 0x8fc036818d0d36 0x26143ec8703045a))) (q (q (w 0x6b410f865f0fa2 0x92c0628059003a 0x198419a80ca831b 0x197c3e88985045a) (w 0x740d6821f0032 0x8de02c80c50496 0x2a5c1e98375109d 0x8b40bb82370d36)) (q (w 0x87c32f87d1130a 0x1ac211bc0c500b2 0x9b4177870b180a 0xc6c190803f0c22) (w 0x23e408482411522 0x252449e89350412 0x2df43e889850e06 0x1b432f87d90e56)))) (q (q (q (w 0x9b41778de4807f 0x2a4418d8407157a 0x82447c81090482 0xfc34d8941126e) (w 0x6341c6823700da 0x1c0c395822d07aa 0x197c3e787a50fb2 0x740d6821f0032)) (q (w 0xfe12580c500b2 0x4264a48a07023d 0x2a4455e826d0421 0x24dc435820911f2) (w 0x1b4084869b1282 0x1e943ec87030e56 0x87c00c865f0f9e 0x31402c801d035a))) (q (q (w 0x80c01f85570496 0x73c43f83d28213 0xf5449a892b169e 0x87c00c865f045a) (w 0x69c02c817708a6 0x154400580c50212 0x47e101803f0aaa 0x47c34d88f70989)) (q (w 0x15440058109034e 0x1f444c2803f0aaa 0x87c101822d0cbe 0xec4426403f818a) (w 0x264330876b10d2 0x31400e81ad0032 0x213c0828d328133 0x198403f86d510d6))))))) (q (q (q (q (q (q (w 0x1a6c32f802d0fb2 0x6b401f84bd0132 0x3141258059003a 0x2a9407c403f843e) (w 0x17cc6218ad9083a 0x1974113813113a6 0xfc06289b30406 0x1b2c14480c280b3)) (q (w 0x15c034880d095e 0x213443481b50c42 0x3144d9821f0032 0x14845c4407f807e) (w 0x1f4403f869b109e 0xebc02c81ad0cbe 0x5dc4d982330b82 0x8b401f821f018a))) (q (q (w 0xfc11380648133 0xd2c4a740658406 0xb94061cbfb0d6e 0x6ec0da880d109a) (w 0x8a445540f98206 0x21a42ab81b10602 0x73429580fb01f2 0x183c10f80c50032)) (q (w 0x1aec01f83170406 0x1f444c28c990fb2 0x1940d6822d1692 0x30c42741098132) (w 0x6ec0da880f17c6 0x145445740c38206 0x12dc42384c3055e 0x6c418088ab0caa)))) (q (q (q (w 0x3ec061886b0aae 0x42412d86210d36 0x31403281ad00da 0xc5c101860f043e) (w 0x1f6435d86d5007e 0x2d243e889851932 0x187a032c22d0132 0x12bc2f48a6d0936)) (q (w 0xebc03f85c08187 0xfc03283a90f56 0x1fe02c81ad018a 0x6d440780c3109d) (w 0x24b45c385fd0376 0x1fc1de86210d36 0x1eac02c81ad00da 0x1941d683a90b82))) (q (q (w 0x87c062822d0132 0x50202cc03f062e 0x1eac0038b4305f6 0x24c1e8809502ee) (w 0x24c03b809e800f 0x384c5a4406589fa 0x150c0e4806500ff 0x20bc27e81fb025a)) (q (w 0x16425e803f062e 0x8204cc019126a 0x5c414582890296 0xfd41d485c1075e) (w 0x203425786cb07a2 0x5dc4d9884d12aa 0x17cc0a7820c8043 0x76401c409f89ee))))) (q (q (q (q (w 0x1d1c05a805113b6 0x10f43ae871100c2 0xf8c0bf8455040e 0x27c0e484090a8a) (w 0x25443aa802100da 0x1f3c3eb86d50e06 0x24d404c865f0fb2 0x644a488ff127a)) (q (w 0x12f401f821f018a 0x1fc0e4402180b2 0x7ec03280c70a86 0x16401f883109fa) (w 0xe6010869b126e 0xf440e48781170d 0x5dc4d9884f013e 0x16401f8317018a))) (q (q (w 0xe410f80210d36 0x18f400d867e80c3 0x213c1b08cf9131a 0x150c2b58ac30a2a) (w 0xf8c0bf849f1296 0x12f404f81c90812 0x8434d893700b2 0x1f443f087d90d76)) (q (w 0x1f5c3aa87cf12a2 0x18401c821f0cbe 0x6c242803e8037 0xafc123401b818a) (w 0x12a40058551096e 0x5dc1e983d107ea 0x80c00d80c5031e 0x1aec20f83cc8043)))) (q (q (q (w 0x845a487d90496 0x6445d82030be6 0x213201cc1ad018a 0x36ac434853904e6) (w 0x60c00584a908c2 0xe41c6896901f6 0x196449e8ca10496 0x1f6435d872b0036)) (q (w 0x80c2f980211692 0x644a481ad1176 0xb6c1448b0e8073 0x9a459d80af00fa) (w 0x2a741bc815b15b2 0x8401c813113a6 0x31400d82030be6 0xe60d680191176))) (q (q (w 0x2c04380f50715 0xf4419d83f50946 0x63c0bb83d300ca 0x6445d893f0036) (w 0x1564005403f818a 0x32e468b40598fe2 0x1eac39b82fb00ae 0x24c1e880950576)) (q (w 0x18fc2fb858680c3 0x76c3ed8df707d2 0xa2c14182711256 0xd2c03085c104d6) (w 0x446587b306f2 0x254402c886904aa 0x1f3c38186bb0f36 0x174c5a487d90fa2)))))) (q (q (q (q (q (w 0x24fc2a181c9007e 0x22ec01c81fb013e 0x6c2ce80191292 0x2a000c0c5035a) (w 0xe62f98ad100f2 0x174c01c8ddb109d 0x8b411385f30042 0x434d81ad0406)) (q (w 0x7b44ef83d08043 0x63c0bb83d300ca 0x13f40fd893f00b2 0x2d2408c87ce807f) (w 0x9c433c892c80f3 0xd841bc85c10516 0x1e4466850300c2 0x2d243ec87d10e06))) (q (q (w 0x164435803f0ba6 0x24fc01685430392 0x12f427e81fb013e 0x6b4000869b0042) (w 0x24aa000c01b018a 0x100c01889c70052 0x3ec0f98a9900ae 0x25a42ab81e50402)) (q (w 0x338c1c688691086 0x74c3958755079e 0x23cc3ec87d70696 0x80c4a4865f11ce) (w 0x63c0008019045a 0xba406281770036 0x6bc2138de28043 0x32bc28a85090992)))) (q (q (q (w 0x338c4aa8869101a 0x1c7c4a986d313a2 0xd2c426894d0e2e 0x252406283cf0d6e) (w 0x27ea014c0010032 0x6d4406884d095e 0x372018c9570376 0x962cd83ff004a)) (q (w 0xfe0f281cb0bfa 0x1544014803110d2 0x15dc3c4800b03ce 0x40108b5d034e) (w 0x196411680191292 0x5dc00d818f0406 0x13640f64021818a 0x232c0e3837907a2))) (q (q (w 0x6c0c780190042 0x21a2010c0c502ee 0x92c361894d06ca 0x2d243ec86bb018a) (w 0x644a480010042 0x2b43148cae8053 0x3e443485570362 0xc607d893d11fe)) (q (w 0x17f40dd805b0c71 0xea42e088690f56 0x2a0c20c8031075e 0x1b5435d825b0052) (w 0x15dc3c487d90fa2 0x5ac5a4852b0baa 0x80c11680210ba6 0x64000801b018a))))) (q (q (q (q (w 0x197c11188228043 0x167406283bb03f2 0x72400c89490036 0x7142db40298002) (w 0x213420186b70c32 0x25240008c2b04de 0x5dc00d818f0032 0x13c0b04031818a)) (q (w 0x15dc0c78619038a 0x1c7c369812480b3 0xd2c018894d12fe 0x6c2ce83bb079e) (w 0x72408681771292 0xa45ae81a70002 0x31400c8021013e 0x1ca45068dc28063))) (q (q (w 0x17f4138405b9b82 0x16c43481e50396 0xa45ae8031071a 0x2524000809f0392) (w 0x31400d80210032 0x21a40da86208063 0x5402b884d1936 0x71c0c589b303da)) (q (w 0x63c0bb80311196 0x64000801b018a 0x3143c08b4a802b 0x27c01488cb0392) (w 0x542e980210002 0x3bc04840318032 0x194c328808b0662 0x12ec05480a50c96)))) (q (q (q (w 0x1adc30c82250572 0x16e1d7865b1012 0x15dc0298a6912d5 0x74c25780090baa) (w 0xf4184880d1256 0x16c42689550f82 0x24f447f83cf0696 0x1f6435d86d5013e)) (q (w 0x16d2004c8cb075e 0x17542bb82710c4a 0x8ec49581d30402 0x2415d821b00a2) (w 0x232c32d803110d2 0x27c3ec80290e06 0x542e9806d1692 0x6c06280190042))) (q (q (w 0xfb401b40098002 0x1aec4c284c907d6 0x1f4433e872b0daa 0x167432f88e70fb2) (w 0x2434d89030036 0x56000824b05d2 0x1adc1a586e5109d 0x213a010c105079e)) (q (w 0x1d341a183410a52 0x664010838d0772 0x86125869b018a 0xa64aa84af101d) (w 0x1c7c2f886d3013a 0xd2c427894d0472 0x1a6c00083cf0d6e 0xfc06281770012)))))))) (q (q (q (q (q (q (q (w 0x154425b802110d6 0x69c2bb823d03ce 0x8b432c8015120a 0x2434d80010406) (w 0x3140bb801b031e 0x337c6e040158496 0x299a010c1770e56 0x15c4a981f30402)) (q (w 0xba426d851d0e2e 0x5dc02c86b68063 0x16dc02481ee806f 0x18640e286371a32) (w 0x3140bb801b031e 0x654265893a807f 0x4741b483410326 0x213c29a8037007e))) (q (q (w 0x9c42cb85fd0062 0x197c48281a70aee 0x72408680210fb2 0x5425e809f005a) (w 0x63c004869b0002 0x92c06281770036 0x21ac0da8874802b 0x213c0e98c9b06c2)) (q (w 0x8544d981ed00ae 0x63c0bb8015038e 0x1a6c000801b018a 0x2f8c66f40158012) (w 0x17d4435874900be 0x1f6435d8cf9109e 0x3141258b4905d2 0x174c004869b0002)))) (q (q (q (w 0x1b3c0144021802a 0x14842f88b890c72 0x17544d9884f0472 0x31411683bd125a) (w 0x2434d80010036 0x312014c021002a 0x8c2018c0211366 0x14c14c800b0a22)) (q (w 0x3ec2f585d50aee 0x21ac40782e7125a 0x1f0401e814d170e 0x213c3c0895519f2) (w 0x1f6436a86bb0062 0x27c01681c91692 0x31400c8029097a 0x2434d89411206))) (q (q (w 0x400a806d0ba6 0x6c010865b062e 0x1b546f183308013 0x2d245c087d90402) (w 0xb6c3d585c105f6 0x174c06280090576 0x196c000801500da 0xd3a000c01b0042)) (q (w 0x94c30c81e70aee 0x5dc0c7878b07a6 0x16dc02481f08013 0x191430c81c51a32) (w 0xf4c004825307ea 0x640bb818f07a2 0x2606280010036 0x352c1e181d705e1))))) (q (q (q (q (w 0x2e8404f863f045a 0x95408283a10392 0x24ac242824b127a 0x1f443cd87d90e56) (w 0x174c00c89490cbe 0x400e81ad0012 0x14540024015818a 0x8b44ce849f0112)) (q (w 0x1d543e8892b0492 0x242e9865f0fae 0x21a4000801d035a 0x34b2002c0c50032) (w 0x140e481430446 0x1b400d859d0776 0x644a4865f0f9e 0x740d680090ba6))) (q (q (w 0x59a002c0c50002 0xeec0e481430446 0x1b42e9801b0b3a 0x400e81ad0012) (w 0x8600c8949018a 0x121412580150009 0x532002c0c50002 0x7944348015820a)) (q (w 0xa6059887f079e 0x2242fd85090a81 0x12bc434808d0c72 0x53440681b501f6) (w 0xa40be80cd0c42 0x6c00285d50166 0x197c3ec86d500da 0x12141258021013e)))) (q (q (q (w 0x6b400485d30032 0x160628001003a 0x5bc0a680fb0119 0x203406580cd109a) (w 0x1417282db0f56 0x8432f87d90daa 0x1b42e984850496 0x400e81ad0012)) (q (w 0x52002c019018a 0x874496401580da 0x21ac2ab81e50166 0x6c04f822d002a) (w 0x197c3ec86d50496 0x174c002869b090a 0x400e81ad0012 0x25ec0e44015818a))) (q (q (w 0x213c1ba83cf002a 0x197c3ec86d50496 0x174c002869b090a 0x400e81ad0012) (w 0x19844354015818a 0x1a6c0368621036a 0x6b400485d3000a 0x540628001003a)) (q (w 0x80c474808c802b 0x5bc1b680f101da 0xaec02881d30f56 0x21ac32f87d90e06) (w 0x740d68be30e92 0x121412580090ba6 0x31400a82db0002 0x14aa00cc0050d36)))))) (q (q (q (q (q (w 0x2f8c00c884f0382 0x6b400485d3002a 0x1a6c0628001003a 0x5b43b64001800a) (w 0x48c06b86c4800b 0x7ac09f89208013 0x161c08004802b 0xc4200cc9850241)) (q (w 0x79c017811d05ee 0x63c2bb80b302f2 0x67c0e281f08037 0xabc1074021831e) (w 0x3b459483128053 0xc617b873c805b 0x22a014c04d0051 0x5c45bb403781d2))) (q (q (w 0xc2449483e503a6 0xf64dc840d16e2 0x98201fc09f1221 0x54c32088010952) (w 0x36045bd800a8093 0x11645b8404d8aae 0x54443a86cf03a6 0xd2c336804d00de)) (q (w 0x24a44cb8c3d0bf2 0x146416806d077a 0xac472806f1485 0x202c4c4819d0aae) (w 0x1acc02cc82d10ca 0x144008892907d6 0xfc28a8051897a 0x256a02fc9471626)))) (q (q (q (w 0x145402f84fb0092 0xcac550868280bf 0x139c6d489571192 0x1242ff81a109ca) (w 0x155c43389470056 0xeec416895b008e 0x24a44dc801880c3 0x2f4c1de89450d9e)) (q (w 0x11c27b89110a42 0x6602f884b105a 0x1df40a986410015 0x6403fc95b00f3) (w 0x6628a805f00c2 0x145402f806100fd 0x2194657880a80ff 0x14844a2803d0d9e))) (q (q (w 0x6403f84f71222 0x184425882d06ae 0x133a00cc51500be 0x13ec024405f82ca) (w 0x2c4c00c851500ff 0x8241ce4019928e 0x26e40c08302810f 0x4141d0872519d2)) (q (w 0x33aa044c2e919c6 0x3f452e408d8cb2 0x7c688409180ae 0x15442aa870c8127) (w 0x17c09d8db0812b 0x19042588c8d099e 0x212c290891109ee 0x237c04989450a2a))))) (q (q (q (q (w 0x6ec4ab405f8032 0x26414b88668133 0x32bc40589b31192 0x5dc416851500be) (w 0x17e4a3801911be 0x25d434c83a30081 0x1e943f48abf163e 0x10440ef86cd05d6)) (q (w 0xd84331887502a2 0x23ec49c8089036a 0x6d428d84530a86 0x2974405855710ce) (w 0x148448884f71276 0x145404989451096 0x24cc2e18947105a 0x17c01581a71252))) (q (q (w 0x1d2020c01911be 0x1040c7863908da 0x145442585211222 0x237c0bb8093128a) (w 0x17c01584a90032 0xfac5b887248083 0x27c464891119c6 0x69c49480411366)) (q (w 0x17c2ab802b10ce 0x6446f882d128e 0xfe290803e8083 0x237c04989451096) (w 0x26cc464405f8032 0x251c2fa88670d86 0x237c020805f105a 0xfc4a240418032)))) (q (q (q (w 0x6446f80410156 0xe627d80388033 0x6602080191096 0xfe45585af1359) (w 0x22ac32a8029199d 0x298412d40298602 0x10641688c9020a 0x17e32e85570bb9)) (q (w 0x24a440584af0139 0x27c4888a2b12aa 0x64331867f0be2 0x1c7c4e886d306c2) (w 0xba467c86bb0fce 0x20b446f8093128a 0x1cc4254075928e 0x1c9203ac8df00ea))) (q (q (w 0x1d44338ce31712 0x27c4888019128e 0xadc2f44075905a 0xa241458043017e) (w 0x1b2c1e883af0b82 0x1b3c4aa4043895e 0x6404f89111712 0x202c4d9884b105a)) (q (w 0x5dc03a88c90086 0x152c499407591be 0x21c2f884af05ca 0x104467c847d1016) (w 0x17d44a3884b0cc6 0xef4020892910ce 0x2324174809f1222 0x251447d89390032))))))) (q (q (q (q (q (q (w 0x1d403688df0126 0xa0c2314041905a 0xa408e800b007e 0xcf428484f302f6) (w 0x17ac0d781b1106e 0x155c1d786970ad6 0x202c43384af05ca 0x2f4c4aa80fb036a)) (q (w 0x5f45c486cf04b6 0x10446f80930032 0x27c48883bd1252 0x212a01fc075105a) (w 0x26cc02040758bea 0xfe46f803f1096 0x14cc21a806109dd 0x244425884f7149e))) (q (q (w 0x25403c4041807e 0x2ea043c4f70a66 0xf463086cf0946 0x17e404389110022) (w 0xf60b8882d007e 0x2264a3869d007d 0x212c1ab803d12b5 0x14cc678403d807e)) (q (w 0x24440208a4f182e 0x20c2e18bc68083 0x231c11586c11266 0x67446482ed03a6) (w 0x1e0c6dc83090312 0x15c52e806300d2 0x2dbc35d86df15ae 0x28ac1f587730ede)))) (q (q (q (w 0x18e1ab882d11f6 0x104034c0891289 0x11c01e892900c6 0xf601f80191096) (w 0x256c29d809f0021 0x162008c03d007e 0x27c48883eb16da 0x24a44ad803f0032)) (q (w 0x4601f803d0022 0xf64888a6117a5 0xfc299806100f1 0x11c01e806909ee) (w 0x20b4008803f0032 0x27c02889108023 0x256c008803f0a76 0xa40d84011807e))) (q (q (w 0xa60e888488033 0x9e41e98a7b042d 0x17cc055817707a2 0xa4433403f89f6) (w 0x1e946ef83a10d22 0x172c4a6871712a6 0x212c1b088c9007e 0x2ac4a289471266)) (q (w 0x219a014c8df0022 0xc5c02f804183d2 0x112a028c01109f6 0x155c09584610ab6) (w 0x119202cc0ab09f6 0x183400586990a86 0x80407d85b50306 0x219c1d0831b063a))))) (q (q (q (q (w 0x17544a3866300b2 0x24a44a987e90aee 0xfc4a684c70e2e 0x232401482e90cb2) (w 0x27c1b0891100a2 0x13ec05589450be6 0xa6425801111be 0x13ec03f85f318c1)) (q (w 0xa6014895b0022 0x237a01fc0411221 0x43c35540418bea 0x13ec20b4051822a) (w 0x4401c802880b3 0x6609e80188023 0x212456684610e45 0x7b411780dc8053))) (q (q (w 0x29740e081488073 0x9c18c405f9016 0x44449891c80c3 0x1a604988de80c7) (w 0x64203fca590299 0x17a041c43f0946 0x226008891d090e 0x22404ac2e50085)) (q (w 0x26cc4254089905a 0x31aa044c8c90112 0x33e40cd87170d26 0x32ba04cc2e906c2) (w 0x24652e8091115a 0x264425853500fe 0x4448e8409105a 0x251446f89470112)))) (q (q (q (w 0x18e2044c93300d2 0x27bc0cd4099895e 0x276174836119f2 0x18646e0838d0d6d) (w 0x80436685b712a6 0x1fc18f814d0806 0x27442585350122 0xec4a28177031e)) (q (w 0x23241748011123a 0x147403a407f905a 0x20b446482e900da 0x1d403f894680eb) (w 0x4448e803b128a 0x16cc4ae838480eb 0x17542bb862304e2 0x137c2a189290806))) (q (q (w 0x263426e81d303b6 0x4448e803b128a 0x1b344a886cf1372 0x20c00b815480ff) (w 0x14d417287ab0b12 0x5e32d801100b6 0x5c425807f0299 0xebc32d80ff00da)) (q (w 0x20b446f808900ea 0x25340bb870e80b7 0x1ca438f80851b82 0x237c49c88c90102) (w 0x1d6008891d105a 0x254426188f509b9 0x96c36786cd130a 0x244403a83af01fe)))))) (q (q (q (q (q (w 0x4446f891d00b6 0x6ac0aa405b905a 0xebc17287ab02de 0x7543d2896e80eb) (w 0x21d4366863f03b2 0x1b40e089550822 0x2a3203fc3610b96 0x2fec5ed88370c3e)) (q (w 0x24ec456802705ca 0x202c2f5895d195e 0x24e447d884b00fe 0x10240498945105a) (w 0x1fe008891d1266 0x161a040cd811821 0x76c24785f10ece 0x9c4948bdb0ae6))) (q (q (w 0x150c45684a9127e 0x1fc29a80830102 0x4448e89330b96 0x704537895480ff) (w 0x15ac405815f0a2a 0x128c2ac85eb0356 0x14c4564083905a 0x24a405685d50362)) (q (w 0x74c0ed84830eb6 0x704208887505ce 0x14e1b0882d1016 0x1bdc21984050941) (w 0x179c6f683ef09c2 0x263438e87010ea6 0x9c49481db0ba2 0x32bc49d88ad08a6)))) (q (q (q (w 0x20c4ae80530162 0x167400b884b06c2 0x251407f806d00fe 0x42c07d88fb0126) (w 0x43446483af0202 0x4448e882d00b6 0x8142d5401791be 0x1dcc31f87a70d76)) (q (w 0x148437581271712 0x15ba029c40106c2 0x212c07b8081030a 0x1be407f85cb00a6) (w 0x24e447d89330812 0x23241d7810b01f6 0x2474416805b021a 0x5c27f891111be))) (q (q (w 0xb9404c40538022 0xf42f881c11016 0x100441685210472 0xf6008891d1222) (w 0xf442580750d6d 0x24a42ea85771506 0x14c32d8219077a 0x23241d780171222)) (q (w 0x247402d80fb021a 0x5e46f882d0022 0x5c433826f128d 0xf6008891d0812) (w 0x1b32029c3610dc9 0x10c425805f017a 0x24cc01e88c91366 0x247400b8867020e))))) (q (q (q (q (w 0x237c0bb882d0022 0x95c1518168807b 0x44436b87bd0c26 0x1d146c38d150d32) (w 0x1b343718a0d0fde 0x101469687290e56 0x9bc02983a119c6 0x14e2a68663020e)) (q (w 0x8c03d80450ef1 0x71c0c5804303da 0x251c02988c90cb6 0x5dc01e859d031e) (w 0x219c4168011123a 0x237c0498945002e 0x258402989468047 0x247400b88671192))) (q (q (w 0x24c4a2882d0022 0x2ff2011c02311be 0x219c08381b51556 0x20b4008891d002e) (w 0x8c4d988de802f 0xaaa00bc0171096 0x17bc03140238022 0xda00bc017007b)) (q (w 0x1794038815901b2 0x9201bc07709fa 0x15f449481a702e2 0x1da435d87c5060e) (w 0x244421b8a970ee6 0x251c53d8663006e 0xd2c4a288c905d2 0xe2c141828b1096)))) (q (q (q (w 0xf4c04983d10676 0x9646f801702ee 0x3d403981a91221 0x4448e88df004a) (w 0x24ba012c03d002e 0x19448880ff03d2 0xe4c0128317002e 0x219a011c023128a)) (q (w 0x7ec1b088ad01b6 0x2474049893f128a 0x212c00b84fd0022 0x237c4518b12804b) (w 0x9600b8025006f 0x24fc08b81ff1001 0x94072853509fa 0x964a380171192))) (q (q (w 0x251c0d482d30081 0xba4093884b002e 0x9448884011192 0x3342012c011123a) (w 0x9418b801703d2 0x4448e89470802 0x16542df80d0807b 0xaec17282011016)) (q (w 0xa741e8832703a6 0x4a435d83af0612 0x219c2f8877311be 0xd8454b869d1252) (w 0x1004263803d0472 0x4448e84fd1222 0x251c0128023002e 0x10e34e88928083))))))))) (q (q (q (q (q (q (q (w 0x184434c404591be 0x1d3c35d87e918ce 0x13341f2842d0eae 0x27341c6807d0066) (w 0x142c488808f000e 0x157424f854303d2 0x122c2b7856910ce 0xc5c49c88fb17ae)) (q (w 0x4448e84090082 0x8c405806b0b96 0x251c4998025002e 0x83c61989788067) (w 0x2474003891108be 0x9449980230022 0x15841914007802e 0x7a448881fb12ba))) (q (q (w 0x170413f88670516 0xcc28a8007075e 0x1a7446f8379106e 0xec4a283610cc6) (w 0xc5c00b8011123a 0x212c4a38041004a 0x1c04a8044800f 0x251c0128011123a)) (q (w 0xa2c13886ec800f 0xa6440f82690506 0x24fc245856f139a 0x2f5c01f8379011e) (w 0xce00b8025062e 0x86c49180e10df5 0x76c2e886350576 0x124431189290a2e)))) (q (q (q (w 0x25742a18561092e 0x4448e81fb127e 0x941bc865b0046 0xefc433403f802e) (w 0xfc488803d024e 0x196c02080170066 0xec4a28361004a 0x202c0358011123a)) (q (w 0xec4a28cd10046 0x8e4a38011123a 0x2514011809519a1 0x24744a380070076) (w 0x1e42580250022 0xda011c5330dcd 0x5c01280071366 0xce1698910802f))) (q (q (w 0x237c008891d002e 0x251c01280071366 0x1abc12f8038800f 0x192c52240119936) (w 0x4455c4017987a 0x40034011862e 0x96501804c800f 0x1e201bc0d30015)) (q (w 0x6201dc4f70a66 0x31e44d640198aae 0x9629d8024807b 0xc201fc0a1001d) (w 0x44a24031800e 0x5a026c0870083 0x5e003817902e2 0x44a2804d0555))))) (q (q (q (q (w 0x1c1b787fe809b 0x16e34e804c80a7 0x7402fc0011059 0x19600088de80c7) (w 0x127c614405b80b6 0x154c01b40718b6e 0x18c02d40378ab2 0x7dc534405b800e)) (q (w 0x44a34063800e 0x15202dc05b00e7 0x7b202ac00705f2 0x5dc3b180dd143a) (w 0x1c0bc805502e2 0x17bc026405591be 0x402a80758002 0x404f891c80ab))) (q (q (w 0x143430b800a80ef 0xb942578caf0c6e 0xdd44438197012e 0x1754031807511be) (w 0x258449985770166 0x14d402a805b00ee 0x1c078800100c2 0x4743d5804e80c3)) (q (w 0x144c0b9817511fa 0x1754031895d1002 0x2cc0f280370aee 0xde00386470c86) (w 0x202c257814517f5 0x9e013893e809f 0x18e2a689ab09a9 0xd6a03cc9ed0561)))) (q (q (q (w 0xa64400803705ee 0x186430b8253023a 0x1c05981e50aee 0xe9c03c86cc806f) (w 0x24cc086806d0382 0x79401b804f12c2 0x237c059806310ce 0x18442585d50d3a)) (q (w 0x1b403b89611266 0x4026805b00aa 0x251c0008027000e 0x1c24240278002) (w 0x1d4026c8df006f 0x9e01380011192 0xdd418a8817005d 0x1c0b88179004e))) (q (q (w 0x13e0008910805f 0x128c0ae4055804e 0x5e0038017001e 0xc4202dc0070619) (w 0x1c1974061800e 0x1de003831280eb 0x37a03cc00701e1 0x1c079407b800e)) (q (w 0x1fe00382f480fb 0xe02040c0070705 0x1c1294083800e 0x21e00386bc810b) (w 0x20e2044c0070ff1 0x1c439408f800e 0x25600385228123 0x1cc204bc0071101)))))) (q (q (q (q (q (w 0x1c4484099800e 0x286003889c813b 0x1afa052c0071171 0x1c44540a9800e) (w 0x2b600384208157 0xc2a057c007122d 0x1c2c140b1800e 0x2ee00386c4816b)) (q (w 0x11fa05ec0070535 0x1c06440bf800e 0x31600382808187 0x26a063c00708e5) (w 0x1c059409b800e 0x32600380ea8167 0xdd201ac0070069 0x1c33040cb800e))) (q (q (w 0x3460038138819b 0x72069c00702f1 0x1c06a401d800e 0x35e003811a81ab) (w 0x68a009c0070025 0x1c00640d9800e 0x36e003812e801b 0x39a051c0070145)) (q (w 0x1c00440df800e 0x1600380048013 0x4ca00ac0070029 0x1c00d40e1800e) (w 0x1e003802c8037 0x26a016c0170135 0x12bc13040e58142 0x100c16040e789f6)))) (q (q (q (w 0x18fc1a58b9315ce 0xc8418d83c501f6 0x1c044a987a50e7e 0xb1c035823b0df6) (w 0x172c0dc80e71016 0xa4000884b10ce 0x16741ca84fb02a6 0x10041f980e50412)) (q (w 0x194016809b00aa 0xa6039805f003a 0xa400e80010725 0x1b64062402980be) (w 0x24ca016c0270166 0xfcc029802d0002 0x1a7404d84010bf2 0x4014894700aa))) (q (q (w 0xa600e800111be 0x16d46e989f303e9 0xa6014805e80d7 0x102028c05105e1) (w 0x5e039869d002e 0x4742fd80311001 0x1e2432c81e704e2 0x34c49985770166)) (q (w 0x146428f8abe8083 0xbbc26182c30b52 0x1c044f8823b0c7e 0x1b444c289530f4a) (w 0x1b42e586cf0d9a 0x284425804717a6 0x8240008911128a 0x3160a383d5004e))))) (q (q (q (q (w 0x25142fc80530059 0x1cc06280011266 0x1cc01480170d3a 0x3163738338805b) (w 0xb4000869d004e 0xe2016c001128e 0x5dc2ce81ed055a 0x5c400088df0082)) (q (w 0x32ba01cc02d01a6 0x1062578bfb01a2 0x1a9a025c0cf0095 0x82403681050a7e) (w 0x219a067c0390052 0xb446f80cf019a 0x138c1a240cf8002 0x1ebc6c0856f1772))) (q (q (w 0x47401888010952 0x32c07b806b0c32 0x1e242ea80b30aee 0x2002035c9330cb2) (w 0xc431286270096 0x16d4042811d079e 0x175405985770bda 0xc649986590f12)) (q (w 0x7040d880fb14bd 0xc4020880b068e 0x2e2c433855703ca 0x1e24035884b0a42) (w 0xe406789330166 0x237c00f89450052 0x9c0008911005a 0x1142018c001128e)))) (q (q (q (w 0x6d45594039804e 0x6cc43380570a42 0x2444066801101ba 0x5c40bb802f123a) (w 0x7c19c814701a6 0x258448e4011804e 0x42ce80390022 0xbe014802d0062)) (q (w 0x5c400880af0035 0x1c22008c02701a6 0x1a64405860d095e 0x283436687ed00ce) (w 0xe842a68dc31a5a 0xe3c433401b821a 0x55c2ea81b30036 0x51c48e84ff1266))) (q (q (w 0x244400f83390cc6 0xbc2288011004e 0xb40188001004e 0x4600089470052) (w 0x4600880011191 0x6ca00dc1630441 0x312014c0c50b46 0x6940f6402d8002)) (q (w 0x192017c177010a 0x44051865d01c2 0xbc2284031802e 0x28c069802702e2) (w 0x5e01880170022 0x36c55d82c10129 0x29413d800909f6 0x4432e84d700fe))))))) (q (q (q (q (q (q (w 0x31e400c400980a6 0x193425181e08033 0x19744cb8ae7001e 0xcc2017c5f90022) (w 0xad430d80bd1552 0x2c4325866d012e 0x197403f8c3d132e 0xf9c54f40318022)) (q (w 0x3c264818708f2 0x18d41e080310a2a 0xb0c163880b095e 0xc5c30782bb057a) (w 0x1b6c42585f911f6 0x2845e986cf130a 0x1541dd8009105a 0xc600b8011001a))) (q (q (w 0x1dc020c5c51611 0xd2c0e981a115ce 0xe6401883c51bae 0x172c2fc807f004e) (w 0x1b4438080c31266 0x20b45e986d30e82 0x4400683bb0012 0x20c00c4031802e)) (q (w 0x5c06182bb005e 0x10200cc011027a 0x20c05f80950342 0x8040e9803d04be) (w 0x219c00c8a8f1bae 0x172c36887010062 0x24029882d17a6 0x449989450bf2)))) (q (q (q (w 0xeec061807f004e 0x1cc00b8011001a 0x2600089470d3a 0x30c49b8003128d) (w 0x9c02780170022 0x24013802c8007 0xc1f940198d3a 0x17a001c0090032)) (q (w 0xc004c065003a 0x640368ab28033 0x24c4a28521002e 0x212c0da800311be) (w 0x1d407d8aa9013a 0x247443380b50cba 0x1fc02a800111be 0x5e00c80030022))) (q (q (w 0x219c08389b30051 0x135c22880011222 0xc0088027002e 0x23c48e40178032) (w 0xc008831711be 0x4600080170332 0x4426b80030071 0xc06680168007)) (q (w 0x1ec03e808a8007 0x1f406c80608023 0x1ec09b80ba802f 0x1fc00a80170116) (w 0x170c10540178cba 0x26a00cc7a50ea6 0x4c405640278d3a 0x31c0db800e8053))))) (q (q (q (q (w 0x197406d80290162 0xc00089288053 0x2c02c808a805b 0x54c0d080df01aa) (w 0x54c121400b89f6 0x13ec04089bd005f 0xe602887068063 0x3c34284a31235)) (q (w 0x21c0cf8049010e 0xba005c4fb0016 0xe201ec4fb0efa 0x1ce439d89530036) (w 0x1bfc1e281d703ba 0x684058834b0522 0xf42aa802b001e 0x202c42581bf058e))) (q (q (w 0xe5407380311272 0x13ec230802e801f 0x23242e8800e8037 0x2c00d802910ce) (w 0x1a74650802d0136 0x24000891d105a 0x2a40e387a28013 0x22c25c8137136a)) (q (w 0x197400a80050132 0x2a52002c00300fe 0x2e0bb80cb03c6 0x4464685250e09) (w 0x155c04681351262 0x3e00184f70962 0x202c05c879d0f91 0xac0f389891266)))) (q (q (q (w 0xeac12686430be2 0x20405580d7137a 0x172008c9450a76 0x2444008884b10f6) (w 0x302008c105013e 0x12bc0ce8caf007e 0x6e2ab805714ba 0x11c48883eb0cd2)) (q (w 0x219c2ab80250076 0xa64a281470022 0x193c04c81fd00b5 0xc04080130156) (w 0xbc416181128027 0x254c3a082ff0426 0x1b3436989850f36 0x2444425805d0d9e))) (q (q (w 0x4c0de8105013e 0xc4a283950052 0xbe03680e28057 0xc64888147008e) (w 0xac43385570076 0x2401680290026 0x7c46f8001128a 0x62009c001128a)) (q (w 0x1b4428c851f016e 0x17464789330d9a 0x212c1f580fb048a 0x21c04089110112) (w 0x19740068005002e 0x251401688fb1192 0x1bc017400d8776 0x5e0a3809f1222)))))) (q (q (q (q (w 0xb200cc0310059 0x6200bc00d002e 0x5c2ab80250076 0x4c0348945001a) (w 0x3600089450012 0x18640e280710c6d 0x14543a980b1033e 0xfac0a88b6f0da2)) (q (w 0x9400d8911008e 0x444998867001e 0x237c0a385d10b86 0x3e2df89450126) (w 0x840e382350385 0x1400a8933010e 0x1fc32e85d10b86 0x342df800f1192))) (q (q (w 0x240168945123a 0x3634e80058002 0x27c48885211715 0x33400588671096) (w 0x24440828424801f 0x3c0368867013e 0x24002800d11be 0x237c0668001005a)) (q (w 0x132004c001001a 0x1400088c90d3a 0x309a002c3f30012 0x8c61d8967006a) (w 0x9c00180c909fa 0x20b400e88df09ae 0x20b400e88df0066 0x10a004c0050002)))) (q (q (q (w 0xf22006c0050002 0x29c1e883d30566 0xc5c031805714ba 0x212c066886702ee) (w 0xdc464400b8016 0x400688df0016 0x7f2005c0050012 0x65c0038077050a)) (q (w 0x24432a800300f2 0xe00180cb0a6a 0xc425806d00c5 0x2324004800b000a) (w 0x4433800d11be 0x1da43cc866a8007 0x24441f88d2d0c7e 0xb4433854d0006))) (q (w 0x2324004800b000a 0x3446f8093128a 0x3446f80cd0002 0xdc02240038002) (w 0x1cc0018001000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h10 h28 h36 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h124 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2697951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R Z1761 u100 100),(R u120 Z2794 120)⟩,⟨⟨Z262,Z4017,Z262,Z262⟩,(R u85 Z1106 85),(R u37 Z1969 37),Z3192⟩,⟨⟨Z516,Z4100,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3512⟩,⟨Z681,Z1544,Z2557,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u36 Z1819 36),(R u120 Z2886 120)⟩,⟨⟨Z335,Z4036,Z335,Z335⟩,(R u21 Z1144 21),(R (R Z2035 u48 48) u56 56),(R u64 Z3277 64)⟩,⟨⟨Z539,(R Z4132 u127 127),Z539,Z539⟩,(R (R Z1366 u28 28) u59 59),Z2348,Z3570⟩,⟨Z750,Z1572,Z2598,Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u101 Z1890 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z404 u80 80),Z4057,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1190,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3375⟩,⟨⟨Z559,(R Z4160 u127 127),Z559,Z559⟩,(R u85 Z1487 85),Z2380,Z3618⟩,⟨Z788,(R u64 Z1621 64),Z2649,Z3825⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,(R u85 Z1062 85),(R u37 Z1915 37),Z3105⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u120 Z1226 120),(R (R Z2195 u44 44) u59 59),Z3462⟩,⟨Z619,Z1519,(R u112 Z2463 112),Z3668⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u36 Z1773 36),Z2799⟩,⟨⟨Z286,Z4021,Z286,Z286⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z520,Z4116,Z520,Z520⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u101 Z2311 101),Z3522⟩,⟨(R Z697 u10 10),Z1550,(R Z2565 u58 58),Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R (R u36 Z1839 36) u44 44),(R u120 Z2897 120)⟩,⟨⟨Z346,Z4042,Z346,Z346⟩,(R u85 Z1157 85),(R u120 (R u112 Z2051 112) 120),Z3319⟩,⟨⟨Z544,(R Z4145 u124 124),Z544,Z544⟩,(R Z1389 u92 92),(R u112 Z2359 112),Z3578⟩,⟨Z769,Z1580,(R Z2616 u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R (R Z429 u10 10) u41 41),(R Z4062 u124 124),(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,(R Z1206 u56 56),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3424⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4167 u127 127),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1496,Z2399,Z3639⟩,⟨(R Z801 u48 48),(R (R Z1653 u80 80) u92 92),Z2656,Z3840⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3979,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1935 101),(R u57 Z3118 57)⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,(R u57 Z1239 57),Z2214,Z3488⟩,⟨(R Z643 u5 5),Z1529,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3707⟩,⟨Z921,(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,Z1785,Z2824⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,Z1129,(R u101 Z1995 101),(R u64 Z3220 64)⟩,⟨⟨Z525,(R Z4121 u124 124),Z525,Z525⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2322 101),Z3545⟩,⟨(R Z719 u80 80),Z1558,Z2586,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R (R u36 Z1843 36) u44 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z353,(R Z4047 u124 124),Z353,Z353⟩,(R u85 Z1168 85),(R u121 Z2093 121),Z3325⟩,⟨⟨Z548,Z4149,Z548,Z548⟩,Z1393,(R u112 Z2366 112),Z3602⟩,⟨(R Z775 u80 80),Z1587,Z2639,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z447 65),Z4066,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1217 120),(R Z2167 u122 122),Z3436⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1506,(R u112 Z2409 112),Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u36 Z2663 36),Z3859⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u121 Z3150 121)⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,(R u57 Z1251 57),Z2220,Z3500⟩,⟨Z648,Z1536,Z2488,Z3713⟩,⟨Z925,Z1729,Z2753,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3924,(R u1 Z42 1),(R u1 Z42 1)⟩,Z968,Z1811,(R u120 Z2839 120)⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R Z3237 u59 59)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,Z1355,Z2336,Z3564⟩,⟨Z724,Z1563,(R Z2592 u122 122),Z3775⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1013 u28 28),(R u37 Z1879 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z376,Z4051,Z376,Z376⟩,Z1180,(R u121 Z2106 121),Z3338⟩,⟨⟨Z555,(R Z4156 u124 124),Z555,Z555⟩,Z1470,(R u112 Z2370 112),Z3614⟩,⟨Z780,(R Z1605 u127 127),Z2644,Z3818⟩⟩,⟨⟨⟨Z149,Z3968,Z149,Z149⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R u121 Z3039 121)⟩,⟨⟨Z489,Z4072,Z489,Z489⟩,Z1222,Z2188,Z3449⟩,⟨(R (R Z614 u80 80) u92 92),Z1513,(R u112 Z2417 112),Z3661⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3864⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u21 Z1085 21),Z1958,Z3168⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,(R u121 Z1271 121),Z2253,Z3506⟩,⟨(R Z668 u69 69),Z1540,(R Z2537 u81 81),Z3721⟩,⟨(R Z930 u81 81),Z1756,(R u120 Z2790 120),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,Z1765,Z2796⟩,⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z3194⟩,⟨⟨Z517,(R Z4101 u127 127),Z517,Z517⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2284 37),Z3515⟩,⟨Z687,Z1545,Z2560,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u36 Z1822 36),(R u120 Z2888 120)⟩,⟨⟨Z336,Z4037,Z336,Z336⟩,(R u21 Z1145 21),(R u120 (R u112 Z2045 112) 120),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,(R Z1367 u59 59),(R Z2353 u48 48),Z3572⟩,⟨Z761,Z1573,Z2607,Z3783⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1031,(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨(R Z405 u80 80),Z4058,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1193,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3399⟩,⟨⟨Z560,(R Z4161 u127 127),Z560,Z560⟩,(R u85 Z1488 85),Z2382,Z3619⟩,⟨Z789,(R u64 Z1626 64),(R u36 Z2650 36),Z3830⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3975,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u57 Z3106 57)⟩,⟨⟨Z497,(R Z4078 u127 127),Z497,Z497⟩,(R u120 Z1227 120),Z2197,Z3465⟩,⟨Z621,Z1520,(R u112 Z2466 112),Z3670⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3915 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R u36 Z1774 36),Z2804⟩,⟨⟨Z287,Z4023,Z287,Z287⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,Z1331,(R u101 Z2313 101),Z3524⟩,⟨Z702,Z1551,(R Z2567 u58 58),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u81 81),(R (R u36 Z1840 36) u44 44),(R u120 Z2898 120)⟩,⟨⟨(R Z348 u69 69),Z4043,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1158 85),(R u112 Z2052 112),Z3321⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,(R Z1390 u92 92),Z2361,Z3579⟩,⟨(R Z771 u80 80),Z1582,(R Z2618 u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3958 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,Z2158,Z3427⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1500,Z2400,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1654 u92 92) u128 128),(R u36 Z2657 36),Z3841⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3980 u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1076,(R u101 Z1936 101),Z3129⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,(R u57 Z1242 57),Z2217,Z3491⟩,⟨(R Z644 u5 5),Z1530,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3708⟩,⟨Z922,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3919,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z959,Z1791,(R Z2829 u56 56)⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u64 Z3221 64)⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,(R Z1339 u122 122),Z2325,Z3559⟩,⟨(R Z720 u80 80),Z1559,(R Z2588 u122 122),Z3769⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,Z990,(R (R u36 Z1844 36) u44 44),(R u120 Z2908 120)⟩,⟨⟨Z365,Z4048,Z365,Z365⟩,(R u85 Z1169 85),(R u121 Z2096 121),Z3327⟩,⟨⟨Z550,(R Z4151 u124 124),Z550,Z550⟩,(R u21 Z1449 21),(R u112 Z2367 112),Z3608⟩,⟨Z776,Z1591,Z2641,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),Z1905,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4068,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1218 120),(R Z2168 u122 122),Z3437⟩,⟨Z593,Z1507,(R u112 Z2412 112),Z3656⟩,⟨Z883,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u36 Z2667 36),Z3861⟩⟩,⟨⟨⟨Z178,Z3987,Z178,Z178⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R Z3155 u127 127)⟩,⟨⟨Z505,Z4090,Z505,Z505⟩,Z1256,Z2221,Z3501⟩,⟨Z657,Z1537,(R u57 Z2490 57),Z3715⟩,⟨Z926,Z1732,Z2771,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R Z1813 u100 100),(R u120 Z2842 120)⟩,⟨⟨Z300,(R Z4033 u127 127),Z300,Z300⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u64 Z3265 64)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R (R Z1363 u28 28) u59 59),Z2339,Z3566⟩,⟨Z747,Z1565,(R Z2593 u122 122),Z3776⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1014 u28 28),(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R Z400 u80 80),Z4052,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1182,Z2112,Z3339⟩,⟨⟨Z556,(R Z4157 u124 124),Z556,Z556⟩,(R u85 Z1475 85),(R u112 Z2371 112),Z3615⟩,⟨Z782,Z1606,Z2645,Z3820⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3970,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R u121 Z3040 121)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,(R u120 Z1223 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3452⟩,⟨(R (R Z616 u80 80) u92 92),Z1514,Z2421,Z3663⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),(R u120 Z2686 120),Z3866⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4011 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1086 21),(R u37 Z1959 37),(R u64 Z3172 64)⟩,⟨⟨Z512,(R Z4097 u124 124),Z512,Z512⟩,(R u121 Z1274 121),(R u112 Z2256 112),Z3508⟩,⟨(R Z669 u69 69),Z1541,Z2541,Z3722⟩,⟨(R Z931 u81 81),Z1757,(R u120 Z2791 120),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u36 Z1770 36),Z2797⟩,⟨⟨(R Z272 u5 5),Z4019,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z3204⟩,⟨⟨Z518,(R Z4102 u127 127),Z518,Z518⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u101 Z2304 101),Z3517⟩,⟨(R Z692 u10 10),Z1546,(R Z2562 u58 58),Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3932,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u36 Z1828 36),(R u120 Z2889 120)⟩,⟨⟨Z343,Z4039,Z343,Z343⟩,Z1154,(R u112 Z2046 112),Z3317⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,Z1381,(R u112 Z2356 112),Z3574⟩,⟨Z763,Z1574,Z2613,Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1034,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1194,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3408⟩,⟨⟨Z564,(R Z4165 u124 124),Z564,Z564⟩,(R u85 Z1490 85),Z2394,Z3620⟩,⟨Z791,(R Z1627 u28 28),Z2651,Z3833⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3976,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,(R u120 Z1228 120),Z2202,Z3467⟩,⟨Z622,Z1524,(R (R u112 Z2482 112) u128 128),Z3689⟩,⟨Z908,Z1712,(R u37 (R u21 Z2719 21) 37),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u36 Z1775 36),Z2806⟩,⟨⟨Z288,Z4024,Z288,Z288⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3525⟩,⟨Z714,Z1553,Z2577,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u81 81),(R u36 Z1841 36),(R u120 Z2901 120)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),(R u120 Z2053 120),Z3322⟩,⟨⟨Z546,(R Z4147 u127 127),Z546,Z546⟩,(R Z1391 u92 92),Z2362,Z3591⟩,⟨(R Z772 u80 80),Z1584,(R Z2619 u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),(R Z4064 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),(R Z2164 u122 122),Z3432⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1501,Z2401,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1655 u80 80) u92 92) u128 128),(R u36 Z2661 36),Z3854⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3981,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z502,Z4087,Z502,Z502⟩,(R u57 Z1245 57),Z2218,Z3495⟩,⟨Z645,Z1532,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3710⟩,⟨Z923,(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z962,Z1808,(R Z2830 u56 56)⟩,⟨⟨(R Z294 u69 69),Z4029,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z3227⟩,⟨⟨Z529,(R Z4123 u127 127),Z529,Z529⟩,(R (R Z1340 u92 92) u122 122),Z2329,Z3560⟩,⟨(R Z721 u80 80),Z1560,(R Z2589 u122 122),Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R u37 Z1873 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z373,(R Z4049 u127 127),Z373,Z373⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z3328⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,(R u21 Z1452 21),(R u112 Z2368 112),Z3610⟩,⟨Z778,Z1596,Z2642,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,Z1219,(R Z2169 u122 122),Z3439⟩,⟨Z606,Z1511,(R u112 Z2413 112),Z3658⟩,⟨Z894,Z1659,(R u120 Z2674 120),Z3862⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z3158⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,(R u121 Z1265 121),Z2222,Z3503⟩,⟨Z660,Z1538,Z2511,Z3716⟩,⟨Z927,Z1737,(R Z2776 u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3926,(R Z61 u10 10),(R Z61 u10 10)⟩,Z970,(R Z1814 u100 100),Z2851⟩,⟨⟨Z331,Z4034,Z331,Z331⟩,(R u21 Z1142 21),Z2009,(R u64 Z3268 64)⟩,⟨⟨Z533,(R Z4130 u124 124),Z533,Z533⟩,(R (R Z1364 u28 28) u59 59),Z2346,Z3568⟩,⟨Z748,Z1566,Z2594,Z3778⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨⟨(R Z401 u80 80),Z4054,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1187,Z2117,Z3341⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,(R u85 Z1481 85),Z2374,Z3616⟩,⟨Z783,Z1609,Z2646,Z3821⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3971,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z3041 121)⟩,⟨⟨Z492,Z4074,Z492,Z492⟩,(R u120 Z1224 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3454⟩,⟨(R (R Z617 u80 80) u92 92),Z1517,(R Z2434 u127 127),Z3665⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u100 100) u124 124),Z3868⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4013,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u64 Z3174 64)⟩,⟨⟨Z513,(R Z4098 u124 124),Z513,Z513⟩,(R u121 Z1277 121),(R u112 Z2262 112),Z3509⟩,⟨Z671,Z1542,Z2548,Z3724⟩,⟨(R Z932 u81 81),Z1758,(R u120 Z2792 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u36 Z1771 36),Z2798⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R (R Z1313 u10 10) u58 58),(R u101 Z2310 101),Z3521⟩,⟨(R Z694 u10 10),Z1547,(R Z2563 u58 58),Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3933,(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,(R u36 Z1834 36),(R u120 Z2895 120)⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R u85 Z1156 85),(R u120 Z2047 120),Z3318⟩,⟨⟨Z543,Z4143,Z543,Z543⟩,(R Z1388 u92 92),(R u112 Z2358 112),Z3577⟩,⟨Z765,Z1577,(R Z2615 u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,(R (R (R Z2142 u10 10) u41 41) u58 58),Z3410⟩,⟨⟨Z565,(R (R Z4166 u124 124) u127 127),Z565,Z565⟩,(R u85 Z1493 85),Z2395,Z3635⟩,⟨Z794,Z1634,(R u36 Z2655 36),Z3835⟩⟩,⟨⟨⟨Z158,(R Z3978 u124 124),Z158,Z158⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R u57 Z3117 57)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,Z1235,Z2203,Z3470⟩,⟨(R Z642 u5 5),Z1527,(R u112 (R Z2483 u80 80) 112),Z3694⟩,⟨Z920,(R u36 Z1723 36),(R u37 (R u21 Z2720 21) 37),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3917 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,Z1782,Z2823⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,Z1128,(R u101 Z1988 101),(R u64 Z3219 64)⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2320 101),Z3540⟩,⟨(R Z718 u80 80),Z1557,Z2583,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u81 81),(R (R u36 Z1842 36) u44 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u120 (R u112 Z2057 112) 120),Z3323⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,(R Z1392 u92 92),Z2365,Z3598⟩,⟨(R Z773 u80 80),Z1585,Z2630,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3960 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z4065,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R Z2166 u122 122),Z3433⟩,⟨(R (R Z590 u28 28) u44 44),Z1503,(R Z2406 u48 48),Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1656 u80 80) u128 128),Z2662,Z3858⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨Z503,Z4088,Z503,Z503⟩,(R u57 Z1248 57),Z2219,Z3498⟩,⟨Z647,Z1533,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3712⟩,⟨Z924,(R u36 Z1728 36),(R u101 (R u85 Z2746 85) 101),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,Z1809,(R u120 Z2838 120)⟩,⟨⟨(R Z296 u69 69),(R Z4031 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z3231⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,Z1341,Z2335,Z3563⟩,⟨(R Z723 u80 80),Z1562,(R Z2591 u122 122),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1011 u28 28),(R u37 Z1875 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z375,Z4050,Z375,Z375⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3331⟩,⟨⟨Z554,(R Z4153 u127 127),Z554,Z554⟩,(R u21 Z1461 21),(R u112 Z2369 112),Z3613⟩,⟨Z779,(R Z1603 u127 127),Z2643,Z3817⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,(R u120 Z1221 120),Z2170,Z3445⟩,⟨(R (R Z612 u80 80) u92 92),Z1512,(R u112 Z2415 112),Z3660⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),Z2677,Z3863⟩⟩,⟨⟨⟨Z181,Z4003,Z181,Z181⟩,(R u21 Z1083 21),Z1957,(R u64 Z3162 64)⟩,⟨⟨Z507,Z4093,Z507,Z507⟩,(R u121 Z1268 121),(R u112 Z2250 112),Z3505⟩,⟨(R Z665 u69 69),Z1539,(R u121 Z2516 121),Z3718⟩,⟨Z929,Z1755,(R Z2777 u56 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R Z1815 u100 100),(R Z2858 u127 127)⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,(R u21 Z1143 21),Z2011,(R u64 Z3271 64)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,(R (R Z1365 u28 28) u59 59),Z2347,Z3569⟩,⟨Z749,Z1571,Z2595,Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨(R Z403 u80 80),Z4055,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1188,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3372⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,(R u85 Z1482 85),Z2375,Z3617⟩,⟨Z785,Z1620,Z2647,Z3823⟩⟩,⟨⟨⟨Z152,Z3973,Z152,Z152⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z495,(R Z4076 u124 124),Z495,Z495⟩,Z1225,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3458⟩,⟨Z618,Z1518,(R u112 Z2462 112),Z3666⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),Z2700,Z3870⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4015 u127 127),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R Z3183 u58 58)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1288,(R (R Z2273 u100 100) u124 124),Z3510⟩,⟨Z680,Z1543,Z2551,Z3742⟩,⟨(R Z934 u81 81),(R Z1760 u100 100),(R u120 Z2793 120),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

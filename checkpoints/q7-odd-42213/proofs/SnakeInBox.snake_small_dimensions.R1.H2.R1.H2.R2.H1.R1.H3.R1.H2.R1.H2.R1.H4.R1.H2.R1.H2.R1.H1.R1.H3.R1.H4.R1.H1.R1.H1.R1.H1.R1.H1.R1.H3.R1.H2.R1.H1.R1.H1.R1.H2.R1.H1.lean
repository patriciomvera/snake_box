import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 121510599237843) (lf 3309875)) (node (lf 9887797121271134789636) (lf 12148056213) (lf 52232909938719) (lf 3457381)) (node (lf 7895918115861830975622) (lf 4362477601) (lf 68726792429645) (lf 126455112319016)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 16980599005) (lf 55528894275589))) (node (node (lf 11074084997) (lf 12819243183) (lf 999917878962176198) (lf 3547567)) (node (lf 3422724115) (lf 8254906427) (lf 59930162274341) (lf 3391859)) (node (lf 972865490711117960) (lf 11953940565911115702276) (lf 16040911055) (lf 126456722931776)) (node (lf 30239724216359) (lf 7315628109) (lf 3227907) (lf 30239724216359))) (node (node (lf 13355835527) (lf 97318524493969) (lf 1117012018962432152) (lf 3244363)) (node (lf 29138736029701) (lf 16980123805) (lf 13208337187768711561254) (lf 83572547584016)) (node (lf 52231030431759) (lf 56630687883271) (lf 1007667) (lf 138553766936676)) (node (lf 127005875364007) (lf 14966989007) (lf 3227925) (lf 127005875364007))) (node (node (lf 79791760605864921497911300) (lf 3959873587) (lf 51132995575837) (lf 3178845)) (node (lf 99516339626117) (lf 106115691405471) (lf 66527500509225) (lf 100066027552796)) (node (lf 10625612834976674545680) (lf 12101532526851584983048) (lf 2040024) (lf 10625612834976674545680)) (node (lf 1044931881915957412) (lf 6107603027) (lf 3326245) (lf 1044931881915957412)))) (node (node (node (lf 1106053) (lf 11611185293) (lf 972894631594852500) (lf 3506485)) (node (lf 112711552966797) (lf 1396149973036711974) (lf 14967070879) (lf 3408231)) (node (lf 153933775577108) (lf 106115624206496) (lf 16980484325) (lf 1474612)) (node (lf 125905692598437) (lf 181425459019852) (lf 16040845503) (lf 125905692598437))) (node (node (lf 13221666949) (lf 16040452263) (lf 119311441764553) (lf 3342661)) (node (lf 14161191059) (lf 1532059) (lf 13134568226422339960868) (lf 3408249)) (node (lf 10404369013426501156891) (lf 117111478853765) (lf 16040714415) (lf 125357748158536)) (node (lf 56628540153895) (lf 15906480325) (lf 3350935) (lf 56628540153895))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 8255168603) (lf 3178833)) (node (lf 46731190509573) (lf 16979959965) (lf 1071984270166769830) (lf 86871619387416)) (node (lf 18144022470681) (lf 113812943986823) (lf 1666398938913718322) (lf 18144022470681)) (node (lf 1035923583082487942) (lf 13893165199) (lf 3490073) (lf 1035923583082487942))) (node (node (lf 110511187370119) (lf 12550840499) (lf 139103053766869) (lf 3211615)) (node (lf 100615582834835) (lf 106115691307167) (lf 15638257865) (lf 138548935098396)) (node (lf 88521223381137) (lf 119310502125765) (lf 8389615707) (lf 88521223381137)) (node (lf 1044931881915941000) (lf 6107586579) (lf 3326247) (lf 1044931881915941000)))) (node (node (node (lf 1089541) (lf 1433647) (lf 1540282755446358086) (lf 3473719)) (node (lf 26940249612297) (lf 1396149973036711974) (lf 1004422578034032798) (lf 3178861)) (node (lf 88520954929301) (lf 55531042054213) (lf 16980484269) (lf 105565330604086)) (node (lf 99517413499013) (lf 14631420108) (lf 15973728446) (lf 99517413499013))) (node (node (lf 2617319431) (lf 1450033) (lf 119311441666201) (lf 3260743)) (node (lf 29138736029715) (lf 12550840477) (lf 1062977070778040516) (lf 3187075)) (node (lf 1286173) (lf 125908377182341) (lf 16040960209) (lf 1736788)) (node (lf 10846928735012546469894) (lf 5436465223) (lf 3178761) (lf 10846928735012546469894))) (node (node (lf 40134925950983) (lf 11879686289) (lf 14967070931) (lf 3391829)) (node (lf 99516071190675) (lf 1564735) (lf 57731273498697) (lf 109961363914776)) (node (lf 35736342749209) (lf 127008023044231) (lf 1859795) (lf 35736342749209)) (node (lf 26940786647049) (lf 14027448465) (lf 3522847) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 1482805) (lf 121510330736797) (lf 3514795)) (node (lf 100615582834823) (lf 12819325087) (lf 15638241449) (lf 1294366)) (node (lf 725166411895472272) (lf 128107668906181) (lf 2072827) (lf 725166411895472272)) (node (lf 163831125229612) (lf 14698602707) (lf 3522857) (lf 163831125229612)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 122610110882003) (lf 3326271)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 15504023779) (lf 3285391)) (node (lf 119307817394313) (lf 46734412128261) (lf 1135037413527748780) (lf 126456051843126)) (node (lf 810742502202318980) (lf 7315529805) (lf 211114555015232) (lf 810742502202318980))) (node (node (lf 10134560903) (lf 26941055115281) (lf 136903762026649) (lf 3490121)) (node (lf 46732801122323) (lf 12953493661) (lf 1062977070777794724) (lf 3416479)) (node (lf 10478164982626875768844) (lf 56630151028807) (lf 130857723101360) (lf 1884262)) (node (lf 127005338443943) (lf 7449731143) (lf 3211535) (lf 127005338443943))) (node (node (lf 40133852274697) (lf 1466419) (lf 1810525) (lf 3359063)) (node (lf 99516339658901) (lf 34638576148511) (lf 57731273269289) (lf 126454038577176)) (node (lf 35736342732817) (lf 1646665) (lf 2039929) (lf 35736342732817)) (node (lf 10920940892388331913224) (lf 14027399313) (lf 3178789) (lf 10920940892388331913224))) (node (node (lf 110512261177481) (lf 1387137825643986964) (lf 1135028616763703452) (lf 3309923)) (node (lf 118209782145171) (lf 7084410014100092207262) (lf 16712016041) (lf 105564391079976)) (node (lf 29139809902597) (lf 7969930299079227113608) (lf 2072701) (lf 29139809902597)) (node (lf 1417261) (lf 1531274456545771588) (lf 3260715) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 119311307530389) (lf 3375413)) (node (lf 86321394720901) (lf 99517749035156) (lf 52232641437727) (lf 3506533)) (node (lf 7896026205551422750854) (lf 1441187619047604256) (lf 68726792429613) (lf 138549740404776)) (node (lf 10773348923201055662084) (lf 647245) (lf 16980484317) (lf 10773348923201055662084))) (node (node (lf 13221568645) (lf 16040468655) (lf 999917878962176150) (lf 3178821)) (node (lf 10109185075051814354963) (lf 3959840795) (lf 13134568226422340206660) (lf 3539315)) (node (lf 17044376608787) (lf 117111747322053) (lf 16040911023) (lf 136352327729216)) (node (lf 25841275035655) (lf 14832771277) (lf 3252619) (lf 25841275035655))) (node (node (lf 11208417415) (lf 11879702697) (lf 6376104027) (lf 3260747)) (node (lf 46730922074117) (lf 12148121757) (lf 13208364209916567142438) (lf 100065222246416)) (node (lf 10551816850933027127310) (lf 12027736546106405347334) (lf 811091) (lf 10551816850933027127310)) (node (lf 127005338427527) (lf 16040730831) (lf 3375385) (lf 127005338427527))) (node (node (lf 92918464454791) (lf 3691405331) (lf 68725718556701) (lf 3244381)) (node (lf 117108525670533) (lf 12953575611) (lf 15638257893) (lf 105563585773596)) (node (lf 88521357631633) (lf 12101532530700077023240) (lf 16712007896) (lf 88521357631633)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 3211559) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 990909030104334484) (lf 3522869)) (node (lf 9961593105864873598982) (lf 170428463505458) (lf 14967038159) (lf 3457383)) (node (lf 153933305774088) (lf 1613893) (lf 15906676941) (lf 125356405981236)) (node (lf 99517145063557) (lf 1695949) (lf 16779165918) (lf 99517145063557))) (node (node (lf 13221798021) (lf 16040583343) (lf 136903762043093) (lf 3162439)) (node (lf 7748434236364146507923) (lf 12953542837) (lf 130307497681093) (lf 3473785)) (node (lf 10404369013426366930962) (lf 125907571875973) (lf 16040911055) (lf 126457259802696)) (node (lf 56627600613383) (lf 15906480269) (lf 3416479) (lf 56627600613383))) (node (node (lf 1122313) (lf 106114751766697) (lf 14967087323) (lf 3211601)) (node (lf 46732801187861) (lf 864793395117523100) (lf 1071983720075411622) (lf 92369177608216)) (node (lf 18144022470673) (lf 118210990497927) (lf 2056419) (lf 18144022470673)) (node (lf 1035927981531652230) (lf 16040845519) (lf 3522841) (lf 1035927981531652230))) (node (node (lf 110512261111943) (lf 12148170899) (lf 121510733455517) (lf 3277151)) (node (lf 118207768879251) (lf 12953575599) (lf 15638257833) (lf 92369580261406)) (node (lf 106113677893785) (lf 119311039013063) (lf 8389615675) (lf 106113677893785)) (node (lf 385069) (lf 14430150867) (lf 3375401) (lf 385069)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 188022797295698) (lf 3506487)) (node (lf 82209907429028706310520840) (lf 105015642742935) (lf 1859683) (lf 3244397)) (node (lf 88520954929289) (lf 46734143692805) (lf 15906480301) (lf 109963377180726)) (node (lf 125906229502117) (lf 1679437) (lf 137454927200446) (lf 125906229502117))) (node (node (lf 4764803079) (lf 35737416622121) (lf 136903762043033) (lf 3342663)) (node (lf 46730922074131) (lf 16980074677) (lf 1062977070778040484) (lf 3219847)) (node (lf 10477894764999764770828) (lf 1026932878649892996) (lf 16040927409) (lf 136353669906516)) (node (lf 10847144912193109417990) (lf 6376005711) (lf 3227913) (lf 10847144912193109417990))) (node (node (lf 22541666164741) (lf 12953460905) (lf 16846151899) (lf 3473749)) (node (lf 117108257235091) (lf 35738356244535) (lf 57731273498665) (lf 116558433779736)) (node (lf 35736342749201) (lf 963883583378350214) (lf 1859763) (lf 35736342749201)) (node (lf 10920940892388331929636) (lf 14027432137) (lf 3178785) (lf 10920940892388331929636))) (node (node (lf 110511187370117) (lf 29140480991253) (lf 139103053717661) (lf 3162467)) (node (lf 118207768879239) (lf 12819292335) (lf 136904835899593) (lf 138549069316126)) (node (lf 1351717) (lf 128107668971721) (lf 16980599003) (lf 1351717)) (node (lf 1433773) (lf 14430134419) (lf 3162411) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 7449600047) (lf 122610110881991) (lf 3350935)) (node (lf 7674638247921714299016) (lf 104465886920854) (lf 15436906723) (lf 3342703)) (node (lf 720660063086346376) (lf 55531042021381) (lf 1957999) (lf 138550679928886)) (node (lf 1026915284316102788) (lf 6241755205) (lf 3162371) (lf 1026915284316102788))) (node (node (lf 11208302727) (lf 35737416572945) (lf 136903761928345) (lf 3539273)) (node (lf 15944596496389) (lf 16980123829) (lf 1892455) (lf 3383707)) (node (lf 14832345237) (lf 56630687899719) (lf 130857454665904) (lf 2031736)) (node (lf 100616656707719) (lf 7449862223) (lf 3522833) (lf 100616656707719))) (node (node (lf 40134926016521) (lf 3691421747) (lf 68725718605909) (lf 3408215)) (node (lf 99516071190661) (lf 34638307647519) (lf 66527500738633) (lf 136349643374616)) (node (lf 35736342700049) (lf 44535120453701) (lf 25233924200) (lf 35736342700049)) (node (lf 97318121824421) (lf 941365585509941392) (lf 3195173) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 1387137825643986964) (lf 1135028616763637916) (lf 3342691)) (node (lf 100615985488007) (lf 1581121) (lf 15638012073) (lf 109962437656616)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 68727732019293) (lf 55528894308389)) (node (lf 3288703013) (lf 1531274456545771540) (lf 3309867) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 1450157) (lf 990910679573217476) (lf 3391797)) (node (lf 95118293082253) (lf 1499191) (lf 1576312102422429726) (lf 3539301)) (node (lf 1253401) (lf 12953575585) (lf 1639370194458083372) (lf 100067638165556)) (node (lf 10773348927599370608644) (lf 745549) (lf 139105000063196) (lf 10773348927599370608644))) (node (node (lf 11074117765) (lf 12819226791) (lf 972895731106496662) (lf 3227973)) (node (lf 10134659219) (lf 1564859) (lf 13134568226422340206628) (lf 3252619)) (node (lf 32437673631771) (lf 125907840344261) (lf 1958095) (lf 116561655005256)) (node (lf 56628003282983) (lf 15906513101) (lf 3293443) (lf 56628003282983))) (node (node (lf 13355901063) (lf 106114751783057) (lf 8255152219) (lf 3293515)) (node (lf 46732801155093) (lf 16980025517) (lf 1071984270166999238) (lf 109960827043856)) (node (lf 122606352326807) (lf 118211393167559) (lf 811059) (lf 122606352326807)) (node (lf 127005875298439) (lf 14966972615) (lf 3408153) (lf 127005875298439))) (node (node (lf 110510650499207) (lf 11289668611578937106450) (lf 12839492372788972978204) (lf 3277149)) (node (lf 117110136283269) (lf 106115691372719) (lf 128108608659657) (lf 1277980)) (node (lf 106113677910173) (lf 12101532530700077006856) (lf 16712007896) (lf 106113677910173)) (node (lf 1044928033423917192) (lf 6107619411) (lf 3227943) (lf 1044928033423917192)))) (node (node (node (lf 1204359) (lf 1941677) (lf 990910679573102740) (lf 3359031)) (node (lf 87420906365063) (lf 170427993702438) (lf 14967038111) (lf 3506535)) (node (lf 153933775577096) (lf 46734412161093) (lf 15906676909) (lf 126455917625396)) (node (lf 125906229469349) (lf 1794253) (lf 16779165886) (lf 125906229469349))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 119311441764505) (lf 3211591)) (node (lf 1220629) (lf 12953542813) (lf 130307766132901) (lf 3506553)) (node (lf 120407194837147) (lf 125908377247941) (lf 16040911023) (lf 136352864600136)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 3547567) (lf 56628540203047))) (node (node (lf 22541666164743) (lf 11879686313) (lf 16846135515) (lf 3342673)) (node (lf 46732801122309) (lf 1135012671697354924) (lf 1908841) (lf 100065759117336)) (node (lf 35736342749213) (lf 127007083520135) (lf 2056403) (lf 35736342749213)) (node (lf 1384489) (lf 1513254010252525584) (lf 3326235) (lf 1384489))) (node (node (lf 84122371432581) (lf 12550856883) (lf 139103053766813) (lf 3318163)) (node (lf 100615985504407) (lf 12953575583) (lf 16712016101) (lf 100066161770526)) (node (lf 106113677893777) (lf 119311039013061) (lf 8255135803) (lf 106113677893777)) (node (lf 483373) (lf 14698586323) (lf 3408169) (lf 483373)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 188022327492678) (lf 3522871)) (node (lf 82209907429036952849072140) (lf 104465887019174) (lf 6913040483) (lf 3211631)) (node (lf 119307817394327) (lf 55530236715013) (lf 139104127590605) (lf 1490998)) (node (lf 125905692565637) (lf 5436448837) (lf 8389599297) (lf 125905692565637))) (node (node (lf 4764852231) (lf 26941189333009) (lf 136903762026697) (lf 3408201)) (node (lf 29139004465171) (lf 16980074653) (lf 1044961022799544484) (lf 3342715)) (node (lf 10478164982626875818004) (lf 1630279) (lf 130857723298000) (lf 1753174)) (node (lf 100617059377319) (lf 7449747535) (lf 3326217) (lf 100617059377319))) (node (node (lf 40133852209157) (lf 12953460881) (lf 14967070875) (lf 3490133)) (node (lf 117108525670547) (lf 35738356211759) (lf 66527500755017) (lf 1245208)) (node (lf 18143888220177) (lf 1035941177416278150) (lf 1728691) (lf 18143888220177)) (node (lf 10920940888539839889416) (lf 114912724066449) (lf 3211553) (lf 10920940888539839889416))) (node (node (lf 110512261111941) (lf 169328347856932) (lf 139103053652125) (lf 3195235)) (node (lf 118209782161559) (lf 12819292319) (lf 128108474212521) (lf 98967321215016)) (node (lf 29140078370853) (lf 119311039013001) (lf 2056411) (lf 29140078370853)) (node (lf 1532079) (lf 1744981) (lf 3195179) (lf 1532079)))) (node (node (node (lf 4630814725) (lf 91277957943850287122137102) (lf 122610110881943) (lf 3375425)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 1876069) (lf 3482023)) (node (lf 972865490711134356) (lf 11953868503918762827780) (lf 201218077605934) (lf 1572928)) (node (lf 1026919682631049348) (lf 7315497029) (lf 3187075) (lf 1026919682631049348))) (node (node (lf 13355786375) (lf 11215908654132681342992) (lf 977398781112287384) (lf 3162443)) (node (lf 29139004497941) (lf 12953428125) (lf 13208364209916567371846) (lf 3211649)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 129757943038128) (lf 2064508)) (node (lf 127005875314855) (lf 6375989263) (lf 3490067) (lf 127005875314855))) (node (node (lf 40134926082057) (lf 3959857203) (lf 51133398294557) (lf 3473751)) (node (lf 117108257235077) (lf 11732417495893935505438) (lf 66527500738601) (lf 138548666662936)) (node (lf 10625612834976808796184) (lf 40136939708425) (lf 16712007896) (lf 10625612834976808796184)) (node (lf 97318121808009) (lf 1728595) (lf 3227941) (lf 97318121808009))) (node (node (lf 24740957921293) (lf 169328347742228) (lf 1135028616360984732) (lf 3375461)) (node (lf 118209782210711) (lf 35738356162593) (lf 9150634525732254580904) (lf 1376296)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 8389501021) (lf 55528088969221)) (node (lf 7315267629) (lf 1531270608053633044) (lf 3522863) (lf 7315267629))))) (node (node (node (node (lf 141838207991812) (lf 1417381) (lf 990910679573217428) (lf 3473717)) (node (lf 112710479126669) (lf 34638307680295) (lf 14967070935) (lf 3359079)) (node (lf 1261025489527668744) (lf 12953460897) (lf 1639378441399271468) (lf 105565196386356)) (node (lf 99517413531813) (lf 745551) (lf 16846151871) (lf 99517413531813))) (node (node (lf 11074183301) (lf 11745419407) (lf 999917328870719638) (lf 3293509)) (node (lf 12013707411) (lf 1532083) (lf 13134550210374361710628) (lf 3375481)) (node (lf 50029859676187) (lf 125908377215173) (lf 1958063) (lf 1638472)) (node (lf 30239321546759) (lf 14832738501) (lf 3326211) (lf 30239321546759))) (node (node (lf 13356032135) (lf 12953460911) (lf 6376087635) (lf 3342667)) (node (lf 29139004465157) (lf 16980025501) (lf 1071984270166999206) (lf 1179664)) (node (lf 1318945) (lf 127007486189767) (lf 679987) (lf 1318945)) (node (lf 819750800968704134) (lf 16040714439) (lf 3473689) (lf 819750800968704134))) (node (node (lf 92919001325703) (lf 12282405043) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 6641530511650192507012) (lf 12953575607) (lf 16712016103) (lf 125354795368476)) (node (lf 106113677910169) (lf 114912455614661) (lf 2056315) (lf 106113677910169)) (node (lf 1044931881915957384) (lf 5839151123) (lf 3309863) (lf 1044931881915957384)))) (node (node (node (lf 9798992004) (lf 15906218125) (lf 1761367) (lf 3408183)) (node (lf 96217938927759) (lf 170428463505446) (lf 14966972575) (lf 3539303)) (node (lf 1261025489527668744) (lf 55530505183301) (lf 16980484301) (lf 138550545711156)) (node (lf 125905424130181) (lf 1794255) (lf 16779034814) (lf 125905424130181))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 136903762043081) (lf 3227975)) (node (lf 15944596496403) (lf 16980123835) (lf 128108474179749) (lf 3539321)) (node (lf 981886983952629915) (lf 117111747289221) (lf 16040714415) (lf 138551887888456)) (node (lf 56628540137479) (lf 1695823) (lf 3383707) (lf 56628540137479))) (node (node (lf 40133852209159) (lf 12953460909) (lf 14832853147) (lf 3375445)) (node (lf 83417800140907063963435012) (lf 1135012671697289372) (lf 66527500755045) (lf 105563317338136)) (node (lf 18144022437905) (lf 127008023109831) (lf 2056371) (lf 18144022437905)) (node (lf 22542605918217) (lf 14027448521) (lf 3522845) (lf 22542605918217))) (node (node (lf 110510650499205) (lf 12282388627) (lf 139103053717709) (lf 3342687)) (node (lf 118208171548823) (lf 12819325111) (lf 15638241481) (lf 105563719991326)) (node (lf 106113677861009) (lf 114912455598217) (lf 1702428837122097210) (lf 106113677861009)) (node (lf 483375) (lf 14295916691) (lf 3457321) (lf 483375)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 188022797295686) (lf 3211583)) (node (lf 6493974569610265067656) (lf 104465887019158) (lf 194620404039779) (lf 3244399)) (node (lf 119307817394325) (lf 55531042086981) (lf 139104127590573) (lf 125356540198966)) (node (lf 125906229436549) (lf 6241787981) (lf 25770819648) (lf 125906229436549))) (node (node (lf 4765048839) (lf 35737416605737) (lf 119311307448473) (lf 3457353)) (node (lf 46731190509587) (lf 12953493677) (lf 1062975421309026468) (lf 3391869)) (node (lf 10478164982626875817996) (lf 47834058006599) (lf 130857723297968) (lf 1867876)) (node (lf 96218610196615) (lf 6375989319) (lf 3178765) (lf 96218610196615))) (node (node (lf 22541666230281) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 3539285)) (node (lf 117110136283283) (lf 35738356211743) (lf 66527500754985) (lf 125354526933016)) (node (lf 35736342732825) (lf 1035945575865442438) (lf 137454121795762) (lf 35736342732825)) (node (lf 10920940892388331929608) (lf 14027432081) (lf 3326241) (lf 10920940892388331929608))) (node (node (lf 92919001391241) (lf 169328347856916) (lf 995415378645057692) (lf 3228003)) (node (lf 100615985488019) (lf 12819226783) (lf 16712016073) (lf 100066832859176)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 2056379) (lf 55528357437477)) (node (lf 12483674284) (lf 51132995510293) (lf 3244331) (lf 12483674284)))) (node (node (node (lf 10000343173) (lf 11879702695) (lf 122609976533143) (lf 3522881)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 59930162520133) (lf 3359091)) (node (lf 972861642219094152) (lf 11953940561512800755716) (lf 1958119) (lf 125357211287616)) (node (lf 1368103) (lf 5167947789) (lf 3195139) (lf 1368103))) (node (node (lf 10134610055) (lf 106114751783081) (lf 1117012018962530456) (lf 3195211)) (node (lf 46731190542357) (lf 16980123821) (lf 13208364209916567371814) (lf 3342721)) (node (lf 52231030448159) (lf 56630687948871) (lf 1007715) (lf 126459138850916)) (node (lf 127004935774343) (lf 14027448519) (lf 3178773) (lf 127004935774343))) (node (node (lf 79791760533807327459983364) (lf 3557187603) (lf 68725718556749) (lf 3490135)) (node (lf 117110136316053) (lf 106115691405495) (lf 57731139051561) (lf 92369446043676)) (node (lf 10625612834976808796176) (lf 12101532530700077023300) (lf 2040040) (lf 10625612834976808796176)) (node (lf 792726454291169416) (lf 5839167571) (lf 3309861) (lf 792726454291169416))) (node (node (lf 42333143965709) (lf 12148170917) (lf 1826911) (lf 3391845)) (node (lf 118209782145159) (lf 4362592305) (lf 1941613) (lf 125355600674856)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 1711436586065690716) (lf 55528894341157)) (node (lf 3020201997) (lf 1531274456545656852) (lf 3178801) (lf 3020201997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5a208c33b0821 0xf7c209474384ce 0xb8c17581f68e8b 0x1d1e35c867e85c7) (w 0x170c2d78659082d 0x1aec32c4749821a 0x1d3635d860c8e97 0x1ae435b474f8b86)) (q (w 0x1d462a6858a8d6f 0x104a3a9c74b0b85 0x96c14547558a8e 0x1d662b885848eaf) (w 0x10223adc3df07f5 0x9da3aec0e50652 0xba40fb475f817a 0x125425e42e185c2))) (q (q (w 0x1d8621d872685d3 0x101a3b1c6d50e76 0x1aec327476581be 0x149c11747678cb2) (w 0x1dae28487588ed3 0x15223b6c1670de1 0x7da34fc5af0d3e 0x10dc398476f85ee)) (q (w 0x10c439a47718e4e 0x1a7432e44318e4e 0x150c253465d8d16 0x1dd617a82968ee7) (w 0x12c23bbc6b90ca1 0xc8c202477989ea 0x1df626787368ef7 0x15923bfc74d0c39)))) (q (q (q (w 0x92c0fb478189ee 0x1e1630682888f07 0x19123c3c25b04f1 0x7c41c485fb0cda) (w 0x1e2e29381f68f13 0x14da3c6c1bb0531 0xbb4184478f8a4e 0x1ae4354479182ce)) (q (w 0xfac20347938c0a 0x1e5e2a284a68f2b 0x18223ccc6b90c09 0x9e43cdc6550ce2) (w 0x1a74329479d87fa 0x1e7e25383fd0d02 0x1952177c2ef03ed 0x94c0f446558ce2))) (q (q (w 0x1e8e0b5871c8f43 0x1a1a3d2c7770d51 0x151c1fe47a78d76 0x17ee2fd81f08f53) (w 0x7a23d5c24d03d1 0xc223d6c24b030e 0x36409047af84a6 0x94c0f347b182d6)) (q (w 0x1ae42f647b389f6 0xc9c25a45ed8c0a 0x1ede21a85628f6b 0x162a3dcc54704ed) (w 0x16c36047bb8ae2 0x1ef635285a08d83 0x7da3dfc0070bee 0x19023e0c2b3058a))))) (q (q (q (q (w 0x1ef61c480070f7a 0x19023e1c25b04e9 0x99c14147c58d4a 0x1f2612d82888f8f) (w 0xad615a82c903ed 0x169a3e5c17b094d 0x150c25145a78b52 0x16ac328867f07f2)) (q (w 0x16ae13685568b53 0x184c328c6710cbd 0x1f3613681f68cff 0x12c23e7c5730aad) (w 0x15dc0fb47d18a16 0x1f5633f828c8fa7 0x18e23ebc3bf0a75 0x16b42e546398ce2))) (q (q (w 0xc2415e82e08b97 0xc441fc416582ca 0x168c2d080068fb3 0x168e2d787848b43) (w 0x14dc29d83a50a31 0x17c62d685f08f0b 0x7da30ac5ad0c29 0x16b430547db8372)) (q (w 0x182e3df81f08b5b 0x164a2fbc5f703e1 0x1741b047bf85a2 0x190632083888fbb) (w 0x7da3efc2ab03ed 0x115a158c2c30562 0x4b62ba8489025a 0x171222bc5090965)))) (q (q (q (w 0x9e2302c6050d72 0x1a7431b47e1818a 0x12ca3f1c5c70c6f 0x1d3c08645178a2e) (w 0x1f963bb85c48e9f 0x166e2ce859b000d 0x16422cec69d0bdd 0x1d4c20a45ef88fe)) (q (w 0x1f563ea84148fcf 0xa3a3f0c5ad0fc1 0x15c42c647e985ae 0x1fb612d828c8fd7) (w 0x10523f7c3310969 0x137c0ea47f18a8e 0x183414647f382f6 0x1f8c08645af8b5e))) (q (q (w 0x1f8e12c82968c1b 0x1fca3fac3310819 0xbc42c947f780ba 0x1c440de86f88ff3) (w 0x1ff635d85ea8ff7 0x25a3ffc3eb0845 0xaa41664801844e 0xb362bb87f88553)) (q (w 0xa46148867f0829 0xb3a2bbc2b70fbd 0x17c40e9467f840e 0x1aee35d867c8fbf) (w 0x1fe613c85450949 0x200e29d83a50a6d 0x201620a85430979 0x157a403c4630eb5)))))) (q (q (q (q (q (w 0x91c184480989da 0x203623183fa9017 0x49609281270f11 0x157a083c7e5020d) (w 0x3e4007412789ce 0x1d143b383fa8fcb 0x17402b86c4901f 0xab415e81f68d8b)) (q (w 0x204632e8414855b 0x11c14c48138986 0x150c2604815808a 0x1d6c3b38414902f) (w 0x13023adc3df0676 0x197c2a286710d1a 0xc2417282ac8cbf 0x1a3412382ac8d1b))) (q (q (w 0x206e12385769033 0xa4620a865f0521 0x1a1a32fc69d0d15 0x13dc39246878ffa) (w 0x87c07881c88d17 0x1a02392c295052e 0xa9433f46818d3a 0x70414a467f8506)) (q (w 0x1ff640b84148d3b 0x1caa40bc2e70529 0x71a40ec4e109ae 0x1aec32c481f8086) (w 0xcec1888415094e 0x37c2044659892a 0x132c2a5858c8d77 0x202e171880a9043)))) (q (q (q (w 0xa0a411c51f0b15 0xfac35d48258aa6 0x169e2d38006904f 0x4d409c807d0249) (w 0x8ac29c407d8296 0x15da09ac2470612 0x130a414c30905ca 0x147c0e4482b8676)) (q (w 0x20b62c682950a4e 0xa0a177c2f305dd 0x146c2c6482f832e 0x20ce11482949063) (w 0x20d62b882f30b1a 0x99c3a182250531 0x20e624a84be906f 0x40a41dc2070505))) (q (q (w 0x187a081c00b0012 0xbbc3a1461f8c42 0x20fe24a84c0907b 0xb9c3a148418676) (w 0x99c41a87c09087 0x21163e9858c906b 0xa0c20483270335 0x41e08383fe908f)) (q (w 0x7da170c2e10611 0x2032424c2bf055e 0x153c2c6484b8196 0x213e24c84c4909b) (w 0x2122407c3df101d 0x8c2044851848e 0x174631085d08047 0x16442c785270fa5))))) (q (q (q (q (w 0x2156168858e90a7 0x215e2a085670516 0xc7c1c487c50c49 0x99c07687748f8b) (w 0xb343b7885290b3 0x206c41442cd8a3e 0x16142a584b68edf 0x7dc178858e9037)) (q (w 0x10b441348298fa6 0x21062688840904f 0x1a2d2c5a5000d 0x16f405140078b3e) (w 0x167e2f981f08147 0x7c22dec5f503e1 0x17f410e41f18bf2 0x9963008264843b))) (q (q (w 0xe222f9c63d0711 0x190c1c445f58c7e 0x17f632283888bf3 0x125a1c4c6470711) (w 0x19ec24b46018cee 0x18fe33a84968c7b 0x125a321c679092d 0x1a842a444978ce6)) (q (w 0x152635185488c8b 0x19122b7c6b50add 0x19c42e446458d72 0x28e33880a28b93) (w 0x16ea2e7c6210b9d 0x188410e45bb8c42 0x1886358862a843b 0x17ca2cfc6b10b3d)))) (q (q (q (w 0x1ac424b45f38d62 0x176e35985da892f 0x16f2003c6b3000d 0x1acc2fa45bd8d66) (w 0x18ae359863e8beb 0x17022d9c6a50b65 0x1a942ee45c18d4a 0x179635285e48bbb)) (q (w 0x18ba312c6a50c49 0x1a94300462f8d4a 0x18c634c86308c03 0x17e20f8c69903e1) (w 0x19b431345f98d32 0x169633685a48c4f 0x18622fec66d0bf9 0x186c2f046198c36))) (q (q (w 0x173630d85cc8bc3 0x16d22f4c61b0bd1 0x186c2eb45b58c36 0x186e26886588baf) (w 0x3a31fc17b0ff1 0xc0a323c0f101d2 0xb5c3ab86598efe 0x5ec3cb82748cdb)) (q (w 0x13bc19383808ce3 0x20ec010819a8ce7 0x1d1c338419b8506 0xb5c14546718f32) (w 0x19de3c982768ceb 0x129c0fe839d0f11 0x147c29b4679894a 0xbe234cc4eb0cf7))))))) (q (q (q (q (q (q (w 0x15c43dd858f0456 0x120c24085fc85f3 0x1a8e078800e8d43 0x99c352c18b0505) (w 0x1d941f7800e8d63 0x1ad618584a28d67 0x131c28681b90fa5 0x126428f86990b1a)) (q (w 0xbac18446b989e2 0x1fe642488510eff 0x1ef2428c6230639 0x9da42dc3e307c2) (w 0x1ea63cc87770f52 0x182a42ec42b0ac1 0x163a42fc1a50356 0x153421248618ae2))) (q (q (w 0x21960d4883890c7 0x432305c2610c15 0x5b437048678b96 0x2cc08446c38d86) (w 0x21ae131828a90d3 0x21b617382ed0dd9 0xa2a437c4870721 0x6a426048718a8e)) (q (w 0x1dee237877a90e7 0xd9243ac0af0b49 0xa3243bc05d0622 0x1340864879834e) (w 0x6142d285de90f7 0x21fe17a886090fb 0x22062f986910a0d 0x8f611e859f0bfd)))) (q (q (q (w 0x1eea2ffc1fd0a0d 0xadc42948838a3e 0x1302443c2e7110b 0x84c14748898a8a) (w 0xc5c2d4488b842a 0x84c41c488d8a02 0x1a043554217842e 0x223e24a855b094a)) (q (w 0x1ba615d82b90dd1 0x219e2ad88670d5d 0x22462e486ad0ab5 0xa22449c51f0fd5) (w 0xa8416e489585a2 0x226628f853a912f 0x1c4244dc4950945 0x99c14c489d8576))) (q (q (w 0xe6c1d084a8913f 0x2cc05784668953 0x19042fc85a10cca 0x119e1d084a2815f) (w 0x102a450c51f0b21 0x13fc2c248a387d6 0x229e00c81d4914b 0x1c6a454c5c90211)) (q (w 0x91c0fb48ab8576 0x1abc2e58108915b 0x224408748af8ab6 0x22c602e88669123) (w 0xe661ca83990b51 0x16a620483a708f5 0x22ce24585250f75 0x1aae2ad865f0d55))))) (q (q (q (q (w 0x17ea35ac6b50815 0x214a119c233046e 0x20ec42348b585c6 0x211e3ae826b01ae) (w 0xb1445bc2ef0b1d 0xf841fc48b98ae2 0x129429f857e9177 0x22f615b88b48a7f)) (q (w 0x93c12382e31089 0x1d3e3a7828e908b 0x134c43283b90981 0x200a1dcc1a9092a) (w 0x147c42284e90a3e 0xf3c1e98390917f 0x10241d383329183 0x2c06b88c3880e))) (q (q (w 0x1eec11588288017 0x155a462c2c510c2 0x148c26448c78ae2 0x167417f81d69193) (w 0x161c2ab42ff8b8e 0x106420e849b0e86 0x99c2af856109ce 0x10241d383908833)) (q (w 0x152c2624587880e 0x185434748cb8b16 0x233617b88528d1f 0x17aa467c2c30562) (w 0x10ac20345a38b46 0xb5c3a748d187d6 0x22b612788ac91a7 0xa0a46ac2c505c5)))) (q (q (q (w 0x1d1c25148d78a9e 0x236e06b800e91b3 0x1e0246ec0d70811 0x149c2c648df885e) (w 0x143c237875891c3 0x149c17b858c91c7 0x239e27b87b691cb 0x128a474c08d012d)) (q (w 0xa32187c30f0a02 0x17ec2d28501835e 0xed41d884bc91d7 0xed634a851c8763) (w 0xffa476c2f30529 0x15821ffc31b0186 0xe3423c48ef8866 0x14242c2447988fa))) (q (q (w 0x23c628f884488fb 0x2122479c50b0a79 0x3a47ac7eb0a4e 0xf141aa48f780d2) (w 0x135438048f98846 0xe409048fb8df6 0x147c2624039823a 0x166c311831e91fb)) (q (w 0x240624c84b291ff 0x1092419c22b1065 0x235447a490387d6 0x14b4426881691ab) (w 0x10c0e449058382 0x105c32e84bc920f 0x242e27b855e9213 0x158a486c3eb0809)))))) (q (q (q (q (q (w 0x13ce2798563885e 0xbb42c882230559 0x20cc3e9416582ca 0x243e17785910b1e) (w 0x20163a587a71009 0x20ba10fc21f0391 0x3fc481491181c2 0x21ac0d6860a9227)) (q (w 0xfea305c28f0516 0x1a9a48ac443088e 0x12642ab49178e9a 0x246e12d82769233) (w 0x9dc454c8a90c11 0x10140148406923b 0x10f621e85608053 0x1e0248fc0bd0211))) (q (q (w 0x149c2c8443b8876 0x156a491c2eb1243 0x249e3a589258d4e 0x24a629583470989) (w 0x662495c0cb04ed 0x59c08e492d8416 0x1e562168794823b 0x1022497c9270829)) (q (w 0x123c2c84931864e 0x19dc2ad49338a4a 0x24d62b888e48cef 0x109249bc5ad0d09) (w 0x9da49cc423078a 0x102249dc69f0c06 0x101a49ec407074e 0x10e42b045a98b52)))) (q (q (q (w 0x23f624c88fc8873 0x1dea49fc4f90abd 0xe023bdc3eb0852 0x248c4244941879e) (w 0x250e270855a9247 0x14f24a2c34d06f9 0xc9c206494784a6 0xfcc055494981be)) (q (w 0x2ae07580d104d6 0x101a1f9c4dd0ab5 0xb8c184494b87de 0x253e1108538929b) (w 0x156a4a8c3ef1261 0xf0c2c847a58f4a 0x21c04f43c38782 0xf3c29d495387ae))) (q (q (w 0x255e12d875e92ab 0xf3c277832706ed 0x5cc25c4345868a 0x13f60e684fc92b3) (w 0xe3c22583550841 0x14e24adc93d08f6 0x10dc4a4495d8786 0x257e17588e09293)) (q (w 0x24323cac0df0f29 0xfc4211490d864e 0x258e2a884b092c3 0x154425a892d0961) (w 0x25460698950925b 0x22924b2c50d0971 0x1912452c4a308b2 0x1d2c20a496784e6))))) (q (q (q (q (w 0x25ae173829a92d3 0x25b60c680d10505 0xa32104c2090331 0x8fc3c1496f8eaa) (w 0x6e412181e68f07 0xf1c01e835692e3 0xd824b9c3770702 0x25d6420833b039e)) (q (w 0xe861d084430711 0x31437182c70e0d 0xac0cc4977817e 0x2e406685a692f3) (w 0x25f617787ea92f7 0x1d344bfc7550515 0xa940fb49818e96 0x247a4c1c585041a))) (q (q (w 0x10dc090491f8292 0x21e40c1498580f6 0x17ec2fb85a50bba 0xa3401b84148307) (w 0x1abc35386150e96 0x184c3288744930f 0xf7c30d46518eae 0x210432e84168c37)) (q (w 0x36c41749898676 0x204640884c09317 0x20f2352c0e50d49 0xc44253498d9076) (w 0x1ac606d86b0931f 0x104a4c8c4370eb9 0x704476499388fe 0x26563d283fa91db)))) (q (q (q (w 0xa0a4cbc74d1249 0x245c14649998aaa 0x10a449849178ab6 0x146c2f7499b87d6) (w 0x267630a828c8bdf 0x1e12464c1b91191 0xfbc423499f8a3e 0x26860aa810e908f)) (q (w 0x202e15b880b0aed 0x25524d1c3270815 0x16b413a49558a4a 0x269e2ad89a58d5e) (w 0x180a4d4c79b07f5 0x10a448649ab8b5e 0x254621b8950921b 0x20e241fc4cf107d))) (q (q (w 0x13ac4b849ad899e 0xd16214834492e3 0x19b2464c4eb1191 0x133c447466d829a) (w 0x21de26f8876911f 0x25b24d7c16b1031 0x134c432496d84d6 0x2e1f7800a90cb)) (q (w 0xe62446c45f1119 0xbcc4824399872e 0x1f2e24a87ca920b 0x23ea05dc0bb10e9) (w 0x1b04368481d903a 0x259c1fe46c18d8a 0x6a412d899c8d8b 0x86c2d181d290eb)))))))) (q (q (q (q (q (q (q (w 0x21940d484d3042e 0x96c2d785ea8b47 0xf8c2a445af8352 0x17fc2d2831d0ad2) (w 0x19e400a835d073a 0x21d434284a7094a 0x16bc0ea81d30066 0x17ec2cf86270d22)) (q (w 0x6a426984c10772 0x5ec12d85a3092a 0x15b41f4854887c7 0xc7442d854887d3) (w 0x190444086250ad6 0xf84428431d873a 0x15b41f485490b36 0xe740fe83e3063a))) (q (q (w 0x1a1425384a506ba 0xcc0e983b910ea 0x6a426984c103aa 0x1a5c28e431d892a) (w 0xf8e0c0827887c3 0xfec1f4c79b04f9 0x129a2a4c58508b2 0x1e9c31b868112ea)) (q (w 0xf7c3ec864f0ca6 0x1d2c4b745a3892a 0x24dc25345af8e9a 0x1d4c3a245eb84f2) (w 0x12bc19945ff8212 0x12f2257c93d0056 0x1bca25ec4950676 0x1c3c36e871b10b2)))) (q (q (q (w 0x194e33484848c4b 0xcec20a46918bea 0x1d4e07288da8de7 0x1d4c2058369080d) (w 0xe2422d83f886d3 0xa323a9c5a711fe 0x16fc067485184c6 0x7ec0c2485b8b36)) (q (w 0x220611c83cc90eb 0x30c06280b310f9 0x75c0ea810b03f6 0x16bc353487d80ba) (w 0x249c3a248db87e6 0x15dc0dc895a91f7 0x59c183810303be 0x240908029023e))) (q (q (w 0xae415d826700e2 0x15544c880df0316 0x8a42c641b98d4a 0xc1c0ef85770453) (w 0x62c2a78071060a 0xbb43d749278d4a 0x46c35282670206 0x1c40dc842d124e)) (q (w 0x11ec205410381be 0x1a9612981de8373 0x15da493c3330815 0x46c18381df036e) (w 0xa0c135800f00ce 0x249a4adc10301be 0x249e248838d0896 0xe2c1c783330371))))) (q (q (q (q (w 0xcce24a87388373 0x163c1f6852f0921 0x249a4b3c5570b1a 0x15444b341b98372) (w 0xaec44281b90a9a 0x256c13f85770572 0x10b421b810301be 0x77a0dcc115060a)) (q (w 0x25b40c6800f036e 0x15dc08181190372 0xadc4a682ab0f06 0xb820dcc2ab0f06) (w 0x9fe1558783056e 0x2a0dcc1b902ce 0xe44c2800f12da 0x112c45e403981be))) (q (q (w 0xfbc35982bb0b52 0xe40b580df001a 0x1da2170c1030372 0xe42bb8305060e) (w 0x19c08f8043007e 0xb8400781b901be 0x120420940398206 0x169c3198342807f)) (q (w 0x42401980c30207 0xff20dcc869021a 0x17d400380c30632 0x21ac01b83430c5a) (w 0x10540dc813f051e 0x18542e587770e96 0x1abc35486a70902 0x6e61ef855b11f6)))) (q (q (q (w 0x1242170c1510219 0x166c2d843198896 0x143c1e985348827 0xa342a284be8b63) (w 0x1abc35386150f4e 0x1da60bd82788d67 0x22160f3802103c1 0x18f2493c7db0991)) (q (w 0x253619d833d12f6 0x1f324adc1510bfd 0xa6e14d8297036a 0x10323e6c2ef0b25) (w 0x259e19480dd086e 0xd4a4b6c19f0995 0x138c263496f807a 0x26160bd81d892eb))) (q (q (w 0x18be320862f0685 0x1f7e1f987df0d5d 0xa3a4c8c1a90f91 0x314085499d8352) (w 0x236e0d488da9363 0xa5a4d9c1a903ad 0x1042483c295120e 0x1fc414644118cba)) (q (w 0x12cc4bc84b08cbb 0x185443884148fe3 0x21c6353874b0d5e 0x25e612e825f10bd) (w 0x17a4dac3110f95 0xd043fe405f8826 0x1abc30a899c8827 0x26de02383548ffb)))))) (q (q (q (q (q (w 0x9f24dcc17304e9 0x5ec13a49bb82e6 0x26fe18883fc937b 0x270606283110f51) (w 0x270e188845b1175 0x27160bb823703b1 0x5f60be831b094d 0x6ac41fc341107d)) (q (w 0x17dc0d385a0938f 0xcc018865c9393 0x197601b85a68063 0x1fd2094c29f0251) (w 0x107c26547f581c6 0x1dce18887729397 0x42a4e6c0cd0b41 0xdc0eb49cf809a))) (q (q (w 0x274e1a1803313a3 0x10524eac151115d 0x23fc1fc49d7876e 0x169c1a0841493b3) (w 0xc7c22188ba93b7 0xfe245dc6290712 0x1cf2233c31708ce 0x147425f49dd9172)) (q (w 0x199423249df8a8a 0x2341ab49e18bf2 0xf261bd809d0792 0x25a61ef89690d4d) (w 0x11924f1c43f06f9 0x12c08549e5870e 0x27764ee871493cf 0x169c20a804d13a1)))) (q (q (q (w 0x23ec23f89dc93a3 0x110c05749dd8b2a 0x21dc3ec833d0732 0x18e4354877707be) (w 0x2be1db80c30d5a 0x18cc1c489c30685 0x21443de46338b4e 0xc431789e98352)) (q (w 0x24541cd83110636 0x18541fd83fd0216 0x1aa43bb86af0b96 0x1d141ef8415076e) (w 0x27ae2ad86a70e96 0x21942d082d507c1 0x1a9c3d389c70ffa 0x2bc1cc863287c3))) (q (q (w 0x1aa43bb810310ee 0x30c1db86ad0c72 0xbf40eb40af8166 0x21ec0d3804d051e) (w 0x30c05983e1015e 0x17c42e5861513d6 0xf7c20a83b70d5e 0x156c353874b0e8a)) (q (w 0x1b8a17ec9dd0dfa 0x1c721ccc6e11086 0x84c0d943e18576 0x205a43bc1d503b2) (w 0xedc2f9487b8086 0x245423289690cc2 0xf7c1fd83fd0736 0x752330c6a90eee))))) (q (q (q (q (w 0x13420a8969806e 0x27b617e871c93bb 0x11fc4f7c8870e29 0xb724f6c8fb13da) (w 0xe241308617007e 0x119c14680070436 0x271c3fe886513b6 0x1abc30a84950352)) (q (w 0x1e9c35487470eee 0x1d141ef8415076e 0x30c2ad86a70e96 0xb723fec9eb0166) (w 0x6e410a85bd0c2e 0xa3c13081d702ee 0x261c02689dd067a 0x18543fe80af034e))) (q (q (w 0xedc4f586af0be2 0x1d2c3a283df082a 0xbf44f6855b0d4e 0x4a609480a2815f) (w 0x21ac1318155029e 0x17342da85a700c2 0xc4418d80310712 0x42408589150736)) (q (w 0x10541db83fb07fa 0x1b7a2dac74507be 0x27b42da80bf0572 0x18542e587770e96) (w 0x1abc35486a70d5a 0xbf405786f90ab6 0x6140f68264815f 0x75c0f581b285fb)))) (q (q (q (w 0x61643b8875030a 0xedc02e80530f89 0x24541cd84150216 0x2bc1ef83fb07fa) (w 0x1aa43bb86af0b96 0x23ec2ad86a70e96 0xe141c1848480a7 0x169c43a89dc8367)) (q (w 0x12120f5c5e113a2 0x110c24245bd8cde 0x1cf230bc415076e 0xe2422f87370ed6) (w 0x1d2c06180b303d6 0x156c35785f10d4e 0x110c22c83df04e2 0x14c47d8415076e))) (q (q (w 0x2bc2ad86a70e96 0x177c0c246f987be 0x1ff600385a50bc6 0x22ec02e833b067a) (w 0xac24e8c485070a 0x12640cf84cb0a5a 0xcec19e872110fa 0x1b8c24283851176)) (q (w 0xcd405f85cb0e3e 0x19bc47d8415076e 0x14c06180b303d6 0x1abc2f886a70e96) (w 0x1aa43bb8271015e 0x27424eec3df0ab6 0x10541db86a90eee 0x30c05981eb0cde))))))) (q (q (q (q (q (q (w 0x1abc2f886a70e96 0xa0a4e8c3df0ab6 0x98411981d902e6 0x18f42d2869f04b2) (w 0x22ec02e833b067a 0x274424283850892 0x10541db80ad13ba 0x2cc0f5866f11f6)) (q (w 0x1a9c3a580530186 0x9c405786af0be2 0xf7c2ad86a90eee 0x26cc43a81d48467) (w 0x169408185df0352 0x274627789e29367 0x274438988b90e5d 0xfd42ac85950e6e))) (q (q (w 0xc2c19a8105081e 0x1aa43bb83f90096 0xf7c353874b082a 0x1abc2e582e100ba) (w 0x6a43f4472f8ab6 0x17402681030e5e 0x1be4119871d05c2 0x1abc2e58615015e)) (q (w 0x14c05980c308fe 0x1a9c3a58415076e 0x13647d83df0ab6 0x2cc0f5866f0c2d) (w 0x17c4353874b0186 0xf7c138855b0d5e 0xc7c1c284848467 0x19bc3148415076e)))) (q (q (q (w 0x17c4353874b03d6 0x1ddc1fc82710d5e 0x185e1ef855b0d52 0x8e40ec81ff0125) (w 0x112434f82610bf6 0x6140d0808b090a 0x17542f185df02be 0x1c2d2887d0b72)) (q (w 0xd6c19e810d0c7a 0xfe430b805d0676 0x1ddc2dd85cb0466 0x10541db80bf0d52) (w 0x30c05981eb0cde 0x1abc2f886a70e96 0xbec1ef82710ab6 0xa3416d89de8117))) (q (q (w 0x24e0dc81a9133a 0x7ac1c4845f0dd1 0xfc13886af0be2 0xf7c2ad86a70e96) (w 0x57e05980c3017e 0x7fe0ea887503ad 0x24c15c88870dc1 0x7ac34d87a70c2a)) (q (w 0x1abc2f886a70e96 0x24e1ef855b04e2 0x24c119c30d0711 0x22c01f815f07f2) (w 0x2fc23f86a90eee 0x2cc0f58415076e 0x17c4353874b0186 0xf7c138855b0d5e))))) (q (q (q (q (w 0x2bc47d8053009a 0xd7447f404d8dfa 0xd743e24053802a 0x105408583b7002a) (w 0xe6c3a289150117 0x24e1ef83fb07fa 0x1c24057c17b04f9 0x7ae062870882bf)) (q (w 0xe6c48a874b0115 0x22e1ef83fb07fa 0x1ddc04585ad02bd 0x1a9c35785cb0d52) (w 0x22e47d804d0ab6 0x22a0afc5a504c9 0x9f2026c04d03d6 0x13437e408b82fe))) (q (q (w 0xd6e163873c85b7 0x216437845b98dca 0x86c41c45d58e2a 0x1b8615c86e48c2f) (w 0x18f42ec85e90309 0x99c4c645e9892e 0x1c1c1cc871101b2 0xc4c19b87bc8733)) (q (w 0x18941f087088627 0x1c2415d873c8dd3 0x1dac16386e68df3 0x1d1617382968e5f) (w 0xb7e16f82e503ed 0x32422e84610f79 0x20e600988a688bb 0x21f6009801903b1)))) (q (q (q (w 0x762453c2350bed 0xc443fe41fd83fa 0xcec43b47fd8036 0x25402f498d86ba) (w 0x23f627188fc812b 0x19024cec76b0e6d 0x229a4e8c45f08b6 0x13bc25c42398472)) (q (w 0x26bc38f48a78a12 0x277638b86d70dce 0x8e4109805f03a9 0x1ff2109c5a10bee) (w 0x15fa3fec33b06ba 0xe0c4f249df8ad6 0x25604a81d693c7 0x74e42f821303a5))) (q (q (w 0x217e3e481cf06c9 0xfec1fe839b11fd 0xe0c4f189d893cb 0x3340bc878693b3) (w 0xe5c150885e8f0f 0xfdc22284650ade 0x75a222c0cb0cce 0x60c0d087c9042a)) (q (w 0xd7418683890ada 0xf7c0ba844507f2 0x96c13a833704b6 0x15a411983f8888b) (w 0x253434f844513a2 0x8ce19b83df04b6 0xcde2d3866713b1 0x2192222c6f90e39)))))) (q (q (q (q (q (w 0x169c34d81030a3a 0xa2414f81368ad3 0x17c048823904c2 0xe7c08189b30352) (w 0x16841fb88ff0706 0x24622c899c80bf 0x1ddc1ef83fb0e7a 0x206a09bc55b0d52)) (q (w 0xc4a14fc5091376 0x1e2a2b6c30d067a 0x81c42987bb054a 0x15b420a46f9914e) (w 0x1e2e05c83df0902 0x1a7c2f182731319 0x253419e8449000e 0x1be439384150ada))) (q (q (w 0x3343a5847f07be 0xfe439b830b0172 0x17c439e83df0122 0x1a9c35487770d5e) (w 0x206e47d81370ab6 0x217e38a887f0de1 0x229e20a803312d1 0x120c240838912f6)) (q (w 0x11fc18b885f07be 0x17c4354867102f6 0x156c353874b0d5e 0x1abc2d680af0e7a) (w 0x206e40d88fb0ab6 0x2182104c0250411 0x1441b1496985ce 0xe8412f85a69367)))) (q (q (q (w 0xff431f82790636 0xf7c4eb817b07f6 0x74e12e81d28743 0x156c35785ad1235) (w 0x26ee0d481028c7f 0x120c3c58415051a 0x276605c825b07be 0x2644261821b0a39)) (q (w 0x1a7c4a686430352 0xe1c1c284491176 0x1a6c1ef825b0f4e 0x1a7c150856e93d7) (w 0x1e9c3e484c30c7a 0x73c13a42a184b6 0xeec19b83630542 0x96c24283b70766))) (q (q (w 0x25ec06589eb0cde 0xf7c4ec80b90b4a 0x8cc4dd42a18e96 0x1d2c1ef8415051a) (w 0x2e42d0897b04b6 0x185415083f913c6 0x18e435487770be2 0x199c06586a70d5a)) (q (w 0x1e1c47d863f12f6 0x96c4c386af0b5a 0x26f440d83df0ab6 0x1abc2d6881b04b6) (w 0xc4c20a42338ab6 0x9dc1ef825f11fe 0xff448a83fb08be 0x1aa4353874b0eee))))) (q (q (q (q (w 0xf7c2ad86af0b5a 0x75c11a83cc8543 0x14432581a306c6 0x1f142fa8789067a) (w 0x229c0ba825d13ae 0x1ab431c82a104ee 0xff448a83fb08be 0x1aa4353874b0eee)) (q (w 0x156c35785f10b5a 0x5e413e41a387be 0x156c35785ad0346 0x23fc4c684148347) (w 0x15041fb857f073a 0x9cc45380070bc6 0xa8605c80cd07be 0x229c2d089d713a1))) (q (q (w 0xcde05c80cd07be 0x17c413982a107f2 0x1a9c3a586b70d5e 0xf7c2ad86a90eee) (w 0x112434f42738346 0x1d2c20a856d129a 0x25d2150c3df0172 0x163a2b7c4990a3e)) (q (w 0x1c7438a85e385ce 0x15fc40dc5670c97 0x10524a6c47f11ff 0xe744a649758686) (w 0x18a42ca82a1063e 0x33435486b712f6 0xfdc2ad86a704e6 0x13fc25b42a18346)))) (q (q (q (w 0x112434f857f0926 0x1e2c329494d87be 0x275c06687c50bea 0x23fa329c3df0e96) (w 0x27744a68653073a 0x1ddc42586b708fe 0x16540b9830b0d52 0x1abc2f8874b114e)) (q (w 0x1a9c13983f70542 0x8cc0d183df0ab6 0xe22150c2db11f6 0x194e1ef897b13ae) (w 0x1e2e19e805106c1 0x8d410a81610285 0x1a7c2b587890256 0xd0401a81d70c02))) (q (q (w 0x1d2c20a8033006e 0x12141c485d70b9a 0x17c44e885f50cd2 0x156c35386af0ba2) (w 0x275c22f844307be 0xcdc0ba86530b2a 0xa841fc844308be 0xb6c0d180b904e6)) (q (w 0x1d2c35785f111f6 0x1ddc119884b0d4e 0xd61ef855b0d52 0x223c34f850303a5) (w 0x112420a8103092a 0xcdc32987d9070e 0x229c1d080cd0172 0xf7c01a817b111a))))))))) (q (q (q (q (q (q (q (q (w 0x16b42f888fb05b6 0x1aa43a387770d5e 0x8cc2ad86a70e96 0x3360d484c2806b) (w 0x6843e482150129 0x96c0ba80810306 0x15ac13a859b0b6e 0x574066863d0d3e)) (q (w 0xeec241835f0b2a 0x27441db83b3077a 0x17c430a83f708be 0x1ab431c87a70b76) (w 0x1a9c35487771096 0x166c2e985a112f6 0x96c4c3863f0172 0x1abc2d6878707be))) (q (q (w 0x18544f540818ab6 0x1e1c05c85a50eee 0x18fc4bd86af0b5a 0xf7c353825b130e) (w 0x872095c55b0d52 0x7440e7818310aa 0x185423f827502ea 0xeec1de825b0b5a)) (q (w 0x18f434f85670ad6 0xeec18f8363019a 0x16f41c183b70766 0x2041fc89d90256) (w 0x18fc05c897b0c52 0x1d2c30a88fb05b6 0x8cc35686390f4e 0x16b43c386a90eee)))) (q (q (q (w 0x96c4c386a70d5e 0x26f401a83df0ab6 0x1abc2d6803504b6 0xd740c240358ab6) (w 0xc7c040c4150de6 0x1b3c32382988257 0x22ac38241438e22 0xc040a1c143102e)) (q (w 0x17e433284650266 0xa8c0ea819f03b2 0x7400a801704ca 0x188c09580110006) (w 0x17f42f985df0bce 0x173c2f8874b04b2 0xff41cd89150d5e 0x156c354877707f6))) (q (q (w 0xf7c3a589d707be 0x4ae2ef82fc8007 0xc7c1db83b31365 0x229c09586270bfa) (w 0xe6c00180050002 0x18e41fd83fd122a 0x1aa435685f10eee 0x1d2c1ef855b0d5e)) (q (w 0x249401a88fb05b6 0x28e09180a28007 0x69411b81250265 0x5c43b81d503b2) (w 0x28c2d3801d002a 0x179c3348485029a 0x17f42fa838913c2 0x267431240178736))))) (q (q (q (q (w 0xb6c22c80170906 0x173c2f886ad006a 0x23ec48a80030d5e 0x1aa43bb83fb07fa) (w 0x105200bc3df0ab6 0x275c3e28123867a 0x25a438341258002 0x99c44e41338e0a)) (q (w 0x99c38d41338266 0x67c0a181330e1e 0x4400e801503aa 0x11fc24280a30b4e) (w 0x17d41c489e10cd2 0xfec1cd8125002e 0x1aa43bb83fd122a 0x1a9c3a580030d5a))) (q (q (w 0xd42ad86af0be2 0xe1ef82db11f6 0x5c00184830dd1 0xff448a839b024a) (w 0x1a9c3bb874b07f6 0xb6c1ef855b0d52 0x20f2001c03511f6 0x20bc41d80118c8e)) (q (w 0x1b743a0871b04ce 0x4943de40178e1e 0x202051c4810906 0x1f14040c5df0bce) (w 0x120c00d86a1024a 0x1be438941338902 0x14d20a1c8b90e2e 0xc340a1415d878e)))) (q (q (q (w 0x5c23f83df0266 0x17c4384830b015a 0xfe4353874b0d5e 0x1ddc05680170122) (w 0x50e1ef855b0d52 0x5861ef87fd0829 0x1c2445c88c50dd9 0x1b5200bc0ad002e)) (q (w 0x50c00b41838baa 0x17f4040401788fe 0xf7c00d830d024a 0x12c2040c01b0f8a) (w 0x2dc22e41438a96 0x23ec16d80168347 0x18ba001c003006a 0x10540d482630626))) (q (q (w 0xf7c24187e90cea 0x69627184b0802f 0x169c00e801503a9 0x15bc386401590a2) (w 0x15b408141d38e16 0x68c39741038036 0x74c08183f908b2 0x21ac0cf81a70352)) (q (w 0x1abc30a82d70fd2 0x1d2c20a86a90eee 0x68e1ef855b0d4e 0x11fc0d189230e39) (w 0x1cf42408483026e 0x74e01981fe8347 0x74c20a41d9834e 0x74e2ed8007034e)))))) (q (q (q (q (q (w 0xd0a10ac0350e11 0x76400a86210352 0x22ec18f85e10c46 0xb14166421d870a) (w 0x1bcc37887390467 0x185423f83df043a 0x1aa43bb86af0be2 0x6c2ad86a70e96)) (q (w 0x151444a8590846b 0x6a406684c10a36 0x98e1ef892e846f 0x8d601a88fb046a) (w 0x6a4348830d0685 0x18c40028851082a 0x1214334866b03a6 0xd447d83df046a))) (q (q (w 0x1d2c35785f10c2a 0x275c00d855b0d4e 0x156c353874b07be 0xd400181a3026e) (w 0xfe210ac21511f6 0x156c35487770122 0x24639e821507be 0x8f20d2c4990349)) (q (w 0x1774445823903f6 0x229c0ec89d304c2 0x18b4081856d130e 0x17c430a83df03a6) (w 0x6c353874b0d5e 0x7342bc809083b3 0x8d6130869e842b 0xa2211cc8970d3d)))) (q (q (q (w 0x130428e85450436 0x33a10dc1a9019a 0x21aa11ec8511072 0x169c0d080a10472) (w 0x8e630c801b002a 0x1a7a091c74b0245 0x188c31384970256 0x1400d8123063e)) (q (w 0x202091c74b114e 0xf7c4eb81230892 0x17c40e6803511f6 0x156c353874b0d5e) (w 0x1a7c1ae85e88247 0xf7c0b080a1082a 0x1abc2f881cd006a 0x6c2ad86a70e96))) (q (q (w 0x188c24b869e8257 0x4ac3a9831f0142 0x23ec1ef80810892 0x17c40e68003006a) (w 0x1d2c35487770d5e 0x48c00d855b0d4e 0x1a9c3a588fb13ae 0x1052040c3df0ab6)) (q (w 0x48e453887513a6 0x19ac2ed863112ea 0xe1418684850cd2 0x23ec1ef80810706) (w 0x1abc2f881cd006a 0x6c2ad86a70e96 0x4ae2bb87088103 0x277c2cf82110e3a))))) (q (q (q (q (w 0x7fc0eb85d903f6 0x229c20a8033006e 0x18ac40d869e82c3 0x40c1a180a10c5a) (w 0xc341ce8161082a 0x20424184810266 0x11fc1ef83f70036 0x1abc2f8800311f6)) (q (w 0x1a9c3a586a90d6e 0x2060e680350ab6 0x33c2df89d70be5 0x63a580050002) (w 0x40e20a83b70d21 0x244432341338e96 0x1b3c37182670732 0x1b0c40541618e22))) (q (q (w 0x1c244ee8161110e 0x61420a862f00b6 0x6443b41858e96 0x17742f281850026) (w 0x4099848313a2 0xfe4231844308be 0x1a9c2f887770102 0xc2ad86af0d52)) (q (w 0x11fc026803507be 0x872000c1cd11f6 0xf7c0928415067a 0x18540e6803511f6) (w 0x1aa43bb86af0be2 0xe2ad86a70e96 0x17ec2bf820103f9 0x105402981ff0342)))) (q (q (q (w 0x1764224869f04c2 0x166c2d2863d0712 0x1adc47d80030b4e 0x17c4353874b0d52) (w 0x73401a855b0d5e 0xf7c05b89d707be 0x156c353874b11f6 0x6600d83f70002)) (q (w 0xb740f685050afd 0x18f430086190d26 0x68434884490d3e 0x216c050885110d6) (w 0x6420a83b70006 0x13401a88fb07be 0x1adc3578615039a 0x156c353874b0d52))) (q (q (w 0x1cf400d83f70002 0x48c11c4003842a 0x19bc2ed862b0c62 0x1d2c24286690cd6) (w 0xe0c1c2830d0036 0xd447d83df0006 0x17c430a86a7039a 0xe000855b0d5e)) (q (w 0x6605088570d3d 0x11fc35080a30c86 0x23ec00d86af0c2a 0x156c353874b0006) (w 0x1a7a029c3df0002 0xd0c31688570c56 0x11fc0ec80050142 0x120424186af0c2a))))))) (q (q (q (q (q (q (w 0x105447d8053061a 0x156c353874b0006 0x73401a83df0002 0x1a4422f873c8007) (w 0xfe410a88fb0886 0x156c35487770006 0x1d2c47d89d707be 0x161ef855b0d4e)) (q (w 0xd92029c56b0469 0x4e009887d1102 0x17ec0098019019d 0x69c0d0862f00a6) (w 0x17043008649047a 0x117c4e886a10be6 0x120c0d1841508c6 0x11fc0268035000a))) (q (q (w 0x1d2c35785f10c2a 0x110c35686390d4e 0x1aa43bb800307f2 0x23ec1ef80010ab6) (w 0x58438f4001839a 0x163b686d48007 0x262c33f8647052d 0x1c44367871f04ce)) (q (w 0x13401a870913de 0x8540e688fb08fe 0x1b92009c131015a 0x1b84001401982d6) (w 0xd402680130e12 0xeec10d4003839a 0x8742424013819a 0x19a400983b70676)))) (q (q (q (w 0xfe447d81d30d2a 0x17c441c885b08c6 0x104c0e68035009a 0x2144353874b0f4e) (w 0x1abc30a80010352 0x156c35487770006 0x17c04a401387be 0xe541cf813f0282)) (q (w 0x28c14786f3082a 0x16ec2e788fb07be 0x1342f8883910b6 0x1e9c20981cd006a) (w 0x6a442886a70e96 0x4c2ad86af0c2a 0x20e442d846307f2 0xc0d488510826))) (q (q (w 0x734026803507be 0x1abc2f886150002 0x1e9c3a586a90eee 0x85439e855b0d4e) (w 0xe0c187088003 0x201c38e80191015 0x42ad86a90eee 0x1c240e6804d0daa)) (q (w 0x409b81cd006a 0x60e680910b2a 0x1c24009c9ef0e39 0x23ec23f803500bf) (w 0x1b8438e4081839a 0x20cc3e640918e12 0x99c06c8282812b 0x1b5438487150dca))))) (q (q (q (q (w 0x2062ca80808147 0x2460e680350121 0x84c2fb81a10fbd 0x1a9c24f850300a6) (w 0x16841f986af0be2 0x1abc2f888a70a7e 0x1d2c35486b70e8e 0x15fa029c3f30d4e)) (q (w 0x1adc25086410892 0x14c2d088fb111a 0xfe440680b70192 0xfcc35487770fb2) (w 0x734026809108c6 0x275c040800107be 0xf7c353874b11f6 0x15fa067c00107e6))) (q (q (w 0x128406789870a82 0xfe405b80c900a6 0x244231880d0fb2 0x1ddc0e6804d07be) (w 0x2041f986a90d6e 0x1114026c5950002 0x27a2029c1cd006a 0xee44e3846702fa)) (q (w 0x1abc30a83df092a 0x1e9c35487470eee 0x20600083f30d4e 0x1f02048c04d0e79) (w 0x15c441d87cd1066 0x48e38a80cf84ce 0x1c52092c83b121d 0x23ec23f80911172)))) (q (q (q (w 0x4c60e680350e12 0x1a4431781a70fd1 0x4c435786150102 0x1ddc1fc83170fb2) (w 0xf7c029855b0d52 0x4ce47d83b70002 0xb5416981f10cd5 0x151433a828b090a)) (q (w 0x2784254846702ee 0x1854026800107be 0x1aa43a387770d5e 0x110c09880530ab6) (w 0x8cc378404d91f6 0x1d2c0998414826f 0x4ce1ef855b0d4e 0x1c240a0c2c70dc9))) (q (q (w 0x271c2b4823682c3 0xb343e087390422 0x1bc40b080b7058a 0x1c2409983870902) (w 0x185447d847f006a 0x4c435387a70d5e 0xc6c3ec83fb0122 0x156c354877707f2)) (q (w 0x600083df039a 0xff2099c47f026d 0x69c230845d002e 0xb5c3f4804d10d6) (w 0x1abc30a83df0906 0x1a9c3a586a90eee 0x110c09880530ab6 0x1ce200bc8fb0002)))))) (q (q (q (q (q (w 0x20400b87090266 0x4c404880010886 0x60e6803511f6 0x5e00082db0d95) (w 0x2cc18b89db0711 0xf7c1ff83fb07f2 0x1c644438720806b 0x14e2938576809b)) (q (w 0x1b3c36680050edd 0x24643688a08103 0x4c613382f50529 0x1d2c1fc83170205) (w 0x156c35486a70eee 0x7bc0d8410387be 0xd042d2815f0bce 0x4ce24a82e9097e))) (q (q (w 0x7bc10c883f02bd 0x276c34d81330a3a 0x1e9c1ff83fb0142 0x1aa435387770c8a) (w 0x1d2c24a800107be 0x286138855b0d4e 0x1bbc38887fb0261 0x1124050804d0122)) (q (w 0x11fc0008103070e 0x1413f404d8102 0x185a040c6cf0d92 0x140c30585fb050e) (w 0x19142d282610afe 0x24635b84950682 0xa3c0a382d10f5d 0x18cc0188037021a)))) (q (q (q (w 0x172c30a873d0122 0x10541ff87a70d5e 0xfec05986a70e96 0x1aa43bb83f9062e) (w 0x112438e83df0ab6 0x105418b83b70d22 0x1a9c3bb874b07f2 0x134040855b0d52)) (q (w 0x6e200bc01707be 0x1ddc3a587d9006a 0xf7c2ad86a90d4e 0x120c23f86d50026) (w 0x2652009c0170902 0xf7c00986d503d6 0x414002880a8027 0x59436f40058026))) (q (q (w 0x5e37586f50196 0x1bc201ac25b130d 0x400b82530f22 0x2654009800508fe) (w 0x25ea002c71d07be 0x437e4017806a 0x267c29381ca809b 0xbc3d687b30f0a)) (q (w 0x1c9c2d3807b09f6 0x1ddc44687d90712 0x1e12040c253093a 0x1ec27d87ad00a6) (w 0x13ac465405384a6 0x1c9c37987390a3e 0x14e20a833500a6 0x2dc44380810cb6))))) (q (q (q (q (w 0x12741ef80190192 0x20639e880b009a 0xfec327874b00a5 0x1274026808107be) (w 0x26bc01a86f680a7 0x212c1c486df12f6 0x1aa43bb888d07f6 0xf7c38186f50ab6)) (q (w 0x1e9442540818002 0x2461ef87090032 0x28618482bd05c5 0x4c6372810384a6) (w 0xf7c38489950196 0x4de3b386f28267 0x20439e80910265 0x120c240847f00a6))) (q (q (w 0x1638e8013000a 0x4e36a80bf0dc1 0x2652029c1b50aed 0xb8a009c3df0026) (w 0x7ac36a40818a1a 0xf7c4ca80130123 0x4ce23f88bc8027 0x1c240afc0cb0031)) (q (w 0x1a6403381ca82c3 0x14340b2c1e903c2 0x1c2c27882e30312 0x5de17582e704a6) (w 0x62428684f102c9 0x94c15682e30dce 0x5dc06582eb05ce 0x4cc12981610612)))) (q (q (q (w 0x160028013009a 0x4e278818912c9 0x161ef80051329 0x4ce07682f50535) (w 0x214a002c0050e39 0x31436a416585de 0x1b5415d81ea82ef 0x5f600283df132a)) (q (w 0xabc17187830611 0xaec0b08183857e 0x141ef804d132a 0x2394414400582fa) (w 0x5f617b892082c3 0xbe20c2c4950949 0xbdc43041a384d2 0x16002871c834f))) (q (q (w 0x105200bc3df002d 0x2cc17085a70066 0x197420a40b387be 0xe2416b87e910d6) (w 0x165439e41b18d22 0x58437841b9800a 0x12e20b0c2c50ae2 0x4920e9c4f10a12)) (q (w 0x1aa43bb83fb015a 0x12040d841258ab6 0x11fc0b041d98906 0x12040b041eb8906) (w 0x18543a581eb0362 0x48c2ad86af0d4e 0x1423f83df015a 0x265418b831b0372)))))))) (q (q (q (q (q (q (q (w 0x1254253412387be 0x48c3d283f88363 0x69c0d1412387be 0x69e0c682830f82) (w 0x1bec44186f30e01 0x1cda0f5c6ff0df2 0x2b418581eb034e 0x1ddc3a583fb07f2)) (q (w 0x48c2ad86a90d4e 0xbec23f800107be 0x252091c1b9000a 0xf7c09240958ae2) (w 0x48e23f812304ce 0xba4092c8830e71 0x69e23f83b70776 0x112432284950249))) (q (q (w 0x19d423f81a70d22 0x6cc35387a70372 0x1ddc1fd80170cde 0x96c33a83df0d52) (w 0x156c35786150e2a 0x48c3848737000a 0x49628d8590800b 0x74a0d3c1230e11)) (q (w 0x69c12d804d1372 0x16b40dc8715000a 0x1ddc1fc830b0d5e 0x161ef855b0d52) (w 0x13617982b50dc9 0x1aa43bb83fb0196 0xf7c43087090ab6 0x11fc0dc8123000a)))) (q (q (q (w 0x25604a87c0800b 0xf7c34883b7125d 0x1422f84430247 0x30c01885a6834f) (w 0x6ce084810d10d2 0x30c0dcc5b50125 0x21ac14780370b42 0x1ddc3a581b3027e)) (q (w 0x1a9c35686150b96 0x98c2ad86af0d52 0x1c5436a80378002 0x117c24183890c82) (w 0x1cf40d380050886 0x69e1db8262827f 0xb1c37284610245 0x48e09f80050886))) (q (q (w 0x19d42a284670e5d 0x1ddc3a383fd12ee 0x156c35786a90c2a 0xf7c36a89e10736) (w 0x116415d85790886 0xff20d9c483000a 0x1dac06486d70636 0x18543bb874b03b2)) (q (w 0x156c35786a90d4e 0x19041c480370d9e 0x120c38a81b308c2 0xf7c09f82bb0246) (w 0xde002844308b2 0x110c348845f0b71 0x1cf2091c1a7000a 0x48c231847f02c2))))) (q (q (q (q (w 0x16541ad4123800a 0x165438e413f8f46 0xb1c39e8131034f 0x437e86e5027e) (w 0x63427a81e48263 0xc6c393873700f6 0x67c06483fd0ada 0x1fa40ec886b082a)) (q (w 0x1a9c30a87770e96 0xb5c2ad86af0d52 0x4c42318461088a 0x41ef86fd0e2a) (w 0x48c01b80050886 0x6f44098738806f 0xedc1dd8295033e 0x48e378869105ea))) (q (q (w 0x2ca02fc28500bd 0x1abc35385cb0e96 0x17c4ea855b0186 0x117c09184830712) (w 0x14221847f07be 0x437e803704ce 0x1184091405f8daa 0xb1c05686e513aa)) (q (w 0x17c39e8445019e 0x110c23f83df0daa 0x1bf401b8267000a 0x62c008405f8002) (w 0xb1404a4011830e 0x4405184630e7a 0x437e805f020a 0x99c142800508fe)))) (q (q (q (w 0xbcc1584037806e 0xde01b870880bf 0xc4418d803300c1 0x24c20a810b029e) (w 0x274434885b30212 0xf7c1fe845f0886 0x172c3bb874b13ae 0x156c35786a90d4e)) (q (w 0x9c41ef86d50122 0xce0028001006e 0x1bf2030c5950f45 0xcc03080010206) (w 0x69c00284630dca 0x90c12681f68067 0x24e27d81e300c3 0x742d0812910d5))) (q (q (w 0x96c00b827907fa 0x185435683df006a 0x1aa43bb86af0b5a 0x19842ad40178b9a) (w 0x1cf423f885e812b 0x1d2c0dc8095123e 0x1ab430a85cb0eee 0x156c35786a90d4e)) (q (w 0x9c400086d50122 0xcca048c033006e 0x15c44ce84671046 0x156c35487470eee) (w 0x110c22c83df13c2 0x1cf442f8483000a 0x1e2204ac47f0066 0x1ce4181825d042e)))))) (q (q (q (q (q (w 0x147c168892b0116 0x187c2d687a70e6e 0x1a9c3b587bb10c2 0x1c740a6855b0d5e) (w 0x254065846112d2 0x11fc38a885f0906 0xdc002844308b2 0xff2045c0330e7a)) (q (w 0x12141cd866f12f6 0x198a04ac4430d22 0x2544f18667002e 0x1ddc1ef80350886) (w 0x1e8c0c140178d52 0x1b9400b86750e3a 0x1abc30a825b0e7a 0x96c35785ad1256))) (q (q (w 0x24437e808b0ab6 0xdc00280010066 0x160a488ae8003 0x23ea00bc2e711e9) (w 0xf1c2c540018002 0x1242019c357078a 0xd643087eb0796 0xad201bc5110eb1)) (q (w 0x88c3e0408b8a4e 0x143c1e985b10a7a 0x122424783908123 0x1842938538812b) (w 0x16141d182b30f82 0x205a051c5710a1e 0x1e32059c26700a6 0xb1441e40c384ce)))) (q (q (q (w 0x5840518094819f 0x29435140a38de2 0x4406786b10506 0x744f2401184ce) (w 0x33e0bf8274803b 0x14da081c3970799 0x48e275851f049a 0xaac27a878303d1)) (q (w 0x19c0ef4129831a 0x3ec0074131836e 0x14240a140f781ee 0xbba09fc47d09e2) (w 0x58614a81df040a 0x6ce37280bf0da9 0x14e20dbc523098d 0x12241c841b98a52))) (q (q (w 0xf7c09b87d8837b 0x142427884b2826f 0x76646282f883a7 0x1bca0f5c2b30576) (w 0x22941fc41ed87be 0x1eec115898283df 0x233441441f190c2 0x7fe49a82b483fb)) (q (w 0x2362100c0010e75 0xc9425c42138afa 0xf143dd42158a16 0x86e2258476842f) (w 0x1e12109c2130cb5 0xab415e821d8a4e 0x4dc10986f28467 0x6da09bc3df092a))))) (q (q (q (q (w 0x1b120dbc1f70fb6 0x1bcc30d865b0eee 0x84e24a831107be 0xdf41c083bf06ad) (w 0x8de40a800e846b 0x7b211cc2d70ca1 0x4220f6c64f0e96 0x143429e423d82a2)) (q (w 0x98e093873884bb 0x1ef2132c8090e6d 0x9ea134c341067e 0xff43cd879f0a8a) (w 0x14b417b87ea84e7 0x32c4d4892a84f7 0x6242a981d284ff 0x3b607681330eea))) (q (q (w 0x1ddc3d4801d04f9 0x50c2c2401d8f32 0xf22099c515064a 0x116414f414380f2) (w 0x1ddc3a381ee83a7 0x1bcc109865b0ace 0x7be24a831107be 0x19f42f887a70639)) (q (w 0x12540bd84a50d0a 0xafc171421384b6 0xa1e1ac843c8507 0x23d2144c5331089) (w 0x9ca14dc2bf05c6 0x1c7214fc31102f6 0x104406642a18536 0x1634430851b08fe)))) (q (q (q (w 0x14f2066c33b0ae2 0x149c4be42a3849e 0x9f2164c2b50592 0x148429d42cd8b5a) (w 0x1fac296884885b7 0x12d216ec2bf05c6 0x1cda0cbc32b032e 0x1f2174c6fd09ba)) (q (w 0x203ec13900fe 0xb34357407f89aa 0xb36302827c8273 0x126425982070fe1) (w 0x48e288812285fb 0x14ea16dc3cf05b5 0x134c0c2430d8492 0x157c27b8726830b))) (q (q (w 0xc7e04a887e8627 0x1b92195c3130e75 0x80c259433382ae 0x16c08143378fe2) (w 0x168c1b0835f13c6 0x157c27387390676 0x1e2c4bd864d0cce 0xc4433880cb0c6a)) (q (w 0x15e41ef84df053e 0x2024384832b0e6e 0x139c0f787008207 0x7be37a855f099a) (w 0x7bc14fc8090dfd 0xbf2081c32b0206 0x1cea0f7c50909c6 0x138c48041038206))))))) (q (q (q (q (q (w 0xe9c4ac854885fb 0x1612099c1330a2a 0x145a195c51508ea 0x5d413a433d840e) (w 0x14602881d682eb 0x1f2a0ebc4ef0429 0x13a4494421589a6 0xd0e24688c4867f)) (q (w 0x26d201fc3e5007d 0x99c0d1435b89be 0x1605e80048347 0xc72109c4d30425) (w 0x134425e431d82f6 0x8ce160823286bb 0x40a1b2c05d0215 0x11fc0ec4383906a))) (q (q (w 0xacc37281570bfe 0x1d8c15082fb058e 0x76608183830ac2 0xf7c06682d10521) (w 0x1ce40d484d90676 0xa4616b8290819b 0x26fa066c0cd0e29 0x1c0414f83df03da)) (q (w 0x49c1c181d9019a 0x167418e40cd927e 0x19643f441d98f4e 0x9a613484c083db) (w 0xa72066c0cd0e75 0x1a3c260429f8a9e 0x9ee13d87c08707 0xe1640885450fa9)))) (q (q (q (w 0xe1e44982250add 0x11dc110844b0b21 0x142427780910a6e 0x1f0429382c708fa) (w 0xb1c0d940918ae2 0x6a414886f08713 0x1f0439c833b126a 0x157c0938727099a)) (q (w 0x1bf41ef83890876 0x33441a87150542 0x1cec49f81030e76 0x1bf426b8738819b) (w 0x33417480008207 0x133419b867a8523 0x126428480cd0002 0x138439343378522))) (q (q (w 0xfd419b86fd0122 0x40c14880cd0002 0xa5a048c0cd0002 0x48c17742918aa6) (w 0x25437841239126 0x11fc38a85b10472 0x147c41181230e4e 0x1c2439b84db0ae2)) (q (w 0xa840488001099a 0x1df439c4123819a 0x48c0668001066f 0x15bc0ed86988247) (w 0x244091850905fa 0x3b40d9813283b7 0x15c418f82c90e4e 0x13341ef873909aa))))) (q (q (q (q (w 0x76c04881230002 0x9fc37240ed819a 0x1dac12d845903fe 0x48c1ef80ed0e2a) (w 0xbbc03d87aa81db 0x112c48f88610daa 0x195c0b984770b96 0x32c1fd85490266)) (q (w 0xb2439384590dca 0x1bc426a85710ed6 0x13341ef83f50e72 0x24409185090002) (w 0x48e07680cd03b6 0x4ce17c82a510c1 0x1c54378823908fe 0xa8417d80ed0246))) (q (q (w 0x9ec37840ed8e12 0x3b4150895b0247 0x1b542b8882308fe 0x11644b8898283b7) (w 0x136c393880f00f6 0x224c06680010e6e 0x76c2b8882308fe 0x2fc0a041db8122)) (q (w 0x25ba0a0c6d501da 0x25c4464807b078a 0x24420781410f82 0x76c2b8882301da) (w 0x5060668001066e 0x142400084cd0f1d 0x33415980610f82 0x246048814101da)))) (q (q (w 0x33626d84cf0e55 0x33439484d50e7d 0x97c4548278819b 0x1fbc013840c81db) (w 0x13943da41418662 0x82c0ce41db8932 0xe420ffc1e1110a 0x7da105c46908de)) (q (w 0xc543cb42398442 0xe420c0c18107c6 0xe541b04279865a 0xe2c1c6849084f7) (w 0x34c06e800e84ff 0x1a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,29690303856664),(2,4464580469338096771097),(3,216055242866692),(5,8412688192242479177875),(8,1139511323186765977),(9,125907236135081),(10,8296273140182238024193367358095366),(11,16980123831),(12,106113677860892),(14,8458012418423302899968253511221254),(17,7969952822021810364549),(20,990910679573217413),(24,12618969110134265028615),(25,1126026365042745478),(26,1139530566855016606),(27,16980345005),(28,959372835650085017),(31,188022595969055),(38,139101040205852),(40,89464347903039054343880711),(41,869295345544536231),(47,105015642857629),(48,12483698857),(62,5760432131980053637443883442012177),(63,544992185599828041),(64,130307497402559),(69,16980500637),(72,16979255381),(73,7416428880081804624008),(74,14966947999),(80,106114684551325),(81,139100369002526),(85,968373436022988947),(87,1387164214124421140),(89,106115154485417),(93,1823973793681547270),(97,824258248953741447),(102,1035953272043544681),(103,1387164214124494893),(105,117108257235078),(118,1955517018993661739027),(123,100615985488004),(129,126455112474729),(131,27808430103891370167140360),(142,7969862721992052097172),(145,139103724544030),(146,14899724399),(147,2040039),(148,8449514115399096279176),(149,12953436212),(150,990912328638914717),(152,6494042136800291659911),(153,1139532764401811614),(154,1062963874222170272),(155,309516445693139239664316129348),(156,207261498900500),(159,1139536614571671721),(160,70126147164368727669645445),(161,315820256148460409418912161107197832716433),(174,1062977069368598727),(175,7121168376110237786133),(176,6752310064631241801864),(178,14899667116),(186,1387137825644060713),(187,83568588398613),(190,14899601567),(192,881506399096678753204311326725),(193,139101174309024),(194,13134568225872583925796),(203,8560320698774204096645),(205,8412530547011919970441),(209,9335052405979573805214),(210,129757876101316),(211,12885926009),(216,13134550211474074664996),(217,85772108210197),(219,8560329705972452130985),(220,1062963875161702575),(222,122609372594335),(233,93096623194259816534417428),(235,125907840344228),(236,8621046651157975999391358970568708),(237,1040457422299799716),(245,139103120572597),(246,19647332212727234408218655),(247,1139537714687148200),(248,139104999948508),(254,14899576991),(255,71637415128336662732808358),(256,136346421878869),(260,98967322140813),(261,139103053717710),(265,32644797613767974375989252),(266,13134545706772720951337),(267,139104194519239),(269,1004424227167240348),(270,9298203973619302129836),(271,1035925232349929606),(276,137451705589927),(281,1044960470828974237),(282,574473699433001609407595872390),(283,896316943107244164),(284,105015844151468),(286,1261043631872221204),(302,1044961021591421101),(305,2039910),(306,2039908),(308,59485062437019035182344139724971720708),(313,257522056684620191652699734036),(316,1031444175731146949),(317,99135754496000829826842632),(319,122609909473438),(321,16980123839),(323,1121513969187749961),(324,15637946545),(328,124807321936022),(333,2072769),(335,1130507972356915350),(337,1062977069368484013),(340,1135012671294636187),(342,12953436317),(344,12148129949),(346,16979968157),(356,16980041885),(358,154484940767252),(365,1044962121036144816),(366,16980435137),(367,106115691372716),(368,1261043631872221192),(369,12953575596),(372,125355600846953),(375,12819292332),(380,9335052405979909374110),(383,84930876043463644256976904),(390,1071984268623077521),(391,107599010100150317097787465),(393,2039880),(396,1004424227301474462),(398,7261835529744121302002566739337220),(399,139101912621215),(405,1139548160047816861),(409,85766269313049),(411,126459139006569),(414,1139538264443338925),(415,127008761307337),(417,139102650802335),(418,1031442526463713481),(429,107598198429891477224464425),(430,13208364209366677250121),(434,1261048030589820948),(436,66498779337646440900370566),(449,11474343244840013709350),(450,31435871731117794966036518),(451,139103724937391),(472,13208337187768711651407),(474,215511728767022),(481,14027448510),(496,16980025408),(497,11363649242107861958661),(500,187470289600532),(505,206716307021865),(524,9187505492032373579957),(536,119307279974472),(540,16711852185),(541,16711753881),(542,1121513969188143256),(555,1139538264443338916),(572,138553297895580),(574,139105000005852),(599,576945348160505239364827390100),(633,136904567349449),(638,9150634525732254580777),(640,1396172513025081351),(689,136904768676041),(695,15504023718),(699,12953493678),(707,8043753310768959438996),(717,213856219611140),(718,3481897),(720,218254266122244),(722,222652312633348),(724,76170370389032406965518484),(725,1126024165750956215),(726,3547445),(727,1860038328989442086),(740,3514649),(741,3547417),(743,3547421),(753,137453853221047),(757,257522057164172478927826354196),(758,2531625),(759,12751593567),(760,3547433),(762,216060075294796),(765,222105241501740),(767,3468379745756368805908),(770,2531609),(774,180871810457608),(778,3547447),(783,3547457),(795,3481929),(796,3514697),(800,217709342736460),(803,100615582834820),(805,137453852164150),(810,3514709),(815,3481959),(822,2398324456702026702877),(825,8449581680390435315848),(826,1396151622304153631),(827,544992733073653780),(828,59152755433121046056936124568792580132),(832,3481957),(835,2941225),(837,1121524414547656776),(838,869295345208918173),(844,129757875667113),(846,1040435979809603759),(850,869287647956467848),(853,24093073512),(857,13909340484717529980966),(858,7221082576900328431828264096145506),(860,1040457420756091049),(861,7969952822025031950489),(864,900803498021822473),(889,1540287703248683081),(892,1139536614705930436),(914,69520245214845787398537369),(929,104465887043734),(930,106115154460822),(931,3416421),(932,3468379737510031597576),(933,3383639),(934,3383607),(935,2287643984012358393864),(936,15973728467),(938,188022797295667),(939,170428463505461),(940,16980476124),(941,3800443658184346378260),(942,7969952822025367494789),(943,1387137825643929625),(944,136903761535048),(946,8117540287063797440665),(948,11363649242107862130708),(949,16980418780),(950,106113677860894),(951,106115154485408),(952,119307279958088),(953,107598235323379625314820132),(955,3416405),(956,8707894651363880632489),(957,1139528917520589001),(959,106114684674208),(960,16711876809),(962,9298230997419579277484),(968,106114684543129),(969,3088693),(970,990910129817165977),(972,3416373),(974,25692699239112873404039188),(975,257522057164249056065618214932),(976,1044941227764777096),(977,88521223381056),(979,3383655),(983,106115624149152),(984,7969862734086948462728),(985,905329639316308104),(986,8560320698775009566884),(987,136904768659657),(988,169330361147412),(989,16980492510),(991,137454927200319),(992,16980025518),(993,169328482099236),(995,100617461989524),(996,1396149973036736550),(998,1126030763625996460),(999,1139534965237235890),(1000,1044961022799618244),(1001,16845750444),(1002,3210102802481504731174),(1003,1071984268556165296),(1004,12544240884268099321929),(1006,99135754459968184181399577),(1008,15975263202941212065817),(1009,104465886789683),(1010,968374535333134468),(1011,154487222845510),(1012,1396151622304055327),(1013,16980492478),(1014,170427993727014),(1017,89464237222577360865640456),(1018,8449599696438547423365),(1019,89464237222577360865640473),(1020,16980123808),(1023,999917878962200726),(1024,53199193175658590463164552),(1025,130857454641328),(1026,15237506058024617959494),(1028,2040037),(1029,12953493664),(1035,106115154460838),(1036,106115154313373),(1038,1035937876733272169),(1039,819750800968704151),(1040,1071983718196297894),(1041,16779108574),(1042,124806717800596),(1043,968391031027835033),(1045,108202919607636519171989542),(1046,9224227821401236897926),(1047,1031423832416747653),(1048,16778772591),(1050,16980041909),(1051,100617462079638),(1052,10920940888539839766533),(1054,100617462055062),(1056,13208332683068834390054),(1057,106115154485398),(1058,15973490865),(1059,7969952817076222886035),(1060,16980123822),(1061,12544348966810663952413),(1062,15973466291),(1063,1071984270167023814),(1064,170427993604115),(1068,100617461948569),(1070,16711868629),(1072,16980361406),(1073,1130522268155822230),(1074,13208364209366676987945),(1075,544992731664162824),(1079,122609976590540),(1080,1697904892972613687),(1081,108202698242201285109932073),(1084,1396146124410396679),(1085,869295345343062151),(1091,122058744193205),(1092,13208337187766832357414),(1095,544994935452770340),(1096,4464580457792821952520),(1097,16980435134),(1100,127558852673712),(1101,13134568226422474448964),(1103,100617462005910),(1104,15503966398),(1105,990910129817288852),(1110,12953534641),(1111,544992731664162836),(1112,4464580480333884162073),(1113,16980304079),(1114,14899749036),(1115,137453853139116),(1116,139103120580789),(1119,127007351972033),(1120,14631444681),(1121,68916741670855888258367620),(1123,139103389237426),(1127,122057938690205),(1128,1121517267924459668),(1129,19647073881740212246355976),(1130,16980123829),(1131,138000857333908),(1133,36573806527536961952342057),(1134,7969952822025031950483),(1135,16711868617),(1136,16778772655),(1137,16980287693),(1139,16711852233),(1140,53198639737299335484866695),(1141,6287802010311564371225781291073540),(1142,127005875388591),(1143,16711868569),(1144,15503728817),(1145,1044961021591658672),(1146,16980123838),(1147,905307647540011140),(1148,569517707998579934010404946054),(1150,15504023750),(1153,972895731307823254),(1154,127006546518191),(1155,8486358058452854882472),(1156,33249297426094277889024070),(1157,2040009),(1158,1031445275377049801),(1160,1031423832416821381),(1161,7969961830873688367239),(1163,544992733207871526),(1164,1126026915805282482),(1165,169328482099220),(1166,238718270189019156),(1167,1261037034802487321),(1168,14899724463),(1171,71939646596761015184359593),(1172,1044962122311262409),(1173,1387155418031472669),(1174,70126147096801536703266948),(1176,8449581680390569533588),(1177,13893091487),(1178,16979976351),(1179,2924853),(1180,972895731106570390),(1181,4501446951832146821140),(1182,972894631594926228),(1183,2039977),(1184,8560262141533687939208),(1185,206716306792489),(1186,70126220906298579530875015),(1187,1062977069368484009),(1188,8449599694788474871961),(1189,990910679572709523),(1191,1071986467646464175),(1192,1031441426146336915),(1193,7563957791726800871560),(1194,127557242003632),(1195,1387138925356883993),(1198,1071986467579347120),(1199,16778797231),(1200,999919528296767638),(1201,1062977070777917636),(1202,1044961020786090148),(1203,990909029500002437),(1205,106115154362518),(1206,1071983720075411495),(1208,127005338443912),(1209,591805464962424588981524570308),(1212,31131795439656287464644612),(1214,139104194322604),(1215,12618969113984703643703),(1216,1860038328989499447),(1217,1139548159443722414),(1218,89464348029142593159110664),(1220,3800484194429417627686),(1223,107598235323386772274618404),(1224,11437445230550093045801),(1225,188031454339154),(1227,20871848040),(1228,116010624778388),(1229,1031442526463664276),(1232,10330307299411780313096),(1233,8449599694789079015572),(1234,207261499015204),(1235,544992733073653796),(1237,169878237888550),(1238,13208413752811003355174),(1239,106115154288793),(1240,1261054628464893960),(1243,1035941177416278183),(1246,1387164214124494889),(1247,12544240880419607224340),(1248,15385039467770274029593),(1249,12544348975607361216585),(1250,89464348029149190027550728),(1252,143617668984422448746939432964),(1253,71939609680768615469858967),(1254,14647097629632178044934),(1255,1261030437329993735),(1258,4464580475935166504980),(1267,153940822007828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246a046c08d0131 0x17b413e4099815a 0xbf612d89bc8543 0x21242c183070371) (w 0x13bc4b189308373 0x101218ac509064e 0xc721c4c46907da 0x167432f8769018e)) (q (w 0x96c30786110f32 0x181c2ce8014863b 0x1c06383e30bd6 0x125418e887910a2) (w 0x6a412d817b09a6 0xc7612d891c802b 0x96c26b81a9122d 0x60c18288f4871b))) (q (q (w 0xe5e4ae84908307 0x9da1ccc07b0f65 0x170c3cc874b0eaa 0xa521cdc1090b8a) (w 0xa9c463439d8aaa 0x1dac01b849b0596 0x14ea165c46907da 0x1d2c4bf439f86da)) (q (w 0x156c35786a70c2a 0xe821dbc2d10743 0x1acc2ad43b989ba 0x110427d839e8777) (w 0xd21cfc40b080e 0x155a01ac8930596 0x81429c42a7854e 0xad401a42cb8a22)))) (q (q (q (w 0xb2a01ac7eb0a4e 0x6f2165c7bb0782 0x15c44c188611266 0x260a0dec93511c6) (w 0x1da217bc57105ee 0x1a142f885ad1072 0x134c0bd8213030a 0x2622109c1a904b6)) (q (w 0x1fca1dec295033e 0x6021e4c8410d0e 0x43a0c0c7990e8e 0xf2e05e82cd859a) (w 0x9e21e6c60d06c5 0x4fe23e813f0ae6 0x1f5414685430705 0x43417f874e8707))) (q (q (w 0xe142a3838285ff 0x5400b8714870b 0x1bf439b87390dca 0xb0435f86bd0e12) (w 0x6e409a401585ba 0xe440fb82830786 0xafc3b58469055e 0x165c00a850911c6)) (q (w 0xd200ac2fb0af2 0x5e471831f05de 0x1d3417b86750de1 0x9d439c86031126) (w 0x5c38a825b0426 0x103c01b875909fe 0xd6384817b0e3a 0x4d629282cb12f9))))) (q (q (q (q (w 0x4d438a825b134d 0x238c01a84690722 0x1cdc174870902f6 0x8c433641b98dfa) (w 0xf0c49985390de2 0x265c3e442138a4a 0x6a410982d10507 0x1ce408181350e2a)) (q (w 0x11a40f786e50722 0x6e4284876b08e6 0x1cec37e871d11c6 0xb8200ac0150e12) (w 0x48c39c41b980ba 0x128c2a284950cea 0x1abc35486150e8e 0x37c205830b0ab6))) (q (q (w 0xdc418686c68247 0x434220836d00ae 0x2b42e584070816 0x55c2ad88af0d5e) (w 0x1b9420781230daa 0x25f438a873b058e 0x1d6427f82c50a4e 0x1fac23f83b683df)) (q (w 0x1c5439d81ef0ea2 0xb143e0852712fa 0x84e0d4884083df 0x208c168847f0771) (w 0x1e9c10987391126 0x84e2b8855b0d4e 0x1bc40d482d703d9 0x1b1c499873902b2)))) (q (q (q (w 0x8c4124822109d2 0x1c9c1e785390a6a 0x11a42c183910426 0x149c4be871503de) (w 0x238c16386e50f82 0xaec38e873b058a 0x1cec39b82e90dfa 0x7b60aa810c82b3)) (q (w 0x5f20acc1590029 0xf4436341ef891e 0xc0c118823b0a72 0xb5c3f4874d0c3a) (w 0x6a40f786f1029a 0xe1c09a87390e2a 0x11a43e083910a4e 0xaec38e88e30ed6))) (q (q (w 0x1bf437281590a12 0x1c9a00ac015058e 0x133426d833705b6 0xbb449941598e6e) (w 0x60e0c180148427 0xe4424a83ed0d69 0xbdc44989330e72 0x1d1c33a80990de2)) (q (w 0x1abc35486150b5a 0x1d6427f88e30ab6 0x894049409984b6 0x259c4c182a5033a) (w 0xcdc393889300f6 0x15c401b873709b6 0x1c2400b87150132 0xdc38e8737081e)))))) (q (q (q (q (q (w 0xe8423f87508127 0x149c3ac84ff0246 0x1ec4b840998f82 0x1cdc26d83370e4e) (w 0x28c38a82d70132 0x1cdc04980110f82 0xd7439340938e3a 0x14dc34a84fb0a3a)) (q (w 0x6bc0d68511000e 0x1f2403081f70e72 0x123c16882f11046 0x2d437881ef1266) (w 0x96c48d8675018e 0x185429283af0ae2 0x1a9c3d386af0b5a 0x1ec1e7837e8133))) (q (q (w 0xcdc3938771068e 0x2d639b84cd09b6 0x4d438a80990ab5 0x7aa04cc71d0e12) (w 0x1c5416b83a108fe 0x2d404c80110146 0x11cc23486e50722 0x1c7439b80910126)) (q (w 0x24d4378401191c6 0x18543728675056a 0x156c33b86af017a 0x1c2412d873b0daa) (w 0x88411281fe8127 0x133419b88931306 0x1cec00b87150126 0x1d6401b85710e3a)))) (q (q (q (w 0xf744c98750802f 0x1a9c056874b073e 0x24e207855b115e 0x6dc1a6855106d1) (w 0x136c19b89270e4e 0x149c0ab8093099a 0x1f0415986e50486 0x103c01b8017058e)) (q (w 0x1cec38e86d50e6e 0x2f418e8714802f 0x1c740ab8709026a 0x19e40fd85fa806f) (w 0xfc181854504c2 0x7bc37882d70cea 0x1f041d781570422 0x1d2c08680310176))) (q (q (w 0x187c30a85cb0e8e 0x22bc35786a90d4e 0x25f438a81570ab6 0x1f02018c525058a) (w 0xdc01881590486 0x11cc23486e50722 0x238c00886d5002e 0x5439b81830e3a)) (q (w 0x82c09f40118e76 0xf0c1528060802f 0x5c29285350a6e 0x54008850909e2) (w 0x6a419d83848023 0x20141688124802b 0x39a00bc6a710e2 0x170c1704031814a))))) (q (q (q (q (w 0xbe402e847f1302 0xd421c82b30daa 0x1cdc0de86f105ae 0xde38e86fd050a) (w 0x4201fc4390021 0x24fc0084037806e 0xde393829b006e 0x24fc37e88350069)) (q (w 0x1cdc00880370e2a 0x60400340358536 0xf2408781ab0b8a 0x1ce40bd80bd01da) (w 0x51c36a805d0e12 0x10e437e83e1024e 0x166435e893f0ff2 0x442ac85790e3a))) (q (q (w 0x85c26440078e6e 0x6a439c84e70a42 0x4402e82ff033e 0x1bf201bc03f0daa) (w 0x55c01b8061927e 0x82c008803f0daa 0xf2a01bc4730dca 0x155a01fc15702f6)) (q (w 0x139c200849b0b02 0x1c242af856104ce 0x1bf436a805d007e 0xdc38a893f0872) (w 0x1b9439b8011000e 0x2024393803508e6 0x1e00888e70022 0x1c00884d104c5)))) (q (q (q (w 0x1eda01ac01104ca 0x1c01a8727099a 0x11fc20b40078022 0xd62a386f28023) (w 0x4200ac4d90029 0x5e35380170e96 0x1cc201bc68b0abd 0x17ba003c0070122)) (q (w 0x13fc447409385a2 0xc9c21b84048133 0x2d62a389bc8147 0xed205dc1470611) (w 0xd7442085f50432 0x13d4193837a818f 0x48e27a87b481db 0x24b2092c33b0fb9))) (q (q (w 0xfb4096413581ba 0xe0401e8376825b 0x56607d829c827f 0x5620c0c0bd115d) (w 0xe4c3204159838a 0x20040ef41838b42 0x20c0c582b10482 0x1e7a03bc07702d2)) (q (w 0x137c18885eb0a8e 0x1484427416982f6 0x6b63dc83fa8357 0x10120d0c1a11391) (w 0x156a09ac40d026a 0x11c0e341398272 0x720d7c4c7098a 0x224200ec54704be))))))) (q (q (q (q (q (q (w 0x226a0dbc05702aa 0x11ac09641bd8622 0x14ac1a784c4825b 0xf64128809e838b) (w 0x23f4023856e813f 0x1bcc22380c6838f 0x1d1c3a587a7061e 0xf342e285c30766)) (q (w 0x134424a8749021a 0x150c4df40c78676 0x24dc4c7410d82d2 0xec419c835e83d7) (w 0x6e00d897883df 0x156a05cc0b91399 0xd5421341fb89ae 0x163c2c8854d0a4a))) (q (q (w 0x436062810c83ff 0x96c30181d90c0d 0x85e215840883b3 0xa940f982eb059d) (w 0x89606e84088443 0x8c6133887b1085 0x232061c0f10185 0x3141cd406580ca)) (q (w 0x1d1c3b983f8811b 0xd3c0d5423b8eee 0x90625784088357 0x1f42121c1a90fd9) (w 0x914156424989da 0x9864608380848b 0xabe0d4833b0705 0xfac0158027042d)))) (q (q (q (w 0x11c42358390842f 0xafe24a85ea8567 0x2372165c0bd04f9 0xaa409e42d787de) (w 0xaa61ca8320827b 0x74a15fc17b057d 0x74e1fe83fb0616 0x8920f0c25303c1)) (q (w 0x29c00742258652 0xe3c23d42db804e 0x8ac0fb42dd8716 0xb8600480e68457) (w 0x14f429d820d0455 0x5ac050422b854a 0x5ae122868c8143 0xeea122c5750b19))) (q (q (w 0xf4c47942f18352 0x108c229855685ef 0x692053c0a5014e 0x13c2d042ff8a16) (w 0x63c091404f80aa 0x23f40e3835280ab 0x63e22688228247 0x23da0d2c50d0349)) (q (w 0x122c3dd430380e6 0x6ae27181aa861b 0xa620f8c57103e1 0x3b214cc26f01f2) (w 0x8a076c06b0692 0x34170402381ba 0x164c2a7829481bb 0xa94102823885c3))))) (q (q (q (q (w 0x1961ea8064840b 0xeb211cc3f10f9d 0x11ac06e42098412 0xc3e1f68409080a) (w 0x26820d2c3270349 0x13bc17b431f817a 0x49626c812485ef 0x8ea115c2050455)) (q (w 0x134c15f423b8622 0xabe26c82ae857f 0x75a03ec14b00f9 0x972104c50b0412) (w 0xc9417f425d849e 0x7860c681e085ff 0x85639b82150e71 0x22604485130759))) (q (q (w 0x3a16fc2df0529 0x192075c0eb01e6 0x3544a54065810e 0xd8c154836081ab) (w 0xc8626f89848553 0x1f8219cc54b12d9 0x4340b486570a8a 0x1ae2086c0c502f6)) (q (w 0x20612986990102 0x163a0ecc31b03b1 0xde21aec5750912 0xc14470435f9182) (w 0x83c1d5851886c3 0x13c13d836286d3 0x147434a86970bea 0x9ee197840c809f)))) (q (q (q (w 0x1ed2092c30b0249 0xcbe2a8892d0042 0xd8e0fb87d30b55 0xd961b280ad0b0d) (w 0xdc612984eb1131 0x16602c814f10cd 0x6ba1bcc80b0e11 0x6be28f849909c6)) (q (w 0x1c221bfc8d50e11 0xe8c23d42ab8556 0xe163b085608707 0x96c3b481d9057d) (w 0x1d7c302831e83b3 0xc7e4738726857f 0xdda1c3c48712c1 0x14c0f043498692))) (q (q (w 0x7863b7870880a7 0xc221c7c8870e11 0xae4384439585ce 0xeae3e08708873f) (w 0x26c13f806f0fc9 0x14e427783690a32 0x1cc204dc3d90a76 0x3d42d487350002)) (q (w 0x26c0b88111022a 0x20b4081854d08a6 0xc1c2938905044e 0xae415b85770166) (w 0x210c1188817028a 0x99c173880b110e 0x1c2415d87090e4e 0x2ce00387348137)))))) (q (q (q (q (q (w 0x41a113c5ad0595 0x2fe23180bf02ae 0x9ca15cc2e50d39 0x137c0bd81690a86) (w 0x83428c41698622 0xfac215840484e7 0xe44159827a8577 0xb96295830c84f7)) (q (w 0xc3630985c90215 0x47211ac3290469 0xc9c09a40ef81de 0x253c2c6411d886e) (w 0x12340fe41358a4e 0x36606c870883fb 0x1c22194c7430e11 0xbd41ae426b84d6))) (q (q (w 0xb0e161870886d3 0x1c220c8c1910e11 0xadc3844187830e 0x37e06f8708856f) (w 0x1c22073c27101cd 0x34438440e181c2 0x35e06b870881a3 0x1c2206dc0db0e11)) (q (w 0x62c38440e581ca 0x99e13387088317 0x1c220c6c18d0e11 0x9c40cc41938326) (w 0x676138819c8333 0x1c22140c2810e11 0x1d9438442c7858e 0xec63d88708875f)))) (q (q (q (w 0x1c22158c2b10e11 0x210c38443b38f8e 0xede42c8708876b 0x1c221dcc6bb0e11) (w 0x20d438443cb904e 0xf4641e8708879b 0x1c221eac8370e11 0x209438443dd905e)) (q (w 0x66e0cd870887c3 0x1c221f1c8b90e11 0xd0c38442c5858a 0x2e00587088687) (w 0x1c221f2c8470e11 0x1d7438443f78832 0xff6467870887f3 0x1c221ffc9490e11))) (q (q (w 0x244438440ab8156 0x101e138892c8803 0x1c22204c7950e11 0x227c38440398072) (w 0x68e0d187088817 0x1c22094c1290e11 0x65c384405f80be 0x1de03b8708832f)) (q (w 0x4f2018c2710061 0x30c384413d84e2 0xb5e16b87088187 0x822118c2310e11) (w 0x9c4187420984e2 0x37613880dc861f 0xcba208c8d70e11 0x2664384432f84e2))))) (q (q (q (q (w 0x14e02987088827 0xa3208ec2710239 0x113c0974271861a 0xf861f084b4861b) (w 0xb3c1108307045d 0x1442d241f583ea 0x5bc1bc40518342 0x8863c982fc8343)) (q (w 0x8be2ba84870b15 0x41a167c0910e79 0x9bc3a2410788c6 0x1e643bb81ac85fb) (w 0x142c27784b0835b 0x13bc1304419864a 0x1fac102853684c3 0x12dc107802c840b))) (q (q (w 0x10dc339402d832a 0x4720cac9510606 0xf3c1c8411d89de 0xfb40ca820f8746) (w 0xefc1c8411d823a 0x13d43bc837d074a 0xfb42a88437064e 0x4740ca89510606)) (q (w 0x47410783fe823b 0x251208ec3ed032a 0x23dc1c0419589ca 0x13bc21b855c841f) (w 0x6a44d5891a8607 0xc0c39d43bf84b6 0xffe0d3873c8607 0xe8c1c884690732)))) (q (q (q (w 0x2544112820f079e 0xdf4023811d0146 0xc9c21b806909de 0xefc38a44238606) (w 0x1ce42ca871d12d6 0x11c21186fd0e7a 0x6541be8469008a 0x24c405680690722)) (q (w 0x83c1e780a30746 0xc0c4a8822509de 0xc9c21b811d0772 0x10dc08e8225001e) (w 0x1e0439d404592a2 0x165412d864a80d3 0x1b9436386d5057e 0x11a422680690e7a))) (q (q (w 0xf641e783910896 0xdf41bb804b0746 0x1a62778045064e 0x113449882db1231) (w 0x76c17f847b07da 0xe42051c2dd06ae 0xd14193877b0712 0x2cc0518068823b)) (q (w 0x7c197893080d3 0x66200fc32700ea 0x75c17b820303ba 0xc43ff844b08f6) (w 0x4744cd84ef003e 0x1ffa03ac069008a 0x8ba051c99b014a 0x3c01384b90a62)))))))) (q (q (q (q (q (q (q (w 0xe041c1844b0146 0x1a44cd811d00ea 0x11ea034c4ef064e 0x24c418a85510832) (w 0xc9c03480dd061e 0x5040734069808a 0x1014206855107de 0x13bc022832700d2)) (q (w 0x1ac4a0839080d3 0xfb4203800f0832 0x10143fa80d50aa2 0x1ae03484ef064e) (w 0x101c00783cf01d9 0x13bc19383ef0722 0xe441e7834880eb 0x1d409d89308147))) (q (q (w 0x1a4035847108d6 0x29400f8260814b 0xc9c034806b08d6 0xb5c007401f89de) (w 0x4fa034c327003e 0xfe2035c0a307a6 0x1a2051c1970aa2 0x7c051832700d6)) (q (w 0x22d41ff406989de 0x162c29884b90326 0x112c1c4855d0e76 0x4fc1f68405089a) (w 0xb5c0518069001e 0x7e19384ef003e 0x1b1c37e8103036d 0xfb41c840698dca)))) (q (q (q (w 0x268c23586e480d7 0x11436a80ad017a 0x1bc40a7839a8147 0x28c45a847f012a) (w 0x4c2ca871d0252 0x11436a8375064e 0x1cd41ec86c70722 0x1ac21480b30e7a)) (q (w 0x29600f83d3079e 0x2244096814f0de1 0x1b1c37e805700d2 0x7b437240698206) (w 0x1a405689a308d6 0x1ce40fd86af0b96 0x15c1c8836b11fa 0x1b541ec86c70dfa))) (q (q (w 0x7c1e983cf00d6 0xe6a02bc0a5008a 0xc7438a88b708fe 0x29638e81f70556) (w 0x52436381430de1 0x1b54052814702aa 0xdc42148735008a 0x13bc129853b0a4e)) (q (w 0x7c38e83270026 0x29415686e4814b 0x149c0fb82ab0146 0x15d438e82530a76) (w 0x1cf402b84ef0b2a 0x4c00f84290166 0x94c4aa4013864e 0x1cf427785950e3a))))) (q (q (q (q (w 0x29600f84290166 0x16544aa88450e39 0x1cf427780d58a4a 0x3b600f84290166) (w 0x142c2ca89470e39 0x13bc00980a50722 0x10a4059873d00ae 0x1d40c64013803e)) (q (w 0xfb43da841900aa 0x4e27780130aa2 0x1ce41c687cd0e29 0xdec19f83c5078e) (w 0xcbc20c8391005a 0x15441f68403080e 0x15c27783270a9a 0xb600f80130dfa))) (q (q (w 0x1ce41c681650e29 0x841bd83c5068e 0x13bc193850d0332 0x15600986fd00ae) (w 0xc9c010815d06f5 0xa8c0cc407589de 0x15c277805500ea 0x1cf400985950e3a)) (q (w 0x15600f84290166 0x7ec37282270d5d 0xbfc104873908e2 0x4c37e8057064e) (w 0x66203ac0450daa 0x11ac4d180e304ba 0x1abc2d682cb0dca 0x15c277873903f6)))) (q (q (q (w 0x4c2ca871d0dfa 0x1cf401680450daa 0x1d41c884290166 0x29602a801f02e6) (w 0x9c4d1844b031d 0xe4405281a50332 0x4c0b9805500ea 0x1040194027805a)) (q (w 0x12c12a809d06f6 0x22bc085871d028e 0xd74378403393aa 0x40c03482ef0066) (w 0x1ce40fd86af0b96 0xb402b80a30dfa 0x12e428687b50a96 0xe3438a84ef064e))) (q (q (w 0x1bf401381db0e72 0x10a402286d50026 0xbbc2c6402d803e 0x1c5401683910a4a) (w 0x1ce42a5850d071a 0x76c0eb87b50972 0x1bf42778327004e 0x10641c840278026)) (q (w 0x69a016c54b0aea 0x2cc39e83590136 0xce013801f0852 0x146c23f87bf051d) (w 0x1a9c1dd85af0c2a 0x40c0fd81a90d5e 0x155a02ac6fd0e72 0x65c035800f04d6)))))) (q (q (q (q (q (w 0x15424c82ff038e 0xcc38a80ed005a 0x7c214873509de 0x10d439d80270026) (w 0x151c0e94013803e 0x17ea00fc0cb1256 0x9e16a82d300a2 0x2472019c4d10379)) (q (w 0xd2c4814051818a 0xf941fc800f01d6 0xe61f5842d0072 0xc1423d844b0b1d) (w 0x4841d8841106fe 0x37c46180230056 0xf2c1d383eb085a 0x8e39a80390812))) (q (q (w 0xe7c155830d0155 0x10b40778409001e 0xf4481403981be 0x10b406f80f3023e) (w 0xe41988022807b 0x8e39a83cb007a 0x104401cc3610255 0x36c090802b007b)) (q (w 0x156c11d86a880ab 0x107c243835f0e4e 0x62c39b82e9116a 0x1cec01e81730322) (w 0xdfc39e846311de 0x48400c873100aa 0x1bf201ec0db023e 0x153c01c405583d2)))) (q (q (q (w 0x36c090803d07ba 0xc240898424807b 0x14bc296822306aa 0xadc09582e30b1a) (w 0x8403984130822 0x1cda010c0db007a 0x10441ee81730476 0x1aa4293858d0a9e)) (q (w 0x36c37e84e10ab6 0xb8c09584330e76 0xe7c3728463056e 0x1044114403d8e7a) (w 0x62c038823f03be 0xadc09582e3007a 0x84218837f01b6 0x8601187350e62))) (q (q (w 0xaac09784551169 0xde43d18167056e 0x1cd400780ab05f6 0x218c01c40218042) (w 0x149c0fa403981e6 0x1e8c1bf82b70256 0xe4023804105f6 0x163201cc7350042)) (q (w 0x149c0b9803d8822 0x156c35785f103aa 0x10626a805b0352 0x270c06480b70305) (w 0x173c32a807d0722 0x1a0c0f784870916 0x18d434489210d0a 0xc4424a823b0362))))) (q (q (q (q (w 0x4c40c681730e6e 0x84423180410dfa 0xdfc09583070e7a 0x1db4017873909aa) (w 0x1c540b786c70032 0x23bc39d80f30652 0x12411688208033 0x641a8812b0386)) (q (w 0x10c408b8119060a 0x8c39880f30072 0x1bf200cc7350042 0x63437e402184a6) (w 0x6600c83788047 0xf6a017c11706f1 0x149c401853b0786 0x4ac26681a1115a))) (q (q (w 0x6439d800105c6 0x4aa01cc2ab056e 0x14641cb4041848e 0x149c470827f0aea) (w 0x1043c888091242 0x4ac1bf8019081e 0xe615b803905c6 0x1242020c43b0e75)) (q (w 0x4ac2938921048a 0x25543c88019081e 0x22b415b82e3099a 0x6401c80410002) (w 0x4c39840398556 0x200c29d83c307b6 0xb8c0d085270f0a 0xe41bf82b70256)))) (q (q (q (w 0x1cc2023c2ab115a 0xf6c2288373075e 0x9fc1e183190922 0x1464256803c8093) (w 0x248413f80490a72 0x4ac17181a10a4e 0xdfc15b8019081e 0x22b43c880470072)) (q (w 0x52c36340398556 0xcda01ec6f10dca 0x4266810300a6 0x10426b8000808f) (w 0x37c39886fd0032 0xa043d040418072 0x10403d803909f6 0xe406f87308083))) (q (q (w 0xbe01785608093 0x6343d040538072 0x1334066881d00ce 0x64396800f0002) (w 0x12ec01c80d101b6 0x10602980490082 0x14c020807f0e75 0x1cfa020c0190092)) (q (w 0x1e840f3818d037e 0x1bf4033804104a6 0x36c26d84e1001e 0x14e266803901a2) (w 0xe62020c0410e71 0x23f41744057837e 0x106020834d00ae 0x1c9a02bc0670df9))))))) (q (q (q (q (q (q (w 0x36c00780530082 0x80439d803901a2 0xe401780490032 0xe627c86fc805f) (w 0x24fc12d82af0df9 0x1061c28263005e 0xbc06584630eb5 0x1b92024c38504c6)) (q (w 0x1240208715135e 0x12647787348083 0xb3c02440418082 0xc82020c7310082) (w 0x102024c17b0542 0x1a9437e40418872 0x16e0f286fc80a7 0x1cec4a187af0df9))) (q (q (w 0x23f439c40418082 0x5ec39b83350676 0x1a9c3a5841500cf 0x23c43eb40699286) (w 0x138c47e851f0246 0x1abc2d687c280d7 0x1ac38e40739286 0x73c0e88283004e)) (q (w 0x188c43982a90e72 0x150c1f3859b00ce 0x5e40bd80690e6e 0x18e443c817500e6) (w 0x18542f885ad0f4e 0x250c35786a70d5a 0xd6412d840f0002 0x200c1c8402789c2)))) (q (q (q (w 0x250a033c1ab09c6 0x1a6093873b0442 0x122c0e2854b1045 0xdc427583a50722) (w 0x147c11788f10d32 0x109c40f84ca80e7 0x1d4417582e70a96 0x122c1a788a11046)) (q (w 0x16436a40758a3e 0x1a41eb80190d8e 0x1c54378807d8a72 0x22d417382ed0a26) (w 0x1cdc37e840f1142 0x1cec478806705d2 0xe4445f8727024e 0x147c117807300ea))) (q (q (w 0x17405d886680ff 0x1c5403480190daa 0x66093873b0dfa 0x5c2034c2b90255) (w 0xaf4184829701ea 0x276289853907ae 0xd8c0e089cb0539 0x152c2a6854f013a)) (q (w 0x1cdc207858d0032 0x1cec478806705d2 0xe4445f8727024e 0x147c117807300ea) (w 0x1c5200cc07f091a 0xb8c173851300fa 0x1fc24686f10032 0x1d41c888bf0e4e))))) (q (q (q (q (w 0x1bf4033873705d2 0x147c2078073045e 0x6647881270e76 0xcd44118339051d) (w 0x1abc438847f0c2a 0x147c26d855b0742 0x1cd416881270e76 0x19e17387150032)) (q (w 0x14dc24e80b304e5 0x23c400c84e90a3e 0x19e0338727117e 0x19c39b8081035d) (w 0xb2033c2eb05ce 0x64271806b1252 0x147c033858d0a96 0x22641e18390805b))) (q (q (w 0x16342ba88f11006 0x14e2035c51f00ce 0x23c41c583c104e6 0x147c03388a10166) (w 0x1b52039c02d0032 0x67c2f887f70f22 0xd4c4a188210d5e 0x16342a7815900d2)) (q (w 0x1bf4093873b0e4e 0x11042e5836480d3 0xfcc01786af0daa 0x12440348715004e) (w 0xba4000873100e6 0x153445088f10dfa 0x147c033858d0aea 0x13a4393802d0e6e)))) (q (q (q (w 0x1cec00c873500d6 0x6603584eb024e 0xe42013c0f507a1 0x6d4158402d8a1e) (w 0x25a033c267052a 0x53437840698336 0x7cc15886e500d7 0x1b541db806a80e7)) (q (w 0x3c03b86e480d7 0x1cc1e880e900d6 0x1ce36a80c3076e 0x58414980670079) (w 0x36c0c580710236 0x1d61db814704ce 0x3a4194805f0079 0x30c1db8075001e))) (q (q (w 0x1bc201ec6d500e6 0x2004483405f876e 0x1b41778725052a 0x1b1c00780830586) (w 0x99c07880e90dca 0xf4035805f02a6 0x1b9202fc1470daa 0x72401d811b01b2)) (q (w 0x1ac02f83d50816 0xee0a386d5007a 0x54437882f50651 0x11fc1de403d8076) (w 0x1004047806880bf 0x3ec133821f0392 0xa5407b808301c2 0xbd403382f504ce)))))) (q (q (q (q (q (w 0xf437286c70de2 0xec0ad815102ae 0x54436a403b828e 0x23b4158403d8de2) (w 0x1b9201dc03b04ce 0xa140828003029a 0xccc36a40038076 0x1b52001c03b0006)) (q (w 0x13ec37e403b82b6 0xee01d86c680cf 0x192034c15f005d 0x38c13d406582c6) (w 0x1b621b822480d7 0xb7a039c16d02d5 0x2a4053407584ce 0xb3c268813680ef))) (q (q (w 0x92c37e407d8622 0x20612686fc80ff 0x1bf2041c1870df9 0x13ac37e408f89e2) (w 0x2760ee86fc812f 0x1bf203cc0790df9 0x1c437e407b80f6 0x18e03186fc80e3)) (q (w 0x1bf2051c1b50df9 0x6ec37e40a58312 0x2a60ef86fc814f 0x1bf2055c1e70df9) (w 0x7340e440b783c6 0x30e0e681988177 0x2aa064c1cd04ad 0x2944b240cd8042)))) (q (q (q (w 0x366426829481a3 0x40206dc0390ac9 0x24c14740df828a 0x24e0d4886511b6) (w 0x8d2070c06700a9 0xe52004c009086e 0x38e2ca871d0042 0x3b62ca80190e39)) (q (w 0xa6414b82f30175 0x3be2b0873a8177 0x26b2079c8e30721 0x1d140cf854f1062) (w 0x16a207bc2e712d6 0x153c2ba87450222 0x29c4b540fb8a9a 0x23e448140a781e2))) (q (q (w 0x16c03f819c8203 0x11401780090156 0x8dc489800e80b7 0x39410b83b280ff) (w 0x4061f581008157 0x2ee13780f90175 0x7aa081c0130e4d 0x1cdc13a849509a2)) (q (w 0x5cc04180a504b6 0x10e403e87308107 0x10ec39381270e72 0x114393407d84ca) (w 0x1cc44d6882b0e6e 0x44603e873b0002 0x47c03380090c8d 0x29c069807b086e))))) (q (q (q (q (w 0x67c41881108013 0xb9c3a2896b0a9e 0x7ec35387a709ae 0x1f439d80190e72) (w 0x28408a80fa8227 0x146c422858d0612 0x135c00087310222 0x44c17386a70f4e)) (q (w 0x1abc30a82430e2a 0x1ce420780b303f6 0x1f439d802f0032 0x11fc28d82e081f7) (w 0x1c9c19d8417100a 0x3ec0cf839d00da 0x44c07880e9001e 0x1d2c121871505ce))) (q (q (w 0x1abc35387310c2a 0x1cec26b81fb0002 0x6439c802f00fa 0x33412080a880db) (w 0x1a9c02081150042 0x1c406c851b100a 0x3a4393800f0676 0x25ac1ce800901a6)) (q (w 0x1ce420782e7014e 0x4398806d0032 0x16a020c07d0e76 0x105a02dc07b00ce) (w 0xa2c16888050bde 0x1d2c357861504b6 0x1f439d855b0d4e 0x6439c833b005e)))) (q (q (q (w 0x1c5402d8727014f 0x103c00087310082 0x1b400c807d0e76 0x1ec0664041833e) (w 0x10426684d50e4e 0x1ce403e873b033e 0xfa2020c06d0032 0x1b940b9884b0196)) (q (w 0x1cc4050805507be 0x133419b80450042 0x1f439d80b30e7a 0x1ec00c802f081e) (w 0x5cc4d2404580da 0x1c5402a825b0ab6 0x1cc4004802100ce 0x1c9c03d80450002))) (q (q (w 0xbc03e873b081e 0x9d2004c06d0032 0x1a9c2d687a71112 0x1540b9855b0d5e) (w 0x2426a833b0082 0xbc03680190e72 0x2102022c07d0e76 0x10404787370d56)) (q (w 0x6439c800909aa 0x10603e873b00da 0x1c5202dc0e905f9 0x1c4007805b014e) (w 0x1b4020804500ae 0x6439c800909aa 0x1b4010807d0e76 0x1cec059873d034e))))))))) (q (q (q (q (q (q (q (w 0x23a2004c40f00fa 0x25e4134404180c6 0x116c2bd893b04be 0x19540c283fb0a06) (w 0x181c30487a70d02 0x9f418b831b0c06 0x1254269817b0f3e 0x273a022c2cf07be)) (q (w 0x40a02bc3410fce 0x16e39c833709aa 0x82c0f8848701e5 0x3b439e82e500c7) (w 0x143c102406d80b6 0x208c28f84870722 0x2cc03dc2e50ae2 0x1f626680ed0e7a))) (q (q (w 0x2861b3836d0841 0xfc443086f90456 0xad445983910436 0x29e28482050a4e) (w 0x2741c0841b06f5 0xc9417b81d70df2 0x2763b580a707a6 0x143425c80a10a79)) (q (w 0xfc424388b5014a 0x1c7401082f70722 0x27439e859501aa 0x1c9c26b8337099a) (w 0x27603e873909aa 0x8c12d81770f39 0xc2c1b7805502e6 0x22d202ac00907be)))) (q (q (q (w 0x178c38a805501a2 0x255417b83910aea 0x143445a40a18042 0x1cd439880a10a7a) (w 0x114415340a58042 0x12ac052857503ee 0xcdc02d83910a1a 0x1cf407689550a4e)) (q (w 0xea4266840f000e 0x29e009809c800f 0x1cd4053807d066d 0x14f429d871d000e) (w 0x1b404e4007899a 0x165439e80b300db 0x1c740108007013b 0x1f439c4007813a))) (q (q (w 0x10fa054c4d7014f 0x16c39a89730012 0x1c29d807d00da 0x13342ac80a90042) (w 0xf82003c09d0e3a 0x17fc04680ad0046 0x25436a86f1029e 0x1cc4052800908fe)) (q (w 0x1b419b805b0e6a 0x27438e84cd00fa 0x1c1ec86c707a6 0x53c04640238152) (w 0x25438a86f1008e 0x28402a86d508fe 0x16c39a87310012 0x8403e806d066e))))) (q (q (q (q (w 0xf6436380230152 0x1c74266800707a6 0x13540534007813a 0x14a003c0070e4e) (w 0xa341218071033e 0x8e017825b01d6 0x10b41c389390b0d 0x91c3bf404787d6)) (q (w 0x32c03486e5055a 0x5cc01180470e62 0x16b448d8275015a 0x96c2ad86af0c2a) (w 0x8e01780190e72 0x1cdc3988279096d 0x1e9c13b80f700d2 0x156c35786a70b5a))) (q (q (w 0x9641738291005e 0xc24103820d0e8a 0x22b40fb84870916 0x153c136895f0bc6) (w 0x1c5407a82e70e8a 0x8e00c87390046 0x314023c7e304ed 0xb9c023405385ce)) (q (w 0x10a419684fc808f 0x200c238893d1146 0xa7c24580a30722 0x257c29389210aea) (w 0x2f437282ad048e 0x1cc41f58047015a 0x11e173801900a6 0x53c02589530d8d)))) (q (q (q (w 0x31445789b1028e 0x10741c8806b0e62 0x257c49085750916 0x247c37282ad048e) (w 0x3fc07e800f0de2 0x172c2d6804701f2 0x1b542ac855b0d5e 0x28a023c2e70046)) (q (w 0x4ac03a81471162 0x11c04d82b703c2 0x262023c0230daa 0x104439b853902e6) (w 0x174363808f07ae 0x16a4214872700b2 0x200c05681b30e62 0x15341c888af10ce))) (q (q (w 0x1bc4243848b0292 0x22b4372895f0a4e 0xe7c09581fd116a 0x6439c82b70556) (w 0x1cda029c0230daa 0xb6404788eb02fe 0xe443ab8803071a 0x7f42ba848b0de2)) (q (w 0xbac4af85271242 0xab415e8211048e 0x1f0c05880c10dca 0x14c48d825b12ae) (w 0x156c35786150b5a 0x8c36a80470e2a 0x4aa011c0190e72 0x1b944ab82b7043a)))))) (q (q (q (q (q (w 0x24c01080670466 0xcec39380130e6e 0x5c30a85ad0f4e 0x1ce42ad86af0d4e) (w 0x1b5400087310032 0x28c03a40138012 0x1c9a00bc2b70256 0x9d419d817301c2)) (q (w 0x219c3aa84170096 0x16b401088b508fe 0x156c353874b0d5e 0x2436a80190e72) (w 0xaf40c086e4808f 0x38c0a38017008e 0x4c38a80090daa 0x1c39e80230e6a))) (q (q (w 0xbdc39340178536 0xda437987370722 0x1bc42a3817b0426 0x1b94002875f0596) (w 0x1abc2d6824f057a 0x1ce40fd86a70e96 0x1600486d50032 0x26f419d81030e6d)) (q (w 0x22d423f8755082e 0x16b40008731000a 0x7ec353874b0d5e 0x639a80190e72) (w 0x26c1c7833b0021 0x7ec353874b0002 0x1cd40098715002e 0xa6c00c87390046)))) (q (q (q (w 0x6cc4574001800e 0xe4447182c70e62 0x1608280b31166 0x59428d82f10e29) (w 0x2cc0028487045e 0x8bc0024011858a 0x2cc00887390a3e 0x2cc1a186f102a2)) (q (w 0xe8c09a40058e7a 0x15c428785850756 0xe4424381328023 0x1436a80270022) (w 0x22cc38e8343058a 0x2ba002c73d0166 0x8544de89ad0036 0x1d1c35785ad0e6e))) (q (q (w 0x7ec35387a70d52 0x11a439840138e72 0x7e4009876b003e 0x264438a8165009a) (w 0x1aa430a85ad0eee 0xb4439c81fb0d5e 0x8bc43088230a36 0x4e2b880b3090e)) (q (w 0x16b43bb801f0e6d 0x4e435786a902f6 0x1c9a00bc0cb03f6 0x138c274873702d2) (w 0x32c00b873900f6 0x4c1c888e30e62 0x156a00bc0b31166 0xcac38a87370442))))) (q (q (q (q (w 0xe4400b86e50592 0x22cc2b880050026 0x1ea002c73d0166 0xb243724013812e) (w 0x121c23681f0802f 0x141c01987268033 0x4d405c869307a6 0x143c39882b51236)) (q (w 0x641c8839311c6 0x1c5412d8501019e 0x22cc2b886e5002e 0x1d1c35785ad0c2a) (w 0x4c39c855b0d52 0x5e39e80b3000a 0x161200cc8b300c5 0x6b422c8239005a))) (q (q (w 0x5c49580cb04b2 0x22cc2b887370936 0x1abc2d680190e62 0x14009855b0d52) (w 0x1b92009c73d0166 0x7c04782050116 0x16b43bb80130a12 0x142ad86af0d52)) (q (w 0x1cf405980190e62 0xf8c15282f8800b 0x441c8848710c2 0x2cc45980050686) (w 0x438e85950e7a 0x10742d44001800e 0xac0614005890e 0x1b540048734800f)))) (q (q (q (w 0x4411783908013 0x4443740139166 0xe4200bc8611166 0x10c213401988d2) (w 0x121c016401b936e 0x7e459875903e2 0x8e1c8849b00ed 0x7fc2a6801b053d)) (q (w 0xbd407e89330b1e 0x1c258401b824e 0x142423e854b08ae 0x123400d400789da) (w 0x9e42e87308037 0x1e003810d0e6d 0x36093800d0175 0x10bc393810d04c9))) (q (q (w 0x6a015c6d50ac2 0x2da00dc0390ac6 0x1ce4393808313ce 0x18242e486d5024e) (w 0x27a016c1771236 0x1040e5802d00f2 0xe40938163010a 0xc72016c7150102)) (q (w 0x6c38a802d0076 0x5dc24681fd02fa 0x1714084401b8daa 0x1cdc21787271382) (w 0x6c01e88090aca 0x1b540bb802b0072 0x8a00dc8ef004e 0x40449c890d0646))))))) (q (q (q (q (q (q (w 0xa406e803101ce 0xfac15d842b11a2 0xcf2011c731024e 0x1cdc2c284ed0a96) (w 0x1c9c003810d0a22 0x118c39e806111be 0x8c22c86e50daa 0x1cda003c01b08b2)) (q (w 0x157439384ed02d2 0x36c065843311be 0x1c01384330dca 0x1712003c73b0036) (w 0x8ca00dc10f1382 0x8601c80211012 0x1cda011c42b01dd 0x20240a387270036))) (q (q (w 0x1cc40c890b0d82 0x9c200dc6d5018a 0x1cdc279872700ba 0x1c5412d81a903b2) (w 0x31409387390036 0x118c37280210daa 0x7c39e80230e62 0x1cec00384590e3a)) (q (w 0x1c477873a800f 0x1740bd82cc800f 0x1cdc08687308037 0x217440480610e4e) (w 0x2d43ec401f8e76 0x1a1434185ad0caa 0x18440486d706b6 0x1b4c36881270db2)))) (q (q (q (w 0x1cec003801f10ba 0x1cec477873b11be 0x1d2c01a8276800f 0x42c2e285c30f32) (w 0x860038734803f 0x62013c0610e75 0x238c3dd81f10a4a 0xa6131873a8033)) (q (w 0xae01480150e29 0xb61c882790491 0xc4c013802b0041 0xb04372402b8e76) (w 0x1cdc0a3801b017a 0x1cec01388090ff2 0xc240a380c68037 0x157c39e82e70512))) (q (q (w 0x17439d802b0036 0x99438e8021004e 0x1cec189873b04c6 0x1cec00382868037) (w 0xdea018c3f5020a 0x9441ab80c300de 0xbdc03281d7064a 0xbd449983690722)) (q (w 0xac0138127000e 0xce1ec873b09ee 0x16b44e289791379 0x146c48440358be2) (w 0x124c2c7858d08fe 0xda4499802d0a96 0x136439b86f105ea 0x9c01580290676))))) (q (q (q (q (w 0x1302016c73b0042 0x1bcc02785430432 0x1d2c3d388050c6e 0x171c24184810162) (w 0x6e43a4801f0b86 0x17400d802d02a2 0xa419d802709b2 0x31a00fc7310042)) (q (w 0x18ec092402d80ba 0x30409e80350112 0xf2426c82fb015a 0xc04024403580ba) (w 0xf5c04382b3006a 0x51c0ad86c70dca 0xe44471873d005a 0x1cc417a83691266))) (q (q (w 0xa400f803f0056 0x84013801b00ba 0x11fc00c873c805b 0x1bc40a88749018e) (w 0x6c00f8731005a 0xa419d802700ba 0x32200cc0310042 0x142c101854b026a)) (q (w 0xcc17b81d70832 0xf4c00d82fb004e 0xda417a89330722 0x6418f401f8056) (w 0x1c9a014c7310e76 0x941d6402d8032 0xc9423c82030186 0x142c00f82f703ae)))) (q (q (q (w 0xf4c39c80450e6e 0xda44998391005a 0xac013812705ea 0x84062809107ea) (w 0x171200fc73b0052 0x1bc411e8051003a 0x1140628105007a 0x31400f826300ae)) (q (w 0x8400c802907be 0x2400d873b004e 0x1fa003c001000e 0x1c1cf400d801a) (w 0x6e000873a8033 0x10ac006401d9012 0x1cca006c00704ce 0x1c161401f8002))) (q (q (w 0x9600380d68043 0x99a013c00701c9 0x1c1da4029800e 0xb600381e08057) (w 0xd0a018c0070799 0x1c0054033800e 0xd600383f68017 0xff201cc007071d)) (q (w 0x1c1bc403b800e 0x10600381a2807f 0xba021c0070461 0x1c001402f800e) (w 0x4600380108007 0x5a022c0070155 0x1c0094017800e 0x1bc401e88d2800f)))))) (q (q (q (q (w 0x9c0074013820a 0xbc36d400f804a 0x10411c40258e46 0x22cc00885890722) (w 0x1e0198007002e 0x1cea008c0610035 0x5e393800111ce 0x5e00b8037003d)) (q (w 0x7e36a84390035 0x1ce400a80230e69 0x438a873b024e 0x1cd200ac011002e) (w 0x49c39c885d018e 0x17439b873b0e7a 0x4400e80310006 0x5c00f80150002))) (q (q (w 0x9421c86d48007 0xe200fc0030002 0x12011c2e700be 0xac0218039001e) (w 0x32002c3eb0032 0x143918011008a 0x2c06f40058062 0xac0218039005a)) (q (w 0x7400287230882 0x1c7401182628017 0x1439a800b0e6e 0xa400f81050002) (w 0x5c1ac8003002a 0xfd4000c731003a 0x4c01d86e48007 0x1cf418881a9017e)))) (q (q (q (w 0x17439b87390e2a 0x23bc39381270daa 0x74008800111be 0x1c540d48012800b) (w 0x1b54008805d0e72 0x1c9c0938005091a 0x1b92002c8df11de 0xc4402e80bf0042)) (q (w 0x1b5439b87270e7a 0x59400e80110002 0x1c4778005006a 0x6c093849b11be) (w 0x6a002c71d003a 0x1400440079216 0x24082843c8013 0xc003801b000a))) (q (w 0x1b54002c02f0007 0x2600c8002800f 0x2437281b3020d 0x17439b873d0622) (w 0xfc14d8313028e 0x1400080070036 0x18011003a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),Z2144,Z3560⟩,⟨(R Z272 u5 5),(R u94 Z1331 94),Z2395,Z3780⟩,⟨Z560,(R u64 Z1626 64),Z2770,Z4027⟩,⟨Z903,Z1870,(R u94 Z3194 94),Z903⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),(R Z2217 u123 123),Z3620⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),Z2560,Z3835⟩,⟨(R Z617 u92 92),(R Z1737 u33 33),(R u120 Z2838 120),Z4072⟩,⟨Z941,(R u37 Z1913 37),Z3321,Z941⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R Z2274 u112 112),Z3665⟩,⟨Z473,(R u94 Z1542 94),(R Z2618 u59 59),Z3895⟩,⟨Z744,Z1785,(R u57 Z2925 57),Z4146⟩,⟨Z980,(R u101 Z1986 101),Z3415,Z980⟩⟩,⟨⟨Z164,(R u57 Z1248 57),Z2347,Z3742⟩,⟨Z502,Z1582,Z2667,Z3945⟩,⟨(R Z803 u48 48),(R Z1842 u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z803 u48 48)⟩,⟨(R Z1037 u92 92),(R u57 Z2070 57),Z3496,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),(R Z2167 u122 122),Z3569⟩,⟨Z293,(R (R Z1363 u28 28) u59 59),(R u127 Z2424 127),Z3786⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R (R Z1657 u92 92) u128 128),(R u120 Z2790 120),(R (R Z4041 u48 48) u112 112)⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u127 Z3257 127),Z922⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2251,Z3641⟩,⟨(R u65 Z441 65),(R u94 (R u85 Z1481 85) 94),(R Z2567 u58 58),Z3859⟩,⟨(R Z642 u5 5),Z1753,(R u120 Z2842 120),Z4106⟩,⟨Z945,(R u101 Z1937 101),Z3328,Z945⟩⟩,⟨⟨Z139,(R u120 Z1218 120),(R u37 Z2290 37),Z3689⟩,⟨Z477,(R u94 Z1546 94),(R Z2645 u123 123),Z3919⟩,⟨Z778,Z1798,(R (R (R u57 Z2929 57) u58 58) u59 59),Z778⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),Z3437,(R Z985 u81 81)⟩⟩,⟨⟨Z176,(R u121 Z1268 121),Z2361,Z3752⟩,⟨Z541,Z1587,(R u120 Z2679 120),Z3959⟩,⟨Z814,Z1846,(R u57 Z3111 57),Z814⟩,⟨(R Z1041 u92 92),(R u57 Z2083 57),Z3506,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R (R Z2191 u44 44) u59 59),Z3577⟩,⟨Z370,(R (R Z1367 u11 11) u59 59),(R Z2430 u112 112),Z3810⟩,⟨Z592,Z1726,(R u120 Z2794 120),Z4050⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u127 (R Z3262 u123 123) 127) u128 128),Z926⟩⟩,⟨⟨(R u1 Z91 1),Z1182,Z2258,Z3647⟩,⟨Z462,(R u94 Z1532 94),(R Z2588 u122 122),Z3866⟩,⟨Z671,Z1758,(R u120 Z2888 120),(R (R Z4115 u48 48) u112 112)⟩,⟨(R Z957 u17 17),(R u37 Z1959 37),Z3351,(R Z957 u17 17)⟩⟩,⟨⟨Z151,(R u120 Z1224 120),(R u101 Z2313 101),Z3708⟩,⟨Z488,Z1553,Z2650,Z3928⟩,⟨Z783,Z1811,(R u121 Z2942 121),Z783⟩,⟨Z1001,(R u120 Z2047 120),Z3467,Z1001⟩⟩,⟨⟨Z181,Z1288,Z2373,Z3763⟩,⟨Z546,(R u127 Z1595 127),(R u120 Z2686 120),(R (R Z3972 u48 48) u112 112)⟩,⟨(R Z825 u112 112),Z1858,(R u127 (R u121 Z3132 121) 127),(R Z825 u112 112)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z3515,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),Z2197,Z3612⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),(R u121 Z2516 121),Z3823⟩,⟨Z609,Z1730,(R Z2804 u117 117),Z4058⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),(R u64 (R (R Z3290 u48 48) u56 56) 64),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),Z1194,Z2265,Z3658⟩,⟨Z469,(R u94 Z1538 94),(R Z2593 u122 122),Z3875⟩,⟨(R Z697 u30 30),Z1771,(R (R u120 Z2909 120) u128 128),(R (R Z4134 u48 48) u112 112)⟩,⟨Z969,(R u37 Z1970 37),Z3384,Z969⟩⟩,⟨⟨Z159,Z1235,Z2329,Z3716⟩,⟨Z497,Z1565,Z2657,Z3933⟩,⟨Z791,Z1818,Z3052,Z791⟩,⟨(R Z1015 u28 28),(R u120 Z2056 120),Z3488,(R Z1015 u28 28)⟩⟩,⟨⟨Z186,(R (R Z1312 u28 28) u58 58),(R Z2378 u112 112),Z3773⟩,⟨Z554,Z1600,(R u120 Z2691 120),Z4019⟩,⟨Z897,Z1866,Z3158,Z897⟩,⟨Z1076,(R (R Z2138 u44 44) u58 58),Z3522,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),Z2147,Z3563⟩,⟨Z284,(R (R Z1338 u92 92) u122 122),Z2400,Z3782⟩,⟨Z564,(R (R Z1627 u28 28) u30 30),Z2771,Z4032⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R u94 Z3204 94),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1159 85),(R Z2219 u123 123),Z3632⟩,⟨(R Z429 u11 11),(R u21 Z1464 21),(R Z2562 u58 58),Z3841⟩,⟨Z619,Z1749,(R u120 Z2839 120),Z4076⟩,⟨Z942,(R u101 Z1933 101),Z3322,Z942⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1215 120),(R u37 Z2278 37),Z3666⟩,⟨Z474,(R u94 Z1543 94),(R Z2619 u59 59),Z3902⟩,⟨(R Z745 u11 11),(R Z1788 u33 33),(R u57 Z2926 57),(R Z745 u11 11)⟩,⟨Z981,(R u101 Z1987 101),Z3432,Z981⟩⟩,⟨⟨Z173,(R u57 Z1251 57),Z2348,Z3745⟩,⟨Z503,(R u127 Z1583 127),(R u120 Z2674 120),Z3946⟩,⟨Z805,(R Z1843 u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123),Z805⟩,⟨Z1038,(R u57 Z2074 57),Z3500,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R Z2168 u122 122),Z3570⟩,⟨(R Z326 u5 5),(R (R (R Z1364 u11 11) u28 28) u59 59),(R u127 Z2425 127),Z3789⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1712,(R u120 Z2791 120),Z4042⟩,⟨Z923,(R u101 Z1889 101),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z923⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2252,Z3642⟩,⟨Z455,(R u94 Z1527 94),Z2573,Z3862⟩,⟨(R Z643 u5 5),Z1754,(R u127 Z2849 127),Z4107⟩,⟨Z946,(R u101 Z1941 101),Z3331,Z946⟩⟩,⟨⟨Z141,Z1219,(R u101 Z2304 101),Z3690⟩,⟨Z478,(R u94 Z1547 94),(R Z2646 u123 123),Z3922⟩,⟨Z779,Z1800,(R u121 Z2939 121),Z779⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),Z3439,(R Z988 u81 81)⟩⟩,⟨⟨Z177,(R u121 Z1271 121),Z2362,Z3754⟩,⟨Z542,(R u127 Z1588 127),(R u120 Z2680 120),Z3963⟩,⟨Z815,Z1849,(R u57 Z3112 57),Z815⟩,⟨(R u21 Z1044 21),(R u121 Z2093 121),Z3508,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3578⟩,⟨Z376,Z1384,Z2488,Z3813⟩,⟨Z596,Z1727,(R u120 Z2795 120),Z4053⟩,⟨Z927,Z1905,(R u127 (R Z3263 u123 123) 127),Z927⟩⟩,⟨⟨(R u1 Z92 1),Z1187,Z2259,Z3651⟩,⟨Z463,(R u94 Z1533 94),(R Z2589 u122 122),Z3868⟩,⟨(R Z692 u30 30),(R Z1761 u97 97),(R u120 Z2892 120),Z4121⟩,⟨(R Z962 u17 17),(R u37 Z1960 37),Z3353,(R Z962 u17 17)⟩⟩,⟨⟨Z155,(R u120 Z1226 120),(R u101 Z2316 101),Z3712⟩,⟨Z489,Z1554,Z2651,Z3929⟩,⟨Z785,(R Z1813 u97 97),(R u121 Z2943 121),Z785⟩,⟨(R Z1011 u28 28),(R u120 Z2049 120),Z3469,(R Z1011 u28 28)⟩⟩,⟨⟨Z182,Z1296,Z2374,Z3765⟩,⟨Z547,(R u127 Z1597 127),Z2687,Z3979⟩,⟨Z883,Z1861,(R u121 Z3137 121),Z883⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3517,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1144 21),Z2201,Z3613⟩,⟨Z402,(R (R Z1392 u92 92) u123 123),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3825⟩,⟨(R Z612 u92 92),Z1732,Z2806,Z4063⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z3317,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1199,Z2269,Z3660⟩,⟨Z470,(R u94 Z1539 94),Z2594,Z3881⟩,⟨(R u94 Z716 94),Z1773,(R (R u120 Z2910 120) u128 128),(R (R Z4138 u48 48) u112 112)⟩,⟨Z970,(R u37 Z1972 37),Z3399,Z970⟩⟩,⟨⟨Z160,(R u57 Z1239 57),Z2335,Z3718⟩,⟨Z499,Z1570,Z2661,Z3937⟩,⟨Z794,Z1819,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z794⟩,⟨Z1016,(R Z2059 u112 112),Z3489,Z1016⟩⟩,⟨⟨Z187,(R (R Z1313 u30 30) u58 58),(R Z2379 u112 112),Z3774⟩,⟨Z555,Z1606,(R u120 Z2692 120),Z4022⟩,⟨Z898,Z1867,Z3166,Z898⟩,⟨(R u21 Z1077 21),(R (R Z2140 u44 44) u58 58),Z3524,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u94 (R u85 Z1104 85) 94),(R Z2164 u122 122),Z3564⟩,⟨Z287,Z1341,(R (R Z2406 u48 48) u63 63),Z3783⟩,⟨Z565,(R u94 Z1635 94),(R (R Z2776 u53 53) u56 56),Z4034⟩,⟨(R Z908 u17 17),(R u37 Z1875 37),(R (R Z3205 u122 122) u128 128),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),(R Z2220 u123 123),Z3635⟩,⟨(R u65 Z434 65),(R u94 (R u85 Z1475 85) 94),(R Z2563 u58 58),Z3854⟩,⟨Z621,Z1750,(R u127 (R u120 Z2840 120) 127),Z4103⟩,⟨Z943,(R u101 Z1934 101),Z3325,Z943⟩⟩,⟨⟨(R u65 Z129 65),Z1216,(R u37 Z2284 37),Z3668⟩,⟨Z475,(R u94 Z1544 94),(R Z2641 u123 123),Z3906⟩,⟨Z757,Z1796,(R u57 Z2927 57),Z757⟩,⟨Z982,(R u101 Z1995 101),Z3433,Z982⟩⟩,⟨⟨Z174,(R Z1256 u17 17),(R Z2353 u48 48),Z3746⟩,⟨Z505,Z1584,Z2676,(R (R Z3952 u48 48) u112 112)⟩,⟨Z806,(R Z1844 u44 44),(R (R (R Z3103 u92 92) u123 123) u128 128),Z806⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),Z3501,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u94 (R u85 Z1111 85) 94),(R Z2169 u122 122),Z3572⟩,⟨Z331,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u127 Z2427 127),Z3791⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1723,(R u120 Z2792 120),Z4043⟩,⟨Z924,(R u101 Z1891 101),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z924⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2253,Z3644⟩,⟨Z459,(R u94 Z1529 94),Z2580,Z3863⟩,⟨Z648,Z1755,(R u127 Z2850 127),Z4111⟩,⟨Z954,Z1957,Z3339,Z954⟩⟩,⟨⟨Z149,(R u120 Z1221 120),(R u101 Z2310 101),Z3696⟩,⟨Z479,(R u94 Z1548 94),Z2647,Z3924⟩,⟨Z780,Z1801,(R u121 Z2940 121),Z780⟩,⟨Z989,(R (R Z2035 u48 48) u56 56),Z3449,Z989⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2365,Z3756⟩,⟨Z544,(R u127 Z1589 127),(R u120 Z2684 120),Z3965⟩,⟨Z817,Z1855,(R u57 Z3124 57),Z817⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),Z3509,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3579⟩,⟨Z377,(R (R Z1389 u92 92) u123 123),(R u57 Z2490 57),Z3820⟩,⟨Z598,Z1728,Z2796,(R (R Z4056 u48 48) u112 112)⟩,⟨Z928,(R u37 Z1906 37),(R u64 Z3277 64),Z928⟩⟩,⟨⟨(R u1 Z101 1),Z1188,Z2263,Z3653⟩,⟨Z465,(R u94 Z1536 94),(R Z2591 u122 122),Z3872⟩,⟨(R Z694 u30 30),Z1765,(R (R u120 Z2906 120) u128 128),(R (R Z4124 u48 48) u112 112)⟩,⟨Z967,(R u37 Z1961 37),Z3359,Z967⟩⟩,⟨⟨Z156,(R u120 Z1228 120),(R u101 Z2317 101),Z3713⟩,⟨Z492,Z1558,Z2655,(R (R Z3931 u48 48) u112 112)⟩,⟨Z788,(R Z1814 u97 97),(R u121 Z2944 121),Z788⟩,⟨(R Z1013 u28 28),Z2050,Z3470,(R Z1013 u28 28)⟩⟩,⟨⟨Z183,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3767⟩,⟨Z548,(R u127 Z1598 127),Z2689,Z4017⟩,⟨Z894,Z1862,(R u127 (R u121 Z3143 121) 127),Z894⟩,⟨(R u85 Z1066 85),Z2117,Z3519,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1154,Z2203,Z3614⟩,⟨Z404,(R Z1393 u123 123),Z2541,Z3830⟩,⟨(R Z614 u92 92),(R Z1734 u33 33),(R (R (R Z2830 u53 53) u56 56) u63 63),(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),Z3318,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1206 u56 56),(R Z2271 u112 112),Z3661⟩,⟨Z471,(R u94 Z1540 94),(R Z2615 u59 59),Z3888⟩,⟨Z719,Z1774,(R (R u120 Z2911 120) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨Z971,(R u37 Z1973 37),Z3408,Z971⟩⟩,⟨⟨Z161,(R u57 Z1242 57),Z2336,Z3721⟩,⟨Z500,(R Z1577 u63 63),Z2662,Z3938⟩,⟨(R Z800 u48 48),Z1822,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z800 u48 48)⟩,⟨Z1027,Z2064,Z3491,Z1027⟩⟩,⟨⟨Z261,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2381 u112 112),Z3775⟩,⟨Z557,Z1614,Z2697,(R (R Z4025 u48 48) u112 112)⟩,⟨Z899,Z1868,(R u64 Z3172 64),Z899⟩,⟨(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3543,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u94 (R u85 Z1107 85) 94),(R Z2166 u122 122),Z3568⟩,⟨Z288,Z1352,(R u127 Z2420 127),Z3784⟩,⟨(R (R Z587 u11 11) u44 44),(R u94 Z1646 94),(R (R Z2777 u53 53) u56 56),Z4035⟩,⟨Z920,(R u37 Z1879 37),(R u127 Z3253 127),Z920⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R Z2222 u123 123),Z3639⟩,⟨(R u65 Z440 65),(R u94 (R u85 Z1478 85) 94),(R Z2565 u58 58),Z3858⟩,⟨Z622,Z1752,(R u127 (R u120 Z2841 120) 127),(R (R Z4105 u48 48) u112 112)⟩,⟨Z944,(R u101 Z1936 101),Z3327,Z944⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1217 120),(R u37 Z2287 37),Z3670⟩,⟨Z476,(R u94 Z1545 94),(R Z2642 u123 123),(R (R Z3909 u48 48) u112 112)⟩,⟨Z777,Z1797,(R u57 Z2928 57),Z777⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),Z3436,(R Z983 u81 81)⟩⟩,⟨⟨Z175,(R u121 Z1265 121),Z2354,Z3749⟩,⟨Z506,(R u127 Z1586 127),(R u120 Z2678 120),Z3953⟩,⟨Z809,Z1845,Z3105,Z809⟩,⟨(R Z1040 u92 92),(R u57 Z2080 57),Z3505,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1112 85),Z2170,Z3574⟩,⟨Z334,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u127 Z2428 127),Z3792⟩,⟨(R (R Z591 u28 28) u44 44),Z1724,(R u120 Z2793 120),Z4048⟩,⟨Z925,(R u101 Z1895 101),(R (R u127 (R Z3260 u123 123) 127) u128 128),Z925⟩⟩,⟨⟨Z88,Z1180,Z2257,Z3645⟩,⟨Z460,(R u94 Z1530 94),Z2583,Z3864⟩,⟨(R Z668 u69 69),Z1756,(R u127 Z2852 127),Z4112⟩,⟨Z956,Z1958,Z3341,Z956⟩⟩,⟨⟨Z150,(R u120 Z1223 120),(R u101 Z2311 101),Z3707⟩,⟨Z480,(R u94 Z1550 94),Z2649,Z3925⟩,⟨Z782,Z1808,(R u121 Z2941 121),Z782⟩,⟨Z992,(R u120 Z2043 120),Z3458,Z992⟩⟩,⟨⟨Z180,(R u121 Z1277 121),Z2372,Z3757⟩,⟨Z545,(R u127 Z1592 127),(R u120 Z2685 120),Z3966⟩,⟨Z820,Z1857,(R (R Z3129 u53 53) u63 63),Z820⟩,⟨(R u21 Z1050 21),(R u121 Z2100 121),Z3512,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1133 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3608⟩,⟨Z400,(R (R Z1390 u92 92) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3821⟩,⟨Z604,Z1729,Z2797,Z4057⟩,⟨Z929,(R u37 Z1907 37),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z929⟩⟩,⟨⟨(R u1 Z104 1),Z1193,Z2264,Z3656⟩,⟨Z466,(R u94 Z1537 94),(R Z2592 u122 122),Z3874⟩,⟨(R Z695 u30 30),Z1770,(R (R u120 Z2907 120) u128 128),(R (R Z4133 u48 48) u112 112)⟩,⟨Z968,(R u37 Z1969 37),Z3372,Z968⟩⟩,⟨⟨Z158,Z1229,Z2325,Z3715⟩,⟨Z495,Z1559,Z2656,Z3932⟩,⟨Z789,(R Z1817 u97 97),(R (R (R u121 Z2945 121) u122 122) u123 123),Z789⟩,⟨(R Z1014 u28 28),(R u120 Z2053 120),Z3475,(R Z1014 u28 28)⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2377 u112 112),Z3769⟩,⟨Z550,(R u127 Z1599 127),(R u120 Z2690 120),Z4018⟩,⟨Z896,Z1865,(R u127 (R u121 Z3144 121) 127),Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2135,Z3521,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1156 85),Z2214,Z3619⟩,⟨Z405,(R u21 Z1461 21),Z2547,Z3833⟩,⟨(R Z615 u92 92),(R Z1735 u33 33),(R u127 (R u120 Z2837 120) 127),Z4071⟩,⟨Z936,(R u37 Z1912 37),Z3319,Z936⟩⟩,⟨⟨(R u65 Z125 65),Z1213,(R Z2272 u112 112),Z3663⟩,⟨Z472,(R u94 Z1541 94),(R Z2616 u59 59),Z3892⟩,⟨Z734,Z1782,(R u57 Z2923 57),Z4141⟩,⟨Z972,(R u101 Z1985 101),Z3412,Z972⟩⟩,⟨⟨Z163,(R u57 Z1245 57),Z2346,Z3722⟩,⟨Z501,Z1580,Z2663,Z3943⟩,⟨(R Z801 u48 48),(R Z1839 u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z801 u48 48)⟩,⟨(R Z1036 u92 92),(R u57 Z2067 57),Z3495,(R Z1036 u92 92)⟩⟩,⟨⟨Z262,(R u94 Z1319 94),Z2382,Z3776⟩,⟨Z558,(R u64 Z1615 64),Z2753,Z4026⟩,⟨Z901,Z1869,(R (R Z3183 u30 30) u58 58),Z901⟩,⟨(R u21 Z1082 21),(R (R Z2143 u44 44) u58 58),Z3545,(R u21 Z1082 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

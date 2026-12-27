import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2648367 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1468220762757849094) (lf 3162371) (lf 141838207991812)) (node (lf 14429642899) (lf 990910679573102740) (lf 116560447045686) (lf 14429642899)) (node (lf 1044931881915957384) (lf 130307497435301) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 846776247694688404) (lf 141303419363505) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1543577607) (lf 7315628109) (lf 3195179) (lf 1543577607)) (node (lf 1564827) (lf 9076798002144061472918) (lf 136353669906516) (lf 1564827)) (node (lf 15906349229) (lf 9076870068535266394278) (lf 15906349229) (lf 15906349229)) (node (lf 4228341811) (lf 2056419) (lf 4228341811) (lf 4228341811))) (node (node (lf 9195012228) (lf 16040845519) (lf 3162443) (lf 9195012228)) (node (lf 125906229436549) (lf 8389369933) (lf 125906229436549) (lf 125906229436549)) (node (lf 401455) (lf 1941613) (lf 401455) (lf 401455)) (node (lf 12685107381) (lf 140754200477912) (lf 12685107381) (lf 12685107381))) (node (node (lf 5704687637) (lf 14698586323) (lf 3309935) (lf 5704687637)) (node (lf 127005875314855) (lf 6376087639) (lf 127005875314855) (lf 127005875314855)) (node (lf 11289668611578937106450) (lf 139104127393965) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 4228358193) (lf 141304224768237) (lf 4228358193) (lf 4228358193)))) (node (node (node (lf 9798992004) (lf 127007486173319) (lf 3252619) (lf 9798992004)) (node (lf 14429905047) (lf 51682885648454) (lf 138550679928886) (lf 14429905047)) (node (lf 12483674284) (lf 1062975421309026468) (lf 12483674284) (lf 12483674284)) (node (lf 30239925518358) (lf 9445818463007429755056) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 4764917767) (lf 1695823) (lf 3227955) (lf 4764917767)) (node (lf 29140078370853) (lf 16644776150) (lf 136353804124246) (lf 29140078370853)) (node (lf 7449485359) (lf 9076870067985174806694) (lf 7449485359) (lf 7449485359)) (node (lf 16845889723) (lf 1859763) (lf 16845889723) (lf 16845889723))) (node (node (lf 5436219401) (lf 663631) (lf 3293515) (lf 5436219401)) (node (lf 1368103) (lf 14832853205) (lf 1368103) (lf 1368103)) (node (lf 7583703085) (lf 68727060930637) (lf 7583703085) (lf 7583703085)) (node (lf 139100905971885) (lf 1024123) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 12147925125) (lf 1744981) (lf 3219847) (lf 12147925125)) (node (lf 127005875298439) (lf 6376104017) (lf 127005875298439) (lf 127005875298439)) (node (lf 12550856883) (lf 7584211047) (lf 12550856883) (lf 12550856883)) (node (lf 491568) (lf 1153060609606910172) (lf 491568) (lf 491568)))) (node (node (node (lf 4630585349) (lf 1695949) (lf 3350935) (lf 4630585349)) (node (lf 1476558856) (lf 119311441748167) (lf 1884262) (lf 1476558856)) (node (lf 7315267629) (lf 61029808136231) (lf 7315267629) (lf 7315267629)) (node (lf 1107989974220161190) (lf 811091) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 13355901063) (lf 6375989319) (lf 3178821) (lf 13355901063)) (node (lf 55528894275589) (lf 8255152219) (lf 138553901154406) (lf 55528894275589)) (node (lf 12819243183) (lf 136905372803303) (lf 12819243183) (lf 12819243183)) (node (lf 1548349) (lf 16712130775) (lf 1548349) (lf 1548349))) (node (node (lf 14161191059) (lf 1728595) (lf 3178845) (lf 14161191059)) (node (lf 56627600613383) (lf 16980353237) (lf 56627600613383) (lf 56627600613383)) (node (lf 132503030849705) (lf 13429788193594314162220) (lf 132503030849705) (lf 132503030849705)) (node (lf 4228341815) (lf 16980599003) (lf 4228341815) (lf 4228341815))) (node (node (lf 1237015) (lf 46734747664404) (lf 117659019165736) (lf 1237015)) (node (lf 22542605918217) (lf 753744) (lf 22542605918217) (lf 22542605918217)) (node (lf 33538661720085) (lf 13503521126143398363182) (lf 33538661720085) (lf 33538661720085)) (node (lf 125908377247941) (lf 7449862207) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074084997) (lf 6241787981) (lf 3211559) (lf 11074084997)) (node (lf 1532059) (lf 9076798002144061571270) (lf 117661971955796) (lf 1532059)) (node (lf 12685025453) (lf 128108608413863) (lf 12685025453) (lf 12685025453)) (node (lf 9076653868811560468630) (lf 2056439) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 2751537159) (lf 7449731087) (lf 3211591) (lf 2751537159)) (node (lf 99517145063557) (lf 6241869909) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040452263) (lf 132506789388457) (lf 16040452263) (lf 16040452263)) (node (lf 4094074925) (lf 16577650871) (lf 4094074925) (lf 4094074925))) (node (node (lf 3556941843) (lf 6107619411) (lf 3342701) (lf 3556941843)) (node (lf 10847144907794660253702) (lf 778331) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3959857203) (lf 139104396091597) (lf 3959857203) (lf 3959857203)) (node (lf 516143) (lf 2072701) (lf 516143) (lf 516143))) (node (node (lf 5838659591) (lf 990910679573217476) (lf 116560312827956) (lf 5838659591)) (node (lf 26391030841352) (lf 59380406698052) (lf 26391030841352) (lf 26391030841352)) (node (lf 32988905898004) (lf 1974385) (lf 32988905898004) (lf 32988905898004)) (node (lf 125358017388676) (lf 7382745150) (lf 125358017388676) (lf 125358017388676))))) (node (node (node (node (lf 1106053) (lf 1468229558850871302) (lf 3187075) (lf 1106053)) (node (lf 118209782145171) (lf 1761367) (lf 117659958689846) (lf 118209782145171)) (node (lf 385069) (lf 1062977070778040516) (lf 385069) (lf 385069)) (node (lf 103366241058964) (lf 9445818464107210014896) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 2617319431) (lf 14832738501) (lf 3244331) (lf 2617319431)) (node (lf 1564823) (lf 9076798001593970114710) (lf 138552693194836) (lf 1564823)) (node (lf 1433647) (lf 8781695141208057757862) (lf 1433647) (lf 1433647)) (node (lf 12819341499) (lf 2056403) (lf 12819341499) (lf 12819341499))) (node (node (lf 13758734477) (lf 16040714383) (lf 3195211) (lf 13758734477)) (node (lf 810742502202318980) (lf 68725718556749) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7583703087) (lf 68727060930661) (lf 7583703087) (lf 7583703087)) (node (lf 139100906021045) (lf 136905708339416) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12147925139) (lf 14295916691) (lf 3342703) (lf 12147925139)) (node (lf 127004935774343) (lf 6376054863) (lf 127004935774343) (lf 127004935774343)) (node (lf 12282405043) (lf 1080994217999302828) (lf 12282405043) (lf 12282405043)) (node (lf 4161241136) (lf 139105067180253) (lf 4161241136) (lf 4161241136)))) (node (node (node (lf 1089541) (lf 127008023044231) (lf 3293443) (lf 1089541)) (node (lf 118209782145159) (lf 51682885648406) (lf 1736788) (lf 118209782145159)) (node (lf 1417261) (lf 1892455) (lf 1417261) (lf 1417261)) (node (lf 34088551759894) (lf 1007715) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 4765048839) (lf 5436465223) (lf 3309875) (lf 4765048839)) (node (lf 55528357437477) (lf 16644776148) (lf 138552827412566) (lf 55528357437477)) (node (lf 4228243495) (lf 132506789404901) (lf 4228243495) (lf 4228243495)) (node (lf 12550824091) (lf 1728691) (lf 12550824091) (lf 12550824091))) (node (node (lf 43981404733448) (lf 7583965261) (lf 3342667) (lf 43981404733448)) (node (lf 30239724216359) (lf 16980353243) (lf 30239724216359) (lf 30239724216359)) (node (lf 401449) (lf 68727060930605) (lf 401449) (lf 401449)) (node (lf 16980091061) (lf 8389615675) (lf 16980091061) (lf 16980091061))) (node (node (lf 14295408773) (lf 51132995510293) (lf 100066832859176) (lf 14295408773)) (node (lf 819750800968704134) (lf 6308986960) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12282388627) (lf 7584211023) (lf 12282388627) (lf 12282388627)) (node (lf 1613893) (lf 1153060609606779068) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1409392645) (lf 1794253) (lf 3244303) (lf 1409392645)) (node (lf 180232) (lf 119311441748119) (lf 1966192) (lf 180232)) (node (lf 4094009381) (lf 60480052543558) (lf 4094009381) (lf 4094009381)) (node (lf 1107989974220161174) (lf 811059) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 13356032135) (lf 7449731143) (lf 3227973) (lf 13356032135)) (node (lf 10773348923201055662084) (lf 16846119067) (lf 136355548954736) (lf 10773348923201055662084)) (node (lf 16040468655) (lf 132506789404841) (lf 16040468655) (lf 16040468655)) (node (lf 4094124085) (lf 16712130743) (lf 4094124085) (lf 4094124085))) (node (node (lf 14161207443) (lf 5839167571) (lf 3277149) (lf 14161207443)) (node (lf 56628540203047) (lf 16980353229) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030833321) (lf 139104396091621) (lf 132503030833321) (lf 132503030833321)) (node (lf 516155) (lf 16980598971) (lf 516155) (lf 516155))) (node (node (lf 3691175955) (lf 50583239688212) (lf 131952670539816) (lf 3691175955)) (node (lf 216195324652584968) (lf 6913040483) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 32988906012708) (lf 132507192058063) (lf 32988906012708) (lf 32988906012708)) (node (lf 125907840311429) (lf 8188182622) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 11074183301) (lf 7315529805) (lf 3227943) (lf 11074183301)) (node (lf 1794203) (lf 8191327264458147414166) (lf 125358553464916) (lf 1794203)) (node (lf 15906250925) (lf 127008828350631) (lf 15906250925) (lf 15906250925)) (node (lf 4228358203) (lf 2023651) (lf 4228358203) (lf 4228358203))) (node (node (lf 73733) (lf 4058707078566841466894) (lf 3227975) (lf 73733)) (node (lf 125906229469349) (lf 8389369947) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040583343) (lf 136904835899561) (lf 16040583343) (lf 16040583343)) (node (lf 8389107765) (lf 2039929) (lf 8389107765) (lf 8389107765))) (node (node (lf 5704425491) (lf 5839151123) (lf 3211631) (lf 5704425491)) (node (lf 100617059377319) (lf 6376054863) (lf 100617059377319) (lf 100617059377319)) (node (lf 3557187603) (lf 139104396091565) (lf 3557187603) (lf 3557187603)) (node (lf 4228341815) (lf 68727664902236) (lf 4228341815) (lf 4228341815))) (node (node (lf 5838921751) (lf 990910679573217428) (lf 126455917625396) (lf 5838921751)) (node (lf 26391030824968) (lf 59380406698020) (lf 26391030824968) (lf 26391030824968)) (node (lf 103366241173668) (lf 62129722499121) (lf 103366241173668) (lf 103366241173668)) (node (lf 1630279) (lf 141304224751857) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1204357) (lf 127008023109831) (lf 3195139) (lf 1204357)) (node (lf 12282159239) (lf 47834326425623) (lf 125356540198966) (lf 12282159239)) (node (lf 163831125229612) (lf 1062977070778040484) (lf 163831125229612) (lf 163831125229612)) (node (lf 34088551858214) (lf 8892402629997261095088) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 4764803079) (lf 15906480325) (lf 3309867) (lf 4764803079)) (node (lf 999903581216882830) (lf 136903762043093) (lf 125358687682646) (lf 999903581216882830)) (node (lf 3288719399) (lf 9076843046387410583718) (lf 3288719399) (lf 3288719399)) (node (lf 16845873339) (lf 2056371) (lf 16845873339) (lf 16845873339))) (node (node (lf 1216014783430647814) (lf 1712209) (lf 3244363) (lf 1216014783430647814)) (node (lf 1026915284316102788) (lf 12839492372788973043788) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 3288703017) (lf 62129722662989) (lf 3288703017) (lf 3288703017)) (node (lf 16980091067) (lf 140754200363224) (lf 16980091067) (lf 16980091067))) (node (node (lf 14295408787) (lf 14698602707) (lf 3252619) (lf 14295408787)) (node (lf 100617059360903) (lf 14967070935) (lf 100617059360903) (lf 100617059360903)) (node (lf 12550840499) (lf 1135039063399170220) (lf 12550840499) (lf 12550840499)) (node (lf 507964) (lf 139105067180221) (lf 507964) (lf 507964)))) (node (node (node (lf 1409359877) (lf 117661570228358) (lf 3318163) (lf 1409359877)) (node (lf 1543675913) (lf 47834259308566) (lf 1753174) (lf 1543675913)) (node (lf 3288703013) (lf 61029808365639) (lf 3288703013) (lf 3288703013)) (node (lf 100617327796375) (lf 1007699) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 10134560903) (lf 6376005711) (lf 3178813) (lf 10134560903)) (node (lf 55528894308389) (lf 6376104027) (lf 136354743648356) (lf 55528894308389)) (node (lf 7449468967) (lf 136904835916005) (lf 7449468967) (lf 7449468967)) (node (lf 16845856923) (lf 1126035161941164210) (lf 16845856923) (lf 16845856923))) (node (node (lf 5570224147) (lf 663629) (lf 3227987) (lf 5570224147)) (node (lf 56628003282983) (lf 139103053717709) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583703081) (lf 68726792429613) (lf 7583703081) (lf 7583703081)) (node (lf 16980091053) (lf 1007707) (lf 16980091053) (lf 16980091053))) (node (node (lf 14295670933) (lf 50583239802948) (lf 1376296) (lf 14295670933)) (node (lf 1035923583082487942) (lf 770140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1482805) (lf 7584210991) (lf 1482805) (lf 1482805)) (node (lf 1459212463857246212) (lf 1139548160517701820) (lf 1459212463857246212) (lf 1459212463857246212)))) (node (node (node (lf 2483200005) (lf 14631420108) (lf 3293463) (lf 2483200005)) (node (lf 163848) (lf 122610110881991) (lf 2031736) (lf 163848)) (node (lf 7315365933) (lf 60480052543526) (lf 7315365933) (lf 7315365933)) (node (lf 1107986125593821334) (lf 679987) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 7305658333200028598407) (lf 5302181903) (lf 3293509) (lf 7305658333200028598407)) (node (lf 10773348927599370608644) (lf 9224371956933029675162) (lf 138554572243056) (lf 10773348927599370608644)) (node (lf 12819226791) (lf 136904835915945) (lf 12819226791) (lf 12819226791)) (node (lf 8389107771) (lf 16577781975) (lf 8389107771) (lf 8389107771))) (node (node (lf 7748434236364146507923) (lf 6107603027) (lf 3318163) (lf 7748434236364146507923)) (node (lf 56628540137479) (lf 1826911) (lf 56628540137479) (lf 56628540137479)) (node (lf 1466419) (lf 132507057823949) (lf 1466419) (lf 1466419)) (node (lf 4228309039) (lf 16846119099) (lf 4228309039) (lf 4228309039))) (node (node (lf 5838659603) (lf 121510599237829) (lf 138549740404776) (lf 5838659603)) (node (lf 26391030841380) (lf 15504023779) (lf 26391030841380) (lf 26391030841380)) (node (lf 32988906012692) (lf 132507192058031) (lf 32988906012692) (lf 32988906012692)) (node (lf 125908377182341) (lf 8188182590) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221666949) (lf 6241755205) (lf 3326247) (lf 13221666949)) (node (lf 12550627475) (lf 9076798002144061571222) (lf 126458065109076) (lf 12550627475)) (node (lf 12684992677) (lf 131407143297191) (lf 12684992677) (lf 12684992677)) (node (lf 4094124083) (lf 2023635) (lf 4094124083) (lf 4094124083))) (node (node (lf 2751537157) (lf 14966972615) (lf 3293511) (lf 2751537157)) (node (lf 99517413499013) (lf 6241820749) (lf 99517413499013) (lf 99517413499013)) (node (lf 1450033) (lf 136905372803241) (lf 1450033) (lf 1450033)) (node (lf 8389107757) (lf 1153058410315186392) (lf 8389107757) (lf 8389107757))) (node (node (lf 3556941829) (lf 12470404365078758055954) (lf 3244399) (lf 3556941829)) (node (lf 127005338443943) (lf 778327) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959873587) (lf 139104127590605) (lf 3959873587) (lf 3959873587)) (node (lf 12819325111) (lf 68727664902204) (lf 12819325111) (lf 12819325111))) (node (node (lf 10256777044238822162438) (lf 972894631594852500) (lf 131953475846196) (lf 10256777044238822162438)) (node (lf 1044931881915957412) (lf 55531914428452) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 103366241173652) (lf 62129789599792) (lf 103366241173652) (lf 103366241173652)) (node (lf 56630687948871) (lf 17249042672) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204359) (lf 118211393151111) (lf 3227907) (lf 1204359)) (node (lf 14429642887) (lf 52232641372183) (lf 131953610063926) (lf 14429642887)) (node (lf 1433773) (lf 1044961022799544484) (lf 1433773) (lf 1433773)) (node (lf 34088551858198) (lf 9445818464107209818288) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 2617434119) (lf 15906611405) (lf 3326251) (lf 2617434119)) (node (lf 1351717) (lf 14564376788) (lf 126458199326806) (lf 1351717)) (node (lf 4228259887) (lf 9076870068535266164902) (lf 4228259887) (lf 4228259887)) (node (lf 12819325107) (lf 1859795) (lf 12819325107) (lf 12819325107))) (node (node (lf 113261375774854) (lf 7583965263) (lf 3260747) (lf 113261375774854)) (node (lf 1026919682631049348) (lf 139103053766869) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 401453) (lf 62129722662957) (lf 401453) (lf 401453)) (node (lf 12685058221) (lf 2056315) (lf 12685058221) (lf 12685058221))) (node (node (lf 117110136283283) (lf 14430134419) (lf 3187075) (lf 117110136283283)) (node (lf 127005875364007) (lf 14967038159) (lf 127005875364007) (lf 127005875364007)) (node (lf 12148170899) (lf 1957999) (lf 12148170899) (lf 12148170899)) (node (lf 507952) (lf 141304224653533) (lf 507952) (lf 507952)))) (node (node (node (lf 2483101701) (lf 181425459019852) (lf 3326211) (lf 2483101701)) (node (lf 180244) (lf 51682885550102) (lf 1867876) (lf 180244)) (node (lf 4094042157) (lf 61029808365607) (lf 4094042157) (lf 4094042157)) (node (lf 855784546461073558) (lf 1007667) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13355786375) (lf 7449747535) (lf 3350935) (lf 13355786375)) (node (lf 55528894341157) (lf 6241869907) (lf 138553766936676) (lf 55528894341157)) (node (lf 7449600047) (lf 128108608659625) (lf 7449600047) (lf 7449600047)) (node (lf 9224227824150620029082) (lf 16712130791) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 10134659219) (lf 925777) (lf 3342675) (lf 10134659219)) (node (lf 56628540153895) (lf 14832804045) (lf 56628540153895) (lf 56628540153895)) (node (lf 925745) (lf 13429734148748914294828) (lf 925745) (lf 925745)) (node (lf 1564735) (lf 1007675) (lf 1564735) (lf 1564735))) (node (node (lf 117110136283269) (lf 50583239802900) (lf 116559507521576) (lf 117110136283269)) (node (lf 1384489) (lf 770128) (lf 1384489) (lf 1384489)) (node (lf 29140480991253) (lf 7449927759) (lf 29140480991253) (lf 29140480991253)) (node (lf 1459221259950268420) (lf 1153060608667254972) (lf 1459221259950268420) (lf 1459221259950268420)))) (node (node (node (lf 4630683653) (lf 5436448837) (lf 3227941) (lf 4630683653)) (node (lf 1269907) (lf 119311441649815) (lf 2064508) (lf 1269907)) (node (lf 11879686309) (lf 56631426072614) (lf 11879686309) (lf 11879686309)) (node (lf 1107989974220062870) (lf 67076786634802) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1122313) (lf 7449862223) (lf 3342661) (lf 1122313)) (node (lf 99517413531813) (lf 1810525) (lf 138555109113976) (lf 99517413531813)) (node (lf 11745419407) (lf 136905372803301) (lf 11745419407) (lf 11745419407)) (node (lf 68723570860085) (lf 16577781943) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1220629) (lf 5704933395) (lf 3178861) (lf 1220629)) (node (lf 10846928735012546469894) (lf 6376087639) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 3691421747) (lf 132507057823917) (lf 3691421747) (lf 3691421747)) (node (lf 516151) (lf 138555311210682) (lf 516151) (lf 516151))) (node (node (lf 3691175943) (lf 121510599237781) (lf 1474612) (lf 3691175943)) (node (lf 22542538801160) (lf 1876069) (lf 22542538801160) (lf 22542538801160)) (node (lf 29140413874196) (lf 131957436039342) (lf 29140413874196) (lf 29140413874196)) (node (lf 116561924366468) (lf 8188051518) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 13221798021) (lf 7315497029) (lf 3162411) (lf 13221798021)) (node (lf 990895282450497676) (lf 9076770979996205891734) (lf 131955623329876) (lf 990895282450497676)) (node (lf 15906218149) (lf 9076870068535266394310) (lf 15906218149) (lf 15906218149)) (node (lf 8254890043) (lf 2023603) (lf 8254890043) (lf 8254890043))) (node (node (lf 335881) (lf 16040714439) (lf 3342663) (lf 335881)) (node (lf 125906229502117) (lf 8389369941) (lf 125906229502117) (lf 125906229502117)) (node (lf 3288719401) (lf 1080992019110461608) (lf 3288719401) (lf 3288719401)) (node (lf 11658900734477227950124) (lf 140754200477928) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 5704425477) (lf 14430150867) (lf 3285391) (lf 5704425477)) (node (lf 100616656707719) (lf 778319) (lf 100616656707719) (lf 100616656707719)) (node (lf 3691405331) (lf 139104127590573) (lf 3691405331) (lf 3691405331)) (node (lf 12819292335) (lf 68727664771132) (lf 12819292335) (lf 12819292335))) (node (node (lf 12282159251) (lf 990909030104334484) (lf 1490998) (lf 12282159251)) (node (lf 8560081976655523119240) (lf 59380406452260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99517749035156) (lf 141303419363565) (lf 99517749035156) (lf 99517749035156)) (node (lf 56630687883271) (lf 17249009904) (lf 56630687883271) (lf 56630687883271))))))
set_option maxRecDepth 65536 in
private def p2648367 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e60fe82db0511 0x65a25dc2d107d9 0x23a0c7c18f073e 0x71c0c1419780c2) (w 0x64a05ec069017a 0x2e40c144bd82c6 0xf241fb44bf80d2 0x130e129828a8983)) (q (w 0x5d2262c38d07ed 0xf400044c780c2 0xea419044c98072 0xda41fa439f873e) (w 0x13361c781868997 0x22267c3950515 0x9ec00e84d180ca 0xe8c13d44d384f2))) (q (q (w 0xe7415044d587d2 0xe641f4429b8536 0x135e23484428543 0xfca26cc3c907e5) (w 0x137614484db871a 0x42226fc3c907e9 0x75c1fb44e1816e 0x5da272c3c909c7)) (q (w 0x75c0f344e782ae 0x13ae1a983ee89d3 0x1122206c40d0829 0x414107842508aa) (w 0x13b60b3817c882b 0x19c00444ef80ce 0x8d411c84dc89e3 0x4142088426846b)))) (q (q (q (w 0x109e1c982fc8473 0xfe226ec1cb07d5 0xb4413d44f386d2 0xb24167821489eb) (w 0x13de0b1817c8593 0xd66169835907dd 0x13e60b181cb02f9 0xd041f744fb80da)) (q (w 0x13fe1e683f689fb 0xe761ce83ab0329 0x852280c38f07ed 0x109408245038596) (w 0xd6c0a98388884b 0x1416262828a8713 0x1232283c3b90329 0xb242694509840a))) (q (q (w 0x13c603784f08593 0x792285c0ad02f1 0x55c0ba450d83ae 0x14461e483de8a1f) (w 0xb22289c3c907b9 0x75c0c2451584be 0xf561ea83ac8a2f 0x2228cc2dd0511)) (q (w 0x135c22d451b809e 0x7641b884d7841e 0x145c1c784e28a3b 0x1194203451f85ba) (w 0x70c0e481088a43 0x1112292c17d0a47 0x148610780010a42 0xfcc293c1d906e1))))) (q (q (q (q (w 0x14ae1e484c10a53 0x1112296c15702e5 0x58c0bf452f88ca 0x26c16582b48a63) (w 0xad61e983ac8137 0x422165c1570309 0x140a0e2c1c5039a 0x2b417e450385a6)) (q (w 0x103e208840e8a67 0xbe2208c16700a9 0x42229ac26d0722 0x5fc0be81dd023a) (w 0x2229bc163097a 0x14ee034853980c6 0xf5a29ec16302fa 0xf0a29fc3ad0566))) (q (q (w 0x18c2764541852e 0x150e03184f889db 0x3d22a2c3c707ed 0x5a40844547815a) (w 0x152e03484f88a93 0xb2a2a6c3c907b5 0xf441d642cb83ae 0x8541b081088a9f)) (q (w 0xfbc1f583d107a6 0xbfa281c503038a 0xa941de42ff815a 0x154e0a681e68aa3) (w 0x155616e807b051d 0x3242abc51f08fd 0x156e1a583dc8ab3 0xefa2aec24f05dd)))) (q (q (q (w 0x4122afc319075e 0x101c20485618846 0x101c00045638002 0x75c2a945658812) (w 0x11fc2b3c4930aa7 0x9941ea456988da 0x15ae00f80c287ab 0x118a2b6c1bb07bd)) (q (w 0x1c4047456f8472 0x116c23484048ae3 0x1dc16f83710002 0x10160c584e307ea) (w 0x10141fa812903cd 0xafc1e4826f00be 0xe540c5807306f2 0xf641fe80c9030a))) (q (q (w 0x15ce070846c880b 0x11fa29cc01b0a71 0x7940d884770a7a 0xafc2b6830b080a) (w 0x15240c944058792 0x150425e453d81ce 0x73c0eb847708fe 0xcc1d7856d080a)) (q (w 0x101615f83c90632 0x5ea2a0c57308fd 0x6a41d6454982c6 0x39c084853d02d2) (w 0x12fc0b380088aeb 0x10142af457782fa 0x15e603084e6880b 0x7da2bdc0bf0a91)))))) (q (q (q (q (q (w 0xe3c0ba457d844a 0x15b62b681bb00c2 0x422222c445041d 0x15dc2bfc1c70382) (w 0xe940c0458181ba 0x7c0fb458389ba 0x161e0a685468b0b 0x11b42498477091e)) (q (w 0x162e03081768b13 0x5542b4816308ee 0x73c0f3458d814e 0x5341d781930b1f) (w 0xfec2c6856908da 0x164600d817c8b1b 0xebc1e182970b19 0xfec24983190abe))) (q (q (w 0xad4084458d8abe 0x11da15ac0b702ce 0xad42bcc47f0af2 0xc6c01983af0012) (w 0xad606e80e1014e 0x38415a80b90af1 0x29c1e182910b1a 0x124a15ac319075e)) (q (w 0x81406e850307f6 0x6ac0d380a48a07 0x11fa052c3d3075a 0x140c070814f09d2) (w 0x140e1bc8568834f 0x16242bcc35f0609 0x140c0738109097a 0xde406483af014a)))) (q (q (q (w 0x29414883c2814b 0xc640d382b50636 0x4dc02340a5875e 0x11e1028033014a) (w 0xf0a052c0890ad1 0x2942c78047052a 0xebc18c814d06f2 0xefa023c1a708da)) (q (w 0xebc24980a587f6 0x140428b41378632 0x11e0238136834f 0x4de20184010001) (w 0x11e2028047092d 0x15fc2a4853902f9 0xf0a148c0e702c6 0x1c41474295854e))) (q (q (w 0xc641d78294856b 0x24a023c04704d2 0x152c004429580ee 0xb7417644018a86) (w 0x10160e283ea8807 0x1324280c05d0129 0x108c20484070002 0xfba203c477020a)) (q (w 0xa94246440985a2 0x122a264c48b0847 0xb742464047808e 0xb1e16382148a07) (w 0x9f613e827b0446 0x9e4163c2cd058d 0x9f40278009003a 0x814152825f053a))))) (q (q (q (q (w 0xb542818033075e 0x74c0ec84068a07 0x1e403a8519098a 0x101c0858574880f) (w 0x7ec28c828f04a2 0xad4070846d0636 0xebc152848d03f6 0xebc1e180470a06)) (q (w 0x97c246431b8632 0x155c01982d109a6 0x101e18d80470192 0xa9423f851f0919) (w 0x11c064831b080e 0x37429185768637 0xa9412f827c880f 0x58c292427d841a))) (q (q (w 0x39c2ab44d381d6 0x9f4102848d09a6 0xc6c01984f10192 0x11b213ec0ef008e) (w 0xc6c278827d080e 0x160213ec033008e 0x3aa18dc03309e2 0x7d418340eb8522)) (q (w 0x81415285148523 0x156428444078066 0x22269c033041a 0x39c26944f1803e) (w 0xcc18d80eb080e 0xcc16440eb808e 0xa72164c25f054a 0xcc106431b85aa)))) (q (q (q (w 0x134e1c783de880f 0x125a164c2c9080d 0xb74284440784fa 0x14260dd85108a07) (w 0x5ac1d64515880e 0x116c295451f84c6 0x140c107844308d2 0xff41bc82290616)) (q (w 0x101c28a82c10576 0x25c02a422984fa 0x11da203c06504fb 0xb242af80eb0452) (w 0x15ac1814047808e 0x8a62b7837081d7 0x6ae0d681ab0759 0xa020d6c14b03d1))) (q (q (w 0xe4c17d42c983d6 0xa941e1444382ee 0x140e10282a688b7 0x14560b185910a91) (w 0xc92291c36907e5 0x14961d7832d05ea 0xee40418267053d 0x14e604180088a57)) (q (w 0x150e01880330329 0xdda2abc0a70305 0xbd41904559847e 0x15a61b483128abf) (w 0xca22bac34307b9 0x6522bbc36703f6 0xf0a2c0c29f0632 0xf122c4c3af065a))))))) (q (q (q (q (q (q (w 0x39c0c843c58662 0x26604c81ae8b1b 0x6520d7c40f0001 0x3040bf440f81d2) (w 0x12f409a81948b1f 0xedc25e413582c6 0x3240e7818e8b23 0x165617983168b27)) (q (w 0xc7a09ac1350a6d 0x14bc219453785ea 0x12f2297c1ef041e 0xec42a844bd8766) (w 0x165e1d983be8aa3 0x14f222dc3b108b5 0xb8c11a453d876e 0x62058000846b))) (q (q (w 0x412205c41f0209 0x10a40b041058842 0x5862158160883f 0x83a210c441041d) (w 0x11241074429888e 0x83e225820e8857 0x972220c44d04b9 0x119c205425d889e)) (q (w 0x108623384208817 0x105a082c4690209 0x119420d441788ca 0x10ce23284328837) (w 0x107a21dc4650875 0x1194220441f88ca 0x10a622f84288883 0x10f221ac4550869)))) (q (q (q (w 0x1154000443d88aa 0x10ae22a842a8003 0x63a20ec42f0839 0x2b4221442f8a7a) (w 0x2b421381728887 0x56c0ac8562884f 0x11261db8324888f 0x4841f5444b81c2)) (q (w 0x8941d1844d86c6 0x113e26a827b0502 0xfa222ac14f03cd 0x113613c8225089a) (w 0xe3c22fc0ad02e5 0x6c0bd44658aea 0x11a60a681e888cf 0x95612b82550a41))) (q (q (w 0xf02125c24b05e1 0x158a29ec3b1054a 0x1592066c0cd01a2 0xb6427f457580e6) (w 0x102c21681be89ff 0xb94132809a837f 0x20402a409b87a2 0x18c04b816704ce)) (q (w 0x16c03b81ae8103 0x25e04a809300be 0x57e039815f030d 0x10b615c82d905d9) (w 0x92a2ccc395030d 0x1144162424b857a 0xb541fb44518842 0x9ea2cdc29d078e))))) (q (q (q (q (w 0x8522cec2d100da 0x15a22cfc2e705ca 0xe3c0c2456985e6 0x15d603b8574871f) (w 0x14e22d0c3430a99 0x4a41fa45398116 0x4a41fc45a3824e 0x115c1a845a5824e)) (q (w 0x44410d84218842 0x108608884208b4f 0x49c092838f0b45 0xd460888350871f) (w 0x5c0f681af086d 0x68420f8560802f 0x7b61c983168343 0xe4e09381250315))) (q (q (w 0x25220fc029062d 0xbea21bc03d00be 0x8dc18942fb85e6 0x9c20f45a98462) (w 0x114c02d82c4883f 0x16ae22284290aca 0xee42d6c0890331 0x108611084208b5f)) (q (w 0xd461a8823908b1 0x74c22cc3cf07ed 0x107e179841e8b63 0xfca2d9c25f04fd) (w 0x16d616f82ef045e 0xa522dbc1d303c9 0x13413742958072 0x16d420a404d80b6)))) (q (q (q (w 0x16ee0ec81e68b73 0x155a2dec0f10311 0x155e04a80fb00ae 0x16fe12f806d04fd) (w 0x14d22e0c1cf07ed 0x7a229ac2170436 0x52c01f85570362 0x170e16f83f68aaf)) (q (w 0x16da2e2c3cf07e9 0x51421245b7836a 0x39c19045c7827e 0x16c420a45c986ea) (w 0x17360ee81088b97 0xfca2e7c46106e1 0xb6421545d186ce 0xb6422245d385be))) (q (q (w 0xe9c15145d585be 0x97c152827a8baf 0x176e12682f08bb3 0x177615183a70649) (w 0x5f22efc1bd03d1 0x77c2c6446788ce 0x1b42bf817c8b1b 0x178e03681808bc3)) (q (w 0xbba112c22503f1 0xac10045a98b52 0x3fe01b80fe8bcb 0x34e0ea80d30309) (w 0x42ba80d50311 0xc4a06ac4250ac2 0x15d62d4822f0456 0xf722d4c14703d1)))))) (q (q (q (q (q (w 0x115c1a745e78376 0xd4c1f4434f8816 0x103e1db840e8817 0x3b2072c0e5031d) (w 0x115e0198139063a 0x7ba1e0c3fb0781 0xc1209bc1370862 0xefa1abc357017e)) (q (w 0xc82218c3af0662 0xc122f4c31f008e 0xcdc1df45eb85ea 0xcb417a83028bdb) (w 0x1fc04280088bdf 0x17ce12f829e8be3 0x17b2292c0e90a49 0xbd42f445ed87f6))) (q (q (w 0xefa2fac3af065a 0x8ea1dfc3af065a 0xa842f64235846a 0x71c2bd423b86a6) (w 0x15ee034858e8543 0x137a146c07b0519 0xeb22fbc367039e 0x75c0c345f985ea)) (q (w 0x11960dd84648bf7 0x17f613c801d04f5 0x60c0be816709e1 0xed414f416784fe) (w 0x1806180827e8bff 0x8f614e823d053d 0xa7e1d882a50539 0xa9414c80310539)))) (q (q (q (w 0xc12301c3b104be 0xb74272460586a6 0x81e10382a28c0f 0x78a304c36909bd) (w 0x6f42ad460b83ae 0x17ee0ab85fa8ab7 0x4841b2460d80f6 0x184619a83c28c1f)) (q (w 0xa72309c14d06f9 0xee40cc429d84ca 0x185e07081948c2b 0x79230cc3310149) (w 0x133c0c4461b8376 0x4ce0998376899f 0x7141ba81510705 0xedc0c8438387de))) (q (q (w 0xc0c08e856a8c3b 0x13ac1f483a1060a 0x35a08ec3fb06a6 0x35e1898317025a) (w 0x1042096c2f50895 0x4222b5c26300ce 0xfac1f481210346 0x111e22381748c3f)) (q (w 0x80a096c32f0259 0xb7428246218456 0x39c2af450583ae 0x136e26d828a8abf) (w 0xfca311c03f0129 0x832312c3c905ba 0xf0a313c321047e 0x6c427e46298766))))) (q (q (q (q (w 0x18ae153862889fb 0xb22316c2750bdd 0x86416242c980ae 0x8ac1c68518858b) (w 0xedc2af462f8b6a 0x2660b480988abf 0xea4147857709b5 0xedc0c7819100e2)) (q (w 0x97c14f457785ba 0x17a61d785e8853f 0x17e22c6c3b70b19 0xfec11d45f9875e) (w 0xdee1bd85a68477 0xe0a2c0c3b70b01 0xe6c19343838666 0x86429a43238646))) (q (q (w 0x47619b811c864f 0x14d615c82bd041d 0x1802299c2f30a65 0xfac1f785830746) (w 0x169e03681cb05a2 0xe8c13f801f0449 0x72c26e858307de 0x3da26ec2d100da)) (q (w 0x2922c1c0d10072 0x88c2c24601867a 0x8ec18183050447 0x6740c2458586a6) (w 0x1ec04841858336 0x18c603a828a833b 0x2d2290c1fd0a41 0xb841f94633821a)))) (q (q (q (w 0x13341fa42e1879a 0x80e21f8202899b 0x866177821905d9 0xf0221fc33b0c51) (w 0x10a422943c18762 0x51c20a42c5858a 0x10a61cf8194828f 0xfe2229c35307fd)) (q (w 0x2b40bb463585ba 0x40400c80fc8c6f 0x18e61d283e88033 0xb5e16d82d70889) (w 0x185a1b8c12906e1 0x1ec0c34617876e 0xbc106463b82ae 0xd2e1a58414805f))) (q (q (w 0x80a31ec1fb0645 0x7ec15a4203835e 0xedc19482b58332 0x6241ca828c8c7f) (w 0x3ae07583048c83 0x1ec146c5990519 0x190e15b84028b33 0x8e2143c2870315)) (q (w 0x332322c1b30372 0x15b2323c15902b6 0x7b428b456d857e 0xe7415141ed819e) (w 0xa1c0d345178112 0xa1e06781d703da 0xb2a324c1d707f1 0x75c30440cf819e)))))))) (q (q (q (q (q (q (q (w 0x192e0ac81728c13 0x193616f836f07e5 0x193e055814501f5 0x98c0b5807f080d) (w 0x3440ff8594880f 0x16560e985c481a3 0x194603a8079035d 0x194e0de814903c5)) (q (w 0x1ec01280230c81 0x36408284188c83 0x7640e984248833 0x195e064818a8cab) (w 0x148c32cc38b0629 0xaec20a465b86d2 0x176e16085da8cbb 0x24213ec16b04f9))) (q (q (w 0xe5a048c03900f2 0x8cc26c465f8562 0xe404946618462 0xae4222466380f2) (w 0xa2410c82ed0456 0xbc2222c25305de 0xb6c16b8535064e 0x1e43288565088a)) (q (w 0xb6e1a683dc85af 0xf72193c3c707e5 0x304004434d8796 0x11160eb83f48797) (w 0x18ce07b863301f1 0x25209bc21d026d 0xc442a3421d8022 0x58600081608ccb)))) (q (q (q (w 0x2be0dc80af02f1 0xd3216dc1bd05b5 0x67c1cb434d836a 0x196c2c984f28ccf) (w 0x164e074832489e7 0xe641e385c10325 0x3400a80fa8cb7 0x2a40dc8178802b)) (q (w 0x17360ef85cc8cd3 0xdb41fc466b885e 0x11660ed84588cdb 0x192a337c2330405) (w 0x4dc13841b7836e 0xcac181413784de 0x19c61af80c28c97 0x199a325c2f50c95))) (q (q (w 0x754212466782ba 0x19d61ad83fe8ce7 0x19de0d981b90849 0xbf233cc07f0011) (w 0x6e420a42fd85e6 0x19f605d85488cf7 0x7560ea814303cd 0x864328822b041d)) (q (w 0xb7402f82ef085a 0xb7414484c304e2 0x9ac201422b84a6 0xb5c09b426b8456) (w 0x9ac03a821d04a6 0x94c14480290456 0x78a09bc2dd0986 0x78a10ec3f506e2))))) (q (q (q (q (w 0x31c07e422b8b46 0x189c19242538032 0xafc201426b866a 0x54c017810085af) (w 0x4ec2ac823f0212 0x63c19a839f0896 0xecc0ca81690752 0x54e1ba8320805f)) (q (w 0x19221bac35f0211 0xebc30844c386d2 0xc1400e857c8c23 0x594270457d860e) (w 0xd2a270c17d0306 0x76411543498692 0xd2e1b383228457 0x9aa017c0e1005d))) (q (q (w 0x150c004426b81c2 0x19260ef81988c4f 0x1482135c3b304d5 0x7ec1a541ff83fe) (w 0x5dc0dc80b28697 0x195433640b382ea 0x91c1774521884a 0x7460e886728cdb)) (q (w 0x422339c03b0a01 0x6641d4816902a6 0x13ca33fc3b70b9a 0x11fa279c28b00e2) (w 0x5f423b46818766 0xc9e19383ea8d07 0x13f60bc84fd0885 0x19c61818671060d)))) (q (q (q (w 0x4221b1c36307d9 0xedc214468586b6 0x26604c81088853 0x17aa1a5c0c90695) (w 0x6c40b945eb8656 0x1a2600086768d0f 0xdd2065c0cb0b0d 0x173404c437587a6)) (q (w 0x105204cc3ed06be 0xdd41f7458782b2 0xfba1bac1c507d6 0xd860e2810906c2) (w 0x19c2324c0e70c91 0xfc41be41f783ee 0x50e0a1867687e3 0x1722324c3b70c91))) (q (q (w 0x4441a845c9876e 0x17761da85dc86a3 0x161228bc3b90a2d 0xe9432d4585866e) (w 0x76e0ed85c48cb7 0xc040b380030449 0xe941f683ab04fe 0x1b40c182d102fa)) (q (w 0x169c26e40038396 0x2660e2809882cf 0x14920c1c3af0c31 0xe6c2c242258a86) (w 0xf4c342427f8bda 0xc060e283eb07de 0xf4e1cc83a50331 0xfbe1b583690405)))))) (q (q (q (q (q (w 0xf12265c6590995 0x72c27043c587f6 0xe6c1d4819289bb 0x6640e783f88737) (w 0xc9419183a906ce 0x146414581fb00e2 0xfaa270c2dd076e 0x16d428e45258742)) (q (w 0x13f228ec4c507e6 0x56c0bb44fd815a 0x171c32a81e68b0b 0x5e40d981b90b4f) (w 0x254048803d0002 0x195230cc0ad0b0a 0x16140f380010cd2 0x23a338c03d0072))) (q (q (w 0x6cc0f1468580ea 0x2a400086550a42 0x53401c803d0ce2 0x14820f1c2dd0d0a) (w 0x111a290c1b30372 0x111e05781790162 0x10ac31082af0511 0x1e41454621887a)) (q (w 0x19c62158621055e 0x18642474685848e 0x25230cc47708da 0x18b415341e383c6) (w 0x4761e28353023a 0xa0c08e81e30925 0x85208ec4950c32 0x47423642cd859a)))) (q (q (q (w 0x98c27a411d88ee 0xb4427e406580ca 0xa4400d82808c33 0x16c42d3401b83ea) (w 0x196a2d3c00105ba 0x1d42d3462d85ba 0x2540478669007a 0xfa2048c4770122)) (q (w 0xadc31683eb0242 0x23c038866b0806 0xfb2048c09108d6 0xfa633581c506b6) (w 0x41c1dd862d07fe 0x23c03886430cd6 0xbba048c11d0122 0x24423f411d8c5e))) (q (q (w 0x18b609b848a8123 0x79a317c0e70211 0x50e32a81e50286 0x18aa321c0e706e9) (w 0x4dc14184a1066a 0xe9403886168c57 0x112a334c3eb011e 0x9ae19a826b0062)) (q (w 0x3f400c811f018d 0x31c08d85cc818f 0xea417a83ed0322 0xcd4017826b0742) (w 0x3f607083b70506 0x405884530959 0x19d408481230cee 0x5a41f6817702ea))))) (q (q (q (q (w 0xedc0cc83d302aa 0xd6c2a283ec8163 0x73c2e683ff05ba 0x1c403a80790162) (w 0x3f4047866901c2 0x2c6048862b05a2 0x15c40cc81cf03c9 0x42207ec17502aa)) (q (w 0xedc07e411b8262 0x24405881b101c2 0x1562058c47f08ee 0xe94190844b0c92) (w 0x3841db83eb0a4a 0x16d40ec867a81fb 0xe3412c84c502ea 0x13842d88219072a))) (q (q (w 0x47e09b847905ba 0x7a404a813d01fd 0x19fa07fc179014e 0xbbc12283890ae2) (w 0xf4a091c0e105ba 0x112c2ac813b0ae2 0xb441f585250642 0x38408f80e1076e)) (q (w 0x47c0d880fe823f 0x15c407e40ff81c2 0x195207ec403056e 0x794338811f8292) (w 0xbbc10c824703d2 0x6c418582dd0806 0x48c07f847d01fa 0xe3412c851c81fb)))) (q (q (q (w 0xde416e821909c2 0xeec1ff80e10616 0x3f604880b101fa 0xd9c191839f0569) (w 0xe3426283f3039e 0x3fe1db82dd09c2 0x7e2091c0250405 0xe8c13c85fd06c2)) (q (w 0x66432481dd0c3e 0x113431c4131876e 0xffc09883a50756 0x3842b883bb05a2) (w 0x4dc14182a90916 0x47c0f441318776 0xccc098411f83ca 0x2c407e8091065e))) (q (q (w 0x47c08186768123 0x3f600080b18286 0x5d2048c09108fd 0xea430e410382b2) (w 0x7ec1b381cf0652 0xa2c14784db098a 0x18f42cc411f876e 0x195c03d84cd06ce)) (q (w 0x66c20c413180f6 0x143c09586410226 0x139c31d8189033a 0x136a095c07b02ae) (w 0x50e2aa84cf0696 0x55c27385bd0255 0xc2c0ce847700f6 0x4340f440918122))))))) (q (q (q (q (q (q (w 0x50a095c1b902f2 0x10120a1c2dd00f6 0x374180415985a2 0xaa4168844e8313) (w 0x18fa0eec2830337 0xe841d283c70ba2 0x852101c3c70b82 0x39c18042b583e2)) (q (w 0x86434280b08697 0x7721b0c40305de 0x77607080ff065e 0x7741c4c361090d) (w 0x3fa0eec2dd0616 0x54406340ff81c2 0xe0c180818906a6 0x15c0ee833305a2))) (q (q (w 0x77c0ac41518122 0x56616e82030aee 0x56407383750335 0xe2402b82d10506) (w 0xd820acc2dd0616 0x734335418985ba 0x80c08f83eb00e2 0x121208fc2dd0696)) (q (w 0x7ac1a0835305fe 0x11ac154828109aa 0x56414182d1023e 0x546048805702a2) (w 0x127c17682b7023d 0xb740a884810312 0x3f208fc30b026e 0x3f602c805d00f2)))) (q (q (q (w 0xc840e2837f07d9 0x5461d183a702a6 0xb440a882a909e9 0xccc14183b701c2) (w 0x136c119812282a3 0x16402e808d051e 0x54423f408d85ba 0x1202091c3ff00ae)) (q (w 0x4dc199812301fe 0x1c414540ff87fe 0xeac128858d07d2 0xa0c154827b0746) (w 0xffc16e805705a2 0x42c2d3412388fe 0x24c03880790cd6 0x48c240846f011a))) (q (q (w 0xc2c09b811f01fe 0x236048805900ba 0xa3c26d80390cdd 0x23423b40ff8126) (w 0x47e03d8504811b 0x236046860d08ed 0x7ec1b385410645 0x3bc16e828f09b6)) (q (w 0xbc23f4123866a 0x48e141812300e2 0x17407f4151811a 0xc2c23682dd00b2) (w 0x3fc07e849281ff 0x2340c181510122 0x171a046c4770c1a 0x2460f481e503a6))))) (q (q (q (q (w 0x82419482430069 0x109c1648178806b 0x3fe1a985ea81fb 0xb441f586430405) (w 0x1a1c1f5415185ba 0x5660cc83d302aa 0x9d415a83d10815 0xd4c2fa85ef06e6)) (q (w 0x16400b419b878a 0xbec10f82d109fa 0x11b4056853301a2 0x2342484017826e) (w 0x5e247816d002e 0x79a068c16708ed 0x5c0684167827e 0xd440b782fa802f))) (q (q (w 0x193a0b7c1e9088e 0x6840b081dd807a 0x59e0ec816682c3 0x7a4122813d070d) (w 0xb741f9836705de 0x6c420583c706a6 0x80e00b82d109d6 0x826291838d09e5)) (q (w 0x187210fc2030925 0x6c40d6423381d2 0x80e10184730487 0x80c0d8846908d9) (w 0x11fc0a884908407 0xc9c1e3836909c6 0x87c16882dd07d6 0x200bc0170406)))) (q (q (q (w 0x13fc0ec86770ce6 0x54612c828b00ea 0xbb2101c03d0a01 0x87e09b83d908a2) (w 0x19dc0f086650c41 0xbbc17681d9035a 0xbcc33885ce84eb 0x59c13a8161072e)) (q (w 0x1d42d884ff05c2 0xa417682b100f6 0xbbc12c82890516 0x4742368379043e) (w 0xeec1ff82dd0432 0x472014c48f002e 0x5440d6416185ba 0xb7412c828b00f2))) (q (q (w 0xf6408e8450843f 0x12ea08ec219026e 0x11dc0e5859d0746 0xa0c154821f04eb) (w 0xbb408e83530776 0x5c1dd846d07fe 0x11da00bc2dd0052 0x1742d540298006)) (q (w 0xbb4145808f04b2 0xa3c12480250432 0xb1208ec2ef0126 0x87e1c882590aea) (w 0x123c19c83530709 0x7a41cb813d02de 0x5440ec8367061a 0x9142d884ff05c2)))))) (q (q (q (q (q (w 0xb14158828500f2 0x7f41778219023a 0x5c17683d9026e 0xac429140178926) (w 0x12e41448017058a 0x86409b83d9043e 0x5e23b82ed05de 0xb1427f852705c1)) (q (w 0x5840c4867108c2 0xbb410c801708f6 0x23409b83d905de 0x47c23f401785ba) (w 0x33200bc01709f6 0x96c31840cd83a6 0x1b60368476823b 0x54606081f50611))) (q (q (w 0x124423680cf08ed 0x56406480f682df 0x2b40ef809300e2 0xfc168830105a2) (w 0x3de00b84950766 0x16402e83470199 0x78c17d83f90a8e 0x124c0a682dd06d2)) (q (w 0x5bc23f80f7019b 0x123c2368491015a 0x3dc1fd80cc81ef 0x1244247846d015a) (w 0xc23b8017092a 0x334001808c819b 0x3de1b98536819b 0x12320acc3fb0335)))) (q (q (q (w 0x104080416f826e 0x18bc19440418032 0x34047418985ea 0xe8c2cd400d8126) (w 0x4412a419b8732 0x254139826f0042 0x9418b41e3811e 0x9620f80930046)) (q (w 0x99c0b5808300a9 0x87e1c981e680ab 0x24c0ae80230ac5 0x87c0c3818b001a) (w 0x4dc240400d82be 0x4ec21440238906 0x57608380e7085e 0x61e100843b0ac1))) (q (q (w 0x2ac17d811101e9 0x87e1ae83088157 0xc4a122c25704dd 0x212dc3150bca) (w 0xdda02dc05b00be 0x4e6192831f0272 0x6aa13dc1630b1d 0x117a131c56b04c6)) (q (w 0x81407b428589a6 0xa2e1aa830281ef 0x5ca14ec2e50539 0x90414c41738376) (w 0xa6a14cc3b5063e 0x7a214dc23f0482 0x10a208ac1150222 0x57614b815d0ab2))))) (q (q (q (q (w 0x14fa129c10704a5 0xed407b41ab8356 0x2241dc82a281ef 0x12c00980948563) (w 0x63415140138076 0xcac07b404b8756 0x63629483f681ef 0x652162c20b0bfd)) (q (w 0xb261dc816b0106 0xa7a17dc06b09a1 0x167a14fc6030a36 0x21c16242ff83e2) (w 0x143408781e6861b 0xc560eb800d801a 0x17620fac1f50b65 0x97c15285fd053e))) (q (q (w 0xc5e09d8376853f 0x4660d181190235 0x140402e800f09cd 0xc9e04486168237) (w 0x157c1a0c13b0331 0x5f21a3c3b701ce 0x16420bec1630346 0x146028817d00a6)) (q (w 0x1642029c0830419 0x6940d484f7009e 0xbd41db8051075a 0x18c0c0405182c6) (w 0x42405f83050242 0x1440b182f501ce 0x58c027819482fb 0x602027c3b702fa)))) (q (q (q (w 0x48605f83050242 0x4840848053068d 0x1124190823f009e 0xedc003805102fa) (w 0x163a003c16305ea 0x482027c0c10afa 0x58c17a80bf0afa 0x3a42a1844880a3)) (q (w 0x240b182f5076e 0x58c17a804f000e 0xad41458214809f 0x6640d483ad04c2) (w 0x58c18e820d0062 0xbd42e483570212 0x14e1b983b7009e 0x22090c0e90795))) (q (q (w 0x3a4090817d8522 0x1c02983250243 0x14e1db804f05ea 0x5f600480c102f9) (w 0x1c17a81210641 0x1562090c3b7009e 0x3a42248031068e 0x1c0b182f502fa)) (q (w 0x4840298121009e 0xbd4003817c809f 0xedc105859280a7 0x70c1b983648243) (w 0x7cc0c08305042a 0xbd4004801d09e2 0x5f41e5830682fb 0x39c028810907aa))))))))) (q (q (q (q (q (q (q (q (w 0x58c1db8325063e 0x13c0908053000e 0xf941b2417d85ea 0x4241d680e702a6) (w 0x60410a83d504ca 0xc1c182857d03e6 0xedc02880090182 0x484029800702c6)) (q (w 0x13c0be820505ea 0x1c1958492800f 0x146132854e809f 0x30410a81f3043d) (w 0x14c164800880a7 0x58c17a83b700a2 0x81410580070632 0xeb404e83d682fb))) (q (q (w 0x20c13380630822 0x2760b182f5076e 0x6040e385cd0b59 0x27400480c100d2) (w 0x1c18c8163076e 0x2760be82130416 0x119c00e860f0611 0xb2431380c10b1e)) (q (w 0xcac0b182f5076e 0x5f404e80070632 0x27629d8180803b 0x740bec16f0915) (w 0x6640188678803b 0x58c06080bf0b9a 0x68e0ef81908063 0x1c18c83b702c6)))) (q (q (q (w 0xc42f141a58afe 0xedc003831902c6 0xf5a00ec1a5003a 0x15ac13182b309f2) (w 0x58c12f83ad0106 0x183a018c3b705ea 0x5440c083e3044e 0xc5a041c1f50182)) (q (w 0xa8c19486150482 0x5461db808b01d2 0xc2041c06f0105 0x544041800900ce) (w 0xbd41db825f075a 0x74003832b02c6 0x2fc0e481808063 0x62407383408107))) (q (q (w 0x740b183b70212 0x2fc04183d6817f 0x58c2b582630566 0xbd41db851f00ce) (w 0x115425a406780fe 0x5c246408389be 0x12da041c08301cf 0x73c041800309be)) (q (w 0x3a419483670656 0xc400e82f5076e 0x58c1198007065a 0x24037827a8007) (w 0x152001c0670006 0x662018c2670356 0xd402ac329062e 0x3d400480370192))))) (q (q (q (q (w 0xedc05380c101f6 0x1c195816305ea 0x71c05f4035803a 0xd40c080378382) (w 0x12340a6808902c6 0xedc2468031026e 0x4dc027816305ea 0xbd41db8030806b)) (q (w 0x17dc0cc403182c6 0x13e00480e90652 0xedc01b81810182 0x11d400e816305ea) (w 0x4dc19784710062 0xd42388089000e 0x122c003832f026e 0x1a402740318006))) (q (q (w 0x58c1db849700c6 0xc6018801d05ea 0x122c09b80890919 0xc60018031006b) (w 0x2406081cb0139 0xd60018034806f 0xc0be82ab0a55 0x13e003832d003a)) (q (w 0x14c00480e900a9 0xc01a817d00a2 0xc4003832b003a 0x13c1db82f502c6) (w 0xca4074803680a3 0x5f402882ab0536 0xcb400e8003006a 0xbd40b18031000e)))) (q (q (q (w 0x12a2001c04f076e 0x3fa003c4a1026e 0x761a9864b0446 0xf7410e822109ad) (w 0xf7c15683c90a22 0x137c26082370792 0xdc41c7856e8063 0x130409784d8806b)) (q (w 0x13e1028298806f 0x51a028c0590b09 0xc23b40538282 0x4dc00b849c80ab) (w 0x8bc11684d880c7 0x1a60e284ba80cf 0x141a041c0cb0ced 0x46c344409d82c6))) (q (q (w 0xd2416083da817f 0x6d42e18035082a 0x13fc1c783c909be 0xdc201ac10f03ae) (w 0x36420e8463029e 0x67c0c285950b86 0x2fc0878035037e 0x13a41c7831500ee)) (q (w 0xd628681d702be 0x177a05fc2d10b7d 0xb7401b40c1828a 0x32e08a8512806f) (w 0xb04175821b07b5 0x3fe118831281b3 0xd5a06ac07301a9 0x2208ac2f50656)))))) (q (q (q (q (q (w 0x155c236412f858a 0x5460f58532828f 0x127a079c17101e5 0x11420c4c017026e) (w 0x18c25341998432 0x56400e823a80c7 0x59c33b8090803b 0x11dc0aa81728123)) (q (w 0x892053c0a70006 0x73c30d4155875e 0x554004807f0326 0xc0c182801f014e) (w 0xbd42f483af06fe 0xefc0018477065a 0xff41df40a7892e 0x9ac01740a7814e))) (q (q (w 0x10fc096815d005f 0x4b619682f501c2 0x19aa0aac45702b9 0x5761f085f90526) (w 0xefc27883050af2 0x142c482a70242 0x29c096800303ee 0x572002c2f5065a)) (q (w 0x12c00285ef06be 0xc9409c82110482 0x16241df82a702aa 0xcb417a85e9075e) (w 0x1623f812d014e 0xf9c28f801b0011 0xddc08380eb07c2 0x1544090825f009e)))) (q (q (q (w 0xcb4001812d054a 0x123200dc3af05ea 0xc053804b811a 0xbd42f480050036) (w 0x7423f80a7065a 0xba001c47f014e 0x63c1d4844b052e 0x18a407083af0322)) (q (w 0x38428b4005866a 0x4ec2ac83170482 0x12c1fe401b800a 0x9dc08b8362803b) (w 0xff400e84dd02f6 0x18a42cb8119054e 0xea41d083170422 0x1409d85590896))) (q (q (w 0x6e00d83350006 0x64080802d0cf1 0xea430b80e10036 0x1409d85590896) (w 0x28c002401b866a 0xcd4070801b0852 0x6e236800588fe 0x103a00ec1bd0471)) (q (w 0x2b407e402d810a 0xbc15b8284805f 0x13b40168008805f 0x58c2c6857f0a2a) (w 0x13e29c812e805b 0x14e4027816b0b01 0x125c232848e810b 0x29e23b804b0147))))) (q (q (q (q (w 0x1482075c2d10bb1 0xe400085650baa 0x142c2458437012a 0x3a41ce40fd82b6) (w 0x11da027c04f0012 0x99c04240e98802 0x8f4166404f809e 0x13c245825f0bfa)) (q (w 0x11da027c3af0786 0x13c05180858aae 0x162a027c3af053a 0x184221834501fa) (w 0x28e2ab8477015a 0x11fc0278269091e 0x13e00d80030926 0xa9400d80a30925))) (q (q (w 0x122c001848f009e 0x11fc044804f054a 0x6c05384928037 0x14236800302da) (w 0x140168476800b 0x12c24b400588fe 0x6dc2da82288037 0x59c056862505b6)) (q (w 0x12016c4770792 0x814191404b8862 0x16342f0404f86e6 0x6400440a382c6) (w 0xcc42f481210702 0x11fc164804b000a 0x29e2b680848033 0x38419383a90031)))) (q (q (q (w 0x29c236401988fe 0x122a00cc48d0032 0x14198848d08b6 0xfec24b40198032) (w 0x12e002804b014f 0x38609180198032 0x123c070802d08d9 0xde4001830b02da)) (q (w 0xe0258019000a 0x11fc1e180a3054d 0xa0c0028331075e 0xe00184770032) (w 0x1612f82a504f1 0xb3c02180a1013d 0x19403580088033 0x38c2ee402d81d6))) (q (q (w 0x1772021c20b010e 0x17ec16580710192 0x4cc18e82528097 0xafc245409f8ab2) (w 0x28e30384968143 0x1844070c14708ed 0xc2b3846c81c7 0x3f62bf847681d7)) (q (w 0xa9424b86070919 0x180424580e30006 0x5640664101875e 0x122c152848d0146) (w 0x38c24981010006 0x3360c184928147 0x12fc27680430011 0x143417681b105aa))))))) (q (q (q (q (q (q (w 0x124c19882a701c2 0x125c15f84770006 0x28c0718269019a 0x28e1b583488087) (w 0x10c00181d708a9 0xb9c2eb85e88087 0xd6410a850306e6 0x5d403881b10136)) (q (w 0xebc19883fb032e 0x1324030842302ae 0xc021816d011a 0x20c21b8000819b) (w 0xcd4196846d091e 0x20e26480030086 0xfb4063813d09d1 0x5b404f85e90742))) (q (q (w 0x10c0ab84c70362 0x10204fc0470006 0x3ac04f85f50266 0x140c105821505a6) (w 0x26c041804b008e 0x131c0cb807300ee 0x234264842302ae 0x124c001804302da)) (q (w 0x15742494041819a 0x6c02082d5019a 0x106021816d07b2 0x97c2fe830d0011) (w 0x5b4046848d0082 0xb4402080650086 0x1042c440478916 0x184431b846c8097)))) (q (q (q (w 0x1840208157091e 0xc02180470096 0x6ec2864041892e 0x10c0208003008f) (w 0x10615a82788007 0x1952021c46708ed 0x75c266404b8196 0x1ce25e847680cb)) (q (w 0x49c095858702e9 0xbb2041c1e503d2 0x168c1be408d8576 0xfc40f3409f86da) (w 0x13141888518818f 0x2dc23b40cb8c6a 0x3360bf8476816f 0x11da05ec0bd08ed))) (q (q (w 0x1bc23b40e18302 0x2e605c847680df 0x11da071c16308ed 0x2ec23b40eb82ca) (w 0x30e0b680c28177 0x11da080c1cb08ed 0x152423b41178392 0x48e09a84768233)) (q (w 0x11da093c54b08ed 0x167423b412d8a62 0x2060408476825f 0x11da099c5e108ed) (w 0x15ec23b41358542 0x4ee29d84768273 0x11da09ec67d08ed 0x27423b414789de))))) (q (q (q (q (w 0x2fe05f8476813b 0x11da00dc16d0035 0xe542c54115822a 0x3e008800f04e2) (w 0x19dc261824b0ba5 0x6d400e4011898e 0x1141268012803b 0x97420985d5035e)) (q (w 0xe407d40138882 0x3c43238176808b 0x12e02581e481e3 0xaec08885b70b71) (w 0x179c11581e90582 0x3ee1e481bb0a22 0x40a088c2d90119 0x43429641038366))) (q (q (w 0xe2c21c825a821b 0x4162e283f5020a 0x4962d181250cb1 0x9bc10b805f0a5d) (w 0x85c0f1415584da 0x5040f3415984e6 0x2bc04186550c8a 0x1242041c42d00c2)) (q (w 0x50624a80af8006 0x24610180010121 0x19c1b782e30469 0x5761b484ca80cf) (w 0x24209ec13d08d9 0xfec06841638b06 0x1484054817881a3 0xba421583f90caa)))) (q (q (q (w 0xaf415c8613048e 0x42054c06106d2 0x16ea008c15703aa 0x83c025801d0b46) (w 0xf242ed81110856 0x12e05d846c803b 0x111405dc2370451 0x120c00b802282cb)) (q (w 0x16d408885ca8047 0x1fe03f827c8223 0x28a092c1290249 0x7f403340a386da) (w 0x3e02f800e80cf 0x11b2012c2f30049 0x2dc236405f867a 0x4a619d846c816f))) (q (q (w 0x11b20b5c33908d9 0x2e4236416d8666 0x36e06d846c8173 0x11b206ec0dd08d9) (w 0x3bc07640df81be 0x31607780c481db 0xcfa061c0ef0185 0x12c18340ef81de)) (q (w 0x198c048416b82d6 0x147c06f800882e7 0x5d61d9839b031e 0x5de02d82450001) (w 0xbc417782df0a69 0xba404f841482f7 0x27e1e482c105be 0x5fe13783950c6d)))))) (q (q (q (q (q (w 0x60606f85f1031d 0xec42f981fb0ad1 0x64606d81088307 0x292025c04b0259) (w 0x3740a940a580be 0x7c06140dd82da 0x2de05b81188187 0x22e06f808b0139)) (q (w 0x197a04ec117016d 0x80406b40b7855e 0x79a06bc2f3004a 0x10ac04b81d10092) (w 0x1261268249041e 0x672075c0eb07a9 0x9c200ac03d002a 0xb0c1a7403d83de))) (q (q (w 0x81a08bc3df07ba 0x1ac0fa4119810e 0x19542d281e6825b 0x7a20a9c42b0b96) (w 0x8640a980530372 0x20c0f740538b62 0x174c12a843304e2 0xbc40bd82bd0baa)) (q (w 0x562041c2df00c2 0x18416f808305d2 0xbbc12480528107 0x25400780210106) (w 0x122c2168061032e 0x3b401982b0801f 0x64c0ca82d503be 0xee41d183a50cb6)))) (q (q (q (w 0x42c0b481908067 0x19b2029c193031e 0x10ac058408385be 0x124c15e82b90106) (w 0x12541d880a48107 0x13241de40838106 0x20c14183fb00be 0x122a076c4950762)) (q (w 0x60c24740838106 0xc0f880870922 0x4a422d410b854a 0xb4249810b03f2) (w 0x97c00282a50bfa 0xadc24a80ed0106 0x2841fe853c8107 0x20c24b8083092a))) (q (q (w 0x3b602f845a8143 0x14e0e780530ca9 0x28424a80ed0915 0x20e0418497057e) (w 0xb9415a802f091d 0xa7c00282a505ce 0xafc24a848b0376 0x122a017c2b70106)) (q (w 0x28615b80570bb2 0xbfc00180ef08b5 0x122c15b829f000a 0x151a077c4950106) (w 0x3c621b809501e2 0x3c409f83510885 0x2b40bc81b90366 0x3bc054849281e3))))) (q (q (q (q (w 0xc0a054c1410106 0x102c1d086050186 0x128c0a880048187 0x3bc1fd84fc81df) (w 0x12540a080a90142 0x28615b8083005e 0x12bc14f82ff0009 0x126a002c2b70946)) (q (w 0x141e082a504fe 0x28401784950152 0xcdc1a980c2800b 0x41c24780a187f6) (w 0x125c15b83fb0602 0xaf403080f08187 0x2a400280c306f2 0x20c01784950282))) (q (q (w 0xbe14184c8800b 0x84206804d00f9 0x18404a81970162 0xa741638040809b) (w 0x1252020c25f047a 0x44026402f805e 0xc14184910023 0x1254002802f0926)) (q (w 0xb40438040805f 0x60a020c4950762 0x104016848f010e 0x125424980030922) (w 0xb4008848a805b 0x124401780050506 0xe24984950006 0xc008c509092d)))) (q (q (q (w 0xcdc22d4003800a 0x15b40528496805b 0x125a017c3b10916 0xec4245856d0bda) (w 0x3b4017402d805a 0xa941e08002805f 0x460028011092a 0x123c245806102fd)) (q (w 0x1254001802f005a 0x19fa001c011000a 0x16a432a40058ae6 0x2b40b1401183ca) (w 0xb74104402d80b2 0x1234057811f08fe 0xbb2017c003092a 0xbc24940418332))) (q (q (w 0xe001848c805f 0xa026c2c10cb9 0x17c2cb847f0c1a 0x11fa02fc495005e) (w 0x17c1fd8497008e 0x17a023c495005e 0x17e24a802f014e 0x41d2800b02e9)) (q (w 0xa3a005c0530326 0x23c02e805903fe 0xb7420182c1011a 0x1d403c800a80a7) (w 0x2bc1d9805300e2 0x186c0e78495008e 0x15b4245800300be 0x734050400b80be)))))))) (q (q (q (q (q (q (w 0x12541fd82d10812 0x2c247802f06a6 0x1944033820e808f 0x100c04682030582) (w 0x14e16e849700a6 0xfec023802d0c31 0x2c0a08495005e 0xc0a0800b00a6)) (q (w 0xb602881628017 0xc09b800b0915 0xdac16f83f28007 0xbe03184b08017) (w 0x1a410a801907a5 0x41c044809b039a 0x11742ea818c8033 0x14609285ba808f))) (q (q (w 0x14e0ab80d301a9 0x22011c0230911 0x1a403583a10242 0xd6c08384070032) (w 0x4343054005800a 0x77c07240198372 0xb4409680990012 0x8404a405f880e)) (q (w 0x93c0634021811e 0x12030c14f0aba 0x11fc2a0804f0112 0x12340b68497001e) (w 0x18401a84930922 0xa0c00d802e800b 0x3ca002c003000a 0x24c0d6814b004e)))) (q (q (q (w 0x188c02c8091007e 0x4740b94005800a 0x6cc029401b85ba 0x75c2fd801903ca) (w 0x15d406b40198236 0xec0ad80b305e6 0x10f420b841b00fa 0x842128561081a)) (q (w 0x40c095808f012a 0xbfc08c80088043 0x9e12f82b503ea 0xbf400081710021) (w 0x7ac013848f004a 0xb4403f809b0b66 0x15c12f847f0772 0x144010805900ba))) (q (q (w 0x3c00280190506 0x5f407380028023 0xcc02f40038022 0xc2c23f848f0112) (w 0x33c01680ad001e 0x1232002c003000a 0xe00180050036 0x4141fc838b01fd)) (q (w 0x125a002c1d7088a 0x27c2a640038006 0x137c26084ff0146 0xe07d8002801f) (w 0x69a008c60708fd 0xc07540198196 0x3740b582b50212 0xed417a811501ee))))) (q (q (q (q (w 0xac1f7401b8006 0x1942cc815f0316 0x53400a807b03ae 0xc0148496802b) (w 0x4bc1d580e08043 0x96001806d0202 0x9d2013c0030051 0xc06840298006)) (q (w 0x1244326801c8057 0x123400d802d8792 0x8200dc4930042 0x6e00d80350c12) (w 0xf240eb85c30039 0x6c3038020805f 0x62c18884908037 0x75c2228143051a))) (q (q (w 0x61a019c07b0792 0x7b40b385b70cc2 0xfe14a80c10922 0x59c2db816509c9) (w 0xfc18580c10792 0xfe00d85530042 0xa1c019832b0921 0x5424940338042)) (q (w 0x11fc00d803f0066 0x1540168020802b 0x122c00ac0150006 0x159401d80968037) (w 0x11642da85d50a6a 0xafc15e81bf033e 0xbc2016c003021e 0x43c03b802d0092)))) (q (q (q (w 0x340f2815f071e 0xb60eb84e9085a 0x332019c47f0036 0xc05e403b8006) (w 0x1260018682807f 0x1ba027c00300d9 0xc07140518006 0x15600180b480a7)) (q (w 0x1ca02bc0030201 0xc09140598006 0x17e001812680bb 0x202031c00301f9) (w 0xc0d040658006 0x1a600181be80cf 0x4ca035c0030109 0xc021406d8006))) (q (q (w 0x1be00181348087 0x18ca038c0030271 0xc09d40738006 0x1e600180e880eb) (w 0x2fa03dc003028d 0xc05c407d8006 0x206001813c80ff 0x272025c0030095)) (q (w 0xc04540838006 0x6d40de80ba8007 0xc601884c109be 0x1312039c03900e5) (w 0x602042c2510636 0x1c4031807503be 0xcc040804b00a6 0xaf412b803c8097)))))) (q (q (q (q (q (w 0x10d402d81770002 0x18c20b807280c7 0xbdc0a285c70ac2 0x1952038c01b0096) (w 0x3d401c811300c6 0x32403881e901f2 0xbdc0e781d30b5e 0x6c21b816700a6)) (q (w 0x55201cc04b0066 0xadc17882ed05be 0x2140cd81b107da 0x10b41dc82f703ca) (w 0xe41a9801b0066 0x22400a82ab0926 0x1a200ac4970066 0x32407a811303a6))) (q (q (w 0x59c0f381cf0b5e 0x534019805303d2 0xf200ac0150096 0x40bb82570586) (w 0xc2000c2f700b6 0x42c1804503c2 0x105c02a8433084a 0xbdc08b84370ac2)) (q (w 0x59c2db80c10792 0x2018c04b0036 0x154018814d008a 0x158421284170866) (w 0x3042db8167086e 0x54025801b05ee 0xcc03785cc8003 0xcc000808900b2)))) (q (q (q (w 0x600d8137091a 0x123a00ac02f092d 0xdec178401b8002 0xc3c00d82f90842) (w 0x6140ed85c3006a 0x13fc0878069079e 0x1ac27481e5071e 0xf6403e81eb03ae)) (q (w 0xd200ac47f002a 0x16d4009866705e6 0x43c03483cf08b2 0x57c1c784ff00ee) (w 0x360f3800d03ca 0x32009c0150915 0x120c25281d7005e 0x36000806b0026))) (q (q (w 0x4e03d80430011 0x1ac00182fb00b9 0x122c00ac0890772 0x14403f803a8037) (w 0x3600d800c8063 0x63c06f80570025 0x4e02980830b9a 0x3a006c00d0919)) (q (w 0x3e1a18653069a 0x79c1b481490009 0x1ac0eb803503aa 0x54002c00d08fe) (w 0x15cc0ae849c802b 0x64c0ca81cf0192 0xee400a806b0112 0x560028053001a))))) (q (q (q (q (w 0x16dc00581d90099 0xf2400785a10ab6 0xc42f880130956 0x5424c84a500d6) (w 0x4006800500a6 0x14016847e800b 0x2401f85cc800b 0x14c04480650326)) (q (w 0x1403580030772 0x17340c04003891a 0x16041805f00f2 0x68a004c01f0189) (w 0x75c00c400b81b6 0x4c2006c00305ba 0xc24e81d702da 0x4dc24b800d004e))) (q (q (w 0x624259400d8006 0xbc0018497001a 0x8c0028496801b 0x9c00340058506) (w 0x1425b80030506 0x72002c003001a 0x1600283c90b6a 0x292003c11f0005)) (q (w 0x125c24f84810766 0xa0c0b780070042 0xbc003c0050006 0x1b4005847e801b) (w 0x2c029847e8017 0x1600680050d02 0x1400182d70915 0xd6c0044005800e)))) (q (q (q (w 0xb4401480250502 0x2ac03340078002 0xb8405b82890622 0xbcc16e825909fe) (w 0x2e09b80408013 0x11c11481dd0ac9 0x2c1e682e10012 0x16c40b084030432)) (q (w 0x12bc0b38663023a 0x1a000c00105ba 0xa0c000804f0552 0x5c25940078006) (w 0xc08f8001000e 0x6001862d000a 0x36401b80c10221 0x1400182dd0792))) (q (w 0xac24940018002 0x122000c001092e 0x44029804f0486 0x600080050006) (w 0x184000862d0005 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2648367 : (runProg 5 (evenMask 217) (s2648367,get4 s2648367 0) p2648367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u8 := (R (R (R Z3906 u36 36) u72 72) u100 100)
  have u12 := (R (R (R Z3928 u36 36) u76 76) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u48 := (R (R (R Z4105 u36 36) u100 100) u112 112)
  have good : Claims4 f s2648367 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1787 u33 33) u36 36),Z3317,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z551 79),(R Z2169 u122 122),Z4054,(R u79 Z551 79)⟩,⟨(R Z1040 u92 92),Z2586,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1339 u122 122),Z2894,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1913 37),Z3519,(R u1 Z90 1)⟩,⟨(R u80 (R u79 Z753 79) 80),Z2221,Z4121,(R u80 (R u79 Z753 79) 80)⟩,⟨(R u85 Z1111 85),Z2642,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u21 Z1458 21),(R u121 Z2939 121),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u101 Z1998 101),Z3661,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z929,(R u48 Z2343 48),Z929,Z929⟩,⟨(R u32 (R u8 Z1190 8) 32),Z2753,(R u32 (R u8 Z1190 8) 32),(R u32 (R u8 Z1190 8) 32)⟩,⟨(R u78 Z1532 78),(R (R Z3101 u92 92) u122 122),(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u12 Z475 12),(R u121 Z2096 121),Z3824,(R u12 Z475 12)⟩,⟨Z971,(R u63 Z2394 63),Z971,Z971⟩,⟨(R Z1256 u17 17),Z2799,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u32 Z1608 32),Z3186,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1810,Z3322,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z557 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4063,(R u79 Z557 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2592 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2911,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z103 1),Z1958,Z3557,(R u1 Z103 1)⟩,⟨Z894,(R (R (R Z2274 u76 76) u100 100) u112 112),Z4130,Z894⟩,⟨(R u21 Z1133 21),Z2646,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1488 85),(R u121 Z2943 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u8 Z372 8),(R u48 (R u8 Z2020 8) 48),Z3668,(R u8 Z372 8)⟩,⟨Z936,(R u78 Z2362 78),Z936,Z936⟩,⟨(R u32 Z1197 32),Z2767,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1544,(R u63 (R u57 Z3106 57) 63),Z1544,Z1544⟩⟩,⟨⟨(R u78 Z502 78),Z2117,Z3868,(R u78 Z502 78)⟩,⟨Z982,(R u48 Z2437 48),Z982,Z982⟩,⟨(R u121 Z1274 121),(R u63 Z2811 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z3205 u122 122),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1889 101),Z3328,(R u1 Z39 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2198,(R (R Z4107 u36 36) u100 100),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),Z2613,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1389 u92 92),(R u57 Z2926 57),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1969 37),Z3632,(R u65 Z129 65)⟩,⟨Z903,(R u37 Z2284 37),Z4152,Z903⟩,⟨(R u85 Z1157 85),Z2678,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1500,(R u121 Z3028 121),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z441 65),Z2064,Z3742,(R u65 Z441 65)⟩,⟨Z946,(R u78 Z2374 78),Z946,Z946⟩,⟨Z1215,(R Z2777 u53 53),Z1215,Z1215⟩,⟨(R u32 Z1554 32),(R u121 Z3137 121),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z512,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4024,Z512⟩,⟨Z992,(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z992,Z992⟩,⟨Z1305,(R Z2829 u53 53),Z1305,Z1305⟩,⟨Z1755,(R u63 Z3231 63),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1907 37),Z3500,(R u65 Z64 65)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2217,Z4114,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1104 85),Z2630,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1393,(R u121 Z2935 121),Z1393,Z1393⟩⟩,⟨⟨(R u12 Z149 12),(R u37 Z1974 37),Z3644,(R u12 Z149 12)⟩,⟨Z923,(R u48 Z2330 48),Z923,Z923⟩,⟨(R u85 Z1168 85),Z2686,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 Z1511 32),(R u121 Z3041 121),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u12 Z462 12),(R u57 Z2076 57),Z3817,(R u12 Z462 12)⟩,⟨(R Z959 u17 17),(R u63 (R u48 Z2385 48) 63),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u57 Z1242 57),Z2793,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3158,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u12 Z521 12),(R Z2164 u122 122),Z4039,(R u12 Z521 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2859,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1788 u33 33) u36 36),Z3318,(R u65 Z19 65)⟩,⟨Z554,Z2170,Z4055,Z554⟩,⟨(R u21 Z1044 21),(R Z2588 u122 122),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2907,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1936 101),Z3521,(R u1 Z91 1)⟩,⟨(R u80 (R u79 Z756 79) 80),Z2222,Z4122,(R u80 (R u79 Z756 79) 80)⟩,⟨Z1129,Z2643,Z1129,Z1129⟩,⟨(R u85 Z1475 85),(R u121 Z2940 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u78 Z293 78),(R u101 Z2000 101),Z3663,(R u78 Z293 78)⟩,⟨(R Z930 u81 81),Z2346,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1191 32),Z2764,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1533,(R (R Z3102 u92 92) u122 122),Z1533,Z1533⟩⟩,⟨⟨(R u78 Z491 78),(R u121 Z2100 121),Z3825,(R u78 Z491 78)⟩,⟨Z972,(R u63 Z2399 63),Z972,Z972⟩,⟨(R u121 Z1265 121),(R Z2802 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3192,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z35,Z1811,Z3325,Z35⟩,⟨Z558,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z4103 u36 36) u100 100),Z558⟩,⟨Z1076,Z2594,Z1076,Z1076⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2923 57),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1959 37),Z3560,(R u1 Z104 1)⟩,⟨Z896,(R (R (R Z2275 u76 76) u100 100) u112 112),Z4131,Z896⟩,⟨(R u21 Z1140 21),Z2674,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2944 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u136 136),(R u48 Z2025 48),Z3670,(R (R (R u8 Z375 8) u16 16) u136 136)⟩,⟨Z941,(R u78 Z2365 78),Z941,Z941⟩,⟨(R u32 (R u8 Z1199 8) 32),Z2768,(R u32 (R u8 Z1199 8) 32),(R u32 (R u8 Z1199 8) 32)⟩,⟨(R u78 Z1545 78),(R u57 Z3112 57),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u78 Z503 78),Z2135,Z4018,(R u78 Z503 78)⟩,⟨(R Z983 u81 81),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u121 Z1277 121),(R u63 Z2814 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1712,(R Z3207 u122 122),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u101 Z1891 101),Z3385,(R u1 Z40 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z2200,(R (R Z4110 u36 36) u100 100),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1390 u92 92),(R u57 Z2927 57),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1970 37),Z3635,(R u65 Z130 65)⟩,⟨(R Z906 u17 17),(R u101 Z2322 101),Z4162,(R Z906 u17 17)⟩,⟨(R u85 Z1159 85),Z2680,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u32 Z1501 32),(R u121 Z3029 121),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u57 Z2067 57),Z3746,(R u65 Z447 65)⟩,⟨Z954,(R u78 Z2375 78),Z954,Z954⟩,⟨Z1221,Z2790,Z1221,Z1221⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u121 Z3138 121),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4030,(R u12 Z515 12)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u57 Z2490 57),(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2838,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1757,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1908 37),Z3501,(R u65 Z69 65)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2218,Z4116,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1106 85),Z2636,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R u121 Z2936 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),(R Z1983 u167 167),Z3645,(R u12 (R u8 Z152 8) 12)⟩,⟨Z924,(R u48 Z2332 48),Z924,Z924⟩,⟨(R u85 Z1170 85),Z2688,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u32 Z1513 32),Z3052,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u12 Z463 12),(R u57 Z2080 57),Z3820,(R u12 Z463 12)⟩,⟨Z967,(R u48 Z2387 48),Z967,Z967⟩,⟨(R u57 Z1245 57),Z2794,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z1566 63),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u12 Z522 12),(R Z2166 u122 122),Z4043,(R u12 Z522 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2875,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1765,Z3301,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1808,Z3319,(R u65 Z21 65)⟩,⟨(R u79 Z555 79),Z2185,Z4057,(R u79 Z555 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2589 u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2908,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1937 101),Z3524,(R u1 Z92 1)⟩,⟨(R u79 Z776 79),Z2252,Z4125,(R u79 Z776 79)⟩,⟨(R u21 Z1130 21),Z2644,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),(R u121 Z2941 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2011,Z3665,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z932 u81 81),(R Z2354 u14 14),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1193 32),Z2765,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u78 Z1536 78),(R (R Z3104 u92 92) u122 122),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u78 Z492 78),(R u121 Z2102 121),Z3854,(R u78 Z492 78)⟩,⟨Z979,(R u79 Z2421 79),Z979,Z979⟩,⟨(R u121 Z1268 121),(R Z2803 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3193,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1813 u97 97) u100 100),Z3326,(R u1 Z37 1)⟩,⟨(R u12 Z567 12),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z4104 u36 36) u100 100),(R u12 Z567 12)⟩,⟨(R u21 Z1077 21),Z2606,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1381,(R u57 Z2924 57),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1960 37),Z3598,(R u65 Z116 65)⟩,⟨Z898,(R u37 Z2278 37),Z4145,Z898⟩,⟨(R u21 Z1142 21),Z2675,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1493 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u1 Z421 1),(R u48 (R u8 Z2026 8) 48),Z3701,(R u1 Z421 1)⟩,⟨Z943,Z2372,Z943,Z943⟩,⟨(R u32 Z1200 32),Z2771,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u78 Z1546 78),(R u63 (R u57 Z3117 57) 63),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u78 Z504 78),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4022 u36 36) u100 100),(R u78 Z504 78)⟩,⟨(R Z985 u81 81),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1288,(R u63 Z2815 63),Z1288,Z1288⟩,⟨(R (R Z1734 u33 33) u36 36),(R Z3209 u122 122),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3428,(R u1 Z43 1)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2201,(R (R Z4111 u36 36) u100 100),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1391 u92 92),(R u57 Z2928 57),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z139,(R u37 Z1971 37),Z3639,Z139⟩,⟨(R Z908 u17 17),Z2325,Z4163,(R Z908 u17 17)⟩,⟨(R u85 Z1166 85),Z2682,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u32 Z1504 32),(R u121 Z3039 121),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z455,(R u57 Z2070 57),Z3756,Z455⟩,⟨Z956,Z2382,Z956,Z956⟩,⟨Z1235,Z2791,Z1235,Z1235⟩,⟨(R u32 Z1558 32),(R u121 Z3150 121),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R u12 Z516 12),Z2154,Z4032,(R u12 Z516 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2516 121),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2839,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1758,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1910 37),Z3506,(R u65 Z70 65)⟩,⟨(R u78 Z650 78),Z2219,Z4117,(R u78 Z650 78)⟩,⟨(R u85 Z1107 85),Z2639,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),(R u121 Z2937 121),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u101 Z1995 101),Z3649,(R u12 Z155 12)⟩,⟨Z926,(R u48 Z2340 48),Z926,Z926⟩,⟨Z1182,Z2691,Z1182,Z1182⟩,⟨(R u32 Z1515 32),(R Z3099 u122 122),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u12 Z473 12),(R Z2086 u33 33),Z3821,(R u12 Z473 12)⟩,⟨Z969,(R u63 (R u48 Z2388 48) 63),Z969,Z969⟩,⟨(R u57 Z1248 57),Z2796,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u79 Z1591 79),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R Z538 u15 15),(R Z2167 u122 122),Z4046,(R Z538 u15 15)⟩,⟨(R Z1037 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1782,(R (R (R Z3314 u96 96) u112 112) u127 127),Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1809,Z3321,(R u65 Z25 65)⟩,⟨(R u79 Z556 79),Z2188,Z4061,(R u79 Z556 79)⟩,⟨(R u85 Z1060 85),(R Z2591 u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2909,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1939 101),Z3525,(R u1 Z102 1)⟩,⟨Z883,(R (R (R Z2271 u76 76) u100 100) u112 112),Z4126,Z883⟩,⟨(R u21 Z1131 21),Z2645,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1484 85),(R u121 Z2942 121),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R u48 Z2019 48),Z3666,(R (R Z349 u69 69) u72 72)⟩,⟨(R Z934 u81 81),Z2361,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 (R u8 Z1196 8) 32),Z2766,(R u32 (R u8 Z1196 8) 32),(R u32 (R u8 Z1196 8) 32)⟩,⟨(R u78 Z1543 78),Z3105,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨Z495,(R u121 Z2106 121),Z3866,Z495⟩,⟨Z980,(R u79 Z2426 79),Z980,Z980⟩,⟨(R u121 Z1271 121),Z2806,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3198,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3327,(R u1 Z38 1)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4106 u36 36) u100 100),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),Z2607,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1388 u92 92),(R u57 Z2925 57),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1961 37),Z3613,(R u65 Z118 65)⟩,⟨Z901,(R u37 Z2281 37),Z4146,Z901⟩,⟨(R u21 Z1144 21),Z2677,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1496,(R u121 Z3027 121),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z434 65),(R u48 (R u8 Z2031 8) 48),Z3706,(R u65 Z434 65)⟩,⟨Z945,(R u78 Z2373 78),Z945,Z945⟩,⟨(R u32 (R u8 Z1202 8) 32),(R Z2776 u53 53),(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,⟨Z1553,(R u63 (R u57 Z3118 57) 63),Z1553,Z1553⟩⟩,⟨⟨Z505,(R (R (R Z2140 u44 44) u58 58) u170 170),Z4023,Z505⟩,⟨Z989,(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z989,Z989⟩,⟨Z1296,(R u63 Z2823 63),Z1296,Z1296⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z3210 u122 122),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1906 37),Z3491,(R u1 Z44 1)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2205,(R (R Z4112 u36 36) u100 100),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1392 u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z141,(R u37 Z1972 37),Z3641,Z141⟩,⟨Z920,Z2329,Z4165,Z920⟩,⟨(R u85 Z1167 85),Z2684,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1507,(R u121 Z3040 121),Z1507,Z1507⟩⟩,⟨⟨Z459,(R u57 Z2074 57),Z3810,Z459⟩,⟨(R Z957 u17 17),(R u48 Z2383 48),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u57 Z1239 57),Z2792,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z3155 u117 117) u127 127),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u12 Z520 12),Z2156,(R (R Z4038 u36 36) u100 100),(R u12 Z520 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2541,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2856 u117 117) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1911 37),Z3517,(R u65 Z71 65)⟩,⟨(R u78 Z722 78),Z2220,Z4120,(R u78 Z722 78)⟩,⟨(R u85 Z1109 85),Z2641,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u21 Z1456 21),(R u121 Z2938 121),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u101 Z1996 101),Z3651,(R u12 (R u8 Z158 8) 12)⟩,⟨Z927,(R u48 Z2341 48),Z927,Z927⟩,⟨(R u32 Z1187 32),(R Z2696 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1525 u14 14),(R (R Z3100 u92 92) u122 122),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨(R u12 Z474 12),(R u121 Z2093 121),Z3823,(R u12 Z474 12)⟩,⟨Z970,(R u63 (R u48 Z2390 48) 63),Z970,Z970⟩,⟨(R u57 Z1251 57),Z2797,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u79 Z1596 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u79 Z550 79),(R Z2168 u122 122),(R (R Z4053 u36 36) u100 100),(R u79 Z550 79)⟩,⟨Z1038,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1038,Z1038⟩,⟨(R (R Z1338 u92 92) u122 122),Z2887,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1785,(R (R (R Z3315 u96 96) u112 112) u127 127),Z1785,Z1785⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2648367 ok2648367)

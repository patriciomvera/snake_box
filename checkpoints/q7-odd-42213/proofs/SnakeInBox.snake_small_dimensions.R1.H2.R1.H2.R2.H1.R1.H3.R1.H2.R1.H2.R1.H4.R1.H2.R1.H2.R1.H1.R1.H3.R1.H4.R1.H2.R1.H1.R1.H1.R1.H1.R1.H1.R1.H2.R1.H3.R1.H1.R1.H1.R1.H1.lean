import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 57349) (lf 57349)) (lf 1532077) (lf 16040714439) (lf 132507192058063)) (node (node (lf 9961593105864873598982) (lf 123155906297886) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030833321) (lf 999917878962176150) (lf 2072701)) (node (node (lf 84023517546408279781031942) (lf 136353804124246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819325107) (lf 6376087583) (lf 3293453)) (node (lf 10773132750418941878276) (lf 46734412128261) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 132505178595473) (lf 141303419363537)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 6376087579) (lf 139104127525053)) (node (node (lf 153933104447496) (lf 138555109113976) (lf 153933104447496) (lf 153933104447496)) (lf 68723839311917) (lf 53332690051153) (lf 3277083)) (node (lf 1368103) (lf 118211393151111) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 11745419407) (lf 14295916691) (lf 679987)) (node (node (lf 172051) (lf 126456051843126) (lf 172051) (lf 172051)) (lf 11363464594523139899412) (lf 68725987057749) (lf 141304224555201)) (node (lf 4093812749) (lf 106115691405495) (lf 123709622460577) (lf 3309863)) (node (lf 127005875314855) (lf 6241787981) (lf 62129722662957) (lf 3473749))) (node (node (node (lf 2751537159) (lf 86871082516496) (lf 2751537159) (lf 2751537159)) (lf 62125695672337) (lf 972894631594852500) (lf 141303956185305)) (node (node (lf 116558232961156) (lf 1867876) (lf 116558232961156) (lf 116558232961156)) (lf 105015642841255) (lf 139103053717709) (lf 3293443)) (node (lf 106113677910161) (lf 106115691421873) (lf 1603340847750594628) (lf 3211569)) (node (lf 1333091880732508168) (lf 15906480269) (lf 139104127590573) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 8781650092566125265038) (lf 131957436039342)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 106114751733905) (lf 123709622509781) (lf 1711436586065559612)) (node (node (lf 100615985488007) (lf 131956428636256) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 95119098552453) (lf 125908377247941) (lf 1612349146650951718) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 1080987069898670284) (lf 132507057660081)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 16846135515) (lf 1139548160517701820)) (node (lf 2080595987) (lf 8389107765) (lf 1585320401457348688) (lf 3490077)) (node (lf 56628540153895) (lf 126457663250566) (lf 136905372803301) (lf 3293515))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 51132995510293) (lf 2056371)) (node (node (lf 172037) (lf 1572928) (lf 172037) (lf 172037)) (lf 103915996881045) (lf 8389402717) (lf 141303419248833)) (node (lf 1279072875734843412) (lf 106115691307167) (lf 9445746397716005126304) (lf 3424553)) (node (lf 127005338427527) (lf 7315497029) (lf 68726792429645) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 1179664) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62126769446929) (lf 52232641372183) (lf 16712007896)) (node (node (lf 2080563219) (lf 2064508) (lf 2080563219) (lf 2080563219)) (lf 104465887019174) (lf 1826911) (lf 3416479)) (node (lf 123156108132496) (lf 141300197744801) (lf 1603340847750348836) (lf 3391797)) (node (lf 128104984289447) (lf 6376005711) (lf 1135039063399170220) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 62127843434513) (lf 62129856716849)) (node (node (lf 26939175837705) (lf 105564391079976) (lf 26939175837705) (lf 26939175837705)) (lf 7084346957107568115856) (lf 123159866687700) (lf 141304224768237)) (node (node (lf 819742003734659206) (lf 131956697071716) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723839311931) (lf 123710025162911) (lf 3326231)) (node (lf 125905424130181) (lf 116561924366468) (lf 131407143297191) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 1810525) (lf 25636585566)) (node (lf 120409073901723) (lf 139100906021045) (lf 123710025212065) (lf 3178789)) (node (lf 10846928735012546469894) (lf 745551) (lf 1117024664621465828) (lf 3244369))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 12544200348022960848916) (lf 137454121795762)) (node (node (lf 5704425477) (lf 125357211287616) (lf 5704425477) (lf 5704425477)) (lf 846776247694688404) (lf 8389369933) (lf 1157563658807279808)) (node (lf 1288081172555055126) (lf 860289795624386718) (lf 6913040483) (lf 3162411)) (node (lf 1035927981531652230) (lf 14027432133) (lf 13429788191944442740780) (lf 3539287))) (node (node (node (lf 92368171745412) (lf 136349106503696) (lf 92368171745412) (lf 92368171745412)) (lf 106114751783081) (lf 1540282755446259734) (lf 8389615675)) (node (node (lf 3691241495) (lf 126458065109076) (lf 3691241495) (lf 3691241495)) (lf 855784546461073558) (lf 53332690001999) (lf 3383707)) (node (lf 29140078370853) (lf 869299194305052832) (lf 130307497435301) (lf 3522869)) (node (lf 1044928033423917192) (lf 5302181903) (lf 62129856897103) (lf 3375461)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 12396644407632502292496) (lf 13577312605488510795824)) (node (node (lf 10035244958226898321416) (lf 123156577386536) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3691421747) (lf 6241869907) (lf 139105067180221)) (node (node (lf 1543675913) (lf 136354877866086) (lf 1543675913) (lf 1543675913)) (lf 35738221977645) (lf 1008928926708973726) (lf 3473689)) (node (lf 810742502202318980) (lf 56630687883271) (lf 1071984270166769830) (lf 3211591))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 6107586579) (lf 1007699)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (lf 11363464594523139899412) (lf 68725718605909) (lf 141304224751841)) (node (lf 119859250970779) (lf 139100905971885) (lf 123709890961617) (lf 3326245)) (node (lf 100617059377319) (lf 1794255) (lf 1117024664621449384) (lf 3277139))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 121510599237781) (lf 3080313)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 170427993702422) (lf 139103053766869) (lf 3195139)) (node (lf 8191075032088930599054) (lf 21475369020) (lf 1876069) (lf 3326251)) (node (lf 26940786663433) (lf 15906480325) (lf 139104396091597) (lf 3318163))) (node (node (node (lf 9887797121270329483268) (lf 105563719991326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 119311441649815) (lf 16980599003)) (node (node (lf 5838921751) (lf 123159664394326) (lf 5838921751) (lf 5838921751)) (lf 8254873627) (lf 53332689936415) (lf 3326217)) (node (lf 55528088969221) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3473719)) (node (lf 483373) (lf 14027448519) (lf 7449927759) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (lf 1532079) (lf 13893165199) (lf 132507192058031)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 972895731106496662) (lf 68726792364093)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 6376054863) (lf 3211535)) (node (lf 10773348923201055662084) (lf 55531042021381) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 6107586587) (lf 1153060609606910172)) (node (lf 18790662152) (lf 8389140541) (lf 1585320401457348688) (lf 3375389)) (node (lf 30239724216359) (lf 127007486173319) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 3556941843) (lf 131953610063926) (lf 3556941843) (lf 3556941843)) (lf 1387141674136010772) (lf 6510321749) (lf 141303956250849)) (node (lf 6241296397) (lf 106115691405471) (lf 141302345441441) (lf 3326247)) (node (lf 127004935774343) (lf 7315529805) (lf 68727060930637) (lf 3490133))) (node (node (node (lf 1140924421) (lf 92368640737296) (lf 1140924421) (lf 1140924421)) (lf 35737416572945) (lf 990909030104334484) (lf 140754200363224)) (node (node (lf 116560313360530) (lf 1884262) (lf 116560313360530) (lf 116560313360530)) (lf 105015642841239) (lf 1008927827197329612) (lf 3318163)) (node (lf 123705863954577) (lf 106115691421857) (lf 1603340847750594596) (lf 3309873)) (node (lf 1333091880732491784) (lf 8707854109071898083468) (lf 130307497500845) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 1712209) (lf 131407076245678)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 136903762043093) (lf 14020088513050138345532)) (node (node (lf 118208171532423) (lf 136354475212896) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 123710025195735) (lf 3227927)) (node (lf 125905692598437) (lf 117111747289221) (lf 128108608643271) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 1080978823360118928) (lf 9445818464107210014928)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 16846151899) (lf 1153060608667254972)) (node (lf 3959676955) (lf 8389107757) (lf 193520556818512) (lf 3522845)) (node (lf 56627600613383) (lf 126458200121478) (lf 132506789388457) (lf 3342667))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 1531274456545771588) (lf 1859795)) (node (node (lf 434197) (lf 116561118134336) (lf 434197) (lf 434197)) (lf 103366241173668) (lf 68725718556749) (lf 1157563659344281824)) (node (lf 10478164998019837231116) (lf 105015911309471) (lf 9445746397715736690848) (lf 3457321)) (node (lf 127005875298439) (lf 5167947789) (lf 68726792429613) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (lf 91880723694654925561987088) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 3691175955) (lf 117661971955796) (lf 3691175955) (lf 3691175955)) (lf 104465887019158) (lf 53332690034775) (lf 3449251)) (node (lf 123158188531870) (lf 106115557105825) (lf 130307497681061) (lf 3424565)) (node (lf 792726454291169416) (lf 7449747535) (lf 1135037413527748780) (lf 3162467)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 44531361882121) (lf 1376296) (lf 44531361882121) (lf 44531361882121)) (lf 8855301943827497320616) (lf 136354476007638) (lf 141304224768221)) (node (node (lf 963857191810515078) (lf 136354743648356) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124085) (lf 123710025097375) (lf 3375385)) (node (lf 125906229502117) (lf 125358017388676) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 53332555817045) (lf 25636487262)) (node (lf 120409073868947) (lf 106115557138605) (lf 141302345490649) (lf 3195173)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 1080992019110461608) (lf 3293521))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 5704687637) (lf 126456722931776) (lf 5704687637) (lf 5704687637)) (lf 103366241058964) (lf 105181121531399715726983244) (lf 1157561459784024256)) (node (lf 1288081172555055118) (lf 1581121) (lf 194620404039779) (lf 3195179)) (node (lf 1384489) (lf 14832771277) (lf 139104396091621) (lf 3342685))) (node (node (node (lf 1140957189) (lf 92369580261406) (lf 1140957189) (lf 1140957189)) (lf 97318524493969) (lf 119311441748167) (lf 1007707)) (node (node (lf 5838725143) (lf 131955623329876) (lf 5838725143) (lf 5838725143)) (lf 1531963) (lf 6510338135) (lf 3178761)) (node (lf 55528357437477) (lf 1153027620231151792) (lf 1062977070778040516) (lf 3359031)) (node (lf 1044931881915957384) (lf 7449862223) (lf 62129856897071) (lf 3391845)))) (node (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (lf 11879686285) (lf 12396716465226540220432) (lf 1657386792661942320)) (node (node (lf 10035389073414974177288) (lf 125355600674856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3959857203) (lf 8255152219) (lf 141304224653533)) (node (node (lf 153933104447496) (lf 138553901154406) (lf 153933104447496) (lf 153933104447496)) (lf 4362575925) (lf 1008928926708908190) (lf 3490073)) (node (lf 1026919682631073957) (lf 1468220762757849094) (lf 1071983720075411622) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 12470404365078758055954) (lf 1007667)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 6241869909) (lf 141304224751809)) (node (lf 119859250946194) (lf 864795044787683500) (lf 141302345474265) (lf 3211559)) (node (lf 96218610196615) (lf 14631420108) (lf 1941613) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 119311307415701) (lf 3080313)) (node (node (lf 117110136283283) (lf 1736788) (lf 117110136283283) (lf 117110136283283)) (lf 1396146124410372118) (lf 123709890928845) (lf 3227907)) (node (lf 8191210140627843104910) (lf 175926223011888) (lf 59930162520101) (lf 3457327)) (node (lf 26940786647049) (lf 13758931085) (lf 139104396091565) (lf 3342687))) (node (node (node (lf 95117487743109) (lf 1294366) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849681) (lf 122609976631495) (lf 16980598971)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 6510338079) (lf 3178765)) (node (lf 55528894341157) (lf 1153027620096835744) (lf 1062977070777794724) (lf 3506487)) (node (lf 483375) (lf 14966989007) (lf 7449927727) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 12483674284) (lf 16040845519) (lf 132507191861423)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607917) (lf 999917878962077846) (lf 1711436586065690716)) (node (node (lf 118208171532435) (lf 125359358771296) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 6376054815) (lf 3522833)) (node (lf 10773348927599370608644) (lf 1459212463857246212) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 123709085556881) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 8255135771) (lf 1153060609606910140)) (node (lf 18790645768) (lf 4094074925) (lf 1585320401457348688) (lf 3391773)) (node (lf 56628003282983) (lf 127008023044231) (lf 132506789404841) (lf 3244363))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 14430134419) (lf 2056419)) (node (node (lf 5704425491) (lf 136351656640566) (lf 5704425491) (lf 5704425491)) (lf 103915996995749) (lf 68725987057741) (lf 141303956250817)) (node (lf 6241624085) (lf 106115691372719) (lf 9445746397716005191888) (lf 3375401)) (node (lf 100617059360903) (lf 5436448781) (lf 68727060930605) (lf 3539285))) (node (node (node (lf 2751537157) (lf 100065222246416) (lf 2751537157) (lf 2751537157)) (lf 62126769446953) (lf 990910679573102740) (lf 17181909224)) (node (node (lf 116560313360516) (lf 1966192) (lf 116560313360516) (lf 116560313360516)) (lf 100617327796375) (lf 1135030266232520916) (lf 3326211)) (node (lf 123708011454623) (lf 106115691323553) (lf 1603336999258325028) (lf 3326257)) (node (lf 97318121824421) (lf 1695823) (lf 139104127393965) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 62128917192783) (lf 1974385)) (node (node (lf 113811198828687) (lf 98967321215016) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 136904298930391) (lf 14020088513050138345532)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026805) (lf 123710025195679) (lf 3277079)) (node (lf 99517145063557) (lf 125907840311429) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 5570224147) (lf 123157382692916) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 16846119067) (lf 210014909087838)) (node (lf 6107160603) (lf 106115557187765) (lf 193520556802128) (lf 3359007)) (node (lf 30239724199943) (lf 647245) (lf 136904835899561) (lf 3359055))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 1531274456545771540) (lf 1859763)) (node (node (lf 696341) (lf 117660629778496) (lf 696341) (lf 696341)) (lf 103366241173652) (lf 6241820749) (lf 1157563659344281792)) (node (lf 1279072875734794252) (lf 105015642808479) (lf 9445746396616225063072) (lf 3506473)) (node (lf 819750800968704134) (lf 7315628109) (lf 13429734148748914294828) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 117657408552976) (lf 92918464454789) (lf 92918464454789)) (lf 91882494582086001678942224) (lf 1540282755446358038) (lf 1024123)) (node (node (lf 5838659603) (lf 123159530176596) (lf 5838659603) (lf 5838659603)) (lf 100617260679318) (lf 6510338139) (lf 3514795)) (node (lf 123158188531856) (lf 141300197728433) (lf 130307766132901) (lf 3473717)) (node (lf 1044931881915957412) (lf 6375989319) (lf 1957999) (lf 3195235)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 53331750395921) (lf 1657386792662171728)) (node (node (lf 44533509398541) (lf 116559507521576) (lf 44533509398541) (lf 44533509398541)) (lf 8855234388183685070992) (lf 136354476007636) (lf 141304224768189)) (node (node (lf 963870386419851410) (lf 138553766936676) (lf 963870386419851410) (lf 963870386419851410)) (lf 68723570860085) (lf 122610245099679) (lf 3408153)) (node (lf 125905692565637) (lf 1630279) (lf 1071984270166999206) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (lf 11142328842871013425166) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 29140480991253) (lf 68725987057755) (lf 210014909087838)) (node (lf 102265185853586) (lf 139101174472885) (lf 123710025179297) (lf 3227941)) (node (lf 10847144912192706764806) (lf 1695949) (lf 1117020816129425576) (lf 3342673))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 119311307530389) (lf 3080313)) (node (node (lf 3556941829) (lf 131954281152576) (lf 3556941829) (lf 3556941829)) (lf 1499191) (lf 123709890978005) (lf 3162371)) (node (lf 1288081172555022350) (lf 175926223011888) (lf 15504023779) (lf 3244331)) (node (lf 26940786663461) (lf 15906513101) (lf 132507057823949) (lf 3211615))) (node (node (node (lf 3020038157) (lf 98966650126366) (lf 3020038157) (lf 3020038157)) (lf 132503030849705) (lf 122610110881991) (lf 1007675)) (node (node (lf 3691175943) (lf 136353669906516) (lf 3691175943) (lf 3691175943)) (lf 4094124083) (lf 53332690001951) (lf 3227913)) (node (lf 29139809902597) (lf 1153027620231151776) (lf 1062977070778040484) (lf 3408183)) (node (lf 1044931881915941000) (lf 7449731087) (lf 7584211023) (lf 3424613)))) (node (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 15906250925) (lf 132506252353743) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 6376087635) (lf 141304224653501)) (node (node (lf 153933104447496) (lf 136355548954736) (lf 153933104447496) (lf 153933104447496)) (lf 68723839311925) (lf 1008928926440472734) (lf 3522841)) (node (lf 1026915284316102788) (lf 1468229558850871302) (lf 132506789404901) (lf 3293511))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 14430150867) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125460) (lf 8389369947) (lf 141304224686305)) (node (lf 6241345557) (lf 1135012671898730668) (lf 123709890961569) (lf 3227943)) (node (lf 127005338443943) (lf 1679437) (lf 68727060930661) (lf 3391829))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 990910679573217476) (lf 3080313)) (node (node (lf 117110136283269) (lf 1753174) (lf 117110136283269) (lf 117110136283269)) (lf 170427993604118) (lf 139103322218709) (lf 3252619)) (node (lf 8191210140627843072142) (lf 21475369008) (lf 55531981545509) (lf 3522863)) (node (lf 1333091880732508196) (lf 15906611405) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 112711552835717) (lf 116558836432926) (lf 112711552835717) (lf 112711552835717)) (lf 106114751766697) (lf 118211661586583) (lf 16846119099)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 6376087639) (lf 3195149)) (node (lf 55528357404677) (lf 1613893) (lf 1892455) (lf 3522871)) (node (lf 163831125229612) (lf 16040730831) (lf 7449731119) (lf 3359079))))) (node (node (node (node (node (lf 141838207991812) (lf 3539303) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 16040714383) (lf 131407143362735)) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 999917328870719638) (lf 1711436586065690684)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 6375989279) (lf 3522835)) (node (lf 99517413531813) (lf 1459221259950268420) (lf 1612345298024710182) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 132506252353681) (lf 141303419347121)) (node (node (lf 7674638256168252833928) (lf 1474612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 14967087323) (lf 1153060609606779068)) (node (lf 1269787) (lf 68723570810925) (lf 193520556818524) (lf 3440925)) (node (lf 30239321546759) (lf 117661570228358) (lf 136904835915945) (lf 3260747))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1744981) (lf 2056403)) (node (node (lf 3556941843) (lf 138550679928886) (lf 3556941843) (lf 3556941843)) (lf 99517816152213) (lf 6510321741) (lf 141303956119745)) (node (lf 1279072873453092876) (lf 106115691372703) (lf 9445746397716005191840) (lf 3408169)) (node (lf 127005875364007) (lf 6241755205) (lf 62129722466349) (lf 3359063))) (node (node (node (lf 2751602697) (lf 105562780467216) (lf 2751602697) (lf 2751602697)) (lf 62125695639569) (lf 1761367) (lf 17181909208)) (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1135030266232520908) (lf 3350935)) (node (lf 123708011454609) (lf 141300197744817) (lf 13134568224772871192612) (lf 3375413)) (node (lf 97318121824393) (lf 5436465223) (lf 1080994217999302828) (lf 3514795)))) (node (node (node (node (lf 9798992004) (lf 3309933) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 53331750412305) (lf 62129856946225)) (node (node (lf 927837190414786694) (lf 100066832859176) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 136904298930389) (lf 1711436585126035516)) (node (node (lf 118209782145159) (lf 126459138850916) (lf 118209782145159) (lf 118209782145159)) (lf 4362575931) (lf 123710025162959) (lf 3293463)) (node (lf 125906229469349) (lf 125908377182341) (lf 127008828350631) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 82814444134824463330082835) (lf 125356405981236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598330101906) (lf 9224371956933029675162) (lf 25636585582)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 123710025212121) (lf 3522847)) (node (lf 56628540203047) (lf 745549) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 1531270608053633044) (lf 1728691)) (node (node (lf 3556941829) (lf 123158187999296) (lf 3556941829) (lf 3556941829)) (lf 99517749035156) (lf 8389369941) (lf 1157563659344150720)) (node (lf 1302559) (lf 864796144299262110) (lf 1859683) (lf 3522857)) (node (lf 1035923583082487942) (lf 7315496973) (lf 13429788193594314162220) (lf 3490135))) (node (node (node (lf 79174032212100) (lf 131951059927056) (lf 79174032212100) (lf 79174032212100)) (lf 91882494649641645491191824) (lf 1540278906820018198) (lf 8389615707)) (node (node (lf 2080563207) (lf 125358553464916) (lf 2080563207) (lf 2080563207)) (lf 104465886920854) (lf 53332690034719) (lf 3547567)) (node (lf 1351717) (lf 141300197728417) (lf 128108474179749) (lf 3506485)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 7584211047) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 62128917192721) (lf 1657386792662171696)) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 6376104027) (lf 139105067180253)) (node (node (lf 963870386419851398) (lf 131956831289446) (lf 963870386419851398) (lf 963870386419851398)) (lf 8389107771) (lf 122609976598687) (lf 3424537)) (node (lf 125906229436549) (lf 56630687948871) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 5839151123) (lf 1007715)) (node (node (lf 10403111059) (lf 1490998) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 6510321755) (lf 141304224751857)) (node (lf 119857371898002) (lf 139101174472877) (lf 141302345490593) (lf 3309861)) (node (lf 10847144912193109417990) (lf 1794253) (lf 1117024664621465768) (lf 3162451))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 121510599237829) (lf 3080313)) (node (node (lf 5704687637) (lf 136352327729216) (lf 5704687637) (lf 5704687637)) (lf 170427993702438) (lf 139103322218715) (lf 3187075)) (node (lf 88521357615255) (lf 175926223011888) (lf 15436906723) (lf 3309867)) (node (lf 22542605918217) (lf 14832738501) (lf 132507057823917) (lf 3293535))) (node (node (node (lf 5167521805) (lf 100066161770526) (lf 5167521805) (lf 5167521805)) (lf 106114751783057) (lf 122610110881943) (lf 8255135803)) (node (node (lf 5838659591) (lf 138552693194836) (lf 5838659591) (lf 5838659591)) (lf 8254890043) (lf 6510338127) (lf 3293449)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 1044961022799544484) (lf 3424567)) (node (lf 385069) (lf 100949364644900102929432590) (lf 7584210991) (lf 3457381)))) (node (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 123709085573265) (lf 141303419363565)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 8255168603) (lf 141304224522429)) (node (node (lf 18790662164) (lf 138554572243056) (lf 18790662164) (lf 18790662164)) (lf 4362575917) (lf 1843297) (lf 3244315)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 14698586323) (lf 811059)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 53332555767885) (lf 141304224686273)) (node (lf 6241624091) (lf 1135011022429913260) (lf 141302345474209) (lf 3260711)) (node (lf 100616656707719) (lf 5436448837) (lf 62129722662989) (lf 3424597))) (node (node (node (lf 1140924423) (lf 3539327) (lf 1140924423) (lf 1140924423)) (lf 62126769446957) (lf 990910679573217428) (lf 3080313)) (node (node (lf 98966046916740) (lf 1835104) (lf 98966046916740) (lf 98966046916740)) (lf 1396146124410372118) (lf 139103322218701) (lf 3260675)) (node (lf 8191210140077751713934) (lf 175926223011888) (lf 59930162274341) (lf 3178801)) (node (lf 1333088032240467976) (lf 14832738445) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 112161729912964) (lf 117658348077086) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 999917878962176198) (lf 138555311210682)) (node (node (lf 47832446984199) (lf 131955757547606) (lf 47832446984199) (lf 47832446984199)) (lf 16845873339) (lf 52232909938719) (lf 3244301)) (node (lf 55528894275589) (lf 55531042086981) (lf 61029808365639) (lf 3350935)) (node (lf 1433773) (lf 14966972615) (lf 13503521126143398363182) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c5c491c8390fc1 0x130408f8527124b 0xa8c175492781a6 0x24ae33686b09253) (w 0x112a496c42f08d9 0x1ac2497c6850c72 0x21243f949318c72 0x1bc43e384709267)) (q (w 0x24de09189358e26 0xa6449cc0d30579 0x24f642a87c69277 0x1c4c49fc8550ee5) (w 0xa6408f82d91283 0x24aa4a2c0d31287 0x2124423494789f6 0x1a144a5c7df1293))) (q (q (w 0x194003494d8a4e 0x68c16b494f80c2 0x1cc43aa818303fa 0x1b5436d86d70dba) (w 0x9240474951800e 0x254e32685948493 0x1aba4aac0f9023d 0x21405049578bde)) (q (w 0x4d2042c3bb00fe 0x24f438949598166 0xb624aec46d12b7 0x2586358895f8c76) (w 0x1bac37688590ef6 0x11b24b1c7cb0f9e 0xa6416c49658c82 0x25a6217844c92cf)))) (q (q (q (w 0x21144b5c85510a5 0x141434486b112db 0x258c236496f8cda 0x25c621780fd0a0a) (w 0x207a4b9c0cd0235 0x185434289759292 0x25e606582bc92ef 0x1cfa4bdc6410636)) (q (w 0x215c359473f902e 0x1aec35c88ce92fb 0x243436388d892ff 0xd24102497f92fe) (w 0x15442c149818686 0x1c9642487249307 0x196442988551065 0x1bac41b865a930b))) (q (q (w 0x1eea4c4c7e1130f 0x1c9a4c5c7c710aa 0x5344c6c76b1072 0x21243c142b98572) (w 0x264642187a2931f 0x264e42988550fb9 0x20a432149958a56 0x214c35848298de2)) (q (w 0x26663c089978de2 0x1f324cdc8390ed5 0x1d9a3e6c803104a 0x21243de499d927e) (w 0x1f924d0c7df133f 0x26963c489a38fce 0x269e1aa898f0ed1 0x14a642e89a30a51))))) (q (q (q (q (w 0xbe625282f9025d 0x1efa252c66d0d59 0x114439389a99072 0x1dbc15f4451829a) (w 0x1ab24d5c7c30dda 0x26be23589ad8c72 0x14b24d8c6ed10b9 0x26ce3de86e90fbe)) (q (w 0x1ba44dac8350cb5 0x113c4dcc7bd136f 0x19b435749bb885e 0x26fe42a8780937b) (w 0xd744c3c9870f09 0x270e3c0835c9383 0x1abc4e2c8530de2 0x272642a8844938f))) (q (q (w 0xb5c4e5c93f0f01 0xb0a4e7c35d139b 0xd561aa87851336 0x8124e8c1870409) (w 0x26dc3b449d384fa 0x544dbc299057e 0x8c416b49d5802e 0x2766145837a93af)) (q (w 0xafa4edc77305ad 0x215440e49dd8532 0x1aba4efc7fd103b 0x174c35549e18c76) (w 0x1b8e371870e93c7 0x1ea2387c6ed0e51 0x7f41d987570fb2 0x279633388e68e53)))) (q (q (q (w 0x279e06d82a70599 0x26ba4f4c0db001d 0x1a9a4d7c3f107ea 0x1b9c3ac49eb866a) (w 0x212441a475983fa 0x24c423549ed8ed2 0xd1c0df82ee93df 0x27ce15582ea93e3)) (q (w 0x8124fac63f0ac9 0x20c438549f78cf6 0x27e62f786b28e17 0x1c424fdc2a30599) (w 0x85c10247118dce 0x27fe424876893fb 0x1dba500c5d90d55 0x113a501c7c30fce))) (q (q (w 0x20943e04a059356 0x281e2b2844f0fee 0xbba504c1c10b31 0x26fc4294a0b8372) (w 0x28364e286b2937f 0x1f0a4d9c9b308a5 0x14dc3534a0f8fce 0x284e2dd86aa9423)) (q (w 0x28563c28839106d 0x1ff250bc99f1069 0x19cc3584a1990aa 0x287632782ec9437) (w 0x12ba50fc63b0d61 0x137c2a24a218cf2 0x2896320844e9447 0x214a3abc75703f9)))))) (q (q (q (q (q (w 0x289e357881d903a 0xeea514c6c90c65 0x18ec15f4a2b87ae 0x214c3b48a2d8d62) (w 0x1e043c186f10dd2 0x61c0fa4a2f86ba 0x27144ab4a3184fa 0x28ce498846c938b)) (q (w 0x28d637887c710a6 0x13cc2958a378fba 0x28ee4e583589473 0xaf451ec99b1095) (w 0x32c26483290d12 0x290614c866d147f 0x1a22521c8391095 0x3744f44a45947a))) (q (q (w 0xd52523c8a713d3 0x19a21aac17704ca 0x1e0c1ac4a498b1a 0x29363b486e91497) (w 0x13243444a4f857a 0x294e336868894a3 0x19fa52ac66d0d0d 0x1ac252bc2030956)) (q (w 0x18ec2408a5989d2 0x214c16e82d701ce 0xd743c086f10ee6 0x276e37889da94b7) (w 0x1e041ac4a5d8ece 0x29864c7884694bf 0x21243a34a6386b2 0x20e43c24a658ed2)))) (q (q (q (w 0xf642f44a678e92 0x19f633e865094d3 0xaf2535c4f308d5 0x2c40074a6d8c82) (w 0x117c240803514df 0x10f425484ab08ba 0xecc4c8881294e3 0x21643e789ee94e7)) (q (w 0x1ddc3bd86eb0dda 0x1f2a4f7c4f305ae 0x29d642c87cb9072 0x18ec32086b108d6) (w 0xd7a4f7c4f313de 0x20e43bb4a778636 0xb5c53cc8590eef 0x20c436d4a7b8d62))) (q (q (w 0x15dc11185e894fb 0x88c0fa4a7f8ae6 0x812540c5e9043a 0x20e43a44a838672) (w 0x2a0a410c821150b 0x2a261668a878662 0xecc0038a7d0f49 0x2a2e181867e94fb)) (q (w 0x2a36155865105d6 0x14b4547c94b0d11 0x2a4e4e882ce9523 0xaea54ac38f14fd) (w 0x211c3434a978532 0x2a6e41887a49533 0x14b254ec2a3059d 0xa941024a9f8986))))) (q (q (q (q (w 0x2a8e2ef85749543 0xb32552c67b0ca1 0x18fc16b4aa78616 0x2aae14c82d69553) (w 0x1ac2556c1770ac9 0x1b9c3724aaf9326 0x1b9e15380bc8dcb 0x15dc10e862714d1)) (q (w 0x29a60c7857503ea 0xa9432882ff0595 0x2ac60fa8281040a 0x112c559c64105ad) (w 0x112c31e8560956b 0x1fce37487bd0fe6 0xb341a5821f0409 0x2ade1518929059e))) (q (q (w 0x1f3a55cc5ff0d5d 0x2af63bd8abb8fce 0x77255fc4f30a4d 0xaa41024ac182ee) (w 0x1bc43ee85269587 0x1a12562c46b0f8e 0x18f42274ac78cda 0x2b2e33c86509593)) (q (w 0x2b3626180d70899 0x14b2567c1770ad1 0x26941ac494b9296 0x26842934ad18a4e) (w 0x2a3e547852695a7 0xd7256ac48b0cc5 0x29843434ad784ca 0x2b6e18e835f15b3)))) (q (q (q (w 0xe544f7c9ef116d 0x9944494add8342 0x2b86264852695bf 0x1ba454c4ae38fba) (w 0x1c76377871c9533 0x2b6a572c299147d 0x48a573c2650b7a 0x105c2954ae981ce)) (q (w 0x2bb62c6866495d7 0x114c577c9a91095 0x15dc2dd837d0d0a 0x18e42264af18aea) (w 0x212c3e18af38d12 0x1dac3b786eb0dda 0x1d563aa81fc8ed7 0x1f0e00386db0dba))) (q (q (w 0x2bd636e86db000d 0x190437587bf0899 0x1dac34482bd1096 0x8fc11b837295ef) (w 0x2bee320844c95f3 0x2bf63b487bd057e 0xdda57fc1a103bd 0x2bda580c23f046e)) (q (w 0x2c0e069866d0652 0x18b431983d50bd5 0x2b162798ac4960b 0x2392583c51f0921) (w 0x2392584c8e10b7a 0x2c2e44988c915ae 0x21fa586c0670245 0x2ad2587c4f309f6))))))) (q (q (q (q (q (q (w 0x1bc437587730f7e 0xe4255ac8451096 0x18bc01b8b1187a2 0x110c33e4b138aea) (w 0x81458ac3bb0cfb 0x2bda58bc5d70baa 0x229c58cc0d3063a 0x16ec3174b1b8982)) (q (w 0x2c7629686850816 0x1ba437587df1096 0x2c7e26087bd0f7e 0x13043ee88451639) (w 0x204c42186d89643 0x3d427b85ff000e 0x2c8e16e86b10d5e 0x211c592c3c90d09))) (q (q (w 0x1e0c3d286e90766 0x1b6c276835d0dba 0x1abc358822f0bfa 0x3444298b23000e) (w 0x2c7c590844d0de2 0x3d430684c10cda 0xb5c32082dd01d6 0x1a2405f8aa69647)) (q (w 0x1ef442388a7089a 0x9341ae87830dd2 0xb5c14b86411646 0x1a041a986d10342) (w 0x19b42608b190a3e 0x2c84126835c954f 0x7044494b238f02 0x157c45b81dd164f)))) (q (q (q (w 0x1e8436b88090b9a 0xf2427684f70766 0x1a2434285270642 0x1bb442387490fca) (w 0x1e143c486e90dd6 0x19b40d0835d0f06 0x1f9458e4b298982 0x1e2437486ed108e)) (q (w 0xd6258ec4c10f06 0x93458e8b2b8646 0x1bc43b98aa71652 0x1b44306857d1646) (w 0x19b428f868106a6 0x2c7656182ea954f 0x16345534b23838e 0x2c9c45b4aa78b22))) (q (q (w 0x2c8c1708b169653 0x228a596c5d7038e 0x81422982a501a6 0x189c2eb8b17163e) (w 0x7945894b178982 0x6f458b85730aea 0x2c4c2b94b17888e 0x2c7c06684529627)) (q (w 0x2c5c0e68237165f 0x163c2c8858d00b2 0x2c5e260839f0cda 0x2c4c11b81e50399) (w 0x2ad434285bb0aea 0x163402c81a1162e 0x111c336858f0b22 0x1a041a986d10982))))) (q (q (q (q (w 0xedc5464ab58a3e 0x15d401b800f0722 0x2ad45968a8d8ae6 0x164334847908e6) (w 0x111c1cf858f0b1a 0x147c34083530da2 0x27ec4534ab5954e 0x211c344830b1627)) (q (w 0x34c29687df0dd2 0x2c7c31784530816 0xc0c1024b178982 0x66c15186511252) (w 0x2cb605f84528337 0x2c5e2608b1f162e 0xb2a0cdc2170335 0xc744534b318546))) (q (q (w 0x1efc375884b0d12 0x1d22599c4c108a6 0x34c45349239246 0x2cce10c8b311666) (w 0xaa459ac3030ca1 0x2cde0e382051646 0x11cc58b819b1666 0x163c2c8858d08f2)) (q (w 0x1d3a0cdc1c70382 0x1bbc3be474f8dde 0x2c5e3368b1a8efb 0x79e0f281e71561) (w 0x2cba558c2a7001d 0x19b40de84c103ce 0x1dcc16b88b683cf 0x2c8422586f10c82)))) (q (q (q (w 0x79c0e68237163e 0x2c5c33484730336 0x16442c680590342 0x1b44260866d0b1e) (w 0x2a9c28f868106a6 0x6f4102419b956a 0x2c6e2b088be83cf 0x2adc3288303069d)) (q (w 0x2c6c0e382a31252 0x163c2c6866908f2 0x2c6c2b088ae9637 0x2fc3b987f505ae) (w 0x1bac216863d0c82 0x212c22584530de2 0x189c3428b1f1642 0x2ad458c819b0b76))) (q (q (w 0x147c1a986d1154e 0x1a042c8858d0342 0x66e260866d15da 0x19a423c84731519) (w 0x2a9e30786ae951b 0x277255ac17711c1 0x1bbc3b84b1b81a6 0x1dc61c188e08ddf)) (q (w 0x2c0e2608b03114d 0x1a1258fc0cd0249 0xf641c84b218b76 0x15dc599c02b165f) (w 0x2ce60c78a690aea 0x19fc1018a8d0399 0x111415383b70ca2 0x15d401b800f0722)))))) (q (q (q (q (q (w 0x57a546c0590ae6 0x1b144a38879020a 0x19fc1db84ad14fe 0x80c120823f14ae) (w 0x2cda52bc681039a 0xa9c3288a57020e 0x64c0cb800f088a 0x1b144644a578aee)) (q (w 0x7340ff85e9166f 0xf6422980bf153a 0x1efc52b837d0ae2 0x212c37886eb10a6) (w 0x16ec59c8685108a 0x111c2c7858d00b2 0x19b457684c10d02 0x2a3252bcb030336))) (q (q (w 0x2c0c52b8575031e 0x1a04223858f0b1a 0x2a360698afc94af 0x114c0b7837d0aed) (w 0x2a3606987bd151a 0x18ec57ec76b0579 0x2c6418e80d31607 0x1a14577844c9633)) (q (w 0x113431c86849673 0x2ce259dc7bb108a 0x158259ec63b0c82 0x2c243424b3f8c6e) (w 0x2d063df86eb1096 0x1e941d94b438982 0x1b6c2fa86dd168b 0x4940ed894f0c2e)))) (q (q (q (w 0x1c5440f87f50ac6 0x211c42586e90dd6 0x2394584837f0d0a 0x10c431e845311c2) (w 0x19b45a1844d0866 0x8125a1c8930982 0x3d416f4b47865a 0x1e9436e86db000e)) (q (w 0x103427684330766 0x1efc2968527089a 0x1dcc37486eb0fbe 0x1a1437888471096) (w 0x2c241bf8b3b167a 0x6843b888e111ca 0x114a16fc66d0982 0x70445b82df1682))) (q (q (w 0x19b40cd8b371686 0x33452b8aed0982 0xb340c68ab08337 0xbfc54942df85a6) (w 0x18e434447bf8c92 0x1ef4423844b14af 0x20944114a938dd2 0x1874558c7e31047)) (q (w 0x212438a4b3b8a5a 0x9945604b3d8ed2 0x224c47288a711c2 0x2d0e51282be9683) (w 0x239445b826514b5 0x3342264a5b9126 0x22dc4e68b0a9693 0x1bac3a481dc939b))))) (q (q (q (q (w 0x2d2e0d0835d0f0a 0x2324449826502de 0xcc1664b4d8d76 0x2d460148070969f) (w 0xb325a6cb4d15d9 0x2d344724b53843e 0x8125a6caed0d6e 0x2a960c382a7154a)) (q (w 0x229c14c8a5d1635 0x2a9452ec1a1116e 0x5bc2c78059001e 0x2972552c1bd0382) (w 0x2d340e08aa5031a 0x16340b7866908e6 0x2a9606982be94bb 0x19925a6c0f11289))) (q (q (w 0x1aec3324b558d6e 0x199435b88e496af 0x1a543284b598b1a 0x273c45b46958596) (w 0x9c0fa4b5b8342 0x2a0c5ad82df049a 0xa9400780591192 0x16434a8297054e)) (q (w 0x22dc55588a69507 0x49438986f10ee6 0xc040af4b5b819a 0xc0633d8651060a) (w 0x9fc0fa805d16b5 0x7d412689ce84ff 0xab4007806d116e 0x81433d8651052e)))) (q (q (q (w 0x163c2c681a104fe 0x21a402c81bd0382 0x7040de8a831192 0x229a13fc58d0b1e) (w 0x9a445b89cf0532 0x11cc54188c904fe 0x7042c781a10cd2 0x9fe2c68b57037a)) (q (w 0x1b5436b86f300d1 0x287c16b42ad800e 0x2a0e3b988530de7 0x14ac3ee8b5b8de2) (w 0x2d7e20b886896bb 0x19945ac8a5d04fd 0x1b6c4a7427f8b1a 0xecc3d281e10dba))) (q (q (w 0x1ac41de84ed09ee 0x19e442987490776 0x1e1432886f10dd6 0xa5c31d82a10f02) (w 0x183445b89cd1616 0x1b6e44988c904ca 0xd5236ec5e10ae9 0x253e47087a58636)) (q (w 0x229c36e89cd81a6 0x1b6c0e382051252 0x224c46481a10602 0x229c06987a48603) (w 0x224c02c81cd1252 0x80c09d46db91c2 0x110c1dd8aa30db6 0x163c0af8301088a)))))))) (q (q (q (q (q (q (q (w 0x2d5c4648a5d073e 0x2a32180c58d04fe 0xd7c47087831092 0x34c261831b06aa) (w 0x9040e68929114e 0x9942c780590602 0x224c2c68b571192 0x43452d430184fe)) (q (w 0x11f60d0847908fa 0x11cc36e86951681 0x199433482050e92 0x1e14170834b0dd6) (w 0x68411f835d039a 0x273445342e180b2 0x296c1dd89291546 0xc0423a847b0a2a))) (q (q (w 0x163c0d0847d05c2 0x9943068a5d073e 0x224c2c68b571192 0x3c416e42e184fe) (w 0x11d626185268603 0xd743c486ed0fca 0x994170887b09f6 0x16344498b571192)) (q (w 0x2504091427f84fe 0x9fc5ac42e185ba 0x11f64cf871484ff 0x1b540034695889e) (w 0x130c22946d58dae 0x66c13f88e88daf 0x1ba43de844c8337 0x130c226427f8e2a)))) (q (q (q (w 0x1bae412874a8db7 0x256c23747498e32 0x1d2e21780f912aa 0x1e963e789b10d59) (w 0x47a3e7c4f30d61 0x19a24d8c44d08fa 0x111c2c6851f0922 0x1e0c56b419b8336)) (q (w 0x1ba44238a52939b 0x29761ac8a5b8f06 0xdc2546c0f50245 0x20e438b4b4182c2) (w 0x47c5acc7850e2f 0x47a5b1c35d16c3 0x263c3de4b65817e 0x2d9e0798876931f))) (q (q (w 0x29da5b4c0cb0249 0x237253bc89304ca 0x2db646d8b6b8916 0x236a5b7c29905b5) (w 0x24c45354b718336 0x13cc3e3c7c710a6 0x5160a2852690a7 0xf5c5b9c4d90775)) (q (w 0x2dca5bac46108be 0x10f42404b7389c2 0x13cc5b58a4896ef 0x29de3c08a7696f3) (w 0xe5453b86f10f8d 0x23223e3c1c1114e 0x1f1c4724a778d76 0x1adc24588dd14ee))))) (q (q (q (q (w 0x19a45768b7116f2 0x184429547c78b1a 0xd6418d88a696f7 0x22dc54186f10f02) (w 0x1aec46481a116f2 0x1f1e57687c716e2 0x2a0e0de8a8705bd 0xe9c245843d16e9)) (q (w 0x7341518a8895db 0x2a240e389ee9513 0xe54576839f11ba 0x1f1c02c89e90342) (w 0x224a4f7c1d316e2 0x1f1c4f489ef1506 0x3a3e3c05916e2 0x193c15384630056))) (q (q (w 0x61c10c82cf03ea 0x3a4f7c9e905be 0xb3c328818d0882 0x139c4f78aa113d2) (w 0x122c1d383b50772 0x6f416f86690f7e 0x1644f4858f0b1a 0x27be1c7857685bf)) (q (w 0x2a0e0e38add11b9 0x3a524c48b1491 0x29245414a89806e 0x2a865ac81229507) (w 0x1e0456ec35f1191 0x93446e88530de2 0x3c0cb85eb0c5e 0xbfc32886d10882)))) (q (q (q (w 0xed41fc8205065a 0x87c245830b074e 0x2a743328669059a 0xb7c54181cd0546) (w 0x16428f839513d2 0x1f1c2c785910b1a 0x1bb43f28abe85bf 0x66c16f88da8b1f)) (q (w 0xb7e26486848337 0xb6a2f5c0cf0249 0x1202376c6f10ee6 0x18ec34446f189d2) (w 0x1da442382bd0ee7 0x3cc43d46e98dd2 0x28fc3208ac48ed3 0x23a23f2c66d0992))) (q (q (w 0x1f9446e47c78f8e 0x1f1e3e3839f072a 0x19423f2c4f3112d 0x229a423c4410556) (w 0x22420cdc19b0f8e 0x29723e3c8b50382 0x28fe26488538646 0x2dc40cd8a49074d)) (q (w 0x1f7455f419b80b2 0x19b43454a498992 0x1d12541c5bb0d17 0x35c57e4ac590aa) (w 0x2cc0ac4afd8652 0x13241948a8e96b3 0x13ec5bac66d16e3 0x2df62de868496f3)))))) (q (q (q (q (q (w 0xc1e18383050ca1 0x2dfe2e283270d0d 0x26461d989910fa9 0x11ba047c241011d) (w 0xccc5a34abd957a 0x2e0610f833c968f 0x2e0e0ff82030679 0xb725c2c98f06b9)) (q (w 0x47a4e5c35d1396 0xf642ba4b879282 0x2e2e1be84649713 0x7825c6c0cd0e95) (w 0x1d3c0ee48219042 0x2d865b0835e971f 0xd7a5c8c43d08c1 0x133c57e4b938646))) (q (q (w 0x2e5628286b095fb 0x2e5e19484cf15ed 0xafc5ccc63f0ac5 0x2e7657786889737) (w 0xca406b84cf12d2 0x2e862458668973f 0x185a5d1c39f0921 0x18f42c14a27944e)) (q (w 0x9dc5a34ba588de 0x25a25d3c37906ea 0xb2a4b4c0cd099e 0x3825d4c6a50ada) (w 0x12343334bab8162 0x192410b82ca975b 0x4725d7c21d0d4a 0x2e742264bb192b6)))) (q (q (q (w 0x19b45d9c4cf173b 0x2ede04380a4976b 0x11325dcc5ef0d59 0x20e442c4bbb899e) (w 0x2efe2478666977b 0x168c5e0c6c30cc9 0x7fc100834e9787 0x167c2aa8596978b)) (q (w 0x2c0048112978f 0x2f2e3638bac9793 0xcf25e6ca430fe9 0x143c23f433d85f6) (w 0xa8c5a78b30979f 0x110c285847e969f 0x41c222848297a3 0x2f56083800e97a7))) (q (q (w 0x14d624385350905 0x15845ebc6370d09 0x2f6e0668bb497b3 0x262e496898b0899) (w 0x4725eec06710d1 0x27243fe427f84fe 0x15442de85850d0e 0x1e4642187909393)) (q (w 0x6741654bdf8f5e 0x1ffa5f0c201054a 0x1641764be39092 0x10043044be580ae) (w 0x17e42fd872897cf 0x2fae2aa859497d3 0x272633685ef1391 0x160a5f6c5051255))))) (q (q (q (q (w 0x17bc30b4bef8bde 0x2fce31b858297e3 0x1fd2577caef0d19 0x2ef440047f59072) (w 0xdec1428980977b 0x20944014bf586ea 0x161c5f187bc9007 0x2f8e288854a8f7b)) (q (w 0x2fde20e850f0a95 0x1a1a3fecac50ff9 0xe542cd4ac58b7a 0xbb25fdc5ed17f3) (w 0xbb25fec4830b1a 0x1fda5ffc1a101ce 0x167c33447f7904a 0xb3417d8b809803))) (q (q (w 0x8dc1bc4b81859e 0xccc5a389811807 0xdec1418980980b 0x21c1254c0786ea) (w 0x2d1c602898104ee 0xb32125cc070666 0xa141024c058c92 0xdd41bd8341068a)) (q (w 0x302e0e382e89813 0x19543448a43106d 0x20ca521c66d106f 0x133c5214c0d927a) (w 0x30461ca8586981f 0x10bc32a8c0d08d9 0x30561a082049827 0x24aa60bca751259)))) (q (q (q (w 0x14f42404c19930a 0x2dde2448b769837 0x3076013802905a5 0x10bc32a8a170899) (w 0x307e2e986a4942f 0x308647985ef11e1 0x308e478842f11f9 0x165a4fec23913f9)) (q (w 0xa944fe4c25809a 0x309e1bd82cd05a6 0x1872606cc0d0ca9 0x2eda614c68512ea) (w 0x19341654c2b86da 0x30be32682ce985b 0x1fa618c3d50a99 0x1b940034c3387c2))) (q (q (w 0x30a63368c288dcb 0xbb261ac279168d 0xd145a34c378396 0x30ee1bd83791873) (w 0xd3a3ffc7ff0b09 0x133c344434f85f6 0x30fe0cb82ce987b 0xbb2620c24305d1)) (q (w 0x310e1518929047e 0x1612622c67b040a 0x20cc32a4c478aa2 0x24a4621834e9893) (w 0x2d4e5a982ce869f 0x312e132826310dd 0x25be19184cf12dd 0xd6c3c5c78d0f15))))))) (q (q (q (q (q (q (w 0x8dc1774c4d90be 0x31462a88586989f 0x314e2dd866b0d49 0xa4a62ac66b0d51) (w 0x2adc1a74c57842e 0x316615182cd1886 0x199a62dc2230d55 0x99c4794c5d8d8e)) (q (w 0x14404e4c5f90d6 0x10bc5da4c618096 0x99c4344c63819a 0x3408a4c6591ca) (w 0x26041bc4115822e 0x24070411782ca 0x1541744c67801a 0x31ae5de86b298d3))) (q (q (w 0x117a400c8391001 0xcbc1024c6d89ba 0x35c5dd4c6f866e 0x7fc101833e98e3) (w 0x31ce2aa8592867f 0x313e1a28c4f06f1 0x2e7a4c5c42f1315 0x99c46a4b9f8cda)) (q (w 0x1e34397486790ce 0x31d6191891a8e5f 0x1e4a63bc32311d1 0x2a6e1c383b31536) (w 0x302263cc5bd0b86 0xdea61dcc3b186a 0x15e263dc333050a 0x31fe3518c7d8c8a)))) (q (q (q (w 0x309e19a8c2706e9 0x672640c9f70d4d 0x922641c02f0442 0x1440474249880e) (w 0x27c608489f0811f 0x2e5a5d7c339175d 0x5846034b9781ae 0x26be28189ae980f)) (q (w 0x2ada125c1610495 0x1b840034ab79886 0x1b6636c80068dc3 0x2ba003c6df000d) (w 0x1d440fe40af8e0e 0x7f63a981fc8dbf 0x8d2383c75b0469 0x1e841d942358eba))) (q (q (w 0x1d4e3d183b28ea3 0xeca3adc7a70765 0x1eac1d9475d8f52 0xfde3d683f68767) (w 0x10ea3d0c7b90875 0x1fbc2a9443b8f6e 0x1e9e3f685528f47 0x190a2a9c7eb0aa5)) (q (w 0x20b432147a99056 0x190e41786428f57 0xfda396c8550e59 0x21243d443f790aa) (w 0x1c1e41287068f53 0x1c6a3d5c8390f55 0x1e34395471b8fce 0x1c163c687048e57))))) (q (q (q (q (w 0x8d2057c78d015d 0x210436f42358f1a 0x1d4642087508dbf 0x154a21dc8410875) (w 0x210c37e45539082 0x1cce42187328dfb 0x1b623c6c8431015 0x210c0fe46d99086)) (q (w 0x1d4e421875283fb 0x1bd23d3c8430f4d 0x20c439a46f59062 0x1cf6418873c8e6b) (w 0x1e6a3c9c8310f25 0x205c003479b9062 0x1d6e40b875a800f 0x1c0237bc7d90ded))) (q (q (w 0x1f643ca47018fb2 0x1e763ec879c8f2b 0x1f5a3d6c7d90f65 0x1f6437047b38fb2) (w 0x1d763ec875c8dc3 0x1d0a39cc77f0e71 0x1dfc37c47438efe 0x1d963bf87648df3)) (q (w 0x29a23bfcb2305dd 0x2404247b78b5a 0x1ee60bb8b9a810b 0xaea3ebc98706bd) (w 0x1f0a3ecc17713ea 0x5d43f3c29d0536 0x6723f5c2c3057a 0x1fb61678b530052)))) (q (q (q (w 0x1f664ff89330fb1 0x1e0c3f7c9330ac5 0x16f4573835f0c6e 0x1ba43c1480b82ee) (w 0x1fd45cc82ba902f 0x1a1c428884b0dde 0x165a3fac1770b7a 0x1df416c48258382)) (q (w 0x1a9a416c85f1057 0x1a12417c5e7044a 0x25240a88ac5027e 0x2fb442f88570e5e) (w 0x4fe2de866d0a0a 0x20c632b89ed0579 0x28541ac48398532 0xf2439448418cb2))) (q (q (w 0x210e2b18565041a 0xb3a424c2691381 0x6fc0074855831a 0x20bc35149ed943a) (w 0x27d620e8544905f 0x1db450ac7f70ac5 0x1fd415d863714d3 0x3052573c5bd02ee)) (q (w 0xdec1ba82770506 0x2e6e1a283789647 0x30565918c6f04ee 0x118a642c4b10a4d) (w 0xc744054c8786fa 0x18ec573480b84ca 0x318417647f58fea 0x17b43574ae7821e)))))) (q (q (q (q (q (w 0x322601982ca98c3 0x8145f0cbe1054a 0xdec1ba8baf0472 0x1e3c1c24c8b984e) (w 0x15843a88179191b 0x13142068c8f8ac6 0x187431b866f0982 0x25244118ac50d1e)) (q (w 0xd7c3c187871266 0x158a648c2650b7a 0x2f5e499894917ae 0x324e219843114f9) (w 0x232264acb9905b1 0x11f42294c97866a 0x130c06681251933 0x16fc2098b3a9937))) (q (q (w 0xb4c0b785649677 0x114c22580bf0c7a 0x327e11185e6993b 0x32764cf89331939) (w 0xaf2650c0611925 0x328e4ff899f144a 0x1aac353821d13ed 0x2bde5818af693ef)) (q (w 0x1f0a581c48b0ccd 0x322a652c1a50356 0x88c0ce4c8b866a 0x192416582cd0066) (w 0xb32653c6ab0d4e 0x8125f0c2a517c2 0x2bd2141c28304ee 0x18443594ca981d6)))) (q (q (q (w 0x21f4655c4fb0a56 0x32be2768a1a995b 0x32c620684130765 0x187427b85bf0765) (w 0x1b946578cb10a56 0x47c032806101d6 0x1b946584cb3824a 0x32de2df8614996b)) (q (w 0xb7265cc6470905 0x19d43ac4cbb83b2 0x32bc3088cb10d5e 0x32fe0648124997b) (w 0x3ac0ec8cc195ea 0xa7c16c82d701ea 0x131c3ae8b450eae 0x33160d48c469987))) (q (q (w 0x382277c4ef0a4d 0x3ac53e4cc7806a 0x332e07889609993 0x1652666c66b0d4d) (w 0x7542b1854f0b72 0x1f0a667c1d30342 0x77c16b8179053e 0x17b43078cce99a3)) (q (w 0x314c3574ccf8c1a 0x333c4784c538c2a 0x158a667c8ef0352 0x3ac31f8cd103b6) (w 0x333c16e82d701ea 0x96c12888ef0c1e 0x3346132835e999f 0x1c3608080070e19))))) (q (q (q (q (w 0x78406880c50086 0x1d3c38e81250246 0x32860328ca099a7 0x130c0668125089a) (w 0x1d7440785d099ab 0x3366218844c99af 0x31466dc0f50dc9 0x3376092812301a2)) (q (w 0x337e07580c5023d 0x338603280610dc9 0xeca66eccdf19ba 0x14b429584bf09ee) (w 0x338e66e8cdf9962 0x13b465789930a4d 0x17d41d94ce58966 0x208c30e861b0b7e))) (q (q (w 0x33746718cb10fc6 0xa7c07582d899cf 0x69c0d187590dca 0x78c0f0817902e6) (w 0x33ae15082d899d3 0x33846744ced81d6 0xd1c1754ce199da 0xa8c677c10d19d3)) (q (w 0x33ce07786e499e3 0x48c66980d1018a 0x20ea669c71d024a 0x197e32f8cf58dd6) (w 0x12cc67bc4ed0a4d 0x7745ff811e99f3 0x284a5ffc16f017e 0x12cc2774cfb8962)))) (q (q (q (w 0x314074811e89df 0x25ac498844c99fb 0x149c3ef87dd133e 0xb62680c4b119ff) (w 0x24fc2268d038c82 0x47c38a8713133e 0x33f457a4d0581e2 0x32c4669806500c2)) (q (w 0x103438e84ef168a 0x1c5c6734cd38826 0x337a673cce50f0a 0x12fc59d4cdf99f2) (w 0x33de25b8cf69677 0xf6c03f4d079962 0x32c467088e09a13 0x20fc3a7877d195e))) (q (q (w 0x149a685c83312d6 0x343608f8151027a 0x1b92687c0f10245 0x7740f181a700ca) (w 0xecc6708cd70422 0x14ac25b84c707e6 0x342c30e861b0a5a 0x1d3c3be868119da)) (q (w 0x20f44d1883b1046 0xe12670c65d107e 0x342e2b0856302f2 0xb32688c4fb10f5) (w 0x2ffe1518b3117fe 0x1d3c5ff8ce1116d 0x338632e883f0e3a 0x2322689c0c1028d))))))))) (q (q (q (q (q (q (q (q (w 0x20fc3c58d1586ba 0x19ac52c4d178cba 0x30408f4d198902 0x1e2c1ae4d1b81d6) (w 0x347e27d86b29a3b 0x120c27480e712c1 0x37422f4d2188fe 0x338667088e69a47)) (q (w 0x2fba692c0c10dc1 0x10342964bef8aa2 0x2cee59d84c319aa 0x197441f878b15b9) (w 0x239c67083350616 0x335631d82d695bb 0x22da670c1a705b5 0x2b9c0074d2799e2))) (q (q (w 0x34a61a3837095cf 0x113420684131941 0x3286066852d024a 0x268c41f871d0986) (w 0x197441a899f107a 0x34b6209852c9a57 0x3bc0914d2f8986 0x33c44324d3180c2)) (q (w 0x1c746714d3382c2 0x20f44d18cf9107e 0x34ac46d4d358cba 0x32a607a8ca89a6f) (w 0x34e61268d29116d 0x320c01980db15cd 0x21841518b31059a 0x14ac27d8d3910ee)))) (q (q (q (w 0x268c133824d03a6 0x96c1288cbd107a 0x2b9e32e883312d6 0x21e269cccbd0a55) (w 0x9944644d3b821a 0x7640d38cc09a7b 0x2d143ac829f05ae 0x330a660c4c70766)) (q (w 0x1c743be825b04a2 0x13dc2968497107e 0x197441e89a30a56 0x25ac12d8251197a) (w 0x2b9c661c65d1066 0x33042964ae79a7a 0x34a445d8d1b197a 0x33dc27b84fb10fe))) (q (q (w 0x96c128824d1a72 0x25ac41f871d0efa 0x197441e89a31066 0x2b745738265119a) (w 0x34442954ae79a6e 0x99c69e8d33197a 0x20cc4b5825b04a2 0x330c32e883d1346)) (q (w 0x330e07882d89983 0x21b40b08cab10fd 0x99c5738cc1119a 0x20cc4b58add04ca) (w 0x2b9e32e883d1346 0x2b7457383351a79 0x2fc2618cfe95bb 0x48c0648cda95cf))))) (q (q (q (q (w 0x2582655c1251a36 0x1f743be896192d6 0x2b744734cc18fd2 0x336e2608ac695bb) (w 0x2a7a688c5bd0ac1 0xdec6998cad197a 0x333c30a4a9f849a 0x23dc47785bd197a)) (q (w 0x1d3c3be8a9f1a6a 0x268c419896b107e 0x24cc41d8823107a 0x944133865d106a) (w 0x147c30686cb04b6 0x2a7e260852c8d97 0x23bc656c66d1589 0x1b2c1858d2b11ee))) (q (q (w 0x1b2e32e88351292 0x234446585bd19b5 0x20d44a486cb11b2 0x32c2365c2650cba) (w 0x19bc17b8cbd8eb2 0xbde34786850a5a 0x14aa365cadd0d95 0x33c44458cd309f6)) (q (w 0x337466f4ccf918e 0x20f44d1871d199e 0x3282667c65d107e 0x1c746678ca18982) (w 0x20d441e89a3133e 0x1974365883f15ba 0x18dc3378c8e999f 0x1874206841305be)))) (q (q (q (w 0x23dc47782df8b7a 0x20d44998949199e 0x20ec41186cb15ba 0x1c7459d4c8f8cba) (w 0x20f44d1899f122a 0x328432e883f106a 0x20f44d1899f0e3a 0x328632e883f106a)) (q (w 0x323c650835d1195 0x197441f878b0d96 0x184c29646cb95ba 0x23a417bc4c905ee) (w 0x268c4a4825104b6 0x2b7432e8835107a 0x252449982de8c27 0x197441d8823106a))) (q (q (w 0x323e338868885bf 0xb7c4704ca1862e 0x1b2c223861311d2 0x96c17b461395ba) (w 0x18e45a442f784a2 0xbdc16f84c10d0a 0x184c47d89030b7a 0x20f44cf89491346)) (q (w 0xb7e56e865d106a 0x239a17bc949158d 0x16f456342df85be 0x1b2e0878bd48c27) (w 0x1aca56ec22f0d5d 0x19ac6304bd5845e 0x77c02186d498c3 0x344062855f0246)))))) (q (q (q (q (q (w 0x106c226844b00ce 0x203c3a887ad0862 0xf0c1f485cf1012 0x1c74106852d0a4e) (w 0x20d44cf883f0e9e 0x333e32e883d1346 0x77a669c7530f5d 0x1c7403081230086)) (q (w 0x19c58f4cdb8e9e 0x334e669841a963f 0x33e441f871d163e 0x268c296852707d2) (w 0x333c3f9837f107a 0x2c7e32e883505be 0x9bc2e7878d0ec1 0x173a3c6c20d0786))) (q (q (w 0xf0c667c7511012 0x1940ef4cdf841a 0x34ae4c083769a53 0x8346674d358bb6) (w 0x34e60b781de9a6f 0x33561168cd515b9 0x18dc2a885ff0d59 0x7e410488431a7b)) (q (w 0x1d4c3b0881304de 0x350636f875e9a7f 0x842b44d4384de 0x1a9463086309a8b) (w 0x1afc1bb89810bb6 0x75416b4c619186 0x351e2b085690c7e 0x20fc3be8cd3077e)))) (q (q (q (w 0x352e41a89331a93 0x24cc41f877d1a8d 0x1e346a54d47906a 0x1df41268c6119aa) (w 0x102c419896b107e 0x1e346a44d4b86a6 0x33c46a58d3319aa 0x20d4499883f0efa)) (q (w 0xcd41a9883312d6 0x352e10685ce9a93 0x35361c286e50f2d 0x5e453e4d4f8042) (w 0x3d46678d4f0ad2 0x13b405488351266 0x48c0ec82da9aa3 0x4920ecc71d0efa))) (q (q (w 0x34cc6304d538042 0x21ea630c33510ee 0x352443d4d5599e2 0x197427d84ed07d2) (w 0x48c6a888b69a93 0x19c12c8415024a 0x1c7427d8d551a92 0x14b41f4865d107e)) (q (w 0x197441e89a30a4e 0x19e41cf83ba9a93 0x153c2a8865111c6 0xefc1518561090e) (w 0x337c21e810d077a 0x236c43d8cd3116e 0x40438883b29aa3 0x35426aac83f19b6))))) (q (q (q (q (w 0x197441a893305be 0x13b427d83e909d2 0x337c1df8d469aa3 0x197416f8d5119a6) (w 0x23226a3c4ed07d2 0x90c5434d5184c6 0x35246a88d469aaf 0x14b42938b1f05be)) (q (w 0x2c7e32e883d1346 0x161a6a3c6751571 0x2c7c4744d498c7e 0x1d963b283b2963f) (w 0x1ca26a8c22d05b9 0x268c29683e9062e 0x25ac56e84ed107a 0x1724521820b1066))) (q (q (w 0x20d44a4866d0d0a 0xdfc3f94d598cba 0xc446474d5b8b92 0x1b6403c8d12991f) (w 0x18420d87af0dfa 0xefc5ec46fd80ca 0x2f7c20d4bd98b92 0x149c6ac8b1e97bf)) (q (w 0x2c7e32e883d1346 0x311a689c0450b0d 0x4926acc22f045a 0x20ea6aec06501a2) (w 0x196c2b18d5f8fee 0xdfc6494d618aa2 0xb4a6b1c44d08a6 0xfcc2c14d65968e)))) (q (q (q (w 0x1946a94d6787da 0x48c05486e49aa7 0x35a60ed8179024a 0x344a6b5c33513f5) (w 0x1c7441f4d138086 0x35be32d81231adb 0x76c31f878d0ac5 0x1df409181d91aa2)) (q (w 0xefc1c24d718e3a 0x35d61e18d4a9ae7 0x20343cb8d730ad2 0x15826bbcaf50dca) (w 0x5e46a24d798aa2 0x1b546b48d289a8b 0xb42694c8091022 0xa8c6b288d9150e))) (q (q (w 0x35ee19a8b309acb 0x359609280bf1ac9 0x231c45a86bf1185 0x1d8426387529afb) (w 0x76c6b2822b04de 0x333a6bfc16f0412 0x210c2b181f9079a 0xf1c1e685689b03)) (q (w 0x2d140608af49b07 0x206456e8ab89b0b 0x35842b1875d0c6e 0x1c746bf8d831a6e) (w 0x25ac41a8933107e 0x13dc24b865d1066 0x26e0a1809a9aff 0x2a40bc870d0082))))))) (q (q (q (q (q (q (w 0x50c6c18d548287 0x19c09181250152 0x125c27d84f71afe 0x20fc382871d0a42) (w 0x50e32e88351266 0x350c6aac6750d61 0x35fe4b58bd50412 0x204c25987911ae5)) (q (w 0x1ab41f585ff1a7e 0x158c2b486371aa6 0x1c743c68d7f1ac2 0x2f5441a8933107e) (w 0x14ac1e0883312d6 0x1e4632e883d1346 0x48c0738c431ac9 0x18dc6c04d3f80ce))) (q (q (w 0x34fc0b78caf0d62 0x2f542958791081e 0x1c7458f8d7d0286 0x25ac41a8933107e) (w 0x197441e89a31066 0x3ac36c4d6585be 0x9bc091876101ea 0x9be10481db02f2)) (q (w 0x18fc6a98cc903b1 0x360c69b85630ad2 0x26a0ecc71d19b6 0x3ac36c87030102) (w 0x9bc091812501ea 0x13dc0ec81db02f2 0x1c74290849709f6 0xfac2ff409b8e0a)))) (q (q (q (w 0x354c57a86ad102a 0x15a466d80eb0c6e 0x9bc6b88d610ac6 0x20d4499871d0f1a) (w 0x1df4419896b19aa 0x1582137c65d107e 0x35d469e8d0b0892 0x35a469487971036)) (q (w 0x20fc3a7871d03aa 0x20cc4b588351266 0x7623c6c3c10cba 0x3ac0ecc78d195e) (w 0x103c091812501ea 0x26c295826f00ce 0x2c7c16f8d6519aa 0x24cc41f871d0efa))) (q (q (w 0x268c419896b106a 0x1aaa137c65d107a 0x21dc19a8d331a6a 0x50c46388b51186) (w 0x1e3627d84b1049a 0x26e3be8cd50135 0xb44386816f19b5 0x2a42dd86491a8a)) (q (w 0x49435586a7017e 0x22d403383350246 0x26c0a1878d118e 0x20fc38e84b109f6) (w 0x20cc4b588351266 0x1924353409b8cba 0xcd43c6c2d10287 0x34fc46388b51993))))) (q (q (q (q (w 0x342e0338125017e 0x35142b484491aed 0x34a46578cde9a53 0x12c4685816f19b6) (w 0x48c09280a9081e 0x76266dc71d00ce 0x4940548cdb01ea 0x1e44033840f0246)) (q (w 0xb7c04d8bd50a56 0x24cc41f871d163e 0x268c419896b106a 0x26e137865d107a) (w 0xd620ecc3cd1a6d 0x2fc169826f8616 0x1e460b781db024a 0x18dc3a988131571))) (q (q (w 0x24cc6c185631ac2 0x1974419896b106a 0x125c27b81d90f22 0x1c743c58b1f05be) (w 0x26c127865d107e 0x2ae63ac88109027 0x1e2c3c84cdb9a96 0x1e4632e883f0e3a)) (q (w 0x1ac20ecccaf03b1 0x24cc0ec85630c6e 0x1974419896b106a 0x7641f586b283b3) (w 0x1e4432e883312d6 0x2c7c16f88130a56 0x26c32e883d1346 0x7666b6865c8137)))) (q (q (q (w 0x118a3c8c5511a25 0x16ec3514813887a 0x14ac1f586ac99bf 0x2cfc3434d0b89ee) (w 0x34ce18883589a53 0x26e58f84c90135 0x2a3258fc1c705e1 0x26c4704a8d80c2)) (q (w 0x34d600f81de8137 0x113269bc0650dc1 0x149a056c0c5015a 0x20f44d18d3d89f6) (w 0x1940f14d3f8cba 0x26c4e04d4582f2 0x359627d8c189aa7 0x22da6b4c71b023d))) (q (q (w 0x35ac4644d719252 0x47a6bac8b711d2 0x35fe05f8d7783b2 0x35c66b880e71aea) (w 0x35d638c86eb03c1 0x20fc38e874f17fd 0x33d40f14d818cba 0x1d240f14d878cba)) (q (w 0x2d1c6c04d89824a 0x13244648d71068a 0x21dc1a48d709b03 0x20cc4b586b109f6) (w 0x1974335867b040a 0xcd435586a70bb6 0x22d44618d7d118e 0x26c16f84c91b02)))))) (q (q (q (q (q (w 0x342a1a4cd530962 0x239435f8b45199a 0x342a666c8e9066a 0xcd44744d718c6e) (w 0x232457a8ccc9b03 0x132425b84c71a36 0x25ac4d18a8d1a8a 0x20cc41e871d0e9e)) (q (w 0xb7c1a4865b107e 0xd266a984b10136 0x1212666c10d05e1 0x26c68b4d1b89d2) (w 0x354e19187d69a2f 0x15a26c5c4ed0ea5 0xf0c3f94d8d82de 0x1ec420d47f3877e))) (q (q (w 0x10cc030806715ea 0x1fcc066844d024a 0x3574296852707d2 0x20f438e899f1346) (w 0xb7c32e883f106a 0x346e1ca8d1a8f63 0x2623d8c3490f61 0x349c43d40818102)) (q (w 0xcac25086fc8133 0x20fc3958a430ea6 0x2f64033841b0f5e 0xfa441a89331292) (w 0x20f44d1852d0a4e 0xefc5ef46fd8cba 0x68c0404bdf9ae6 0x1c243d781010836)))) (q (q (q (w 0x290c0a086d90e06 0x4940f080430152 0x1c1438e86fd0246 0xfa441f874f1a8a) (w 0x268c2968bd90a4e 0x20d44998949107a 0x268c29384fb0cba 0x1eba040c65d107a)) (q (w 0x5061f4841b1b16 0x15a431f81d705ad 0x1df40a083c30ac2 0xfa40338bdf1266) (w 0x31820a0c74f1a8a 0x231c4618865051e 0x102c419896b0282 0x1d3c5ff883500ce))) (q (q (w 0x360432e883f0e3a 0x1bf633a86ae8283 0x2bd440d8d470ea9 0x48c09280a91956) (w 0x2ffc45b81a90346 0x10c6a2883312d6 0x5cc38e81e10246 0x197441f874f03c6)) (q (w 0x13ec1f481411b02 0x268c29685270102 0xb7c68b865d107a 0x2063d883490136) (w 0x102204dcbe10409 0x2242108601073e 0xf0c49741418a2e 0x33f453e42df877e))))) (q (q (q (q (w 0xd266ae84ef1a62 0x1c0e3ae880f0b99 0x1a1427682130786 0x1c1629685271486) (w 0x2d12384c81b0bfd 0x20447047b18f36 0x34c467e87c28103 0x1c74699880f9aba)) (q (w 0x2f6612b824f0f16 0x323c16f83e90e51 0x2144296852709de 0x93c5ec87c50fd2) (w 0x1fa2277c4c104ae 0x2f6626085271a3a 0x1d5a040c08111b9 0x16525efc24f04ae))) (q (q (w 0x34ca5ffc603038e 0x2e4a630cc8f14c2 0x299c0f04c8f8f16 0xc2c5294a6786ba) (w 0x345e1918a8e9957 0x299a040c08111cd 0x1b2c2404d278346 0x35ce3c583589a8f)) (q (w 0xc3c4ccc99906b1 0x35543944d818cea 0x26e543809a9b17 0x363e38b878506b1) (w 0xc3c6c8c6e117bd 0x1e2c3be835919da 0x1940308d630f8a 0x33467f4d93819a)))) (q (q (q (w 0x365e6358cc49b2b 0x1e044b0c93f12c1 0x1ff40ef4d9986ba 0x367633c83ba9b37) (w 0xefc3428bcd0ac1 0x367e14f82d8979b 0x161a5e6c5c91799 0x1b941cd81791b36)) (q (w 0x6a42a880eb01ea 0x36860d482e09b37 0x2d141d9879b1b35 0xa3c0b083769b37) (w 0x33141f785869b47 0xc026d2c1a90aa2 0xe6a6d3c8070efa 0x33746d285870f3e))) (q (q (w 0x1fa43ee871d1432 0x12126d4c1a90aa2 0x25041804dab872a 0x2a326d6c0f10246) (w 0x36be3f48da90e3a 0x36c61808a79128d 0x13ec277c4ef17b1 0x188427283e297b3)) (q (w 0xd41dd807b0b76 0x110c0078b390b26 0x121c216864b088a 0x2fc0cd81cb040a) (w 0x310c55b82ed0696 0x21ec08681411252 0x23a433684c117b2 0x19945d086b711b6)))))))) (q (q (q (q (q (q (q (w 0xa8c5ee851f0b46 0x19fc17f8b4e80f7 0x43c0838a71001e 0x122c35b84810ca2) (w 0xf8e1518b03087a 0x88c05f8d010d55 0x2cc45a782cd033a 0x1c5c08f44e58546)) (q (w 0xd640738785019a 0x13ec272830b069e 0x21ec5ec88e90d6e 0x73a310c8c903a6) (w 0x310c55b82ed18ce 0xf8c46d8621021a 0x23240e9807b0aae 0xbfc5f0407b8546))) (q (q (w 0x155c32884ab0cfe 0x10f45d086b70b46 0x2f1404d44ab9606 0x199c23b89291886) (w 0x21ec27788e90d6e 0x12ac46d84e91192 0x26e0e982a300f6 0x26c0868ae7156d)) (q (w 0x1ec27484ab11b6 0xe4a03dc1d30546 0x26e22f846107ae 0x139a23bc00b01b6) (w 0x31dc52e44e78772 0x1886258885289df 0x2a1c429c67b0d49 0xa1c13d8625040a)))) (q (q (q (w 0x2b5404484210142 0x188447486b715da 0x37422f84610062 0x15c23b8111001e) (w 0x10f4245848108fe 0x25064a08cec8843 0x2d141d98af519ba 0x364c5c28d6294e3)) (q (w 0x12fc0308065019a 0x19427b84ed14e2 0x32ec1ae4ae780c2 0x4643f4878b0efa) (w 0x2e162618cff0a4e 0x20421088db15ce 0x22dc4708bdd00ba 0xd746768d908843))) (q (q (w 0x217c3c5877d1a66 0x131c6694ae79256 0x30446904cbb896e 0x1f743be8a1912d6) (w 0x17e465d85270fd2 0x15440d48d9716ba 0x122c56a85a311c6 0x1adc033860d087a)) (q (w 0x1940308ae711d2 0x2b9c5c288da95cf 0x1ec45b842109d2 0x1ee46488e10102) (w 0x12ac2d1855707c5 0x25ca1f1c2a31742 0xd6407387850e2e 0x1adc272830b069e))))) (q (q (q (q (w 0x21ec27d8bd911d2 0x74c1f188db1192 0xc2c69c8b3087c7 0x1c5c375878506b2) (w 0x2fc0d081250e32 0xa8c0868ab705da 0xf8e46488b707c6 0x672210c4fb1115)) (q (w 0x77a255cb31169e 0x2d760928ae78e92 0x2a1c5c2c5db0d49 0x15c0884bd9840a) (w 0x2bd2608c48108fe 0x32ee6988cfd1aba 0xf8e040807b07c5 0x340627d866d151d))) (q (q (w 0x24a41a78bc50955 0x117c5158460869f 0x75468588429457 0x18ec31f829f0346) (w 0xb6416e8caf06ba 0x25ac49f87151266 0x1c5c3f087850e26 0x122c24080e70246)) (q (w 0x201a690c8e1087a 0xd62698c2d70efa 0x13b43ae4ad995b2 0x93c6934d3989ee) (w 0x13dc2768b449a4f 0x2bd44a081229b23 0x51409249419952 0x348446d414586b2)))) (q (q (q (w 0xf8c03d88c90102 0x19d414f8a7a9a43 0xdfc4a08d910eaa 0x326c17080f50706) (w 0xb866938a6704ae 0x25061c1837f14e1 0x3652538c4f71936 0x33945388c9b8986)) (q (w 0x1d12170c2e1034e 0x2b9c09149db93b6 0x232417088e094e3 0xb861f1807b1a42) (w 0x117a379c96b0de5 0x512573c43d0916 0x2d6c3c087130fba 0x28fc474414589d2))) (q (q (w 0x238c2d18ad50d6e 0x348642f86b296b7 0x6a446d8b5b0101 0xf8c03d88c9028a) (w 0x2694293407b85c2 0x1ec2748c9a828b 0x268c59d407b85c2 0x1e143c4899f0e2e)) (q (w 0x236c132835d0f06 0x7843a4812285c3 0x24a40d080e707c7 0xbb24d2c2a305d2) (w 0x1e140d0871715d2 0x1182533c35d14ce 0x3c06e8a9d1512 0x11dc2d98bfd021e)))))) (q (q (q (q (q (w 0xa8c21e848b1742 0x232447288b705c2 0x1ec04081d311c2 0x23a463b8c9085c3) (w 0x6a4403858695d3 0xe7c4718d1d0aa2 0x3c06e8ae915da 0x11fc240839500ae)) (q (w 0x10f423b88e104ca 0x268c6594ae98916 0x2fc4b587171046 0x1e043c287870f12) (w 0x145428b8b0b1456 0x232413281d310f6 0x2bb621e88e111ca 0x1cb438b89a31a19))) (q (q (w 0xd743c087850f12 0x2ba42748aed01e2 0x239413288db0916 0x339c5854ae99192) (w 0x2394464826503a6 0x20417088e115d2 0x13ec64d407b80f6 0x2c0c46d809905c3)) (q (w 0x3346824ae98d8a 0x2c2e1238b4695db 0x584603824b174e 0x1c6c66e879e8497) (w 0x36942c3877b0736 0x92c43d8da70602 0x1845ee8ae90352 0x238c2a88b0311b6)))) (q (q (q (w 0x2ba636286650b46 0x1f8447484c10a4d 0x48c1b98717066a 0x24a44d280e7049a) (w 0x23a42608cfe8fc3 0xd8c4fd84e5017e 0x30ec27d81d30fc2 0x2c0c46d8099116e)) (q (w 0x105429647e18d8a 0x36a44d2c4bf082b 0x13b46d080f51b36 0x130c6d7852709ee) (w 0x36b443d824b10d2 0x238c57487e10352 0x168c58188e111b6 0x20403d86c50cca))) (q (q (w 0xa1413c82048fc3 0x2ba657f82ec850b 0x21a463284171851 0x10a41b7836d014e) (w 0xc401584b105a6 0x11845738a890716 0x23a40078b0901ba 0x11dc35d851f11ca)) (q (w 0xe7c1b6c48b087a 0x2e8423f85b3074a 0xdbe0e9843d0916 0x149c67184fb0131) (w 0x213c38e89a319f2 0x2c24260868510a2 0x239446d88e90cda 0x1ec35d836f0717))))) (q (q (q (q (w 0x13921b7c7e10102 0x236c04c88b709f6 0xb8443d40999606 0x25042fa8c5289cb) (w 0x32744b58823151a 0x1f7c3ee87e30e3a 0x1f8e672852d0fd2 0x21a41258aed10f5)) (q (w 0x26426187e3082e 0x239446d838b192e 0x2c0c1a981d311c2 0x20403d836f0133) (w 0xe94241436f8fc2 0xdb44a0c10b0fc7 0x25ac4a3887b0a2e 0x2c242648685108a))) (q (q (w 0x10f435d88e90cda 0x74c5d085b30916 0xdbc04c86bb0716 0x1ee040807b0fc2) (w 0x20643d824b10d1 0x2663c0893f05b1 0xd7a1b6c3bf0ac1 0x90c0e6436f94c2)) (q (w 0x28321c5c5970b26 0x272a3f0c5ef09f6 0x26842264aed8352 0xb3257fc5271343) (w 0x19b44e24b3b9912 0x311c0ea8616938b 0x11140074b5b8ac6 0x149c4c986ac9853)))) (q (q (q (w 0x19b4629c5ef1327 0x32761a68c0a9913 0x21fa03dc07b11b9 0x17bc5ad4cb381e2) (w 0xff43044b5b8aa2 0x338e0668bba99bb 0xe4a673cd5906b9 0x359c2954d0587b2)) (q (w 0x3476023839a9a1b 0xb5a693c0f102a9 0xf9c2c14d67835e 0x34366868d9387d6) (w 0x14aa12ec25d06bd 0x6e417444f989f2 0xe0c06884529b2b 0x366e4c485269b2f))) (q (q (w 0xeea6d0c31d0d0d 0x36a626d8da789aa 0x17326d6c9a31079 0x13244a64daf9012) (w 0x294012807e929b 0x19b44bb4db38146 0x1ae43334db58bde 0x4fe07e813e9b6f)) (q (w 0x86c01683df00fd 0x289a03fc09f014a 0x284210dc5bd0cda 0x1af435143df8a62) (w 0x289e2e986a29423 0xcbc63782851735 0x12c6124db99812 0x1f7449e846c984b))))))) (q (q (q (q (q (q (w 0x36f631c846c9b77 0x366a6ddcdbb0a4d 0xf2c0a64dbf8992 0x90c2c881ce9b83) (w 0x1afc6dc4dc380b2 0x371635d86669b73 0xea26e3c6b70ccd 0x14b26e4c48107fe)) (q (w 0x11d26e5c61b1562 0x15bc0ce4dcd9312 0x1e3c1c34dcf806e 0x252c3474dd18daa) (w 0xb3c5a9819c8d1f 0x374e2f086a89297 0x37562eb81930ae9 0x16526ebc5a30cc9))) (q (q (w 0x15d26ecc5930336 0x16a43324ddb8aaa 0x167c2aa85729bbb 0x31061238c409bbf) (w 0x40c6f0c109001d 0x379621e84829bc7 0x24a26f3c1cb178d 0x37726f4c2a318d2)) (q (w 0x1540e74deb8d6e 0x37b60d082ee80ab 0x3762557caaf0a4d 0x19926f7c59f0aaa) (w 0x1aec5814df18b3e 0x37d62fa86ac9be7 0xfda312c62506e5 0x1f342c143f7935e)))) (q (q (q (w 0x154468847cd88e2 0x67460e80a0935f 0x207430a4d11848a 0x5841418370903b) (w 0x37e609d815e9bef 0x2e9649e8a191749 0x27f6598834113f9 0x1aba6fdc4dd0d55)) (q (w 0x59c60a4dfd977a 0x37fe0878de4982b 0x1aba700c5510ac5 0x1132701c66d130a) (w 0x11ba702c497093a 0x357c32a4e0781f2 0x382649f88329abf 0x383616c8e0b8cb2))) (q (q (w 0xaf2707c5550ca1 0x35a43b74e118532 0x117401a845e9c27 0x130c64c811e9c2b) (w 0x133c52e4c99819a 0x267c2254e178646 0x386e065811e9c33 0x258a36bc0cd0dad)) (q (w 0x13cc23a4e1d89e6 0x388650182bc9c3f 0x1b5a711c30b12f1 0xc2c4204e25933e) (w 0x1af421385489c4f 0x38ae2b884629c53 0x2102716c0cb1061 0x2e3c3fd4e2f8646))))) (q (q (q (q (w 0x152e20f854a971f 0x120a718c6ef0ff5 0x12021ffc48107fe 0x1d9c15e4e338916) (w 0xa646614e359052 0xd6471287829c6f 0x117c1eb84609c4b 0x26604c83589c73)) (q (w 0x198a71dc5a30cc5 0x15c2404e3d8b3e 0xe842424e3f88fe 0x122c71f4e418216) (w 0x42c2434e43887a 0x391e36186629c8b 0x174c2ba4e49891a 0x2400680de9c97))) (q (q (w 0x174c2ec83929c9b 0x39463be82d69c9f 0x121a706c63b1c19 0xbf43534e538742) (w 0x30c43554e55826a 0x2cae3c58b2a9863 0x17bc7014e57907e 0x214e2e988529cb3)) (q (w 0x15da72dc2270bd1 0x142c5104e5d8aaa 0x397e36089ea9443 0x1a8a730ce21089d) (w 0xc6c5274e638c8e 0x399e07c89669ccb 0x2f6a734c2250bd1 0x169c3344e6b8646)))) (q (q (q (w 0x2e5e3368b969cdb 0x3482737c2650c35 0xd41694d218efa 0x15d455183910d3a) (w 0x2a8e0c78ba10aee 0x38b24cac9950d65 0x268c5704e2d8532 0x39ce302862c9ce3)) (q (w 0x120273ac3a908fd 0xca45214e778886 0x39ee0e081f09cf3 0x278a73ec40b0a91) (w 0x12c466f4e7f8d7a 0x129c28d45618ac2 0x337e26e845c894f 0x146a740c1c105d9))) (q (q (w 0x168c5aa451b876e 0x3a1611081989d07 0x2a724ddc0cd1375 0x116c2bb4e87831e) (w 0x3a2e18e83589d13 0x30a2746c96505b5 0x30a62428481074a 0xb2a747c23d0c11)) (q (w 0x274a748c18f054a 0x2b4c56649d384e2 0x125c1d94ad38986 0x123c3314e93879a) (w 0x3a5e01b81989d2b 0x15d474cc573043e 0x174c4f186a30c8a 0x15544124e9b8d6e)))))) (q (q (q (q (q (w 0x130433689929d3b 0x110406d86e69d3f 0x2d660588b588dcf 0x288626b84431441) (w 0x24fc07c896505b1 0x940f54ea1927a 0x9c0f54025805e 0x1f9c15e4ea38066)) (q (w 0x19b41948a509d4b 0x3a9e2f1857894a3 0x24c274ec5a11d39 0x3036606846d130a) (w 0x1f7470f4ea98a0a 0x3aae279892d127a 0x1eae3d588590d61 0x217a68bc4c91a2d))) (q (q (w 0x363c08f4b2b9656 0x3ab610c8ea29b1f 0x39c64958e7110b9 0x2152757c3451b29) (w 0x3346bb485581ba 0x35b66b681249d63 0x9c0f84eb38cb2 0x39c6bb4eb5831a)) (q (w 0x3ae602e81f49d6f 0x2faa754c0f31d51 0x16ec2b14beb838e 0x3af627d8cfe9d77) (w 0x4924d6c9ad08d9 0x382c16b4ebf80ce 0x3b0e32782ce9d83 0x3b1632d8e0905b5)))) (q (q (q (w 0x3b1e26f85e70d49 0x1822764c0f908e1 0x31ac2c24ecb880e 0x29e653c86ae98d7) (w 0x3b3633684f30d59 0x77a767c4c90a59 0x3a4267ac65919ea 0x10041d34e91865a)) (q (w 0xaa41744ed18b2a 0x20a44228ac49da7 0xc2c5094ed58cda 0x3b5e22b8dde9427) (w 0x15325c5c0bf1715 0x18e453543fb87f6 0x14aa76ccd0b07ce 0x2fec4d64edb8816))) (q (q (w 0xc6c1614bfb88e2 0x3b7e2608af69dbb 0x2aaa770c34505dd 0xdc1c84ee39c16) (w 0x176421186349dcb 0x30c626f8c309dcf 0x3ba621e848918d9 0x396a775cbbd1771)) (q (w 0x10f471943e187c2 0x356e2658d5a9c67 0x30525e6c3c11799 0xed42734c158d82) (w 0x2a8e2d68aa289cf 0x38e071800b01c9 0x39628c83b90a39 0x1fca23bc44108ed))))) (q (q (q (q (w 0x16a474d45198782 0xb7e26582de8a3b 0xeca3f9c1871af5 0x2ab2259c4b3097e) (w 0x32469244bf8aa2 0x1e343238e2a955b 0x22d2692c6a70d56 0x357c25f4d3b9a76)) (q (w 0x6a43be8aaa9abf 0x35644ed81dc9c57 0x2a437049db8352 0x159416d80211a26) (w 0x27fc499893f057e 0x154414c87470e8a 0x190a689c1a902ee 0x1b841c2866f0866))) (q (q (w 0x641e4860f1a96 0x1fec2b285631086 0x77c0ee803f1c56 0x1b7c3ca88091a26) (w 0x6a42c38da50eae 0x5dc14c89db0aa2 0x10e43214809998a 0x324c32144398cee)) (q (w 0x333c3c98671070a 0x3232421c3c9168a 0x10e432186d50862 0x83440488430cee) (w 0x15942b183c90c1e 0x33146d28e2b0ff6 0x161c0ef803f03ba 0xafa21cc5510352)))) (q (q (q (w 0x280c161460f82fe 0x1a94258830b089a 0x16bc5aa46438d46 0x20262ab86508cef) (w 0x3a32421c3d90d55 0x3b924edc93f127a 0x33162ba8c8d87ae 0x333e21b80ed08dd)) (q (w 0x1592689c5af0cc9 0x24b26d2c2bf1c62 0x7b24adc11f12b6 0x19045ce4e5b8b5a) (w 0xbd416b4b9d8c76 0x2aa655485849d1b 0x15bc1c94e9b845e 0x4822b7ce39006e))) (q (q (w 0xce43554e3981f2 0x2a46a74eed8bb6 0x11b2054c1250246 0x36b42964eef81da) (w 0xe5c53e4dad8caa 0x24b423580ed1de3 0xecc25c844a9de7 0xb6a77ac6e51ba2)) (q (w 0x112a77bc0fb0542 0x25244cf84cb164a 0x3bee10481849df3 0x3bf607e85051465) (w 0x151a77fc41711c9 0xd1c17743fb87f6 0x126424e85229e03 0x8b4119861a8a47)))))))))) (q (q (q (w 0x37d631c8df49e07 0x1ee2782c48919bd 0x20d43778f079266 0x335a784c65b107e) (w 0x3c2e30a861b041a 0x1ca23d0c49d0f41 0x15942b183c90b82 0x19cc27e86ac9e1b)) (q (w 0x5660b181589e1f 0x3c4607985051359 0x13fe07984ff08d9 0xe72789ce0d0d5d) (w 0xe042274f158f3e 0x13f428187288703 0x3c6614d89389e2f 0x1096212841f0775))) (q (q (w 0x3c6e41785e10d45 0x3c7629583c10a4d 0x19a278fc6b70cc5 0x287c5274f218b5a) (w 0x1d040d94f2389f6 0x1043724f258dc2 0x4f4063815102a6 0x3c741f583b301aa)) (w 0x1e0439685270a56 0x1acc1ac87891346 0x10679184fb195e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,792726454290980997),(32,14093749357216107241503),(42,1035923583082487959),(61,1026920227353051177),(63,66800826099900788803485832),(64,1153027619625877520),(66,539804728798110070748749037703),(71,113260906021007),(76,292766964819312662),(77,8412688192243149996164),(84,10330555025432120459270),(86,1531274456545288211),(87,130869245464505973024653331),(113,14228553877),(114,123160269340830),(138,117659959279767),(139,9445746381770133438623),(159,4612194980716456894495),(160,8892371093253319286929),(161,1153060607593250995),(162,176478126587996),(172,68010268423848631332905102),(205,1121523314164293729),(236,2302073),(243,1040433780048076967),(254,216057927548972),(269,563012083211083824),(282,15975375790182915948558),(292,131401304367238),(293,1153027619626934417),(302,1441187618913361937),(311,21476384833),(319,3394583760612337287176),(321,106115355779217),(322,132504104681649),(342,1475820599486753849348),(348,27807507699143586621849612),(367,14021056788617746849869),(368,6510256159),(379,229256563884124),(380,1270082716897075218),(384,170427993604127),(387,124258908332187),(414,1135012672032972972),(415,138551150149807),(420,871594416043331936725246484511),(423,68915856092016416312770710),(426,34155880939183128199897108),(438,13134568224772871299149),(439,209461327659056),(448,12544168821175965876229),(453,70126220951332925597876358),(473,224306412503116),(495,9335178524913900683425),(496,138554573168781),(497,216195324652470280),(507,8377581055865370199753447348756550),(509,9445746396616225054880),(511,972895731106570390),(522,1585320401323008017),(528,1134993975838253151),(530,123709689569425),(540,59488956659663841706005026728650768388),(541,14351972260597132320786),(552,27808430166961558508437516),(570,193520556818517),(571,1026939476591943827),(574,2793753),(594,210015110414430),(595,1008928926910234782),(597,8412562074958963245224),(601,1837521980522930254),(607,13134545706772720951337),(626,10603995221),(627,138553499295951),(631,138546854461505),(636,1585320400517718047),(639,1540281106178916383),(652,1878056575655616589),(653,1008928925903593630),(654,76473745654667421699965096),(657,1585320401255948368),(660,1724931989905834064),(666,8302003222551192674454),(677,77379554490087314904318097),(681,213861857525859),(688,881490688558824548731148017732),(695,70427898945374174525563028),(711,235851754471511),(757,153935184723973),(775,11363649242107861958661),(777,1711436585461653596),(784,14832083009),(786,77380144853461012930085052),(801,5192923331761277002917761473871892),(815,2433145),(827,139104932995241),(830,1017933926738911410),(837,1711436585126035516),(839,4612172460519632535612),(842,1265558230038773780),(869,118209782145156),(874,213856219611140),(875,186923486978116),(876,216055242866692),(877,1531277205324840980),(878,9335097462319832473764),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,959366236768223379),(884,15385147558008749203476),(885,3481897),(886,1860016886029533206),(887,3547445),(888,972895731106103391),(889,1860157076715003942),(890,3252489),(891,3318025),(892,3350793),(894,25636487227),(896,3318029),(897,33853944789827131569438764),(898,63145469517485875874379903688447328334),(899,15680227885003563122702),(900,15053047628335000698926),(901,3252503),(902,25993897505195122300600324),(903,3514653),(904,3350807),(907,3449113),(909,3514649),(910,3547417),(914,3416349),(916,3320765255823988736044),(917,3547421),(919,3547423),(921,3219749),(922,3252517),(924,3350821),(926,3252519),(927,3285287),(929,3350823),(932,2433305),(933,391859901523484692),(935,3547433),(936,213861052039244),(937,216060075294796),(938,217707194990636),(939,222105241501740),(940,224854020571180),(941,220458121805900),(942,222657145061452),(946,167681563672652),(948,10603913239),(949,11400650838089163833364),(952,125350030385157),(953,1711436584052031539),(955,3449143),(958,3547447),(959,1040435979809554582),(965,3547457),(966,77380587498732848476881044),(968,1612345298225651719),(969,3252549),(970,3318085),(973,3252551),(974,3318087),(976,14757823148216879308818),(977,224307217989731),(978,188574432346206),(979,216060880781411),(980,1878068121400131634),(981,549493036917866546),(982,3318097),(984,179776191578188),(985,3318111),(987,636377351706831180215142916232),(988,107605761626495690282967060),(990,1535784104359411750),(991,9261116804849248575636),(993,2140029502323630850052),(995,8523260544995784310824),(997,3449175),(998,33249260510085932839911446),(999,210014908981335),(1003,66524816048176),(1004,15385039458423552778281),(1008,4169428084750654242847),(1009,8523368657784918950023),(1010,963862685744357416),(1011,1955584580685928644612),(1013,762589200042650530363560067078),(1014,8412530547011919970441),(1015,1878060425020194852),(1017,9334921796642577686697),(1018,4612194980714644938793),(1019,3481957),(1022,2941225),(1023,1873557925038669862),(1024,3449191),(1025,3481959),(1028,1126026365982359730),(1029,4612194980714980483113),(1031,84627943580750642961260575),(1033,990910129817288852),(1035,11843372695856515293204),(1038,1724940787072729168),(1040,1661854653530554376),(1041,3481969),(1042,8560329705973257527465),(1044,1860053722890649650),(1045,238047958810646),(1046,210560168116246),(1047,77380587633869427754893516),(1048,544968543817842708),(1051,563017031751532604),(1052,544968543952085012),(1056,8120705084),(1057,9445872497405053149372),(1059,1126024165952250003),(1060,66528037314577),(1065,9445872508951535780027),(1066,959366238378991749),(1075,8855301925678172479529),(1169,2892073),(1170,2892057),(1171,4612122919273994035222),(1172,104465887043734),(1173,25636610142),(1174,1540282755446382614),(1175,114860497212369227316109380),(1176,25636356179),(1177,3416421),(1178,1265563178176659478),(1179,423386198426435592),(1180,1387155418501259314),(1181,1387155418501275701),(1182,3383639),(1183,3383607),(1184,8523368657784919023751),(1185,30240126713876),(1186,46732935602198),(1187,210015110307871),(1188,3416445),(1189,8412530547011919970436),(1190,563017030879158366),(1191,8412224240107133411348),(1192,51509613221243524374061317447175159812),(1193,1071984270166614182),(1194,153937466810388),(1195,210014909112423),(1196,102265185853589),(1197,423386199433068564),(1198,1265563178176757782),(1199,170432557146134),(1200,227055459819542),(1201,188572552847382),(1202,1540282755446104086),(1203,170427993726998),(1204,186925366042709),(1205,3383679),(1206,3137917),(1207,562997787881906207),(1208,47834460512287),(1209,153937332322312),(1210,3121521),(1211,37783433377478385121067088),(1212,169328817643570),(1213,169330361245749),(1214,27918188638),(1215,1157562001754161216),(1216,106115691282591),(1217,1612349146651205702),(1218,3137657),(1219,2629753),(1220,2891897),(1221,3468402264857574031380),(1222,2531613),(1223,2793793),(1224,192970331111500),(1225,549499634189058140),(1226,60479649857616),(1227,27716960350),(1228,67076518060092),(1229,3449141),(1230,2548021),(1231,3416405),(1232,1589821251701587988),(1233,3514721),(1234,1585320400853245969),(1235,169878909059120),(1236,3449173),(1237,1535756613347213332),(1238,14094852763866106617878),(1239,13134644792563942072388),(1240,414377900465373204),(1241,3579082728199984545812),(1242,3407993),(1243,544965795038658580),(1244,2793593),(1245,66526292648004),(1246,25636610158),(1247,3137857),(1248,8120705072),(1249,27649384496),(1250,563012082741026864),(1251,67077591801904),(1252,4612194981816908087334),(1253,292764215570382870),(1254,228706002411561),(1255,292764215704682534),(1256,837769048171552933),(1257,106115355779241),(1258,544965795038437381),(1259,1396146124410445839),(1260,9445818439364976648352),(1261,15237433991081509568534),(1262,1387138925356941332),(1263,3023207),(1264,25636487219),(1265,9445872508951536042172),(1266,17181638776),(1267,117110606307475),(1268,117110136283270),(1269,9445872513898734166197),(1270,7785350250756039655556),(1271,8560320698775009263749),(1272,869295344739147911),(1273,104465886789779),(1274,77380144799411771899838671),(1275,9445872497403912134830),(1276,210014305050718),(1277,103366375415956),(1278,7121303503347090104497),(1279,3416373),(1280,9445872508950931939516),(1281,2793781),(1282,25692699239112873404039188),(1283,30528992889958886600376340),(1284,8781695141206178586793),(1285,855784546259771542),(1286,60479448293424),(1287,3514709),(1288,9335178533710866424028),(1289,1153060607592603709),(1290,1914089222039158820),(1291,544986138285875220),(1292,3383655),(1293,25636356187),(1294,116010759012502),(1295,25636356147),(1296,1139534415481462938),(1297,77380587521269540660576461),(1298,1531270607113969684),(1299,9445872513900143747292),(1300,72846562326919316090921136),(1301,8043753310768959438996),(1302,14094699632679931117588),(1303,3468280648973454442516),(1304,8560158544446727987336),(1305,1720563080452825110),(1306,227055460081686),(1307,194070111248406),(1308,53332153073686),(1309,20871389244),(1310,3121461),(1311,8389402689),(1312,68725986746421),(1313,68727597662268),(1314,1391681012522254396),(1315,117107988676660),(1316,226507784724567),(1317,27917819964),(1318,20737171516),(1319,292766964685094932),(1320,208915598680117),(1321,208915598639164),(1322,208915598770236),(1323,1711436584052219964),(1324,25637412986),(1325,176480005619772),(1326,68725651284028),(1327,27649384508),(1328,3121473),(1329,25569009724),(1330,2531625),(1331,6752310007448717303816),(1332,1391671665264181284),(1333,1540284404713799750),(1334,1387154318989631508),(1335,83023128215684),(1336,184668477859217416),(1337,201766424133708),(1338,3137879),(1339,141304224751680),(1340,20871856238),(1341,549490835277103142),(1342,3320765255821304053764),(1343,76171182117838041390874820),(1344,76171182140357687318487176),(1345,1711498158918041660),(1346,3449129),(1347,139100905971886),(1348,108312969494662),(1349,138555311210687),(1350,153935319212039),(1351,4612235510914550038588),(1352,4612235510914415722556),(1353,15385147558010427047996),(1354,623994323909329235074650570885),(1355,1387141674270367780),(1356,1878069772278399036),(1357,3689754181594427990020),(1358,100617461989524),(1359,1585335794821406800),(1360,21542125576),(1361,636377653938286083874718392489),(1362,1387155418031472676),(1363,1720442135449018417),(1364,13209264933140576002086),(1365,170427993727014),(1366,27179261958),(1367,67076719624284),(1368,3023201),(1369,170429872791590),(1370,125347882672165),(1371,824258248282652820),(1372,200664764760108),(1373,3514711),(1374,1400667318371532822),(1375,193520556802135),(1376,10920927384338698674214),(1377,100617327853740),(1378,14020088513050473963580),(1379,208915598770268),(1380,1531278304836354068),(1381,1139534965237235890),(1382,1531277205324841013),(1383,13134568224770857803817),(1384,436900847075991612),(1385,436900846606368821),(1386,1153058409375523029),(1387,175929444278313),(1388,563017030878896188),(1389,4612235516959917514800),(1390,210014908588079),(1391,92366560567345),(1392,193522435891294),(1393,226507784724574),(1394,563017030140616757),(1395,1121517267924459668),(1396,89467262961536736419938312),(1397,1585329197751713809),(1398,3800322043399738040342),(1399,12581242475300793319484),(1400,4706086072895540145821421006397460),(1401,114860497212360430753120276),(1402,218254266122244),(1403,4612100396326377136148),(1404,1153027620096827559),(1405,1531274456545517588),(1406,68725181423666),(1407,3579091739247865643028),(1408,9445602263833211363488),(1409,140754200223957),(1410,633901471333153050184327233708),(1411,119311374647393),(1412,131956697178221),(1413,1076466426632970421),(1414,153934379532305),(1415,117658348167263),(1416,116562259910788),(1417,103366375145524),(1418,8338896708499991388338),(1419,810716658913681473),(1420,563000536660975669),(1421,1387155418165714980),(1422,855784546192687254),(1423,8523251546600273993878),(1424,1711498158918287452),(1425,9445602263833748177041),(1426,14020088513049064480837),(1427,127005875298344),(1428,127004800630824),(1429,25703718977),(1430,1531305793096949828),(1431,130306356584580),(1432,103366375415972),(1433,130306356584585),(1434,1017928977325973682),(1435,141303956250688),(1436,37783433354950489835978772),(1437,103366241173637),(1438,2531609),(1439,1603349094557589572),(1440,7121298999746992791697),(1441,102770058244436240212721684),(1442,217709342736460),(1443,106115557138606),(1444,186923151433810),(1445,752136875120336932),(1446,46732935602207),(1447,103366375415941),(1448,92370050818182),(1449,99517749108884),(1450,139104932995304),(1451,139104932921537),(1452,8191075032088595030158),(1453,911232080909486138256526188585),(1454,184668477859201032),(1455,79172421296209),(1456,292766964349321236),(1457,35737349308436),(1458,18791702550),(1459,819741999438938135),(1460,18790916104),(1461,136903762026582),(1462,136903760986196),(1463,1396146124611698710),(1464,563017030140936245),(1465,139103053717710),(1466,68725987065909),(1467,1013431976379195542),(1468,68725986730015),(1469,12987016795678822875185),(1470,14020088513050473963612),(1471,14020088513050473570349),(1472,9298023809293577765012),(1473,138551351550127),(1474,9445872513900143411373),(1475,20871036948),(1476,8560320698774472663204),(1477,990910679572062229),(1478,47834460635191),(1479,1607811458002108452),(1480,972895731307806868),(1481,175930249584688),(1482,210014908899359),(1483,8389304373),(1484,1603340847750209572),(1485,9445602261084499468448),(1486,4612100396326377119764),(1487,68725315903541),(1488,136904768676053),(1489,8523404687681584226503),(1490,15237506057473788264470),(1491,9445602264933125587089),(1492,633901773896626827518304231602),(1493,116558367203460),(1494,140754200305879),(1495,1153060604975915181),(1496,188567720722440),(1497,4612235504316674703380),(1498,562996688168910868),(1499,62870636662092569238446216),(1500,1720442135448969310),(1501,1531292598487629844),(1502,3137895),(1503,140754200305877),(1504,136905372795105),(1505,136905372786913),(1506,105565935476894),(1507,1121523316177813670),(1508,117658348609669),(1509,136904298913985),(1510,4612235513113841639501),(1511,8302007728900404797638),(1512,1013430327178879174),(1513,972895730301067411),(1514,210013029539887),(1515,15385147566807594008612),(1516,77380587633869974691815598),(1517,68725181661244),(1518,9664012297),(1519,1819489987478298665),(1520,1026924081684324520),(1521,77379554463065167451390111),(1522,109413689344135),(1523,131957435981998),(1524,4095641104608263618604),(1525,8781695141208258961583),(1526,210015110225951),(1527,1612350795918647366),(1528,1657386792527913008),(1529,1612356293946564678),(1530,9445818439364976574623),(1531,77380144799408473029337248),(1532,1071983720075149383),(1533,945889561695021247652740915222),(1534,576949881743031782161245421718),(1535,8892375605650314944687),(1536,136904701681880),(1537,9445602264932722991264),(1538,138001327235220),(1539,1153027620096696465),(1540,9445818439364976763040),(1541,1040435979809603759),(1542,66526762426390),(1543,68727597604924),(1544,67103352950441142543171730),(1545,544987237797502998),(1546,1139534413736370321),(1547,1724930340168572950),(1548,8389599326),(1549,68010268703105347361185942),(1550,103366240837765),(1551,9445872513900143747260),(1552,1080990368634101844),(1553,1035945576267300947),(1554,1044962122310688903),(1555,9445872482560035258516),(1556,8523395679932774531204),(1557,5213094309532466471032427897823368),(1558,124807187701924),(1559,124806717800596),(1560,77380587521266241387331744),(1561,130303671771268),(1562,1085473625753428145),(1563,1040432131183132807),(1564,869299744128032949),(1565,9445818439364641202336),(1566,1711436586065502268),(1567,1031423832416747653),(1568,131403921899695),(1569,100617462079638),(1570,9335183005420965167254),(1571,1612349146651205670),(1572,3375225),(1573,1080943079768596521),(1574,210560839286832),(1575,9445602261084432236694),(1576,1612345298226036774),(1577,4501514517374382620764),(1578,1139540462862303355),(1579,8855301943827497287845),(1580,864791745917010068),(1581,9445872497403912102053),(1582,136904298922177),(1583,8855391997672062066729),(1584,68725651284027),(1585,68725315903548),(1586,131951059410985),(1587,14228299911),(1588,855784546460950663),(1589,495452590437023782),(1590,9335065929974743187604),(1591,139101174472878),(1592,1531292598487629877),(1593,1071984270167023814),(1594,1135033556780195901),(1595,16911966269),(1596,37783101318059662709923844),(1597,9445818439364506919072),(1598,1130533264211607716),(1599,77380587570812985120686244),(1600,9445872497403912110252),(1601,125355601207437),(1602,193528878342238),(1603,990909030103941189),(1604,4612194981816639930460),(1605,77380587534764394274947232),(1606,121510263562405),(1607,238052656554032),(1608,37783101282034713109168169),(1609,3136320334185749331972),(1610,107605835413471985255350294),(1611,139100905971776),(1612,53332018757654),(1613,6510329941),(1614,1040432131183337631),(1615,1080994217999302821),(1616,208915598639163),(1617,15384967400829514850324),(1618,31131979875570177766735876),(1619,77380587534779238151790760),(1620,218256749289476),(1621,208919893876828),(1622,1711436585461653564),(1623,25636380763),(1624,1837530776884428881),(1625,963857187447693335),(1626,34155733477832071730741252),(1627,13577312605488041033805),(1628,1130522268155822230),(1629,1788082989398564895),(1630,34155733477832074415423532),(1631,18790547461),(1632,194070110986262),(1633,170427993702431),(1634,71335183677961896854192325),(1635,116561454211218),(1636,77380587498735597255950484),(1637,1720545488266518559),(1638,7932955736241568268447),(1639,188022327394323),(1640,1441214007528095785),(1641,4132476041012858945552),(1642,1720545485649223727),(1643,37480722248671019093557292),(1644,1531274456948449300),(1645,307042983687456031321362907180),(1646,131957436063918),(1647,9335065929974743187652),(1648,11437229051169969717255),(1649,186925366026322),(1650,6510305365),(1651,13209309965288424874031),(1652,869295345343127702),(1653,170427993473043),(1654,20804198419),(1655,968380035039117471),(1656,968380035039142047),(1657,1841989291568414724),(1658,544958097450631176),(1659,23623114843),(1660,193520556793941),(1661,1153060605445120093),(1662,153937332396051),(1663,436900847076155412),(1664,563003285909766175),(1665,170429872791574),(1666,130307430326404),(1667,1837662169597747281),(1668,108313439215748),(1669,1720568579890094159),(1670,13209454080476299665487),(1671,153935319130120),(1672,2542568099300901199494519804879232591740412044),(1673,140754200436905),(1674,21476409392),(1675,563017030140936257),(1676,14094442994582253355158),(1677,972895727079120967),(1678,1468220762757849127),(1679,210014103674911),(1680,20871757918),(1681,8117540287063797440645),(1682,633901773121805020831254225044),(1683,1288081174165708814),(1684,114861087508179586625601596),(1685,77378373745322217581052063),(1686,1585329197751697485),(1687,1585329197751640141),(1688,197366028582950),(1689,175930249584699),(1690,10920657160112907026437),(1691,1823980390281453574),(1692,222657614962764),(1693,7932964725840985636894),(1694,193520556802079),(1695,66526963793951),(1696,167679415926828),(1697,33852284393686771224117264),(1698,1333121018260430853),(1699,8191327264458147291268),(1700,1612345296145506342),(1701,13429788193594314162225),(1702,3099395315889243996164),(1703,3099395315889445421062),(1704,1396146124343336982),(1705,68727597441072),(1706,25636356155),(1707,1139542110049312935),(1708,1612345298225864751),(1709,1878069770868924493),(1710,153937332477957),(1711,4464575992129231691817),(1712,544994935452770340),(1713,841829755485587614731245502468),(1714,68727597703199),(1715,1396172513025081391),(1716,28789882900),(1717,1139516820879220884),(1718,25300205576),(1719,8120352776),(1720,1720568578346590287),(1721,29058670652),(1722,1265537886321950728),(1723,8120352788),(1724,1603340847884836932),(1725,1139516820879220900),(1726,9482446177196128600118),(1727,10000211990),(1728,6308765755),(1729,1603336998922854436),(1730,3320765255821505380356),(1731,544961945942654984),(1732,216195324518236168),(1733,115455884166449796097622060),(1734,1603372184301772868),(1735,35738154614804),(1736,217709812637772),(1737,1612345298024800335),(1738,855784546461147305),(1739,1531279404817883141),(1740,423374102792110102),(1741,66526963810396),(1742,139105066926284),(1743,170428262178838),(1744,14020088513050138124341),(1745,77380144655278989489987729),(1746,30528992813381748808515604),(1747,1013431426489106636),(1748,123709890928846),(1749,999917878961684551),(1750,66526963794000),(1751,14315177864286972772396),(1752,563003283426557983),(1753,62871669684270893737582734),(1754,4612194984565821636688),(1755,139104932864216),(1756,1139543209829392544),(1757,3579091739247999860758),(1758,1540298698834763798),(1759,68727597703262),(1760,10478165007368572076052),(1761,131404995559591),(1762,139104932790465),(1763,139104932995288),(1764,69521204589670402033369222),(1765,4169459609949858037808),(1766,66526963810389),(1767,1049447026616762533),(1768,3689691126247949647876),(1769,9335178527112722612397),(1770,8892375604550803300525),(1771,140754200436967),(1772,9187550532977523703905),(1773,1062977070912282788),(1774,140754200436965),(1775,1121526065091354820),(1776,824246153117843588),(1777,100615985488004),(1778,972895731307823254),(1779,9187519006128649724039),(1780,104465887043719),(1781,139104932995301),(1782,104465886789671),(1783,1121527164602982497),(1784,140754200355045),(1785,1139547609352544449),(1786,1720437186371412047),(1787,7121298999747663880337),(1788,549711270910478344306795102350),(1789,9445872506202488479932),(1790,24093081710),(1791,7969961830873688367239),(1792,1603340847884836900),(1793,8389599342),(1794,1531276106215890964),(1795,1540278906820018231),(1796,3088695),(1797,2547833),(1798,67628085731350),(1799,1126026915805282482),(1800,1387141674270367764),(1801,20736819220),(1802,990910679573217413),(1803,8389304385),(1804,1878051627853299780),(1805,18790916118),(1806,1544788004340949014),(1807,193520556761173),(1808,1535760461839351828),(1809,169337474687026),(1810,436895897663053884),(1811,12684566593),(1812,76473450434700800018350225),(1813,1950115267191676969),(1814,66524480462901),(1815,8389599297),(1816,2924853),(1817,1121518367436087446),(1818,36875853429412795251048468),(1819,170427993727007),(1820,1261055728110698504),(1821,1153058409979633880),(1822,1153058409308528856),(1823,999917878962176135),(1824,8191327264457945768071),(1825,1121518367436087431),(1826,8191322758108935348359),(1827,1121528813937500376),(1828,1121528813937500375),(1829,9335137996365948010660),(1830,12080816263),(1831,1139543212782297220),(1832,238047958810662),(1833,8191322758109539254407),(1834,77380587633858427940462738),(1835,25301065793),(1836,68727597834343),(1837,9187509969790390550692),(1838,1044962122512498852),(1839,9335178524913699397813),(1840,25692699239116721896177684),(1841,1153060608667254995),(1842,35737685082132),(1843,170430141227061),(1844,1135039063399170237),(1845,68725181661249),(1846,136904701575337),(1847,13577312605486631624745),(1848,8389402718),(1849,77380144848956864486310063),(1850,69521425955105635693084806),(1851,999919528296767638),(1852,68727597662261),(1853,8560329682331811217544),(1854,9445746397716004733009),(1855,9335137994716412084412),(1856,1040432131183288470),(1857,139104932995303),(1858,810740302977540228),(1859,1031424932129874068),(1860,70126147164367078200475797),(1861,175930249584693),(1862,1396149423549374502),(1863,131957436039345),(1864,1031430430090764457),(1865,1837528577726980174),(1866,1153058409375604949),(1867,887308094182588581),(1868,584377824689863841435209760933),(1869,108210298300736012535848998),(1870,1040457421293019305),(1871,563010433071169621),(1872,227055460081719),(1873,792726454291046533),(1874,762589200042650530362150666244),(1875,8449626711987856973988),(1876,8120885279),(1877,53332153114646),(1878,6973648475517619445893),(1879,869295345343258793),(1880,8120868886),(1881,8120336392),(1882,8560104494653659848837),(1883,10134429716),(1884,1044931881915940873),(1885,1603411766250586148),(1886,436899747094323220),(1887,153934379515921),(1888,66524144877606),(1889,116010624778388),(1890,544965794837348374),(1891,5192923331761425220963724221186220),(1892,1540282755446259767),(1893,131957435777167),(1894,1720443784515035223),(1895,193522435891280),(1896,70126220951341722831732870),(1897,104466155495590),(1898,37783101282035264005832754),(1899,75264340174670879870623957),(1900,115465403821309382422569039),(1901,193528073035870),(1902,1387144422915080212),(1903,4612122914324513988628),(1904,869295345141858454),(1905,66524144902182),(1906,116561924366501),(1907,77380587593332632860598448),(1908,1139534415213011092),(1909,1616859344019447902),(1910,9445872508950931742893),(1911,1540282755446358035),(1912,255042852133805447216663412740),(1913,56826586140754261115400559110198968324),(1914,56494725369673081613575009960063975428),(1915,1396163716931960851),(1916,15385147574503101579341),(1917,10773348927599706152964),(1918,1720563079982800927),(1919,131947905556497),(1920,869295344537821334),(1921,1657386790648406055),(1922,9335065929424987373764),(1923,126041880375618785197236244),(1924,4464598510126361813012),(1925,7464233777429770628539699872514124),(1926,7220817623877866079342033702862884),(1927,210014103625815),(1928,1720563081526566943),(1929,1720441585491435542),(1930,1837524728295251974),(1931,3505273228957730586668),(1932,1387155418501308469),(1933,77380587633869427217891501),(1934,193520556818509),(1935,1139547611097530584),(1936,136904567357609),(1938,30829305680793252013326340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293a09ec95305d9 0x16842ca415381a6 0x225a396c5550382 0x18ba791c8fb02ee) (w 0x35cc42f4f278c16 0x173a020c0411ae7 0x154425f85630792 0x17bc6354f2982ee)) (q (w 0x1b8439b4f2b8aa2 0x3cbe00b8f2d8306 0x3cc63aa873d0361 0x36da799c5030d65) (w 0x3e44ad4f35891a 0x161279cc0cd1e6f 0x286416d8f3b8c7e 0x20fc419877d1e7b))) (q (q (w 0x17ec53c8aaa9e7f 0x41c2404f41835e 0xf5c4214f43888a 0x210e0bb82be87af) (w 0x3d160f9802903d9 0x12127a3c6490d45 0x18527a4cc290752 0x25ac2fa86ad07d2)) (q (w 0x3d2e41d88231066 0xcea7a6c0f312b5 0x17fa7a7c1ff0406 0x6e45614f51845e) (w 0x24e2561c2ef05d6 0x3e416c49398636 0x1414079846c9ea7 0x3d5e02683a69eab)))) (q (q (q (w 0xe727acc0f91aed 0x39127adcb450f36 0x6a45554e45874a 0x3d7e5ee81249ebb) (w 0x255a7b0c1a90601 0x3d964b58f638cda 0x2fa27b3c5ef0435 0x3da6357892b0a02)) (q (w 0x39d6721843d1ce9 0x1ca26d5cdab0b11 0x24fc7ae45c58b8a 0x1541754f6b8e8a) (w 0x2e3c2b1405585d2 0x3db638d8e1a971f 0x2bd27b7cf6b03b9 0x29940f14f71808e))) (q (q (w 0x3dd60b3854c9ee7 0x7827bbc3950b31 0x2dc09d4f7980ce 0x1b9478a4f7b82b6) (w 0x3df61858cac9e2b 0x15ca7bfc5bd0c2d 0x1ea274bc5751d2e 0x138c3544f81886e)) (q (w 0x13cc07c8d989f07 0x13cc70e84709b33 0x3e1e1f48a7c9f0b 0x3e2625d84cd1689) (w 0x20fc419877d0de5 0x381a7c5c6590de7 0x1df407c8f8d9a06 0x3e3e419893d107e))))) (q (q (q (q (w 0x3852782c43d1e09 0x12027c8c4dd087a 0x12c455f4f93943a 0x3e5e23482dc9f2b) (w 0x6062b183830301 0x3e6610782130ac5 0x3e6e18683190eb1 0x3dbe0d481771edd)) (q (w 0x3e7614d829d1949 0xb5a7cfc4c11631 0x20fc3be81a91a92 0x1a126a4c8331432) (w 0x121a337c66f0972 0x19627d0c10d143a 0x1df47cb4fa39f1e 0x6a441f8d490de6))) (q (q (w 0x1641d446f38cba 0x3e962f987289f2f 0x1ff656087fd188d 0x47a7d3ca3b1ccd) (w 0x1aca7d4cba50e26 0x3e470e8965105a 0x32c5274fab89e6 0x3ebe37087409f5b)) (q (w 0x3e144b2858114f5 0x3e47d584f31c3a 0x3ec60b782c29f0b 0x255a7d9c3290fe9) (w 0x3ed6336880310b6 0xb5a0a2c14506bd 0x16fc3944fb7852e 0x25944164fb98b82)))) (q (q (q (w 0x3eee4958963105b 0x3ed45f74fbd81f2 0x3f060bb82ba9f7f 0x2b127e1c42d0899) (w 0x31347b14fc586de 0x3f1e02983a8989b 0x6627e4cca90ea9 0x13cc7644fcb8066)) (q (w 0x20d44a48a509d93 0x3ac4a84fcd8caa 0x17e43564fcf81ea 0x1942f54fd189ee) (w 0x3f5625a85269fa7 0x3f5e0bc83830ac9 0x3f660d5839918a1 0x11aa7edcca9023d))) (q (q (w 0x1c327eec3e71bea 0x17d430d4fdf815a 0x34dc0924fe187d2 0x1d540d38af49a6f) (w 0x14ac25a8cb09fc7 0x3dc37244b58a4e 0x17dc3aa4fe581da 0x19b45dc4fe79952)) (q (w 0xc8412f83569fd3 0x3fb612987569fd7 0x18527f7c1fd0e75 0x25242e186850782) (w 0xf0641d8823106a 0xde27f7cfef0365 0x2fcc4ab4ff1868e 0x3fd62178ef89fe7)))))) (q (q (q (q (q (w 0x3fde16181710fd5 0xb727fcc3ef0765 0x18dc2c24ffb8342 0x3ffe2f78bb91ffb) (w 0x14aa800c3eb0e51 0x131420a50039a0e 0x40160158390882b 0x401e03080f70241)) (q (w 0x30f2804c0f31aed 0x9944e04c3d8646 0x1b941cc846ea017 0x126c414500d9fca) (w 0x40461f784a4a01f 0x4042809c50308d6 0x172c343501187da 0x78c11681b6a02b))) (q (q (w 0xcc070501783be 0x35da80ccd6b1af6 0x19c0f1501b81da 0x407e0308120a03b) (w 0x184237804703bd 0x1b04653502181ee 0x19c43435023866a 0x77c77d81e08ce3)) (q (w 0xfb400c8a9a9df7 0x492812c46f0242 0x381481250278032 0x113422783c7125a) (w 0x160416e5025885e 0x2f7c4e050299e26 0x40b60bb8edca057 0x140c3368ff50765)))) (q (q (q (w 0x5ec161502f89fa 0x126c7fc50318632 0xbc27fcc6b10d66 0x1b041bb89f71602) (w 0x40ce7f28d769603 0x20a280ac3212029 0x126c787839d0afe 0x19c224dc96b0762)) (q (w 0x1b041bd457f8622 0x1b947fc5035866a 0xe5c0d287289ff3 0x40e60e58596a06f) (w 0x81281dc66b0d61 0xbac81ec341068a 0x1e342dd8d8ca07f 0x5469a478d8d56))) (q (q (w 0x5400f81e29a6b 0x5c418c82c29b1b 0x410e301859aa083 0x1ee416182130b9d) (w 0x50c580504582ee 0x2c062f085788287 0x2d12823c08300b5 0x3742824c4cb0972)) (q (w 0x412e226844f078e 0x278c1858fb118fd 0x1afc4674fb18ba6 0xbc742504d8d7a) (w 0x3a166528584805f 0xb0a827c2b31051 0x1622828c171064a 0x8440f150538352))))) (q (q (q (q (w 0x415e3228572a0ab 0x33aa82cc59d0ae5 0x17840cc40fb81f6 0x416e0d4839c99d7) (w 0x30ea82cc55520b1 0x424177505d8d92 0x41860d281dca0bf 0x2ba831c28b1fe1)) (q (w 0x175c2ba40af8252 0xdd2832c5ab0316 0xcbc4e9506782ca 0x3a4433d8ec6a0d3) (w 0x9c45d789d313ee 0x3b1e19a903513b2 0xdec1ba834113a5 0x31bc4e98b9aa0d7))) (q (q (w 0x11ba5cdd06b065e 0x168472e506d807e 0xc3418c8756a0df 0x41ce081800ea0e3) (w 0x159283ac0d31159 0xc4442050778aa2 0x15a62de8568a0f3 0x272837c18f20dd)) (q (w 0xa04102409d810e 0x3cc70d427584ea 0x41f60b28876a0f7 0x81283fc18f1661) (w 0x3fc21a5c34d0696 0x2a1c3534ff1a0d2 0x4206011904aa0d3 0x29f2057c29d015d)))) (q (q (q (w 0x17cc30d50838706 0x421e1518e80a10b 0xba2844c2531381 0x41f445e508b8382) (w 0x3b1e3608ec6a0fb 0x41aa846c1bf20bd 0x30144f54ff19fe2 0x5947f84c05866a)) (q (w 0x9f44c04ff18d82 0xcbc4e98116a0d7 0x16ac0cf508f866e 0x1b92848c1eb03e6) (w 0x40ca849c0c501a2 0x113c1e383b3204e 0x1c7421780cd142e 0x195441a899f107e))) (q (q (w 0x1aba813c50309fa 0x61c1a550338bee 0x397284aca871662 0x25ac7fc4e5d831e) (w 0x24f4217846b008a 0x646b640459066 0x33450b83c7008a 0x26ec32a90271826)) (q (w 0x1168138c1301da 0x26ee74e8be70e59 0x285e3578f5106ad 0x304e35e841d0a91) (w 0x185a6b6cadd06ad 0x31bc1ba4f518bee 0x16ac2e990569ff3 0x83c0c15027944e))))))) (q (q (q (q (q (q (w 0x8c2ae8dd0a0af 0x157622782bf078e 0x2bba84bc28506ed 0x2bbe63884cf0652) (w 0x3b462d38ed10b2d 0x186a84ccbe70b29 0x2e40074ab19562 0x316284dc5570ca2)) (q (w 0x42761518b53207e 0x2682757ceaf168d 0x26862178e1f0986 0x2ece33683231765) (w 0x113a70fc04511cd 0x6064cf89330302 0x21ec2828c171729 0x3a1c2ab86510cd6))) (q (q (w 0x2e8c1d34c178546 0x199433485990d72 0x44c05c8c170b4e 0x2e8e0738467088e) (w 0x6409483f514f9 0x5440aa844f0d66 0x1cbc4cf885d023a 0x1f443e48abb0e3a)) (q (w 0x262c49684cd0976 0x2e8c01c887b0a0a 0xd2c5c08a871882 0x39c1a9842f05ce) (w 0x387c1518b53059a 0x1efc84d4151819a 0x37a417481b90382 0x2a74166818d02a2)))) (q (q (q (w 0xd2a0a8c2a31d0e 0x2eca1fac2e71d5a 0x2e8e47487bf885e 0xfd417481b9150e) (w 0x2c40708b4f1792 0x334233844702a2 0x311432841518546 0x3840c38557016a)) (q (w 0x2a1c5a78b3120fe 0x421c621909d1746 0xa8c066844702a2 0xb345438b8082a3) (w 0x2d1c81e8a0a87eb 0x61c81f4b818666 0x36525c0cb811662 0xb345a98b47207a))) (q (q (w 0xa8c7574ba38546 0x305c5a780e0982f 0x111c4648ba30162 0x2a1c5da88d89747) (w 0x8125dac42f0616 0x61c2ab80b5166a 0x2d3c598907f001e 0x24a484383f5176a)) (q (w 0xa8c17681bf1886 0xa8c0a88ba31702 0x3d5c0f94151819a 0x2f9c20082050502) (w 0x169c4a98825048e 0xbb4154864d05de 0x5460a888a687eb 0x1b7259ac5a70cc9))))) (q (q (q (q (w 0x25d45624b818316 0x2e8e2178e6a92eb 0x2ed626780cd1671 0x10bc27984c11b75) (w 0x3ab630185949cd7 0x2552735c0f91cd5 0x10bc227847d88fa 0x426e27a8dba9d5f)) (q (w 0x10bc066847d1775 0x304e2898c1288fb 0xb7284fc3d50a91 0x2d1449f80fb1ee2) (w 0x47c1f683830e26 0x3345c68f391d5e 0x231407c84cd0976 0x18143184f39808a))) (q (q (w 0x428606689b09ee3 0x23142178f3901f2 0x38744964f39808a 0x363a851c0f909e6) (w 0x3ce2852c30b019a 0x2aec8124f3982a2 0x1dd43bd899f0e36 0x15e41538cc6a04b)) (q (w 0xc2c1698c2d0596 0x111c59c86890b76 0x2eec507884f0cda 0x63c21780cd099e) (w 0x331e79c80451226 0x2fca853c6bd144d 0xa5c1654bf38bde 0x33481290a505b2)))) (q (q (q (w 0x3a8c11f8204a14b 0xa9c35280e10bc2 0xb4c16583730c92 0xcd474886c113a6) (w 0x231422390a511ae 0x1144908913031e 0x3a8c755890a9d47 0x3ce466380f9008a)) (q (w 0x331e0a88045118a 0x2112723c5af1c8d 0x2cbc2ba4ea39eca 0x209a79cc5771d57) (w 0x20ac42850a58f16 0x20ae3368ac501f2 0x23a248bc91b122e 0x245c2a888e51daa))) (q (q (w 0xb4c167830b052e 0x40bc39c8180922f 0x86c7de885704be 0x2c2433685ef0d5e) (w 0x154447488e51192 0x22dc48b80bf11c6 0x60621786c30d8e 0x245e2178917116d)) (q (w 0x2c2433684cf1671 0x16bc48b80bf11d2 0x74c21781810cca 0x6064708cc702a2) (w 0xa5c474882b11c9 0x20ae16982cf0616 0x2fc4748bb31191 0x54421788b71056)))))) (q (q (q (q (q (w 0x169c33286c71786 0x6064708cc70302 0x237a415c5af1781 0x245e45b88e91cd6) (w 0x3d420c0c1510302 0x25ac3574bb395ba 0x17bc70087f11783 0x381c0238f149cd7)) (q (w 0x1fc43be893d05ba 0xb6276ac0f90ff6 0x112431f8bd70eea 0x34476a85690ac6) (w 0x112607c842f018a 0x32522b4c0f91ad1 0x11242b4877b0ff2 0x19b47358fbd0a06))) (q (q (w 0x23a44728b0901f2 0x6040b78151116e 0x606663882b11c2 0x6060c08151122d) (w 0x3aba224c5af1e3d 0x3ec37247f9819a 0x1c4c1cc83b3127e 0x1d2c4d884970a06)) (q (w 0x3e42178f3712aa 0x238c3fc837f0706 0x22dc06686b9166a 0x2aec42e89f88e97) (w 0x238c279892d122f 0x237c2248e6d11ca 0x22dc07c874b0922 0x331c0a88467088e)))) (q (q (q (w 0x15d20c0c8e10302 0x397459a87b71666 0x11260c785ad0aaa 0x8941ec882b0bd1) (w 0x30bc16985770aea 0x2cba3a5c18f0b5a 0x2cbe2bb8575006a 0x31340d0824d1cb5)) (q (w 0x23a407c902505ba 0x238c47288c9116e 0x20ac332830b0d8e 0x1d2c05f8b2f185a) (w 0x11240c785ad0ab2 0x199424886b9088e 0x111c0c085ad0cd2 0x546663815108ce))) (q (q (w 0xb3416982a513a1 0x17cc0d785848303 0x17162e185c48893 0x3c320a8c151114d) (w 0x1584225474b8c6e 0x20ae11986ae8ac3 0x10bc4e8c4cf2141 0x32561c88a7e9667)) (q (w 0xeea663c5ad0cc9 0x15926b4c4d709be 0x24cc3d4844f056a 0x2e7c0a842b5933e) (w 0x5fc6b68ea4973f 0x1f1437782c32062 0x113c651878310ae 0x39761298f509cb7))))) (q (q (q (q (w 0xfd25cfcb9f11d1 0x413c3dd4e6b8382 0x1f32757c44f140e 0x251276ac503072e) (w 0x7047684f0d81f2 0x2b0e1a58ac29da3 0x238a817c9ff1271 0x6843de504f8b4e)) (q (w 0x37f66fe8c468f7b 0x3a850c16f1c01 0x35c4d050a997ca 0xbb43de844ea157) (w 0x15ec326854f06fa 0x386442b47bd8aea 0x132c25c87289c33 0x2ae655c85cca15b))) (q (q (w 0x3b4a857c4170a59 0x1efa1b3c9d306ce 0x108c2a64ed381a6 0x1414267898aa163) (w 0x13cc4c550b381e6 0x2de65bc887aa16b 0x2b4a85bc41d0c15 0xe647784ad3885e)) (q (w 0x42e606b81509de3 0x242a85dcbbd13f1 0x105c30d50bda156 0x43064b589f8a17f) (w 0x420a861c26906b9 0x1c5408f508386fe 0x396a862c0d3205e 0x396e31f863b1d5e)))) (q (q (q (w 0x3972757c29d2106 0x2bd41d987550b7e 0xc34377860f0dca 0x113c73087c50632) (w 0x207c0768e61a106 0x10bc757902f218a 0x482841c15101a6 0x3dc38a87c920da)) (q (w 0x256e069895aa0db 0x207c73050c582a2 0x3992730ceaf205e 0x40be0a88eaf81a6) (w 0xfc40da82530469 0x40c42358ef30eae 0x1b8437787cb0e76 0xe0c42f88590db2))) (q (q (w 0x18ec14d8e5b0d5a 0x39841d685f5205e 0x54406981d3085e 0x431407b80ed01f2) (w 0x11342ae87aa836b 0x24f424d846a846b 0x3f943cf82350ece 0x10bc227844d0706)) (q (w 0x19cc07b80ed01a6 0x8d44cb87ba846b 0x17dc50642358ce6 0x15763ab82530937) (w 0x40c40bd85c114d1 0x396c1c186e10aba 0x6d411a863f0536 0x10bc86280ed01ee)))))))) (q (q (q (q (q (q (q (w 0x3d320dac15101a6 0x108c1dd42358a0a 0x4204161455d883a 0x1eae4ff899f1946) (w 0xb0a651c35f0f06 0x34c79b4e5b802e 0x176c81e83729de7 0x17843de4f4d8516)) (q (w 0x241c48285ad0316 0x11a47358ac31cc2 0x119c07380ed01ee 0x41d427e8503085e) (w 0x242428288810562 0x387c4bf86b90d6e 0x1ef60a88b9f0d02 0x1ef4730c31b1b1d))) (q (q (w 0x25fc0a882b120ea 0x387c5cf86b90d02 0x1ef478688bc8f7b 0x387c5cf86b902a2) (w 0xbb40d08c6a8f7b 0x17bc36e864d0a9e 0x39ac56189070316 0x22042d6895b01ce)) (q (w 0x41d40da8235120a 0x25fc0a882b108ce 0x1ae435b89090d02 0x256e3de8e1f173e) (w 0x1ef44ad8ef31179 0x2e7c70f86b902a2 0x1ef456984f30f7b 0x19dc47247bd82a2)))) (q (q (q (w 0x2b0e5cf8e1f12b7 0x3ea2569d04f0cc9 0x3cc25cfc0f70732 0x1eac5254c6b84be) (w 0x2e7c8418e6101da 0x10bc28184fd0636 0x2b4c2f781512172 0x1eae5618e1f0f7a)) (q (w 0x387c66381b511c1 0x6d63d58ac30f7a 0x24cc15a866b0ac1 0x3cc08f42b5933e) (w 0x1eae83583748ac3 0xdea525c4910ccd 0x21ec0b2908f0f56 0xad43b88ef08f57))) (q (q (w 0x12ec3e887c9015e 0x262c23687cd099a 0x1eac2a880f30a0a 0x256c52588e10bde) (w 0x10bc2338447198e 0x23240a880d30f7a 0x10e2057c7bd15a6 0x8e44fb42b59432)) (q (w 0x241c6f889048977 0x1f3655d846a8f57 0x3fe24adc9ab0899 0x1d3c15a498b989e) (w 0x5dc2b187fb0fe2 0x329a15ac2990aa2 0x26ae19a8c8b0a7a 0x81433d82a51751))))) (q (q (q (q (w 0x249475f4abb975e 0x2c41764ac395d6 0x7fc07081cf15a7 0x12ac5a78b9f98ce) (w 0x2ea619a82a31ad6 0x2c6a5d7c63f140d 0x1dd481289ff02ee 0x313e06980f91cce)) (q (w 0x2f1a496cbb11259 0x22da5d8c3950342 0x2f72627c893189e 0xcdc3bf4ef1982a) (w 0x21ec1a3816506ea 0x405a779c0e701e6 0x1d4c39d8ab52042 0x1bac227844d078e))) (q (q (w 0x140c27e899f127a 0x24b438a87130e32 0x10bc7788ef30242 0x224c16a857d01a6) (w 0x199c332859f0922 0x1aec2338447189e 0xde419782828e33 0x2ad61a381611646)) (q (w 0x2c8e07985051259 0x16cc43d81651b71 0x5944c54ef38ab2 0x39c4c5c87b068e) (w 0x24b6591892d1e1b 0x40c0848011001d 0x1e3c43d898b070e 0x113c22683c70ea2)))) (q (q (q (w 0x10bc0908715133e 0x140c0698ef11646 0x3bcc4968f0d09fa 0x111c2488ef11646) (w 0x199c38c80d308ce 0x224c35d8c4f0cca 0x1d462488dc48e33 0x1994333859f1355)) (q (w 0x2aea3c7c6bb114e 0xcd40b3903504ee 0x31946ba8120925b 0x22dc47180f90352) (w 0x26ac6f5892d17ba 0x33445386650cce 0x119c22387510f1e 0x24b644987190d76))) (q (q (w 0x64c55dcbab207d 0x35ac6bd8ba9169e 0x1e3c45383350546 0x1c644968751088e) (w 0x2be0578467088e 0x1f0437787f70f71 0x2be402a47198f8a 0x1c64226475185d2)) (q (w 0xb0c50987b88f1f 0x2be05788c8925b 0x1a941b985db1301 0x17dc2fa874a9427) (w 0x1d2e6aa86b30d62 0x2c8e2b98ceb0aed 0xdca5d4cc6f06ed 0x274c0f94c4f84e2)))))) (q (q (q (q (q (w 0x200c7eb843899d7 0x1dd43bc89330dd6 0x35d614c81770aa2 0x3bce50c896b1ffd) (w 0x1ee2786c0671b11 0x267c499844d19f6 0x42642cb47b993fe 0x2be0578e1e99f7)) (q (w 0x1fcc70fd03d05d1 0x1aa27d4c2a30382 0x1fcc81e4ff98bce 0x40be4c090969fff) (w 0x41f2818c04900dd 0x24ea81ac0f901e6 0xb0a827cb1b20ae 0x8ac7fb5057967a))) (q (q (w 0x41d64298284a0d7 0x11343e286ef1db9 0x176c1024edd8962 0x420e33288e6a103) (w 0x2eda847c5a311cd 0x423c841509784f6 0x1af485e88b2a107 0x18b2841d0830d6e)) (q (w 0x1af485e5099846e 0x40344089044a173 0x1f0414e86ef0fee 0xe0c226895b0f8a) (w 0x5dc2a88a0706fe 0x1f9a4adc0d3085e 0x8ac37788292082 0x158c10287fb0fe2)))) (q (q (q (w 0x16ec2ed866b0cf6 0x1aac353906d0706 0x154476e87b9140e 0x34c47088e302ee) (w 0x420c05786b7085e 0x1fc66ba8f5c8fcf 0x38023f3c7e7114d 0x190c3b685bb0fee)) (q (w 0x18aa321c1770586 0x90c84c48298c0a 0x3ca4103833a9aeb 0x1fdc14e900d1022) (w 0x1db41c18e35127a 0x281c335867b0ece 0x5dc2a886430586 0xc2c1a98681085e))) (q (q (w 0x238c47080d3015e 0x1f9c35b90830c1a 0x190e4df8a1e8677 0x2e3a19dc33b114d) (w 0xa743708ca517be 0xb0c8208aa5061a 0x16ec70087fb0dde 0x1a044ad84b10d56)) (q (w 0x40842a88a070706 0x1ee43a381770f92 0x35c306842f015e 0x7741a58dec8f73) (w 0x20447948d4b040e 0x47c0bb80e71fca 0x183434082351112 0x10bc503837f0706))))) (q (q (q (q (w 0x22cc0bb8e010aa2 0x1dbc37587f70e36 0xc2c0bb82c30eda 0x420c48c90b90f72) (w 0x35c19d88b31226 0x23123dcc33b1166 0x244c48c87b90fe2 0xcee841833b1166)) (q (w 0x377a3dcc2170c69 0x1f262d48555198a 0x101c073815917b9 0x494093822b0c16) (w 0x5247fb862b023e 0x21ec29c852f0636 0x42ac2b0900711be 0x1f1438e86ef0e56))) (q (q (w 0x1f24258842f089a 0x198c22385d30a3a 0xcec05785a90d6e 0x15d2093c8a7019a) (w 0x239a0acce970f72 0x3b92093c893024e 0x19142b9857507ae 0x16a42e986b7183e)) (q (w 0x18ae2ce8dda8677 0x49c3dcc94f11c9 0x1f2644980d7015e 0x29c04f823b0525) (w 0x1fc61a5877e8fcf 0x2d8407b80ed1945 0x191474b48b3885e 0xc6c057494f8d46)))) (q (q (q (w 0x2bc13285591166 0x224c09387c911ca 0xf0c66b412781ae 0x22ce03081228f93) (w 0x229a4adc0ed0dc1 0xf544174127824e 0xe445914a078d46 0x15e25c7c0091647)) (q (w 0x94c838421f843e 0x33162f88fa49947 0xaf2321c643149d 0x34224d3c299134e) (w 0xa8c42a4a4f8062 0x34262448f9090ab 0x336a6edc6bd1dcd 0xd844fe4cdb841a))) (q (q (w 0x13fe21a84fe86c3 0x3d324fec48b1ce9 0x6bc74d4ded8d7e 0x39d606590089c6b) (w 0x262a4d5c6c11355 0x5dc21c498b8d82 0x3a6e1f48fdc8873 0x2efa76ecc931de9)) (q (w 0x2c41754ee58d72 0xb340c980e10696 0x3b9e1518b31169e 0x2a1c5b080e71885) (w 0x2245ac4ef58616 0x3c3407083bb10d2 0x14bc26b84df0a7a 0x2d3c1668ca702de))))))) (q (q (q (q (q (q (w 0x99464e8a871662 0x199c52588e510f6 0xbb25acce830546 0x2d3c0b78de31696) (w 0x99464e8a871662 0x2d6435c89091102 0x237a5a5ce830546 0x2d2c2cf86650d72)) (q (w 0x2bc2338447046a 0x12aa5a5c1271342 0xa8c5a782cd173e 0x310c0738d8e96b3) (w 0x111c5ac830b150e 0x3bd47734b59815e 0x37ac43d88e504ca 0x2bc223823516b2))) (q (q (w 0x3d6a093c1271696 0x26c40d481a7078e 0x13f449f82dd0ff2 0x255479b83ed0e26) (w 0x22dc21780f9171a 0x164a093c893024e 0x1f2430d423587f2 0x1aac33d90808f93)) (q (w 0x6d405747f98d4e 0x1bac21c40af824e 0x192417841279432 0x17d42f78f14836b) (w 0x2d6610986169697 0x1c4a057c0af11cd 0x190c1ac46ed8dda 0x2be06680ae8c87)))) (q (q (q (w 0x1d525c6c33117c1 0x3ff44ab4b9f853e 0x17ec6908d669dcf 0x359e35b8e3a9a43) (w 0x2ba77aca870301 0x3a6431540af808a 0xf9c7ad4e998aaa 0x16642f686b29e1b)) (q (w 0x24f44b58a6b072a 0x2a1c640459989e6 0x3ca632286a69903 0x26ea79bc5031e29) (w 0x39c4b349bb848e 0x3c74669852a9e9b 0x1c6c4d18d0b1d7e 0xafc3b3876f12d6))) (q (q (w 0x14ac67b8f0c9ebb 0x268c8368a6b1e3a 0x1d9c3b789ff127a 0x13cc2be831b0586) (w 0x18e421a8f5c9e1b 0x23840bb8f0d0c82 0x13cc30688a71126 0x3d7642f89309e1b)) (q (w 0x239c46d8e9511bd 0x242a7d2c0af1f23 0x3c347d286b70d7a 0x27fc499892c9e1b) (w 0x423c786492d82ee 0x25764ae811e9e1b 0xa740768e13057d 0x28be2798a2e9c27))))) (q (q (q (q (w 0x257224dc49b0ead 0x126a4aec43701da 0x47a7d2c30d0632 0x24d607b803f126a) (w 0x3c1a7d2cca31f49 0x1ae47c84f0793fe 0x1ee44494f9191be 0x6da3dccf0d114e)) (q (w 0x7f439d81b7807a 0x19e44174f0d83c6 0x9942798a0c9fbb 0x147476b84909fef) (w 0x239228ecd670ba6 0x37bc2f6851d1fee 0x2bc7c884670a3e 0x147647387b90b3e))) (q (q (w 0x224a3dcc4e10775 0x2ac4295451d8a3a 0x3b5e5ab88c89563 0x2ad438e907b10f5) (w 0x2b0c29388690fd2 0x21ea7c8c4b109e6 0x47c43480f3156a 0x3e4449687151d7e)) (q (w 0x232445b86bb11c2 0x3b5c2d188a711ca 0x25fc3324f918a3a 0x305462f4ff78d02) (w 0x23b40bb8ef11b12 0x3b9446f4c5f91de 0x22dc0578c5f2043 0x3b944564c5f9192)))) (q (q (q (w 0x3fdc2d18c5f1152 0x317e28e80af1f22 0x224c62f859f1dad 0x119228ec8e70a3a) (w 0xe3c4f78c5f8066 0xddc13b89f69f23 0x1f5c0ed82c284ef 0x76e32c883f0dde)) (q (w 0x1a9c7fbc4f32075 0x3e540ed830b2077 0x1c744b589a3024a 0x196441f8833107a) (w 0xc348155045914e 0x1a9c11286a2a0db 0x1fc455f84b11fee 0x158408f887301ce))) (q (q (w 0x20f438e896b1346 0x223c32c883f1066 0x20f22b0c51d208a 0x31ba2c7c6590b1e) (w 0xa3c0b08277176e 0x239443d8869068e 0x174279852b0816 0x1c744d18ebf024a)) (q (w 0x2ede32c883f107a 0x3c5453584351969 0x29ae279852b081a 0x49408f806501da) (w 0x1c7449e89a3200e 0x197441f8833107a 0x12c4464857d176e 0x147480485610b1e)))))) (q (q (q (q (q (w 0x41ac637458f9126 0x21946038bb78616 0x1c743778ebf200e 0x223c4518659107e) (w 0x40242c78877116a 0x3e522b0c51d0ac2 0x163e32c883d1346 0x219615e83591149)) (q (w 0xc2c432863b0f9d 0x3fdc36985db0d52 0x158428f858f0fe2 0x20cc4b586ef0f16) (w 0x20fc38e811f01ce 0x1f3e28e86530cb2 0x21d4370906d03b5 0x19407687cf10f2))) (q (q (w 0x1c748038125023e 0x14748048659107e 0x1fc618d83588f9f 0x219632c883f0f16) (w 0x14743e7888d1122 0x21d676c852a8f9f 0x131c37284f30766 0x1940768abf096e)) (q (w 0x268c8038125023e 0x20f438e893d12d6 0x301e32c883f1066 0xec53580171459) (w 0x25ac4d18125023e 0x20f438e86ef127a 0x257432c883f1066 0x301c44687e5113a)))) (q (q (q (w 0x15f423387cf0d7e 0x76a3e7c51d0ac2 0x228c44781db8636 0x1f945358d7c8fcb) (w 0x49408f806501da 0x1c7449e89a3200e 0x196441f8833107a 0x15f434087cf111e)) (q (w 0xbc22b0c5610a3a 0xfbc78a47cf852e 0x40f40e387ce8fcb 0xc2c19b8c6f057a) (w 0x28b60e382048f9f 0x1c7409281db1191 0xd720edc659107e 0x224a535c3591946))) (q (q (w 0x76e453851d03b6 0x11ba603c175202d 0x190414e89651e6e 0x32d6044815c9947) (w 0x15e278ac0af11b5 0x6d279bc5df0712 0xddc35389f7038e 0x3e562b088de93ef)) (q (w 0x220a3e7c7cf13ed 0x37ec2dd85e11e0e 0xd141a08c6f040a 0x39c07987cf068e) (w 0x9da4fbc6c109ba 0x40f27fbc6c109ba 0x2f747fb88e10bc2 0xaf40bb830b1bf6))))) (q (q (q (q (w 0x4840328ca3057e 0x401c360857d13ee 0xd1c43949f7914e 0x47c07380f30f9e) (w 0x1c7441a89f7111a 0x20cc49e883f0dde 0x1f3e36084dd0cb2 0x3cc439806710c1)) (q (w 0x5940b38125023e 0x1c7478a8f950f9e 0x76c28e8659107e 0xdd425d837a8f9f) (w 0x12ec81a811e8977 0x401c26e86c1176e 0x223c45188b9117a 0x1c7437781db0f9e))) (q (q (w 0x14740578659107e 0x1fc446b41db8ac2 0x2afa28ec78b1cd6 0x39c28e85618fd2) (w 0x158228ec4b108ce 0x12c428e811f0e3a 0x19240738e808a3b 0x24f44b58bfa8ac3)) (q (w 0x13cc2b0811f0e26 0x15860e08f290d4e 0x169c76880571049 0x3d14111819e8f9f) (w 0x1e2468a47f183da 0x1fc4126811f0e36 0x1f3c32285550d52 0x119c2d38e6b01ce)))) (q (q (q (w 0xc6c32147f18382 0x14743f888d709e6 0x1e94235451d83b6 0x8e611c82048f4b) (w 0x86432682e905f6 0x169c73581ed0f9e 0x13cc32147f18382 0xb0c0b787f111ae)) (q (w 0x76c233851d0616 0x12c413785608a3b 0x13cc59a88d70a4e 0x13cc49885988ac3) (w 0x1fc64b581c10b4e 0x1b4c2d28f5d0b31 0x15843f884f30382 0x27fc37789a30f06))) (q (q (w 0x76c28e87670ede 0xfd40738e608a3b 0x119c28e890b119e 0x22dc45381db0382) (w 0x239c35c8b3487eb 0x2cd21fac1db07ea 0xfd4473851d8d76 0x12c46cd43f583b6)) (q (w 0x15540c889ee8ac3 0xd2c0c48e7a8b33 0x1fc60848103001e 0xfd2396c9bb0e59) (w 0x3fb41ae486190ca 0x22361ac830f063e 0xc7c3ab48a38f16 0x218445349bb861e))))))))) (q (q (q (q (q (q (q (q (w 0xc4c192875690c3 0x2afe1e8839293ef 0x262a430c8611191 0x262e08f80e701e6) (w 0x39c0798f0110f5 0x76c43081c11aee 0xaf20edc8b707ea 0x2fe423543f58536)) (q (w 0x218635989310bda 0x19642f68f771f1d 0x3fec07c896b1e26 0x31245fcc0f9127e) (w 0x20fc3be8e6697f7 0x8241af4ca38cb2 0x76a68ac3190586 0x24fc4b34e6192aa))) (q (q (w 0x76c07c8e610e26 0x2554750871283b7 0x39ee77288da9cc3 0x269a0edc1db114d) (w 0xeea4d3c31904be 0xe242cb85950802 0x19ec33c846303ce 0x3b462d085550c8e)) (q (w 0x3d1e7a3862312a5 0xbba7aec3890775 0xf0c30b4f7780ae 0x229c06581da9f2b) (w 0x26b403087e483b7 0x22ca3f2c12308e2 0x10d466948b381ee 0x2c3423689ad07de)))) (q (q (q (w 0x229a1f7c4f308e2 0xc3c24d4fed8196 0x126e1ac8265063e 0x11b25b3c0f916cd) (w 0x2aaa21ac4fd086a 0x9a44314ff78346 0x20c04f486384ca 0x3fe07f8ce08107)) (q (w 0x24b43ec80bf190d 0x1f645c582c299c3 0x1c263ac87088fb3 0x1aac33d85db205d) (w 0x3543704b8b8d4e 0xe4c66f40c7818e 0x78c53282c29ff7 0x31e06389f694cb))) (q (q (w 0x253a4fbc9ff1085 0x354307494f866e 0x210c06a8438a02f 0x1de44ff86eb1006) (w 0x2cf470840d58eea 0x6a47624439823e 0x259415e4ec58532 0x1c5438989ff127a)) (q (w 0x3cc817c0cb1c36 0x411638d8ebea06b 0x3a662e9859d1d31 0x1dea235c63d08d5) (w 0x3f43bdce671eda 0x41ae07c8ec49edb 0x3202836c28b06e5 0xcd47768f292086))))) (q (q (q (q (w 0x3cfe79f865aa087 0x1924840c1870595 0xa2c8368a131302 0x1340425083866a) (w 0x7fc1008350810b 0x176c10c863086a3 0x42662ef83baa11f 0x1a92855cd0508b9)) (q (w 0x3db443946258c4a 0x1bbc69a8842a173 0xad470087fb0e9e 0xad60d4829902ee) (w 0x32c70d8b3d1085 0x42f449e8964a17b 0x21ec83d80f30e26 0x224c4708467161e))) (q (q (w 0x43163228c1ea17b 0x398285ecdeb2179 0x3d7a730c4f30196 0xb0c3b78ab50e36) (w 0x431e065830b116e 0x199431286490ea1 0x15f486388b7068e 0x3984470889302ee)) (q (w 0x189474188e28c4b 0x18b41fe83ba8c4b 0x189485e47518c6a 0x415c09246259bd6) (w 0x3d72730c31b0196 0x409e51390270cf2 0x115c7ae8679144d 0x174c6f78ddf0c02)))) (q (q (q (w 0x327c35244579ace 0x188c6888168993f 0x1a945098bd90bb6 0xb3416986491906) (w 0x1994142845906e6 0x199c6458b8d194e 0x23246f58a13866a 0xb4c3248c9e971b)) (q (w 0x329c2708459059a 0x2b3a64fc667066a 0x16ec2318acf86fa 0x3aec5084d118c8e) (w 0x33847e086470c7e 0x33860bb893309ba 0xc2c6fd8d110d4d 0x137449680bf19c2))) (q (q (w 0x1bbc4708ce19266 0x344632d883f106a 0x21cc6b3c5052069 0xcdc1978285022e) (w 0x40f44474ebb8616 0x59414290b906e6 0x1a9c25d85db0cf6 0x3aee26e8ebb1bf6)) (q (w 0x20fc41a86ef19c1 0x38c671882c299c3 0x220a81acce10cb5 0xa1408b90351ace) (w 0x415e19783370616 0x40d44418f6d117d 0x5941428373207a 0x1a9c25d85db0cf6)))))) (q (q (q (q (q (w 0x239c26e90571bf6 0x2fc7d84ebb9d76 0x10143184f6d88c6 0x15e47e584629f63) (w 0x18c43028c6e9f97 0x40d61978285083a 0xcbc63782851ee1 0x35ec59d819c9ee3)) (q (w 0x118a82bc3350546 0x27ac3238cc91b9e 0xcd4643878c9993 0x21da3c6c9eb0c8e) (w 0x3d64804907d1716 0x20d4499878d017e 0x3bb482b83350cb6 0x31bc3fc4b8b89ba))) (q (q (w 0x9d473982048ff3 0x174c322867b1702 0x32c70842758b56 0x42426e7c30b190f) (w 0x6e45058bc92062 0xa2c7f88c15207a 0x2141d54e7383fe 0x38547fd40858812)) (q (w 0x22c04243ab89ba 0x409a042c3b9076a 0x32c496427584ea 0x3dee7bd815c9ff7) (w 0x181c0e483a30b35 0x39d47f88886a04f 0xb2a818c8b11186 0xcd44f5818f0c92)))) (q (q (q (w 0x42f605880dea173 0xcd484085e71bf5 0x20be26e882f0c92 0x337a730c1771cc1) (w 0x13747ae90991cc6 0x398e7768c8099bf 0x426647182b103b5 0x14ac6868ebf19a5)) (q (w 0x183427980cb19ee 0x20cc50c883f0e3a 0x19642a8883d1346 0x357c0bb8d610792) (w 0x238446f90991126 0x4266064811e9abf 0x431e0ff827b1b65 0x1aac32380dd2155))) (q (q (w 0x321419a89eb0f1a 0x268c45388c90926 0x195c41a883d1266 0x357c279865308ce) (w 0x26ec1ac449391be 0x42ae263852c9abf 0x357c864c24f06b9 0x432e78e8f5a9abf)) (q (w 0x40ae67b875d2055 0x40aa064c0c91fc9 0x355478e852b1db2 0x24f444984f32057) (w 0x20f44d1883312d6 0x124e46f84930cb2 0x2382866c9bb0fad 0x18c37244938926))))) (q (q (q (q (w 0x257449a83b319a6 0x3c7467b80cb024a 0x3afa49ac4f30a56 0xcd465340c98192) (w 0x258c4168a32a19f 0xc7c12e40fd81fa 0x3b64669872904bb 0x268c2958f1d19ee)) (q (w 0x24f441f883d0f16 0x20b6279896b1aaa 0x28ce556895d1a6d 0x1f9269bcbdf2199) (w 0x140008fd901ee 0x1c746aa8d371466 0x25ac50c893d107e 0x3142002c6591066))) (q (q (w 0x4946b0846903ae 0x1aac55685bb1aee 0x3f64420830b1376 0x20cc50c883f0e3a) (w 0x3dc2002c0050cb2 0x3db47ae88c91db6 0x20f44d1883f0dde 0x278c33c86470ba6)) (q (w 0x1f96279865d144e 0x278c519c335114d 0x268c64287e51192 0x1f96279865d107a) (w 0x191419b83351d2d 0x32162e98a2713c6 0x118a3f2c7e50925 0x18c2164cc7f0592)))) (q (q (q (w 0x20f412689a31db6 0x1ab42f6865d0fae 0x174c32e883312d6 0x278c1858a270cd6) (w 0x124c3f2858f09e6 0x9ec102449391be 0x6de0db81dc84f7 0x286441a893316b5)) (q (w 0x163e41d88231066 0x1d72356c0f9116d 0x126e78e849b19ee 0x268c2958ed91269) (w 0x20f438e893d12d6 0x1f9632c883f1066 0x3bca49ac1cb05d1 0x6a479f4b5b8352))) (q (q (w 0x34de13287d698ff 0x24f441e89a32055 0x13cc32e883312d6 0x3f628280fc9db7) (w 0x42aa63fc5ef18fd 0x3246694f3f8826 0x14ac76c83b307de 0x3262798cf71e3a)) (q (w 0x36121f7c0651fc9 0x3f946bb812300c2 0x32fe0328cbe9b0b 0x12dc2068cb11b0a) (w 0x17c41cb89829b0b 0x25ac49e88748be3 0x20f44d1883310eb 0x3b6604390c69307))))))) (q (q (q (q (q (q (w 0x3db618f825706bd 0x149c2958d850191 0x25ac49e883f0e3a 0x197441e89a31066) (w 0x3c72064c89309e6 0x20f44d180c909e6 0x12dc29340c98cba 0x31a46224d8589d6)) (q (w 0x17bc7874c698546 0x3f663ae888c9ee3 0x3f62743ce87116d 0x3e470d4fe59e7e) (w 0x33c06186e4a057 0x420e35f9082a157 0x13cc32e8ea11065 0x421c0738c0c9d43))) (q (q (w 0x20cc86087e4981b 0x430462447e58cb6 0x1f963f288a6a18f 0x1f963f281db11c5) (w 0x1e2c4168bd506b9 0x1974419896b107e 0x1f9627987e4905b 0xeea2c4c3950b11)) (q (w 0x19e412385d9010a 0x27ac3fc8eed0d56 0x158419a906d0516 0x2d9c0b48a390816) (w 0xcd484189d901ca 0x1a0445a88c31afa 0x3a84064851f08ce 0x1afc83640858fca)))) (q (q (q (w 0x2324072c3351ffe 0x1fba0b4c0c90fca 0x195435488350b76 0x2444007855118d2) (w 0x35ec83f80db02de 0xcd46b587f31ffe 0x149c258816911aa 0x15f404280c910aa)) (q (w 0x20ca042c9890fca 0x431c0424169a182 0x20cc4b589f9105a 0xd2c84640858cba) (w 0x21627980848fdf 0x22da488c18f1af5 0x13fc86549899d42 0x3cc49e89a308e2))) (q (q (w 0x2214419883d1306 0x3c01c89f10caa 0x21544698d6b01b6 0x303406487e5010a) (w 0x40ea042c7e50192 0x20b430686d31c4e 0x25ac4d185270962 0xd4c32e8833107a)) (q (w 0x262428f8653010a 0x3dc796408589e6 0x47c68a82c3053a 0x1e2c18d80cb057a) (w 0x196441f86ef0e3a 0x32472d81248193 0x1bbc38e831b0196 0x229a064c659107e))))) (q (q (q (q (w 0x21482684931d76 0x338445244ff8ca6 0x197427f889111a2 0x13fe042904d0926) (w 0x150431986051b39 0x9e46ed86470756 0x18cc20e83ba8fcb 0x376c3f28377048e)) (q (w 0xcd44f582790cf2 0x13fc73188c909ba 0x214826849309ba 0x22f471588ac8927) (w 0x223a27fc9071132 0x1f9641f877d1cce 0x3384487906b117d 0x13fc35e88a70fca))) (q (q (w 0x13fe0428657107e 0x329a3f2c08511bd 0x1f9435e84dd1c4e 0x124e24984ff105b) (w 0x241c44c86f31179 0x2e2c45a44ff810a 0x223e35e8085117e 0x124e32985b50925)) (q (w 0x22664698ec51149 0x5947e58c131eb9 0x224c43d8899066e 0x24f44b58efd01f2) (w 0x19146fd865d1066 0x174c50886470cf2 0x13fc35e849309ba 0x40d47ae8fca9133)))) (q (q (q (w 0x226445a88a5866e 0x19e432286bd1bf6 0x124c2e98a110c8e 0x37ec64b84ff09ba) (w 0x13fc24985d30d7a 0x1af47138dfa9133 0x226427f84930ba6 0x1af468888a68927)) (q (w 0x229227fc7e51126 0x191473f85d30d7a 0x137485386790c8e 0x22663f284ff1192) (w 0x3bb4452d0571191 0x124c44c84dd0d7a 0x325c73f49838fca 0x1f9426e88991306))) (q (q (w 0xd7c13188689133 0x3d7443d8c1302c6 0x429c33c8e7f0616 0x87c7e5498389ba) (w 0x19ac5ca88931306 0x39fc85386450c8e 0x1e2c4b584ff0ba6 0x137432e883f1066)) (q (w 0x1210fc8990fca 0x238c4708e630456 0x1af444c84dd1126 0x18c2002c7e5043e) (w 0xd2c0da8605046e 0x3bb44398de31cc6 0xe3c7ae841d1306 0x19ac33c82c9172a)))))) (q (q (q (q (q (w 0x174c73f90a70c8e 0x20cc3c5896b000a 0x226410f865d107e 0x1f9435e84dd0926) (w 0x229c7fd88e0800b 0x1f9432b883509ba 0x253c6fd41b59126 0x152420586150b76)) (q (w 0x21ec0b2816909d2 0x208c47285ef1e22 0x20cc41d893d12d6 0x238c46484dd0cba) (w 0x194c00285b7036a 0x1b0446441b58fca 0x23920dac7e5036a 0x20cc4b5866b12ae))) (q (q (w 0x6d426e8e5f0cba 0x6d647180050fca 0x232210fc1630a91 0x1bf481b41b5836a) (w 0x16fc5f785851e1e 0x163c50c896b0b82 0x15442f786571066 0x1444988e511c2)) (q (w 0x124e109835e8593 0x39bc1e18e9b19ae 0x25ac4118f0f17e2 0x20cc41d878b127a) (w 0x17bc132865d107e 0xb242ac889311ca 0x160da80050d02 0x238a0dacaad1375)))) (q (q (q (w 0x212420c4005800a 0x186c2df87530f5e 0xd8c6ca42c98c2e 0x262a27fc64f18de) (w 0x20fc38e88b70196 0x1e322dbcca30caa 0x137407c88a716ca 0x20d4499883f0e3a)) (q (w 0x3a302c6c10caa 0x1fcc72f80db18d2 0x229c6b58fff10aa 0x13742db8605116e) (w 0x386a2dbc8e10fca 0x181632a883f0e3a 0x16de46485b70009 0x1df407c90291f1d))) (q (q (w 0x1e36419896b107e 0x3c50580db1de9 0x212642a908d1bc6 0x2126424834d2129) (w 0x22f442488651159 0x21475488810f1a 0x41cc50548738cba 0x21ec42a8c81211a)) (q (w 0x22dc43d834b116e 0x1af44538eed1133 0x19743c6886509ba 0x142db88731d52) (w 0x3dc1cc847090e7 0x253e21b8eee915b 0x36c0c387ef001d 0x210418589fb1662))))) (q (q (q (q (w 0x230c458888710aa 0xb246ac8c6a8fdf 0x3c3c62386fd0732 0x1fbc2f785f117de) (w 0x25ac0e9808510ca 0x1e34754883b1046 0x21632e88331432 0xb2607b83991749)) (q (w 0x214064c1d30191 0x22c643985b7000a 0x22fc4588849115d 0x3aa43c680851106) (w 0x142db88730cba 0x137413a90a6810b 0x171c5f842758d7a 0x3cc439d825f0ea6))) (q (q (w 0x1b0485c45b78362 0x3262ac80c88b8f 0x21ea424d03111a9 0x3c4446488b71fe2) (w 0x25ac65188490bde 0xac432d8833127a 0x229a424c7e504ea 0x137442488c90b8e)) (q (w 0x212600280850fca 0x7dc12987c91cb9 0x1406480848f93 0x3a1c45340c99092) (w 0x3bcc6aa85b690e7 0x3c3c1cb84690f92 0x2d947f9896b0bde 0x1fbc2f782c910e6)))) (q (q (q (w 0x208c0648ea90f1a 0x20ec38e8a1912d6 0x1a0432e883f1066 0x1f9413a855903a6) (w 0x238c4248005010a 0x216133901c800b 0x12064c2891681 0x2fe4002427583b6)) (q (w 0x2322164c65d1066 0x1af477682c91992 0x16de13a87e509ba 0x16dc3c6c8a5111d) (w 0x1f9426e86bd1dda 0x20b413a45b784ea 0x1e322dbc5b70f93 0x197441f871d12aa))) (q (q (w 0x137413a86bd1dda 0x16dc05f87c90fca 0x1e3662d8c808b6f 0x9d426e90231191) (w 0x16e416447c98fca 0x1e32164c6530b6e 0x3344472478d950e 0x20fc3c5830b0fdf)) (q (w 0x3c340ee482d8cba 0x99418f830f2192 0x1d3c3c588e50fde 0xb4c0b7865d107e) (w 0x15f41648893105a 0x1f242db8275000a 0x228c65f895a8593 0x224c80388e5023e)))))))) (q (q (q (q (q (q (q (w 0x16dc3e482c9017e 0xb2632e883f0e3a 0x398a2dbc9971065 0x13403747c98406) (w 0x33ac82181671e8a 0x79c4648ec70516 0x169435e8eed0f92 0x9d43f284dd000a)) (q (w 0x3e8c45b47c98592 0xdcc123859b072a 0x17940f389d31902 0x20bc3558f290cf6) (w 0x1b047d483351cbe 0x9d43f284dd000a 0x1f263e488c90592 0x7f440d825f0bfd))) (q (q (w 0xc2c39d874306ae 0xa7c11982cd0366 0x3c4c2818047052e 0x25847d182dd05b2) (w 0x9d4002857d01f2 0x1df43c582c903a6 0x1974419896b107e 0x27ec45b481b8f92)) (q (w 0x1f2413a881b1c4e 0x39c84388b68f93 0x197441f871d023e 0x143e480bf1eb2) (w 0x1c4a164c2c904ea 0xb423e4c95517f2 0x35ba40dc6a90ae2 0xe3c2bc482d81f2)))) (q (q (q (w 0xeec8138c809093 0x3742ef85e1001e 0x3494355867901b6 0x232436083351cbe) (w 0x14164855504ea 0x3ab2447c7e509ba 0x15542ce85d31aea 0x65c42448a38d7a)) (q (w 0x228c4c387ee9093 0x1fbe449830b150e 0x1fbc73f900b11c9 0x1444782751126) (w 0x1fbe3f284dd0592 0x30944a9823d03dd 0xa9400781e7040a 0xc2c52f488f854e))) (q (q (w 0x3b44439881b17f2 0xac44648599111e 0x1f940c784dd0b8e 0x9d483785a11702) (w 0x1416485550fde 0x3e41268b609037 0xc2c34e889903da 0x1f2445b4873817e)) (q (w 0x3c0e1887320fe 0x3aa440d80bf01b6 0x63c2e385751192 0x16842cc8b8104ea) (w 0x15543f284dd0fde 0x239a002c0050592 0x18942d9427594ee 0x239c46f88c90cca))))) (q (q (q (q (w 0xb26453800504ea 0x190a2cccd4104d9 0x384c12786e120e2 0x398403280cb145e) (w 0x171e46f84f302ee 0x3dc0308399126d 0x238c46f84f30b8e 0x229c16488e11126)) (q (w 0xb2677288e681ef 0x3de07b85c7800a 0x36f2312c4591cc5 0x13cc07c8f851c3a) (w 0x48c51a87128c87 0x189462c47c989e6 0xfac76a46259886 0x33dc2958f1d19a6))) (q (q (w 0x39c3e48067146e 0x190c45b86670c4a 0x15443068a1309e6 0x14473889311c2) (w 0x190c45b462591be 0x18942d986648c87 0x238c00288e701ee 0x1e043ee849a81ef)) (q (w 0x994558840d2182 0x1adc47284f30bde 0x237c44980f704ea 0x3de00288e711c6) (w 0x3da13ac00511cd 0x1adc6eb80f78b8e 0x366445b462584ea 0x1d2a3e4c8e504ca)))) (q (q (q (w 0x1f24449474b9436 0x1f9637290028f93 0x1e2449e89a3129e 0xd7403280610f02) (w 0x2394279826514ce 0x76c3e482a31126 0x189631288df01ee 0x1f263128a7704e9)) (q (w 0x18940ed8c9f1191 0x1f2607b82750f92 0x1f2435b8b8d03b5 0x3b9407b82750c4a) (w 0x3e5c17740f784ea 0x1f2606e8c3e8c4b 0x1fbe21e848908fd 0x206e1dc84031bf1))) (q (q (w 0x21ce7c984e90d65 0x31ca447c9bf0d5d 0x7941b948998c02 0x228e4c284a483cb) (w 0x115a452ca6d0899 0x34c08f44578d6e 0x22c62538e14915f 0x102461c4f316e9)) (q (w 0x171434340418636 0x132452e45c5853e 0x255e0d18fe2926f 0x11aa1e7c3cf00f1) (w 0x418a235cd9307d2 0x145c1d4495b8d92 0xe9a4c1c4810906 0xbb4300847917ca)))))) (q (q (q (q (q (w 0x37f24c4c5950b2e 0x1640e6498b835e 0x1a320e6c5950b26 0x35c26782bd147a) (w 0x30d408b468d8652 0x31c24cbcc7b17ea 0x300a509c0d71c42 0xbf409a4a1b847e)) (q (w 0x1a9c517c157016e 0x10ac3118f1e946f 0x135c35183b70772 0x58c2a288e70cf2) (w 0x236a311c4d70a8e 0x28e605786a3800a 0x28e40ab8e7711b9 0x55e26b85470c46))) (q (q (w 0x28e40ab8a2111b9 0x3c46bb41578c46 0x28f633c86a68c47 0x39da533c0af11b9) (w 0x19e45338a21146e 0x233251bc4d70a8e 0x256253bc8cb000a 0x10fc63684af05fa)) (q (w 0x1a9c46d84d70cf2 0x28dc0ab84d70cf2 0xecc0748cf282af 0x256651c88dc895f) (w 0x55c4ac848911b5 0x28de073860492b3 0x3aca51cc0e71d61 0x28bc5054ab180ce)))) (q (q (q (w 0x28be353836318de 0x395202cc05905e1 0x2c7c1024b418cf2 0x2ac44494b1fa07a) (w 0x2d860668ab190d2 0x59c51788e712b2 0x123433c8a2109ae 0x28be360850b02ae)) (q (w 0x176c5b2c3370d55 0x121c1d48b1f1703 0x3405b81330176 0xedc1dc842b1682) (w 0x2c7c1d440b78886 0xee400681330176 0x4d417e81428177 0x11e478d903d0176))) (q (q (w 0x2dc7148679076e 0x1b0451081570a92 0x395205bc50b09ae 0x19e405b8487020e) (w 0x142c26b84431442 0xa0c5d440b78d82 0x3d1c1784087810e 0x21c215808f0492)) (q (w 0x57424380530752 0xee40988347021a 0x288405b8443076e 0x142c26b86c10a92) (w 0x13fc3534053945e 0x22a405788aa810f 0x23c73a887c811f 0x2372047c0af000a))))) (q (q (q (q (w 0xb2478a40b780a6 0x143404740bb816e 0x2dc05780bb12b2 0x19e402984d713d6) (w 0x2e6c64540538d82 0x2de24788e6811f 0x1b040728e730ff1 0x274c1b940bb89ba)) (q (w 0x4ce2e388da8263 0x41d414a8af905d1 0x1b040c9903d06e6 0x30546bd82a3066a) (w 0x23ac7a19018826b 0x408c4d584dd0a62 0x4cc3608135011e 0x19c0bb8cf4811f))) (q (q (w 0x225447a88ef1152 0x34146fd413590d6 0xcdc0d081351e0a 0x2eb4083903f05da) (w 0xaac005808f0d82 0x68477087f8826b 0x2140ef80e711fe 0x24b438a87470236)) (q (w 0x13740a1c0670196 0x225c43688fb1e46 0x1b0409a88ab11d6 0x4d660a808f0266) (w 0x19241b18b852079 0x6846dc82ed05de 0x197c04281df11e6 0x19c0bb88f5146e)))) (q (q (q (w 0x225447788a9175a 0x4cc36088eb10d6 0x31b2124cc15011e 0x10f42448d0901be) (w 0x23ec791814281bf 0x37c455889710da 0x305409a824909ba 0x23e04781330d82)) (q (w 0x34246a3850f19bd 0x240409ac43d0912 0x14c09a88dc8287 0x4cc04788db0d82) (w 0x31bc51b8a0a811f 0x1b045cd824986c6 0x4c217ec9111156 0x1a9c2f0867b207a))) (q (q (w 0x50c09a82fd1bf6 0x23c09980530d82 0x3a0209acee509ba 0x1abc2f788fd146e) (w 0x19ac32b883312d6 0x1b0426e86a70c92 0x240404780bb11fe 0x22ac1248ee50266)) (q (w 0x240404786c11736 0x320205dc1331dca 0xcd43f98fff189e 0x137404786c10176) (w 0x3941eb882e8177 0xeea099c6c1066a 0xbac287836307ae 0x37c15581071e86))))))) (q (q (q (q (q (w 0x122478281331736 0x14c36081350176 0x41c81f408f811e 0x2ee15187f32032) (w 0x4e2047c08f11b5 0x41c17580bd0682 0x247205ec2ab088a 0x3acc489891917de)) (q (w 0x37e09287131432 0x16c406f82231d71 0x14f435585e11bda 0xe547cb850f0902) (w 0x3345cd8f350a6a 0x17406f41338d82 0x12141ca85b103ea 0x62429e85e11bda))) (q (q (w 0x27b404386a507be 0xd8c1b281330c8e 0x3a04175903f05da 0x2f40668b9b1e6a) (w 0x21e02986c11fe2 0x37e1b18a0b18dd 0x37c1ef8c1b0d4d 0x2e6c04386490c9e)) (q (w 0xb8c09840878d82 0xc244e941318552 0x162c2ab413386e6 0x9fa09ac47f0ca2) (w 0x7ac02e8135085a 0xb9c2f0822303da 0x14f4099903d06ca 0x1a941ef86a70962)))) (q (q (q (w 0x14c7f881371736 0x4c6360813101ce 0x3c0c480250451 0x196c47340258d2e) (w 0x17408e871b107a 0x94355822303d6 0x274c1b9903d05ce 0x33479a81310cf6)) (q (w 0x2f408780e70d82 0x9604380531fe2 0x3cd44738831114d 0x1bc0f94053819a) (w 0xa5c02940879e8a 0xd8c63781b905d2 0x2ec07180250616 0x23c22386c11736))) (q (q (w 0x14e7fe86ae804b 0x23a05dc4010c61 0x9601280bd94ce 0x239a071ca691085) (w 0x2f605e86c1175a 0x782098c6c11759 0x28b42cd4133994a 0x2f7444941358aaa)) (q (w 0x6260b38ab08287 0x3344498ef11d65 0x9604780bd004a 0x23e23f864b0b35) (w 0x55a05ec50f0a95 0x2408841578a16 0x13dc2fa86b28223 0x49400c84528493))))) (q (q (w 0x267c3f4871d01a2 0xca4643427f8fbe 0x5f60be856285c7 0xbf619083111e2d) (w 0x1c5c67690990dc9 0xc263c08785127e 0x47c092803b1ac5 0x59c05243419b2e)) (q (w 0x8041018294814b 0x3d7426d845c86c7 0x191c68c43658776 0x65c61789ee87bf) (w 0xec00c8c928857 0x47c0928453089a 0x9ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,220453289377796),(18,139103321989303),(23,98967322140813),(32,53330676457503),(34,8120885333),(41,1720571877619720230),(42,8486358058452854882472),(44,7342659925882862485639),(61,1026920227353051177),(63,66800826099900788803485832),(64,1153027619625877520),(65,62870046294216368882516103),(66,1333127614860394513),(67,8560081976655522955398),(71,71939609662750368669941926),(76,292766964819312662),(77,8412688192243149996164),(78,53199193144132843315757192),(82,68009752068149049088393352),(84,10330555025432120459270),(86,1531274456545288211),(87,16979255381),(91,123709622493304),(93,77380144848943670346965168),(94,77379554463065167384281233),(99,274748717414916102),(100,7121298999746523029649),(106,93997782959210404992401449),(111,76471679385118693416771734),(113,267425577478387965482737369108),(114,9335137974922383892649),(123,1139536064345866327),(125,170430141227027),(126,5838921759),(127,11437373169107428777991),(136,819742003734659205),(138,117659959279767),(139,9445746381770133438623),(147,8621046651157975999391358970568708),(152,1139547610023649473),(153,6003848275860182703849139551141892),(154,71939609694265668510605484),(158,8781695141205171814550),(159,4612194980716456894495),(160,8892371093253319286929),(161,11275468809),(162,3579091739246523285552),(168,92914571714612),(169,382841706481360946),(171,9445872500154771898583),(172,5192893616968946859784893688610984),(180,207265525981278),(190,13134568224772871004165),(192,846776247426293908),(196,8301904120267162984468),(205,1121523314164293729),(218,292767513970909190),(219,6004321182253595113821105285267465),(230,71939646596776408078729384),(236,2302073),(237,139103724535895),(242,77378373754336013704290469),(243,1040433780048076967),(254,216057927548972),(269,563012083211083824),(271,77379554490089513994674321),(282,8781695141208057848015),(284,105015844151468),(292,210014305001551),(293,1153027619626934417),(302,175926222888977),(311,21476384833),(314,139104865656919),(315,633901772789642017670159401105),(317,1085469776657350801),(319,194069977014277),(321,106115355779217),(322,132504104681649),(342,1475820599486753849348),(346,3984960646211910934569),(348,27807507699143586621849612),(356,139103322153080),(367,14021056788617746849869),(368,6510256159),(369,169333179736117),(379,229256563884124),(380,1270082716897075218),(382,37782437136186119910039598),(384,170427993604127),(387,124258908332187),(388,1842148722901958662),(413,9335174030110769184956),(414,1135012672032972972),(415,138551150149807),(416,102769025298838902803120148),(420,871594416043331936725246484511),(421,105015642783903),(423,68915856092016416312770710),(424,105015575683230),(426,34155880939183128199897108),(432,869299743725363377),(433,1080966726785761424),(434,69219305189674169868632270),(435,9482495749231985631398),(438,13134568224772871299149),(439,209461327659056),(448,12544168821175965876229),(453,70126220951332925597876358),(469,76472970819351584565772492),(473,224306412503116),(480,13909408048608216727629),(487,9887945740058032709636),(491,1153060606586691772),(495,1720513060862091414),(496,138554573168781),(497,216195324652470280),(503,1842020079101992969),(506,1387141674538803220),(507,8377581055865370199753447348756550),(509,9445746396616225054880),(511,972895731106570390),(522,1585335794821341201),(528,1134993975838253151),(530,123709689569425),(533,8560320691626036068485),(538,188022595969046),(540,270246217768943636),(541,14351972260597132320786),(548,13208377720165357772847),(552,27808430166961558508437516),(555,76473745654668521815842913),(565,108211478892374324280942662),(570,193520556818517),(571,1026939476591943827),(574,68725315903543),(585,1441211808504741933),(589,871606505891877945367455080489),(594,210015110414430),(595,1008928926910234782),(597,8412562074958963245224),(599,3320765255822176608260),(601,1837521980522930254),(602,15054128499942889365598),(605,9445872497404247769248),(607,13134545706772720951337),(626,10603995221),(627,138553499295951),(631,138546854461505),(636,1585320400517718047),(639,102769025258302657396310036),(652,1878056575655616589),(653,1008928925903593630),(654,1139547610426122409),(657,1585320401255948368),(660,1724931989905834064),(681,213861857525859),(686,132506252427473),(688,121504155836510),(692,235851083079700),(695,70427898945374174525563028),(703,1711436585125814331),(708,1612398075388420134),(711,13909353997715435724841),(716,33852062992223840661471248),(731,25301041246),(738,63140865403075485482535976146993307694),(757,153935184723973),(760,13208377720165559361615),(770,8120606742),(775,11363649242107861958661),(777,1711436585461653596),(784,14832083009),(785,66524144721940),(786,8486430124843791212694),(789,1085497268072390820),(801,100062471135319),(823,1711436585126027349),(824,1711436585125773371),(827,139104932995241),(830,1017933926738911410),(837,1711436585126035516),(838,4612235516961259692082),(839,4612172460519632535612),(842,1265558230038773780),(849,139096341798996),(854,12214525975),(869,118209782145156),(874,213856219611140),(875,186923486978116),(876,216055242866692),(877,1531277205324840980),(878,9335097462319832473764),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(883,959366236768223379),(884,15385147558008749203476),(885,3481897),(886,1265541735216627734),(887,3547445),(888,972895731106103391),(889,544992185599582249),(890,3252489),(891,3318025),(892,3350793),(894,25636487227),(896,3318029),(897,33853944789827131569438764),(898,63145469517485875874379903688447328334),(899,15680227885003563122702),(900,33854018585804027250196524),(901,3252503),(902,25993897505195122300600324),(903,3514653),(904,3350807),(907,3449113),(908,12581165902558564524052),(909,3514649),(910,3547417),(914,3416349),(916,3320765255823988736044),(917,3547421),(918,8855477612801408032937),(919,3547423),(921,3219749),(922,3252517),(924,3350821),(926,3252519),(927,3285287),(929,3350823),(932,2433305),(933,14094915815910627065892),(935,3547433),(936,77380144848956865224736944),(937,216060075294796),(938,217707194990636),(939,222105241501740),(940,224854020571180),(941,220458121805900),(942,222657145061452),(946,167681563672652),(948,10603913239),(949,11400650838089163833364),(952,125350030385157),(953,1711436584052031539),(955,3449143),(957,47832447229974),(958,3547447),(959,1040435979809554582),(965,3547457),(966,9445872497403442348197),(967,267425577257171169379289997332),(968,1612345298225651719),(969,3252549),(970,3318085),(973,3252551),(974,3318087),(976,14757823148216879308818),(977,224307217989731),(978,4501501001627026997318),(979,216060880781411),(980,1878068121400131634),(981,9445854485198653915232),(982,3318097),(984,179776191578188),(985,3318111),(987,636377351706831180215142916232),(988,1139532216391082190),(990,141298586280021),(991,562997787881906196),(993,2140029502323630850052),(995,8523260544995784310824),(996,1031441424804364421),(997,3449175),(998,1932095923027591238),(999,75264155684703895750516887),(1003,66524816048176),(1004,69292256807205571728195901653097193508),(1008,4169428084750654242847),(1009,8523368657784918950023),(1010,106389641527148867842260996),(1011,4868293345967529398097962876371080),(1013,762589200042650530363560067078),(1014,8412530547011919970441),(1015,1013431976379195590),(1016,574474000741979680196294533256),(1018,4612194980714644938793),(1019,3481957),(1020,9445872508950931841198),(1022,33249260523574189116170278),(1023,1873557925038669862),(1024,3449191),(1025,3481959),(1028,1126026365982359730),(1029,4612194980714980483113),(1031,84627943580750642961260575),(1033,990910129817288852),(1035,11843372695856515293204),(1037,549707946696533826645857058962),(1038,1724940787072729168),(1040,1661854653530554376),(1041,3481969),(1042,8560329705973257527465),(1044,77380144848956864553672879),(1045,210014908571687),(1046,66526292402184),(1048,544968543817842708),(1051,563017031751532604),(1052,544968543952085012),(1056,8120705084),(1057,11363649242107862130708),(1059,1126024165952250003),(1060,8707894651364685815941),(1065,9445872508951535780027),(1066,959367338091946117),(1072,115465034386599273395109975),(1073,756683909819277361),(1074,8120705077),(1075,8855301925678172479529),(1081,115460385735011465050636398),(1082,15238595925285546942543),(1094,222122824572993),(1095,21542944878),(1100,8892375605650516467910),(1105,68727597809758),(1106,102770058275970783923052564),(1110,1540287703718486023),(1111,153937332576278),(1112,554664543184246700757000372357),(1113,153937466695687),(1121,68725987008565),(1163,188573828309086),(1169,2892073),(1170,2892057),(1171,4612122919273994035222),(1172,104465887043734),(1173,25636610142),(1174,1032519373351505834276999733268),(1175,114860497212369227316109380),(1176,25636356179),(1177,3416421),(1178,1040435979809603719),(1179,68725986828348),(1180,1387155418836803634),(1181,1387155418501275701),(1182,3383639),(1183,3383607),(1184,8523368657784919023751),(1185,30240126713876),(1186,46732935602198),(1187,210015110307871),(1188,3416445),(1189,8412530547011919970436),(1190,563017030879158366),(1191,188022797295635),(1192,51509613221243524374061317447175159812),(1193,1071984270166614182),(1194,153937466810388),(1195,17531453724441157293981700),(1196,77380587521269540861190228),(1197,72846082535909921813430431),(1198,51682885140499),(1199,170432557146134),(1200,227055459819542),(1201,188572552847382),(1202,1540282755446104086),(1203,170427993726998),(1204,186925366042709),(1205,3383679),(1206,3137917),(1207,562997787881906207),(1208,47834460512287),(1209,153937332322312),(1210,13614260143428863828028),(1211,37783433377478385121067088),(1212,169328817643570),(1213,169330361245749),(1214,27918188638),(1215,1157562001754161216),(1216,106115691282591),(1217,69521204589670399349014662),(1218,3137657),(1219,2629753),(1220,596757225156504635872403407014),(1221,4501501006575768625199),(1222,2531613),(1223,2793793),(1224,192970331111500),(1225,549499634189058140),(1226,60479649857616),(1227,77380144799395826363531423),(1228,67076518060092),(1229,3449141),(1230,2548021),(1231,3416405),(1232,53332153114644),(1233,3514721),(1234,1585320400853245969),(1235,4169256924874264649748),(1236,3449173),(1237,76472970819352132979171496),(1238,14094852763866106617878),(1239,13134644792563942072388),(1240,414377900465373204),(1241,3579082728199984545812),(1242,3407993),(1243,544965795038658580),(1244,2793593),(1245,222105711386670),(1246,25636610158),(1247,3137857),(1248,8120705072),(1249,27649384496),(1250,563012082741026864),(1251,67077591801904),(1252,4612194981816908087334),(1253,292764215570382870),(1254,228706002411561),(1255,292764215704682534),(1256,68725181661206),(1257,106115355779241),(1258,544965795038437381),(1259,1396146124410445839),(1260,9445818439364976648352),(1261,15237433991081509568534),(1262,1387138925356941332),(1263,3023207),(1264,25636487219),(1265,9445872508951536042172),(1266,17181638776),(1267,117110606307475),(1268,117110136283270),(1269,9445872513898734166197),(1271,8560320698775009263749),(1272,869295344739147911),(1273,104465886789779),(1274,77380144799411771899838671),(1275,15385039450176544382996),(1276,210014305050718),(1277,103366375415956),(1278,9187514498681872752846),(1279,3416373),(1280,9445872508950931939516),(1281,2793781),(1282,25692699239112873404039188),(1283,77380587633869427754893521),(1284,8781695141206178586793),(1286,60479448293424),(1287,3514709),(1288,9335178533710866424028),(1289,4612068869479718101042),(1290,1914089222039158820),(1291,7748786737422262079492633850814524),(1292,3383655),(1293,1153027619224346784),(1294,116010759012502),(1295,25636356147),(1297,77380587521269540660576461),(1298,1531270607113969684),(1299,9445872513900143747292),(1300,72846562326919316090921136),(1301,8043753310768959438996),(1304,8560158544446727987336),(1305,139101174472756),(1306,227055460081686),(1307,10134429749),(1308,10134429781),(1309,20871389244),(1310,1153060607593504956),(1311,8389402689),(1312,68725986746421),(1313,68727597662268),(1314,1391681012522254396),(1315,117107988676660),(1316,226507784724567),(1317,1153058408838643924),(1318,20737171516),(1319,13221855373),(1320,208915598680117),(1321,208915598639164),(1322,208915598770236),(1323,1711436584052219964),(1324,25637412986),(1325,176480005619772),(1326,68725651284028),(1327,27649384508),(1328,3121473),(1329,25569009724),(1330,18135842865286575351300104),(1331,16980295765),(1333,1819630178901958709),(1334,1387154318989631508),(1335,83023128215684),(1336,184668477859217416),(1337,201766424133708),(1338,3137879),(1339,9335016377178527531072),(1340,20871856238),(1341,549490835277103142),(1342,3320765255821304053764),(1343,76171182117838041390874820),(1344,76171182140357687318487176),(1345,1711498158918041660),(1346,3449129),(1347,139100905971886),(1348,108312969494662),(1349,138555311210687),(1350,153935319212039),(1351,4612235510914550038588),(1352,4612235510914415722556),(1353,15385147558010427047996),(1354,623994323909329235074650570885),(1355,1387141674270367780),(1356,1878069772278399036),(1357,3689754181594427990020),(1358,100617461989524),(1359,1585335794821406800),(1360,21542125576),(1361,636377653938286083874718392489),(1362,1387155418031472676),(1363,1720442135449018417),(1364,13209264933140576002086),(1365,170427993727014),(1366,27179261958),(1367,67076719624284),(1368,92368641400852),(1369,170429872791590),(1370,9445872482560169468049),(1371,824258248282652820),(1372,33853944789819433645621292),(1373,64080189707044398033969284),(1374,1400667318371532822),(1375,125358352932996),(1376,10920927384338698674214),(1377,4169401061502011736081),(1378,14020088513050473963580),(1379,208915598770268),(1380,1531278304836354068),(1381,1139534965237235890),(1382,1531277205324841013),(1383,13134969048988199067689),(1384,436900847075991612),(1385,824256599484965011),(1386,1153058409375523029),(1387,175929444278313),(1388,563017030878896188),(1389,4612235516959917514800),(1390,210014908588079),(1391,92366560567345),(1392,193522435891294),(1393,226507784724574),(1394,563017030140616757),(1395,1121517267924459668),(1396,89467262961536736419938312),(1397,1585329197751713809),(1398,3800322043399738040342),(1399,4612235516961259929653),(1400,4706086072895540145821421006397460),(1401,114860497212360430753120276),(1402,218254266122244),(1403,4612100396326377136148),(1405,1531274456545517588),(1406,68725181423666),(1407,3579091739247865643028),(1408,9335083949869669654692),(1409,140754200223957),(1410,633901471333153050184327233708),(1411,119311374647393),(1412,131956697178221),(1413,1076466426632970421),(1414,153934379532305),(1415,117658348167263),(1416,116562259910788),(1417,103366375145524),(1418,8338896708499991388338),(1419,810716658913681473),(1420,563000536660975669),(1421,1387155418165714980),(1422,855784546192687254),(1424,1711498158918287452),(1425,5132024103121443089840328007811204),(1426,14020088513049064480837),(1427,127005875298344),(1428,127004800630824),(1429,25703718977),(1430,1531305793096949828),(1431,8560320698774942154901),(1432,103366375415972),(1433,68725315903510),(1434,140754200354985),(1435,141303956250688),(1436,37783433354950489835978772),(1437,103366241173637),(1438,2531609),(1439,1603349094557589572),(1441,102770058244436240212721684),(1442,217709342736460),(1443,106115557138606),(1444,186923151433810),(1445,4169464099250867585028),(1446,46732935602207),(1447,103366375415941),(1448,92370050818182),(1449,99517749108884),(1450,139104932995304),(1451,139104932921537),(1452,13577312605485356417069),(1453,15237519568273140015145),(1454,184668477859201032),(1455,79172421296209),(1456,92368641400917),(1457,35737349308436),(1458,9445872506202152771757),(1459,100066162040855),(1460,18790916104),(1461,136903762026582),(1462,136903760986196),(1463,1396146124611698710),(1464,563017030140936245),(1465,139103053717710),(1466,68725987065909),(1467,1013431976379195542),(1468,86869807996981),(1469,12987016795678822875185),(1470,14020088513050473963612),(1471,14020088513050473570349),(1472,9445872508950931841197),(1473,138551351550127),(1475,20871036948),(1476,8560320698774472663204),(1479,5132024103121443089840328007811207),(1480,972895731307806868),(1481,175930249584688),(1483,8389304373),(1484,1603340847750209572),(1485,9445872482560169549984),(1486,4612100396326377119764),(1487,1783455692431409196),(1488,136904768676053),(1489,68725315903553),(1491,9445602264933125587089),(1493,116558367203460),(1495,30528513261094473547677716),(1496,1121523316176773159),(1497,14094969864054763257903),(1498,563017030879060050),(1499,762647535879179296554430398470),(1500,1720442135448969310),(1501,1531292598487629844),(1502,3137895),(1503,140754200305877),(1504,27716960366),(1505,136905372786913),(1506,105565935476894),(1507,1121523316177813670),(1508,117658348609669),(1509,136904298913985),(1510,4612235513113841639501),(1511,8302007728900404797638),(1512,1013430327178879174),(1513,972895730301067411),(1514,210013029539887),(1515,15385147566807594008612),(1516,77380587633869974691815598),(1517,68725181661244),(1518,9664012297),(1519,1819489987478298665),(1520,1026924081684324520),(1521,77379554463065167451390111),(1522,109413689344135),(1523,131957435981998),(1524,4095641104608263618604),(1525,8781695141208258961583),(1526,210015110225951),(1527,1612350795918647366),(1528,1657386792527913008),(1529,1612356294147891270),(1531,77380144799408473029337248),(1532,15238055566999353483319),(1533,1044962115263848503),(1534,576949881743031782161245421718),(1535,8892375605650314944687),(1536,136904701681880),(1538,9445872497404247711892),(1539,6004321182253595136336352428212229),(1540,9445818439364976763040),(1541,1040435979809603759),(1543,68727597604924),(1544,67103352950441142543171730),(1547,869298644213735593),(1548,8389599326),(1550,103366240837765),(1551,9445872513900143747260),(1552,1080990368634101844),(1553,1035945576267300947),(1554,1044962122310688903),(1555,9445872482560035258516),(1556,8523395679932774531204),(1557,5213094309532466471032427897823368),(1558,124807187701924),(1559,124806717800596),(1560,77380587521266241387331744),(1561,130303671771268),(1562,1085473625753428145),(1563,1040432131183132807),(1564,869299744128032949),(1565,9445818439364641202336),(1566,1711436586065502273),(1567,1031423832416747653),(1568,131403921899695),(1569,100617462079638),(1570,9335183005420965167254),(1572,3375225),(1573,1080943079768596521),(1574,4612194981814492168240),(1576,1612345298226036774),(1577,4501514517374382620764),(1578,1139540462862303355),(1579,8855301943827497287845),(1580,864791745917010068),(1582,136904298922177),(1583,8117540287062857785477),(1584,68725651284027),(1585,68725315903548),(1586,131951059410985),(1587,14228299911),(1590,9335065929974743187604),(1591,139101174472878),(1592,1531292598487629877),(1594,1135033556780195901),(1595,16911966269),(1596,37783101318059662709923844),(1597,9445818439364506919072),(1598,1130533264211607716),(1599,4464621029224144510998),(1601,125355601207437),(1602,633901773564580930594052513960),(1604,4612194981816639930460),(1606,121510263562405),(1607,238052656554032),(1608,37783101282034713109168169),(1609,3136320334185749331972),(1610,623994323909329235074583462020),(1612,53332018757654),(1613,6510329941),(1614,1040432131183337631),(1616,208915598639163),(1617,66526292402229),(1619,77380587534779238151790760),(1620,218256749289476),(1621,208919893876828),(1622,1711436585461653564),(1623,25636380763),(1624,1837530776884428881),(1625,963857187447693335),(1626,67103020796430335752716433),(1627,13577312605488041033805),(1628,1130522268155822230),(1629,1788082989398564895),(1630,34155733477832074415423532),(1631,18790817797),(1632,194070110986262),(1633,170427993702431),(1634,34156250045217882449068076),(1635,140754200338601),(1637,1720545488266518559),(1638,7932955736241568268447),(1639,188022327394323),(1640,1441214007528095785),(1641,4132476041012858945552),(1642,1720545485649223727),(1643,37480722248671019093557292),(1644,1531274456948449300),(1645,37480832969660160073408558),(1646,131957436063918),(1647,633901773121827541580049457358),(1649,186925366026322),(1650,6510305365),(1651,13209309965288424874031),(1652,869295345343127702),(1653,8560158547195238596744),(1654,20804198419),(1655,968380035039117471),(1656,968380035039142047),(1659,23623114843),(1660,193520556793941),(1661,8855482117502895767718),(1662,153937332396051),(1663,436900847076155412),(1664,563003285909766175),(1665,170429872791574),(1666,130307430326404),(1667,1837662169597747281),(1668,1139534415213011077),(1669,1720568579890094159),(1670,13209454080476299665487),(1671,153935319130120),(1673,140754200436905),(1675,563017030140936257),(1677,972895727079120967),(1678,1468220762757849127),(1679,210014103674911),(1680,463922442357063727),(1681,8117540287063797440645),(1683,1288081174165708814),(1684,114861087508179586625601596),(1685,77378373745322217581052063),(1686,1585329197751697485),(1687,1585329197751640141),(1688,197366028582950),(1689,175930249584699),(1690,1333088032240345093),(1691,544997681681367081),(1692,222657614962764),(1693,7932964725840985636894),(1694,193520556802079),(1695,66526963793951),(1696,167679415926828),(1697,33852284393686771224117264),(1698,1333121018260430853),(1700,1697913689065578537),(1701,13429788193594314162225),(1702,3099395315889243996164),(1703,3099395315889445421062),(1704,1396146124343336982),(1705,68727597441072),(1706,25636356155),(1707,1139542110049312935),(1708,1612345298225864751),(1709,1878069770868924493),(1710,153937332477957),(1711,222122824179753),(1712,544994935452770340),(1713,841829755485587614731245502468),(1714,68727597703199),(1715,47832782774303),(1716,139103322218702),(1717,1139516820879220884),(1718,14094753691269427855407),(1719,8120352776),(1720,1720568578346590287),(1721,25703227452),(1723,8120352788),(1724,1603340847884836932),(1725,1139516820879220900),(1727,10000211990),(1728,6308765755),(1729,1603336998922854436),(1730,193520556793943),(1731,544961945942654984),(1732,216195324518236168),(1733,115455884166449796097622060),(1734,1333091880732368901),(1735,35738154614804),(1736,217709812637772),(1739,1531279404817883141),(1740,436896996973273136),(1741,66526963810396),(1743,170428262178838),(1744,14020088513050138124341),(1745,77380144655278989489987729),(1746,30528992813381748808515604),(1747,1013431426489106636),(1748,123709890928846),(1749,886432171481282684980134993958),(1750,66526963794000),(1751,14315177864286972772396),(1752,563003283426557983),(1753,62871669684270893737582734),(1754,4612194984565821636688),(1755,139104932864216),(1756,1139543209829392544),(1757,3579091739247999860758),(1759,68727597703262),(1760,10478165007368572076052),(1761,131404995559591),(1762,139104932790465),(1763,139104932995288),(1764,69521204589670402033369222),(1765,4169459609949858037808),(1766,66526963810389),(1767,169337474703413),(1768,3689691126247949647876),(1769,9335178527112722612397),(1770,8892375604550803300525),(1771,140754200436967),(1772,9187550532977523703905),(1773,9335137996365679403184),(1774,140754200436965),(1775,1121526065091354820),(1776,824246153117843588),(1777,100615985488004),(1778,972895731307823254),(1779,9187519006128649724039),(1780,104465887043719),(1781,139104932995301),(1783,1121527164602982497),(1784,140754200355045),(1785,1139547609352544449),(1786,1720437186371412047),(1787,7121298999747663880337),(1789,9445872506202488479932),(1791,7969961830873688367239),(1792,1603340847884836900),(1793,8389599342),(1794,1531276106215890964),(1795,1540278906820018231),(1796,3088695),(1797,2547833),(1798,67628085731350),(1799,1126026915805282482),(1800,1387141674270367764),(1801,391842307055452179),(1802,990910679573217413),(1803,8389304385),(1804,1724929240522702916),(1805,18790916118),(1806,1544788004340949014),(1807,869295345343234214),(1809,169337474687026),(1810,436895897663053884),(1811,12684566593),(1812,76473450434700800018350225),(1814,66524480462901),(1815,8389599297),(1816,1607818055877165076),(1817,1121518367436087446),(1818,13209264929289064030255),(1819,170427993727007),(1820,1261055728110698504),(1821,1153058409979633880),(1822,1153058409308528856),(1823,999917878962176135),(1824,8191327264457945768071),(1825,1121518367436087431),(1826,8523395679382683246727),(1827,1121528813467664553),(1828,1121528813937500375),(1829,9335137996365948010660),(1830,12080816263),(1831,1139543212782297220),(1832,238047958810662),(1833,8191322758109539254407),(1835,25301065793),(1836,68727597834343),(1842,35737685082132),(1844,1135039063399170237),(1845,9187518997881305768086),(1846,136904701575337),(1847,13577312605486631624745),(1848,8389402718),(1850,66526292385823),(1851,999919528296767638),(1852,68727597662261),(1853,139104932864084),(1854,9445746397716004733009),(1855,9335137994716412084412),(1856,1040432131183288470),(1857,139104932995303),(1858,7261375016049396473581712483434500),(1860,70126147164367078200475797),(1861,175930249584693),(1862,1396149423549374502),(1863,131957436039345),(1864,1031430430090764457),(1865,1837528577726980174),(1866,1153058409375604949),(1867,71335183677961894102401192),(1868,76473450461726243993059496),(1870,1040457421293019305),(1871,563010433071169621),(1873,209465354625127),(1874,762589200042650530362150666244),(1875,8449626711987856973988),(1876,8120885279),(1877,70126147164364328347664516),(1878,8892375605650314879142),(1879,46733606690866),(1880,8120868886),(1881,8120336392),(1882,8560104494653659848837),(1883,10134429716),(1886,436899747094323220),(1887,153934379515921),(1888,66524144877606),(1889,116010624778388),(1891,9335065917328211648672),(1892,1540284404713701431),(1893,131957435777167),(1894,1720443784515035223),(1895,193522435891280),(1897,562997787881906229),(1899,139104932921408),(1900,72845455396146612939251857),(1901,544988887064780841),(1902,6896328780477671077391603794493444),(1903,4612122914324513988628),(1905,66524144902182),(1906,139104932864213),(1907,14094924823110485860390),(1908,1139534415213011092),(1909,1616859344019447902),(1910,9445872508950931742893),(1913,1860048775423967270),(1914,1139510223205376148),(1915,1396163716931960851),(1916,15385147574503101579341),(1917,732948758531360015135107252228),(1919,131947905556497),(1920,869295344537821334),(1921,1657386790648406055),(1922,1139534415213011140),(1923,15385071001762416369684),(1924,4464598510126361813012),(1925,7464233777429770628539699872514124),(1928,1720563081526566943),(1929,1720441585491435542),(1930,16980279383),(1931,3505273228957730586668),(1932,1387155418501308469),(1934,193520556818509),(1935,1139547611097530584),(1936,136904567357609),(1938,30829305680793252013326340),(1939,596758434119235748101247860910),(1940,1153060608063275196),(1941,508963389520461862),(1943,30224768984008543076163590),(1944,17531416839961858464342022),(1945,210014103593039),(1946,139104932864215),(1947,9335083949870810767524),(1948,8560320698774942154884),(1949,1612349146650796070),(1950,124833028351988749761298454),(1951,193521630584909),(1952,549495783079452719),(1953,999917878961954963),(1954,1044931881915957381),(1956,67103352950438941372235908),(1957,1697924137312157775),(1958,170434436194357),(1959,105565801316527),(1960,1657386792527462447),(1961,170430141227058),(1962,188022327492639),(1963,117661570228361),(1965,3763541157889266212870),(1966,1031444175731146949),(1967,153941291900948),(1968,1396172513025007647),(1969,210015110439015),(1970,227057540669543),(1971,563012082741321776),(1972,945823973447362953716724760607),(1973,1337625717869289513),(1974,175926222889001),(1975,3800484172986658979881),(1976,1720437186975457367),(1977,1391638675888308232),(1978,77379554481080115716956305),(1979,896320791733649543),(1980,1333091880732508177),(1981,67103426624814251081195662),(1982,1711471770639147109),(1983,13577366650333441073200),(1984,15385134050510213890067),(1985,626473226450000462390811525308),(1987,28715308994614063085436932),(1988,217709544120398),(1989,66526762164262),(1990,12618969110135272038422),(1991,207263780880439),(1992,70126147164368727669645445),(1994,13577312605486698831920),(1996,1603336999258267693),(1997,1842007985816510510),(1998,31131795439656287464644612),(1999,563003285440045109),(2000,8191322751510859006111),(2002,14905478169996619653173),(2003,391848905736118325),(2005,60479649800247),(2006,35738154868786),(2007,162179173105668),(2008,77380144848951916751347888),(2009,563012082606710825),(2010,197370726719591),(2011,170436315242534),(2012,34156176249234388490338350),(2013,563001636306739222),(2014,68725785681975),(2015,563012082741321798),(2016,11363649245956354228265),(2017,1531339877957410836),(2018,37783433377473434432798768),(2019,126457663250575),(2020,2140070035821533782020),(2022,68727597703221),(2023,6287794582671328658943031914979332),(2024,1720442134777831503),(2025,153935184994309),(2026,1585335794821480539),(2027,13134536697925339521029),(2028,11806425163415264264257),(2029,1788082987385126916),(2030,77380587588826833874542796),(2031,6896247072203837765530578852036612),(2032,1657386791655301168),(2034,106397278551254631734427713),(2035,34156249842536655616139268),(2036,1720443784716410974),(2037,1441220607819128877),(2038,1474581),(2039,30829748429675369062522886),(2041,14094924823110485860422),(2042,15385147574503235821645),(2043,1396146124611772457),(2044,626473226597592430477972045996),(2046,1612356293946564646),(2048,33551012273072582468943916),(2049,1837662169597747294),(2050,116561924366473),(2051,1261055727171174407),(2052,66526292205588),(2053,66528037314601),(2054,123625283092460846325055492),(2055,15237452008780970213426),(2056,210015110160455),(2057,14094852772111974023247),(2058,14020088513049668362285),(2059,1387164214124494853),(2061,66526292115475),(2063,1261030437128667143),(2064,139104932765792),(2066,11474325221644538396692),(2069,153937466810421),(2070,11363649248705133223956),(2071,423386197755600918),(2073,210014909112367),(2076,8560329705973257527431),(2078,106115691372716),(2079,869295345343234198),(2080,11363487112520941248532),(2082,235847995785233),(2083,59847953106111429574983815),(2084,1783494178157273166),(2085,841829452995864751357164568580),(2087,762659319474357768217977749508),(2088,1387137825308483604),(2089,13208364209364596613161),(2090,10920963410386737242120),(2092,1085497268072390852),(2093,98530332310453589293457414),(2094,8892344059559316725920),(2095,855784545655709831),(2096,10920936388789107236900),(2098,1085493419445690537),(2099,9445746381771073093791),(2100,9445872513898734067886),(2102,9445818439365111021737),(2103,1040457421158785193),(2104,1819489987679658030),(2105,824246153117745284),(2106,77380587593330981445533873),(2107,1603338098971279396),(2108,68727597441083),(2109,153937466794015),(2110,7121262956101197283358),(2111,1031427681043259561),(2112,846776247694762153),(2114,13577312601638340788271),(2116,66528037314607),(2117,1040435979809603753),(2119,77380587593335930254500013),(2120,596741507091464576815783280772),(2121,224855832305670),(2123,72845455265533977341075592),(2124,18790662149),(2125,3579082729299630088214),(2126,100617461874836),(2127,77379997225459182223335584),(2128,1603372184301789285),(2129,53332153114679),(2130,3023169),(2132,896316943107244164),(2133,224853684822022),(2134,37782363340203724858834988),(2135,1585329197751697425),(2136,77380144799410672119685280),(2137,562997787881627668),(2138,3579082729299831341076),(2139,8892407130297883828398),(2141,197369921331294),(2142,98966181159044),(2143,13577312605487772336145),(2144,227056735281246),(2145,175929444278289),(2146,9445872508951536099516),(2147,66528037625950),(2148,175926222905385),(2151,77380587534779238487335080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c01e803f0b0d 0x38246a8403f8f22 0x1f0a298c9c10cb2 0x4264091829f007a) (w 0x1c7429882d905ba 0x196441f877d19da 0x14d64c28cd48a63 0x3f122a5c64f08fd)) (q (w 0x2bc45c458b8cda 0x11446645c79176 0x1d1e28689588cbf 0x17463ac88110ba1) (w 0x30ea3c8c413196d 0x167c2bb47f38d8a 0x1dfc123813c905f 0xa12435c1ff038e))) (q (q (w 0x15602a83790552 0x44a436c31d06ad 0x1b1433348a98162 0x39c05f8ab69223) (w 0x256a4acc123024a 0xac540495b82ca 0xed41e88f26930b 0x2bc00288ec87a3)) (q (w 0x274c74885b093db 0x7c60f581f10516 0x38ea4e9c07b112d 0x8340ee4a0b8d86) (w 0x20fc3a781731c02 0x18aa0b9c8351266 0x264428441dd8ba6 0x2886132858a9323)))) (q (q (q (w 0x195441a894914a9 0x28be2ef8578945b 0xea2534c4330899 0x3d943c04a8187f2) (w 0x2c7e6a0826a95f3 0x160a3d8c7b10735 0x20d25a0c5851a3a 0x285217bc65d05ee)) (q (w 0x2e643074a158c6e 0x2e160bf89ff1266 0x1db25c5c2651b11 0x49e14c8767024e) (w 0x2f8a5c6c6d10cc5 0xf4c2a34b9582ca 0x19b44ba861687a7 0x151a4bac5bd0bde))) (q (q (w 0x2ea62858ba589aa 0x11fa01ec03d0241 0x170c3424bad891a 0x31406886e097eb) (w 0x164c12186089807 0x122c2304c0d8b2e 0xba40f28b309827 0x2d020f2c2a3182e)) (q (w 0x28543e04c158f36 0x3c223e0c44d1672 0x2ecc3944a158b7a 0x134425e83170656) (w 0x143c71f4b39958a 0x306e2858e3e9767 0xe7c32884ad0775 0xa8c61f4c478aaa))))) (q (q (q (q (w 0x1b9c2208306989f 0x3f842fa84a498b7 0x1b242138f7498d3 0x96482a868698d7) (w 0x3d2c59c42598656 0x25242de866d158e 0x208c419896b106a 0x29846684b399076)) (q (w 0xb02639c3230d16 0x3f02160c76b173a 0x1dae4ff89490ee6 0x384a3b9c3291425) (w 0x14b2509c0c302ee 0xe7c44c4b9d898a 0x11862b784609133 0x317a2b7c1a916dd))) (q (q (w 0x1b146ee4c5f806e 0x321e2ea85729903 0x21b2645c5151ced 0x18ec562486d84ca) (w 0x1fdc377884d0576 0x1fee2de8e010ff6 0x10f401b80331825 0x164c202847e8067)) (q (w 0x10042028484909b 0x2f3e1cf8bce958b 0x3692609cda918bd 0x136c8584c978aa2) (w 0x32c19482c2993f 0x32de1f68f5a994b 0x14b429383e90835 0x325e0bb8c968837)))) (q (q (q (w 0x1512664c50b1ced 0x20ba670c41d0d86 0x14547ae482f8aaa 0x110406d845e99e7) (w 0x344619a8e6899eb 0x2b403083cb1ba1 0x32fc092814d08a6 0x1c6c3878a0f023e)) (q (w 0xa647d64d15819a 0x426a692c3231a33 0x1a1a6a0c0f3085e 0x9341bd830b1d46) (w 0x351e33685bd1ece 0x17d418883212159 0x3546132821b0b16 0x2ee26bac5f52159))) (q (q (w 0x1e6c3a98d910ce6 0x30543aa47538f32 0x21ac5f3813c982b 0x414007486b88f2) (w 0x30a6614810b1afb 0x20063be88011551 0x5e60bc80d11b11 0x1572554c4cf18e5)) (q (w 0x151e2a3854d0a16 0x39f22aecc8f10bd 0x4345bb4c8f8962 0x364e2018fc696ef) (w 0x151c5fb8c9f1b4d 0x82470045478912 0x2612104c5c117e2 0x6442ba857707b2)))))) (q (q (q (q (q (w 0x36561d28dfe930b 0x1bb26cec29f12ad 0x190454680f5034e 0x36f61338f789b4f) (w 0x37b636285a90cc5 0x21626fcc39520a5 0x2006357885f1002 0x2d026a0c4c11a81)) (q (w 0x28644b58dfd8ea6 0x384e2798fbc9c13 0xb6416e82071b39 0x31bc83a4e219302) (w 0x175482c427984f2 0x4342434e2b9eba 0x122c21e847e9cab 0x28644b58ff288ff))) (q (q (w 0x38342db4e5b8bde 0xd022dbc0f10cb2 0x3836261847509ee 0x2a6a13cc6bf04f1) (w 0x112c22683bf0042 0x397627d84748043 0xb9632782e5090d 0x1aba72fc16f20c1)) (q (w 0x13ec2db495f92be 0x146e1da851a8b6f 0x226259fcb3f0d61 0x324c22548998b3a) (w 0x1bf4394444b81a2 0xaac08382ec9cc3 0x277e4ef86149cc7 0x29be7218a6f1c65)))) (q (q (q (w 0xeea28dc51b0725 0x1b2464f4e6789b6 0x39ce59c8656993f 0xea206fc0df06e5) (w 0x70415482ab1036 0x3c041a389f119d2 0x2104105835c9037 0x1e2c73bc53113e3)) (q (w 0x204a73ec65d107e 0x29bc5734e87871e 0x3a4621e848b1c2a 0x35c536ca6d1599) (w 0x1f7c4cf87e90dde 0x3a8612386089d37 0x15446ac803f0f85 0xc41ed83908f87))) (q (q (w 0x19b45e087669ab3 0x9c024800e9783 0xf9c2354eb98162 0x21d6279887488d7) (w 0x86617d82190471 0x7042d38eb51539 0x27542f54239831a 0x50e0a1812093ab)) (q (w 0xe12455c0cb1155 0x3bc57a4eb58032 0x3dcc8164ebb81d2 0x15540c98f389d8b) (w 0x3b5612382f09da3 0xb325f5c1c717d6 0x24a2770c2a305f6 0x2d605a8ee10172))))) (q (q (q (q (w 0x24a205cc107074d 0xbfc18189fb0162 0xa8c2aa80b50ca2 0x3b8619188ca816b) (w 0x235c44f8aa91239 0x36c768489f91ea 0x64c2ba822505a2 0xa8c2aa81c7040a)) (q (w 0x2b4a768c0b50016 0xb42569ced10546 0x8960c98575044a 0x89410280b917d5) (w 0x165c2ca840115a6 0x155400680b51da2 0x2cbc61f40b58546 0x2cbc11240b9832e))) (q (q (w 0x2b4e15185550326 0x15540e58be50b2d 0x2e405a800f0546 0xeea05cc2a30aaa) (w 0x194421f8f5d190e 0xe9c02b82f10606 0x375410282a30b22 0x180405c855517fe)) (q (w 0x321e0cb800e8b23 0x27bc0074ed18396 0x3b460e58ed11ddf 0x155405a85910b2e) (w 0x65c77745918172 0x3b442ca4eef801e 0x3b4605c80b50aaa 0x165c02b8beb17cd)))) (q (q (q (w 0xa8c2aa8eef0396 0x164476880b9016a 0x2d477740b99da2 0xe9481c45918aaa) (w 0xcc430085e897d7 0xe3416885750776 0x155400780351512 0x3b4464385769da3)) (q (w 0x71c56982050cfa 0x2d415185970b26 0x155405c8beb0b22 0x3ab434c85e8990f) (w 0x110c1028651038e 0xe3416883bb0cfa 0x65c2bb8575165e 0x2d41518ad3001e))) (q (q (w 0xe7c2aa8beb0b22 0x19fa05ac0b9190e 0x2e61db83030bbe 0xc0e05a859d11c9) (w 0x16462dd84cf158d 0x28ba34cc4431595 0x28be0cb83bb071a 0x28bc565ce63001d)) (q (w 0x163415185550d32 0x2b4e1cf83a5016a 0xba244fc89f1241 0x321e05a858d0546) (w 0x2fc01387e71561 0x1f9c19e82d08fcf 0x3c23d854502d6 0x1944366844508e6))))))) (q (q (q (q (q (q (w 0xf5405c889f0696 0x15b41f085e307ba 0x167c15185550b76 0xe9405a859d0b42) (w 0x15e21f0cc8715a6 0x19421c6c197071a 0xe3400784451516 0xe94151855507c2)) (q (w 0xe366438ad3076e 0x64c2f1807d0451 0xd8473190a9168e 0xe341518345207a) (w 0x1f605a858d190e 0x2cec01a8e690af1 0x398c8548197187e 0x16342ce82a30aaa))) (q (q (w 0x2a84668438d816a 0x2b4c03e838c87c3 0xbb41a3811280fb 0xe3615182e917ca) (w 0x239a23dc04511b9 0x2d423d85e38b3e 0x41ca03ec8db00fa 0x64c1a582f100ae)) (q (w 0xba2366c2a3032e 0xa8c1c689e71872 0x2d42d08ade871b 0x31dc3eb47e78606) (w 0x239c3f3807d000a 0x232446e80b50b3e 0x1f405a858d071a 0x12a41ee83ba871b)))) (q (q (q (w 0x4e2254ce871092 0xe2405c85790d9a 0x316c1788c47095a 0x12a400781070dce) (w 0xe7c21e89e90ca2 0x163403e838d074a 0x1f605a82a30aaa 0xe2423184e10cfd)) (q (w 0x4e205cc4ad087a 0x12b405c83bb0a2e 0x41c3738c5b090e 0xa8c21e865100fa) (w 0xf7473440b98aaa 0x65c42482d10d2e 0x101475041399d0e 0x72c243859b05e2))) (q (q (w 0x37409c438d821e 0x3c06d80b88273 0x10f4328838d0272 0x2d42ce82a30aaa) (w 0xce416840b980fa 0x71c76a41398326 0x1f41518205026a 0x4d66208134871b)) (q (w 0x27ec5a9832d168e 0x812231c07d0546 0x279c5a982ff026a 0x211c06d807d0546) (w 0xee430442ff8aaa 0x178c05a44a98cfe 0x16360c98ea6895b 0x40f45a381931661))))) (q (q (q (q (w 0x1a5e70188e88bc7 0x1a5c366c00511b9 0x19b42ae86ae8d2f 0x17b434b84ac8abb) (w 0x1f42aa81cb0b36 0x37462740b98172 0x2e617f80b9001e 0xa8c49a8c410bc5)) (q (w 0x1f42aa81cb0b36 0x24a462185e285ff 0x2d1c19981348d2f 0x2c40078b3b065a) (w 0xa8c23182ff0d2e 0x43c61b413580fa 0x166c75082f085ff 0x1a5e1328d5288c7))) (q (q (w 0x1684449830311d2 0x1c744b94303816a 0x5bc57446e7907e 0x4d446447e78546) (w 0x2d42cf88e70606 0x3adc06688da8607 0x22540578896913f 0x12b405c889e926b)) (q (w 0x11ee23d88da913f 0xeec19c83d70b19 0x19ec299850f071a 0x2f4c3288487092a) (w 0x227c23d8699088a 0x167c03e80b9095a 0x15541518303016a 0x3c0e58462871b)))) (q (q (q (w 0x227c23d8699145e 0x167403e80b9095a 0x15541518303016a 0x64c5804463871a) (w 0x1a9429d86a88a67 0x2ac401680a08a77 0xa4c05f80e1004e 0x14ec2b685e105a2)) (q (w 0x181c20383fd150e 0x121c323838d0546 0x11ec231850f090a 0x2e409a8303113e) (w 0x2d42d0807d0b3a 0x312c433402d895a 0x2820f0cbdd03c2 0x3a29dc089083e))) (q (q (w 0x71c0e58a871676 0xc0c03e802d0b36 0xb61c685550546 0x166c0e384e320d1) (w 0x1b4c24a8cb9158a 0x1a6423183b5005a 0x4d4256889f08f6 0x16742cf807d0172)) (q (w 0x15541518303016a 0x1f67ae8572805b 0x2d646d8afd11d1 0x2e647a80af1201) (w 0x4d65f382030cfd 0x3dea05ec1670179 0x8ee1b182950476 0x2bd214ac5e516c9)))))) (q (q (q (q (q (w 0x772181ccbf1166 0x7762e99059191a 0x29ca1b1c63b1d81 0x290c3438a17079a) (w 0x19b434484970cda 0x20d44a4883f0f16 0xfcc32b883312d6 0x114a1c6ce031832)) (q (w 0x834343444b8896 0xd5a231c32106ae 0xb72256c32314b6 0x138e21780f9157a) (w 0x2dda1e7c215079d 0xccc840456d8a22 0x10ae06e842a8b1b 0x178a221c4431835))) (q (q (w 0x1afc3fc45e3868a 0x1b4e1cf884c8bcb 0x265a3fcc6bf1909 0xf641e8484d8d92) (w 0x5e6032817887a3 0x732433d03d2115 0x227e3178595046e 0x3aaa4cbca931069)) (q (w 0x27a62aa906f031e 0x22dc517c02d114d 0x29ce362866494b7 0x2bc4774a8b8b5e) (w 0x13cc6294a9391f6 0xd7412f85309543 0x235c32f88ca957b 0x276636489d88cbf)))) (q (q (q (w 0xb624bcc32912f1 0x546d242f585ea 0x2a5c0ef81270032 0x154414c81a91ed6) (w 0x1af46fd401582ee 0x2b4e6b986ae824f 0x65c0c78b11113d 0x167482c862b0aaa)) (q (w 0x2b7e2d48e48913f 0x132c25c81a9196d 0x3fc16d8e0708da 0x267c49f893d089a) (w 0x3e421787150e26 0x358a07fc0d30532 0x1e6c4708a0f2092 0x2c6c1ce8bc70ede))) (q (q (w 0x75c1ca83ed11c6 0x381c23681a10352 0x10bc49f893d05b6 0x48403290070532) (w 0x3e405788e901fe 0x409477b4ae981a6 0x2c6c421904b03ae 0x19457487670f76)) (q (w 0x34c07f90070242 0x23a407c842f0532 0xa640a840ff815e 0x2f7c1ae41519ea6) (w 0x1e2c45989551806 0x3440904ae98e3a 0x118c4ab4afd80ca 0x255e150829f0c76))))) (q (q (q (q (w 0x50e5d380cd0285 0x2bf40a180fb1c41 0x1b1c07c877d0e3a 0x11447380ff114e) (w 0x50e46481651126 0x2c245be8c8f0c39 0x238a580c8e511c2 0x13a45808df11ec6)) (q (w 0x209c428885f08da 0x239463281430fa2 0x10bc0b2884d0496 0x3fc45386c701f2) (w 0x11447388c91126 0x50e05788e90cda 0x50e0a180fd10f5 0x92e28883d317c5))) (q (q (w 0x23c21e9cd510c25 0xb72413c0af000a 0x12924abc2d912ae 0x812252c3eb07d2) (w 0x2c0632682a920ca 0x34625b2c50d1749 0x216c4af4b778636 0x216e40388030efa)) (q (w 0x14de29b853f1d21 0x14fe0d485ef1001 0x28125d2c3a71819 0x28c40f34a05975e) (w 0x7044c441e783e6 0x10044358f569313 0x254c334882519d6 0x28c60e0864d0552)))) (q (q (q (w 0x1941c186950bd5 0x1c743f488748bd7 0x2464a46958e26 0x1554606838b076a) (w 0x2a5c06389dc974f 0x2a5e32e8920818f 0x23da5d7c2a305d9 0x1b846af4bd38986)) (q (w 0x2ab40758d7697c7 0x32fc3c58d5f0dc2 0x2f9632e883f0e3a 0x18c13682491fc9) (w 0x1b84556875f1d66 0x32bc29a89bb0dbe 0x1df44b589a306ba 0xc7c07a80eb0f16))) (q (q (w 0x20fc419883d061e 0x2f9432e88411cfa 0x49229ace7d01ea 0x2e721f7c11f07de) (w 0x13c427583b31962 0x3e6452a44b5896a 0x13ae4a489330b96 0x19c22e5c4f31255)) (q (w 0x3ad2338c31106de 0x353c05483ef0f2e 0x6942c240a99166 0xa7c04c45f38be6) (w 0xc2425a4aad8622 0x272c3c481ad1346 0x2e7607c825306ba 0x2f9649f893d1f19)))))))) (q (q (q (q (q (q (q (w 0xbf42fa90ad17e9 0x40cc357892b0622 0x212c42c8feb06ae 0x9ea17ec66d0f0a) (w 0x133c256427b850e 0x12b627d8aae850f 0x2fd621e8a6f0135 0x405260dc66d0959)) (q (w 0xdbe190825706de 0x1e043c489a310e9 0x31062798d169873 0x17343374c478cda) (w 0x8a22e6c8110766 0x1d642e642299ab2 0x89e1138c328b9b 0x2c7a337c04b03a1))) (q (q (w 0x204630a861b041a 0x3e441f877d05b9 0x30ae6158b46963f 0x1b141ba8c3506f1) (w 0x9e45f0828486eb 0x329a142c28b066a 0x82c800437993c6 0x32bc6aa8f1d0a56)) (q (w 0x268c1ac8d1f17aa 0x20cc41e878b12d6 0x39425eac9c1107e 0x2d1c45341a38346) (w 0x30ce7058e3697c3 0x2c9261ac3ed0b05 0xd8c4004b25878e 0x119c03d43638352)))) (q (q (q (w 0x158c1e480a89897 0x2ecc1dd40a98aca 0x16746ea4bb38886 0x12245d4459d8aaa) (w 0x30b474482d29753 0x309c22c84ba989f 0x13245e94c27866a 0x1402288ee97a7)) (q (w 0x288e35e8a2298b7 0x387427989650131 0x1ca4819870292cb 0x319649586af07e6) (w 0x1c0e39482530e05 0xeea642c29712f1 0x1cb41744c879c56 0x1f8c007472d8382))) (q (q (w 0x2ee65f98bb8991b 0x2392150c2a11b39 0x1ec44947f38fe6 0x119c5458ddd17e7) (w 0x323e36288df0922 0x331c4ec8b0b1609 0x2bc0a1828b0b5e 0x236c6478bcb11ba)) (q (w 0xdd43628c7b06a6 0x276673888e88287 0x122c61388df161e 0xdd44c08143091e) (w 0x22dc33386c518f6 0x160476441438d8a 0x1fcc0a188e486eb 0x19c6a14143914e))))) (q (q (q (q (w 0x13046cb8d628fe7 0x309e260844c9617 0x1fca63dc0d31dbd 0x77c1068ff71d1a) (w 0x3dbc7b580d5002a 0x6a414c8177056a 0x3565cb88e8802b 0x23a402a834716f1)) (q (w 0x344c6dc8dd7067e 0x15636282b11812 0x239402a8a41116d 0x2cf45b442b58286) (w 0x13843a847f392f2 0x1fe413c85d309b2 0x3fc46d80f70b52 0x1dba07fc8930d8a))) (q (q (w 0x12c4185893b1a2a 0x224c2ac87f90676 0x23743628ad511b6 0x32a46c844e181fe) (w 0x18e435a82d90ea3 0x365c229844d06fe 0x17b430185e50962 0xd0427b85248ff3)) (q (w 0x1fe4319840b0986 0x25ac38d8a0f1346 0x238c3b3876f127e 0x138447080151086) (w 0xd4c56a88db01a6 0x237444982990d8a 0xad4474867701fe 0x50c4728055116e)))) (q (q (q (w 0x238c00a88e08ff3 0x1dba00ac5a30b52 0x34c4218869208a 0x1fe446d88e1051e) (w 0x237400a8ad509c2 0x23a433b889301fe 0x15445b8299056a 0x2394362814306a6)) (q (w 0x10bc3b988e880ab 0x123446d88dd015e 0x25e215ac299091e 0xb6c3ba87f993fe) (w 0x3fc47188e90352 0x224c14c80f91416 0x15446f82b51c8e 0x237216dc14311ca))) (q (q (w 0x224c00a82db1c92 0x23941a982b51c8e 0xad602a88df0286 0xb6e44981771949) (w 0x2cd431a90b70c59 0x1bbc16d828b0b5e 0x31c457787c50b76 0x244424688dd085e)) (q (w 0x238419f88db0cda 0x32046048bbf11d2 0x237c15a88b7004a 0xac447286c500aa) (w 0x8fc0e840558286 0x1fdc38d80a88287 0x284c16d876d0ede 0x3204470855102ee)))))) (q (q (q (q (q (w 0x2c0c6eb88dd11c6 0x2a2c44986c5088e 0x7465cb88da8153 0x267471b40a98152) (w 0x238215ac29912f2 0x138416dc71513ee 0x21a400a80cb1d7e 0xa64449835302c2)) (q (w 0x15454580a911d2 0x34c16d88ae867f 0x1b1456a88db09c2 0x3fc46e82991126) (w 0xcfc43d80f1002a 0x23a4545889306a6 0x19044d840158152 0x24b442184b101ff))) (q (q (w 0x34c457871513fe 0x12c42e7878e85b7 0x2bd41bf85e5101a 0x17ac5028345040e) (w 0xa5c32082eb207e 0xbba19fc0d302ee 0x2b0410381a1207a 0x38044068d4b0b9e)) (q (w 0xdfc37587f715ea 0x2a946d2876d0ee2 0x39c07480ef067e 0x15440bb80d305b6) (w 0x138607b88dc867f 0x2cf455245cf9606 0x33a443482971d7e 0xcfc073887b156a)))) (q (q (q (w 0x173c46d80d305b6 0x3a0c47088e302ee 0x23a400a88b71902 0x1b1454588930152) (w 0x2a63fc8714802b 0x32c4bc85690edd 0x17b4582433f8532 0x36ec31c8aae8ad3)) (q (w 0x3dc4ec45cf89e6 0x237c2798c811a26 0x21ea2f2c6c5091e 0x23a40b280cd2166) (w 0x179446d8491015e 0x15602a84671222 0x27945e58b03191d 0x154362865311ba))) (q (q (w 0x239400ac015114e 0x6bc71a870680ab 0x32a22f2c9d70bf6 0x3f3c08f45eb93aa) (w 0x1df414c831313aa 0x83c32c883f0e3a 0x335438342b7856e 0x11c680884708c5b)) (q (w 0x12c43418acf08c9 0x6b60d68aaa88cb 0x2b82341c77d1a05 0x196441e89a309e6) (w 0xefc07a8f868e0f 0x49421984310032 0x1b5c23a811f0a5a 0x1c7426180cd0db6))))) (q (q (q (q (w 0x268c41a899f107e 0x373223ac659107a 0x145c72a46db89f6 0x1b541e68dae8ee3) (w 0x294c8288a5502ee 0x32c1948ca5200e 0x329414e8175114e 0xa747c043cd92f2)) (q (w 0x1fe61948a2c8f1f 0x114478480d8b76 0xa3c052491191fa 0x224c5ee8d6e814b) (w 0x229c1948d66851f 0x163481e81e4925b 0x1b24147892d0546 0x21ec079802511d2))) (q (q (w 0x79646e816502ce 0x21ec4ad83cd1125 0x1c74377894920f6 0x23a432c883f106a) (w 0x30ec45388dd004a 0x79647286c903ca 0x142c7a18e15001d 0x12245d98da90776)) (q (w 0x304099428f887a 0x46c12c8ca1049a 0x1c743a789490c62 0xbdc41f88350b76) (w 0x21a44498bdd0cae 0x229a099c66d11c6 0xa2c42a8631101a 0x100425880110266)))) (q (q (q (w 0x1fbc2a280e7001e 0x143c1ff8bcf1e86 0x23a45d9828f083a 0x59c21e8489004a) (w 0x3062008c6c90a8e 0x108c26d854509d2 0x1b240f284890022 0x4601288e911ca)) (q (w 0x352099c2a30b19 0x3d7a06ac8db004a 0x229c82e816703b2 0x40f206ac89301aa) (w 0x4ce60b83730266 0xa2c0998b97114d 0x239436480cd01aa 0x4446d802511d2))) (q (q (w 0xd1c6b2887a8023 0x4ce2608d3e81ab 0x1aaa0eccbd9114d 0x1afc2ed83370ac2) (w 0x21ec27d80d511d2 0x206a06ad03d068e 0x425c63741e5821a 0x79455881611b46)) (q (w 0x3954065812500ba 0x33c445386bf087a 0x34c7e1848083cb 0x229c0f288db092a) (w 0x102c46e810d19e2 0x14b443d84e909e6 0x267c4d18d3d0a4e 0x20fc41a883d0e3a))))))) (q (q (q (q (q (q (w 0x79646f80d50cb2 0x1aac47085bb1e11 0x224c5db889313c6 0x37c5cd42598d7e) (w 0x39c01d82590516 0x1c74377811f024a 0x35435f8659107e 0x39419a837881ab)) (q (w 0x32c06a40df8d7e 0x79425880df114e 0x84416140d591be 0x23a206fc32714aa) (w 0x15447280d51f9a 0x2372072c01111be 0x268c6788ae109e6 0x196469f883d10f6))) (q (q (w 0x23a407288a70992 0x239402a88df01aa 0x44c84e40d58022 0x209c47e40e58882) (w 0x8464f688f883cb 0x23ea12cc1010241 0xf2475a428f98b6 0x1b4219acd6120ee)) (q (w 0x1b143044337891e 0x15d41c485e8879b 0x6642cf8555105e 0x11062798b708803) (w 0x1a622b0cd150f11 0x65c74b42af855e 0x29fc2f483910aea 0x7fc0e483a7076a)))) (q (q (q (w 0x15540e685950b26 0x16362cf89e88393 0x176e864907106b1 0x167c5ff8b011311) (w 0x3ddc6f346998aaa 0x223c74547ef8396 0x15546ec85ed0cda 0x23a401688a70b3e)) (q (w 0xe3c1ee8dde901b 0x167c2aa8f91152a 0x1f3e3e78e6a87bb 0x7fc2aa84a9108d) (w 0x100601684010402 0x2b6a40dc5e91d2d 0x3b2c6ec48278cda 0x10a242ac59f0aaa))) (q (q (w 0x2154050488f87fa 0x167c2aa8dd9111e 0x21ac3e748558a3e 0x15540e08f211d3a) (w 0x370c435488f8b3e 0x208c5af8618925b 0x2154431835d0f0e 0x1b742dd82930c33)) (q (w 0x2a2401580310aea 0x2fac1a98dd90bda 0x2c28f8c010922 0x2034447802d1646) (w 0x1862018c5550b3e 0x16ec017802918ae 0x2c8c0188ddf105e 0x165c60681c7076a))))) (q (q (q (q (w 0x147c6008491125a 0x167c2aa8dd90bda 0xb4447880d06a6 0x3a017c8b711ca) (w 0x1a4434d88471f22 0x1b4c30481ff1d2e 0x122c56a8beb087a 0x15542cf802d111e)) (q (w 0xa4e0ed88dc8063 0xbc018802d101a 0x20342cf85551bb2 0x22dc4068deb116e) (w 0x19dc74c833a805f 0xaa458a4031805a 0xcee74b82050baa 0x6542b98b1102b1))) (q (q (w 0x34c578833b0bae 0xb44538e3d0922 0x19b4465859f17fe 0x32042aa803111b2) (w 0xaac2228e0e82b3 0x167c2aa8beb1512 0x10bc70c8ecc832b 0xedc33f8195119a)) (q (w 0xdf401b83910402 0x187c2b985751d2e 0x18042f6851f02b2 0xb42aa859f1bb2) (w 0x232c01888d90982 0x1a6479040319902 0x122c22088cc806f 0x115c46c866d114e)))) (q (q (q (w 0xdc01680311802 0xc645b8c81005e 0x3a017c02f1191 0xed46f38a950802) (w 0x167c2aa83cd17ce 0xe9a0accdf10d76 0x181c1238bc70fde 0x30042458159038e)) (q (w 0x1fbc43583a682b3 0x71c3038247178e 0x167c2aa8dd91802 0xcee5838c00838f) (w 0x1c740928bdd1651 0x3fb446d844f0f8a 0xac216821d10aa 0x32546ac86510aea))) (q (q (w 0x12a419d82e5032a 0x206c53f820106fa 0x2f9c1da84050b2e 0xb40ac81c7079a) (w 0xc42cf85551bb2 0xbc45b8df10d76 0x167c518872c832b 0xed40048ba4838f)) (q (w 0x20bc53f82230332 0x6662cf85551bbe 0xc401781c70329 0x2e5c476402f916e) (w 0x229c1a9897f0063 0x6566f886c7005a 0xee4100867f108d 0x72c1d3881b001e)))))) (q (q (q (q (q (w 0x16542c98389071e 0x15540ca81590332 0x1aec640802d0b3e 0x2e8401841599be2) (w 0xd4c4bf859f02b2 0x37c4363802d114e 0x65624688de82b3 0x66635c848d02ad)) (q (w 0x71e01781951801 0x742100c63b1b41 0xcee01688a7091e 0x15f419d86d10f55) (w 0x23a40ac8c010ab2 0x23e20acc8b7005e 0xa4c0ac433b815e 0x56645b802d038e))) (q (q (w 0xc20e3c48f11bd 0xb445381c71786 0x237a016cdeb11d2 0x22dc0ac802d1416) (w 0xdc447402d805e 0x1f3a016c8b7005a 0xbbc326882508f2 0x169c33481c105d2)) (q (w 0x1b442f38f82805f 0x3d141b38219178a 0x122c5d68fa10d96 0xed433286690382) (w 0x191475084050772 0x20943268e810c96 0xb4017824717ce 0xa4c36840318b4e)))) (q (q (q (w 0x116410b8ff8806f 0x1b4401b8ef50596 0x25bc43d40378922 0x1ef4466415991ba) (w 0x85c1a58159079b 0x23a424788db0596 0xd9c10c80370d72 0x191432680310382)) (q (w 0x3a841da8be7104a 0x1994334802f048e 0x229a0acc5a7005a 0x199435c88e91da6) (w 0x19a424788db0b4e 0x16f441344018b4e 0x23a4126840111fe 0x229c2d386650d72))) (q (q (w 0x23ec63188ee8803 0x23a4247831d0802 0x169c33486650d72 0xf344654401914e) (w 0xdc24781590802 0x19940e083670432 0x191475083b50cd2 0x91c5f388250c9a)) (q (w 0xc42d3802d005e 0x8841b480a28063 0xbec0c04037978a 0x2c401b8205033e) (w 0x124037800f0206 0xc47a281ed03e6 0x101c66e86650382 0x20943268e811d42))))) (q (q (q (q (w 0xb4017824717ce 0x22ac5b140318b4e 0x28e20086d103b6 0x169c3328367049a) (w 0x76c19b41598382 0x5641e688cd1196 0x19a408980b113f6 0x169c332836701ce)) (q (w 0x56601782190382 0x9c5a980a31191 0x40c3f8834b2152 0x704126836702b2) (w 0x15c23c80e70cca 0x28e2d38669005e 0x219c6d9854302d5 0x21c0078103006e))) (q (q (w 0x7040518f4503da 0xfe41da802f0cca 0x19a423c83a70806 0x4f44a980570b4e) (w 0xb40e080311412 0x34e4535402f8b4e 0xbe01788b68063 0x2f5c78380bf08c9)) (q (w 0xc0a01bc1771266 0xc843ac4087929e 0x4f610082bc8147 0x59c0b78bdd16b9) (w 0xd845a3837b1662 0xbb40d0834f0d8e 0xa8c45489291886 0x23220accc67017e)))) (q (q (q (w 0x2d1c464416b99d2 0x5ac05880e1169e 0xa8c0178159193a 0x23220acc8b7005a) (w 0x32745a3416b9796 0x2484e88c90226 0x564166894b0016 0xb4151802f02d6)) (q (w 0x31744644113916e 0x44e0898159891e 0x4245e2833d0955 0x4261518de9186e) (w 0x39c29d8bdd07c1 0x320c0198c1301ca 0x11843f6909d18ae 0x3741858b83153a))) (q (q (w 0x19a4084800f169e 0xa8c340848f08ee 0x2aa446d40e586a6 0xb408980e51612) (w 0xbc44988b7005e 0xca43fa88e081cb 0x123c62e4109914e 0xb408488928227)) (q (w 0x2562072c0e5005e 0x2f743f3874d0e36 0x2d4405880a7069e 0x14f429c8c6701c2) (w 0xb342558c83042e 0x945988b4f194e 0x24d435c86670546 0x2eac4a540a79e6a))))))))) (q (q (q (q (q (q (q (q (w 0x2a1c6218c9d1792 0x29e1518f35014e 0x224c47083551191 0x2322084c8a71fda) (w 0x29c45381090636 0x22dc012802f005a 0x2372053c0e511d2 0x23a405380f71e6a)) (q (w 0x29e017802d01ca 0x3960bb89ff0fb1 0x39607284b10ed5 0x302a053c0a711c9) (w 0x1b2c6464109868a 0x6041558bfc8303 0x202c470419f8d96 0x36447d2420191d2))) (q (q (w 0x2e2c03086e115ea 0x5dc13288db02f2 0x804464421786aa 0x193c0cd84828403) (w 0xbc449422185de 0x3c0e58a1c848f 0x22c40cf41818302 0x10f45d08e3307fe)) (q (w 0x33bc1a382208397 0x11140cf4221821a 0x2ad405a41818302 0x236c0698ac310d2) (w 0x13a428b8c0d0cc2 0x1934177819b05ca 0x33bc1a388a7052e 0x236a05ac48b19e2)))) (q (q (q (w 0x2d443d82e10916 0x2d645b88e5048e 0x72c46d822109c9 0x29c45b80b50442) (w 0x53c0e588da816b 0x67e0e5887c8337 0x10f470a83ff0f71 0x606334818111b6)) (q (w 0x8040e5c07b114d 0x67c645818108ce 0xa7410b41818336 0x3c1c4ff85bf154a) (w 0x229c0bb80d3139a 0x23840cdc8c900f6 0x29c45b8181088e 0x91c016846711ca))) (q (q (w 0x66c4724181816a 0x2d4123802d08ce 0xb447081810916 0x2d60c0848b11b6) (w 0x23240c0c04110f5 0x2d40868c4b114e 0x66e123802d116e 0xa8c5a78109168d)) (q (w 0x238416d88da833f 0x8060738df30d76 0x80410bcfb311d1 0x229c01688e5048e) (w 0x2d4365819b033e 0x2d601688e1116e 0x23ec0ed88c31229 0x66e01682b1016a))))) (q (q (q (q (w 0x66c46e81db042d 0x66e15880b511ca 0x224a100c34720bd 0x39c20cdc02f0336) (w 0x3dc474821789e6 0x1b42110c89300f6 0x1ec24886671e2a 0x1f02123c8930442)) (q (w 0x2bc47484c11612 0x5bc47088db085e 0x252c5a380bf1662 0x1ec123819f0212) (w 0x229c44982a30442 0x16f42648c728213 0x88647088c9033f 0xb405a819b0211))) (q (q (w 0x237c05388b7005e 0x32c1aa402f814e 0x2f0c01740a78636 0x375c01740b591be) (w 0x66e14988e88213 0x1c6c50789a31c19 0xbc59b8108848f 0xb6e7cf81ca8527)) (q (w 0xa8c11c82ff001d 0x2c5c45b81c11cc6 0x224a0e0c293016a 0xb446e81c105b6) (w 0x236a016c293016a 0xbc2d188dd1742 0x1adc474402d805a 0xbe01781090383)))) (q (q (q (w 0x19b405a8c41005a 0x24aa016c293005e 0x29ca017ce8b137e 0x2c15740b58b46) (w 0xe2c1da8b8e8213 0x8e62aa8be70c12 0x1eda149c6b90cc5 0x27a48378aa30056)) (q (w 0xabe2cf85550cca 0xb6e15380db05a1 0x117219bc6c51c75 0x313a19ec43d0916) (w 0x15d441783891cd2 0x2e743ac43458aaa 0x26142c6434f896a 0x23b21aac5a70aaa))) (q (q (w 0x17dc1e9433b8676 0xb721b0c2650436 0x1512150c2d90542 0x191c1dd84df140e) (w 0xd9e2428481073e 0x21e21b4c265050d 0x145c23f437b81fa 0x1aec867438b873e)) (q (w 0xb543038238879b 0x20ba1e9c59f005a 0xb1435443e19712 0x19e426c843f1c1e) (w 0x10066608b7a858b 0xa821a7c7e9069d 0x1712201c77d1fce 0x25ac4a482d92066)))))) (q (q (q (q (q (w 0xd5c3c08783127e 0x2bf44ab43578cda 0x1e0442287130efa 0x3e47038be50fa2) (w 0x3e46594405885e 0x19b41918ad2880f 0xc8c4504441919a 0x37462f8ec288c3)) (q (w 0x33d400784659a46 0x224c11088e488f3 0x3dc4e9422191d2 0x146c19e42218442) (w 0x2421e847f1282 0x12ae584894c8953 0x19b44e984b589e6 0x39b411083cd11d2))) (q (q (w 0x252a110c59f0b46 0x237a04dc09b0c9e 0x167c23c84a90442 0x12a670988e88443) (w 0x39b401689d301ee 0x78637581e089cb 0x19a2272c4e511bd 0x300427242218442)) (q (w 0x88623c8221074a 0x23fa23cc2651725 0x782272c8fb1442 0xb742048779083e) (w 0x17b42cd81a100a2 0x2cac7de86af09d2 0x232407c83a30cda 0x22742de8ad883c3)))) (q (q (q (w 0x23321d1c8911136 0x9941ab441f89ca 0xd5c1848a1686af 0x140c3ae83b31032) (w 0x19b45958fbd09fa 0xef4184c8c901f2 0xe8c20f81e10776 0x78601c866d0afa)) (q (w 0x2242272c3231191 0x13940f0446188c2 0x786325843f087a 0x15f42728309083d) (w 0x25ac49543098072 0x27c5ee811b0e26 0x13a40738049009e 0xc245fa87e30a6e))) (q (q (w 0x1b1c04d80bf03c2 0x282c6db88e90cce 0xf6c55f802d1cda 0xe8a027c393077a) (w 0x78422e804f08c2 0x1b1c3368465001e 0x30046db866711d2 0xb467a82211416)) (q (w 0x23a2027c8a71cda 0x232204dc4dd09ca 0x137447484b114ba 0x23e204dcc5d0136) (w 0x19b425a409f93a6 0x3714474811b91be 0x237a0f0c0b51802 0x30040f08bf30136))))) (q (q (q (q (w 0x23a20f0c09b1cda 0x239403d819f01ee 0x237c46488e11126 0x39b460086690b46) (w 0x229c02781e10136 0x26e07c85ce809f 0x237a0cfc46717e5 0x119c453889300f6)) (q (w 0xd3a0f0ce6d0b3e 0x3244556832115d2 0x239446d80af11d2 0x237c07c88c911c2) (w 0xb40f0809f1126 0x167c02788a71cda 0x2bf43a48d4483c3 0xc843bb82a08443))) (q (q (w 0x23a4110858b05fa 0x239446d8265015e 0x13c07c88c911c2 0x2142110c59f005a) (w 0x19c410d83210806 0x86e132858b06c2 0x86c428874f1a89 0x23840168b0906c2)) (q (w 0x86e472826511b6 0x144450f8cc310f5 0x17045cc430989d2 0xa844b982d903ae) (w 0xc241b380e71396 0x24cc54287171a8a 0x1e0c3c2893f12d6 0x2384016835d0f02)))) (q (q (q (w 0x66435c88e504ca 0x237446d821b11d2 0x884464859f0437 0x39b444981e1009e) (w 0x8865d188e883c3 0x224449a8895112e 0xd3e0f08b8c8613 0xcec46e90a311b5)) (q (w 0xd3e027802d069e 0x23846a283210541 0x2e9c542877706ae 0xe5417e850309fa) (w 0x101413280f91f76 0x232447288dd11b6 0xc241a7829311d2 0xb416a8e6d009e))) (q (q (w 0x86c46f42a183c2 0x1ee736889300f6 0x994474828711b5 0x39b4464889311ca) (w 0x19fc10181cc8437 0xa9c1db8e0f026a 0x2e9c2aa800f192a 0x86a09ac02d05aa)) (q (w 0x1ec46441cd809e 0x229c1508467009e 0x2a346978a7c80f7 0x268c27b8ced1aba) (w 0x1e24506893f0e2e 0xd742f687810f0a 0x237c1328def19ca 0x232444988e511b6))))))) (q (q (q (q (q (q (w 0x1ae403d821b805a 0x39b40f08663039a 0x67c46f404f809e 0x199c3638c011cda) (w 0x23a408d809e80f7 0x300433386c700f6 0x229c736804f1b8a 0x13c2d18668809f)) (q (w 0xb745d88e06809f 0x217c42c877d0f96 0x1ee01680f90d5e 0x1abc03d868310bd) (w 0x17b4220802d01f2 0x13c5e1849080f7 0x167c2aa83e0813f 0x67e53388da8237))) (q (q (w 0xd54336807b0391 0x27c6f886b911d2 0x229c01682d50922 0x2b6203dc59f009e) (w 0x65403d409f8646 0x29e416c407b809e 0x13a0e4c6410c72 0x88447c41cd832a)) (q (w 0x7860e688cf0676 0x15fc81990150e51 0x217c336850309fa 0x1dd43be89491ab6) (w 0x2c24554889302a2 0x2f0c0168fbd11ca 0x23a20a8c8dd1192 0x5460a8828794ce)))) (q (q (q (w 0x23ec110c0af0441 0x1ec0f0815111a2 0x13c0e388db039a 0x15d473482d280f7) (w 0x4d40cb8b2f0236 0x46e5d38473074a 0x237c027848f11b5 0x23a401680f91666)) (q (w 0x1b1c6f88b351356 0x13c46f88a700f6 0x1ec46f8bcb11ba 0xb5408d849080f7) (w 0x1ec28f804f005a 0x1aec2cf8555016a 0x21ba05ac8a71be2 0xd141aa411b9dfe))) (q (q (w 0x169c453804f031e 0x23a470988dc826b 0x1ec027802d0916 0x3da0a8c67711b6) (w 0x122c46e84a908ae 0x54403d802d11b6 0x229a0a8c04f11ca 0x23920e3c07b17e6)) (q (w 0x130427741cd9d06 0x1ec0a881cd11d2 0xb20a8c0551192 0x3220e6c07b1c26) (w 0x1740f38c2b0686 0x102c08e828902c2 0x42bc29680f510d2 0x1c744d489a31616))))) (q (q (q (q (w 0x21ec428884b109e 0x12b434284f7019a 0x2c2447084ab11b6 0x19b409a802d0992) (w 0x169c45386650da2 0x544306807b0a3e 0x13c0e68b6b0d02 0x31dc2b08b928193)) (q (w 0x236c05a88c904ca 0x15640a886811126 0x2dac26480c9038e 0x32603d804f039a) (w 0x2a346ae90931fb5 0x3140688edc823b 0x94c3088e60818b 0x14b41ae824904be))) (q (q (w 0x1f7c3c18cf91a5e 0x54403d8ed710ae 0x71a09ac0c911d2 0x86a0e6c5a70b3e) (w 0x1ec28f81c7016a 0x23a405781510c1a 0x72205ac0c9088e 0x113467f837f0ea2)) (q (w 0x37642f680cd08a6 0x267c6cb802d00f6 0x23a405781cd026a 0x7245a441c78192) (w 0x30ba0e4cd911952 0x26cc2b380bf02de 0x153c20985bf06fe 0x32a44dd809883c3)))) (q (q (q (w 0x7246c88d390bee 0x3342268cff0c82 0x23846cb81c703c2 0x2d428e82af1192) (w 0xb409a899f1266 0x7340a8807b114e 0x32422388e9015e 0x2d40648286816b)) (q (w 0x2d404d8b6c816b 0x26e03d804f005a 0x147435d8df10799 0x2d604d84b1114e) (w 0x25846cc87dd16f5 0x3e42798fab1192 0x13c2618b6c826b 0x2d409a809b00f6))) (q (q (w 0x23a40a8807b005a 0x3994464404f8192 0x34c14c860d002a 0x13c15881db16da) (w 0x3abc464407b805a 0xac40ed8b6d0532 0x2c8a04dc02d009e 0x3a5c2ef83bb0212)) (q (w 0x8e41e981ff0406 0xb542aa859f1bde 0x2d602782b1005a 0x238442182470edd) (w 0x26c28e8893016a 0x2db40698b6b0532 0xb402782b103b6 0x66c24688df00f6)))))) (q (q (q (q (q (w 0x371402782b10d02 0xb45bb804e80f7 0x38da03dc07b1192 0x92a04dc85f0efa) (w 0x2e1c71b40b582ca 0x349446740c981e2 0xb4572804e8213 0x15446441358cda)) (q (w 0x71e03d88e882a3 0x4d603d813511d1 0xa6403d87f311d1 0x2aaa0e4c02d009e) (w 0xf3c0fd80671e4a 0x53437f871f025e 0x3c407a8ca90292 0x1d9c49f83290196))) (q (q (w 0xa644bc876f0e1e 0x10cc00c868d023e 0x1dcc22986390862 0x1c6c065857d099e) (w 0xa644bc876f141e 0x72446d802d009e 0x3a42033c07b11d2 0x72621e8bcf1b52)) (q (w 0x221c1c48cad1105 0xeec26d8e3708ba 0x2f3c0e485110a16 0x282c027802d087a) (w 0x1b1c69288cc8393 0x23fc65688fb1c7a 0x24fc37788510392 0xb414c89790ece)))) (q (q (q (w 0x19c505804f0652 0xdf4258833c8393 0xca42de868b1a52 0x1bbc428876d0fee) (w 0xa6403d88e912f2 0x1f20e6c02d009e 0xf742dd8c290a2a 0x241434385550b3e)) (q (w 0x2144194860d039a 0x22041c5866d0dde 0x25e43b3893f1c6e 0xb414c807b11d2) (w 0xcdc084407d809e 0x72447c807d1212 0x23a4033804f005a 0x122c47c407b80f6))) (q (q (w 0x4d4033807b091e 0x3afc49290ae80cf 0x1f6061894280f7 0x3fb403389550059) (w 0xa64054804f0562 0xb60e3802d009e 0x23ea027c96d1959 0x3cc2033c8830a22)) (q (w 0x184a054c047045a 0x2be41ac41099d46 0x71e18d8fa6826b 0x25dc42284131c11) (w 0x15442f785bd16fa 0x277c6fe41c98cda 0x3f440e484c50a42 0x16f433685511fd2))))) (q (q (q (q (w 0x19b42608aa08393 0x7262f781c8839b 0x17bc6908cbd1329 0x78618b8be883b7) (w 0x117200ac60d0029 0xedc7ee41e79eba 0x8b62948fe88437 0x8e60c983330595)) (q (w 0x7260e4896d0c25 0x264a04dc09b1a3d 0x2cec45342478c72 0xabe75d8e1a8543) (w 0x13ec5ea42fd968a 0xcde06984fe8613 0x257a19dc3090cb9 0x20fc419877d12d6))) (q (q (w 0xd0e2878ce0867b 0x2bda1a2c4231445 0x24a4453434f863a 0x104c2e1868e86ab) (w 0xa9e15388a686af 0x229a1b0c31d14b9 0x1afc5c04367969e 0x1f144288af28717)) (q (w 0xe4c395814c8727 0x61c45343a3899e 0xb2e16588a6830f 0x229a167c2cf114d) (w 0xcb445342cd859a 0xcce19988a6865b 0x229a168c2d1114d 0x36c45342d385a6)))) (q (q (q (w 0x37606e88a681b7 0x229a0c6c18d114d 0xb1c45342a38546 0xa9615288a6858f) (w 0x229a198c331114d 0x64c453418f831e 0x65e0cb88a68327 0x229a19cc339114d)) (q (w 0x2adc45343b79662 0xf3654e88a6877b 0x229a1e7cc1d114d 0x316445343d3950e) (w 0xf7662188a687b7 0x229a1f0cc3f114d 0x35ac4534403985a 0x107e6bd88a6880b))) (q (q (w 0x229a21fc477114d 0x355c453444199e2 0x11766f488a688af 0x229a040c081114d) (w 0x3bb4453446193d6 0x11ce1588f4e88cb 0x229a23bcc45114d 0xac48484491a13a)) (q (w 0x12ae83f88a68953 0x229a256cec7114d 0x1e3445344b5980a 0x139642488a689b7) (w 0x229a215c42b114d 0x213445341f183e2 0x145615890bc89df 0x229a28dccf5114d)))))))) (q (q (q (q (q (q (q (w 0x279c453451d9a22 0x14a62f188a68a43 0x229a112c225114d 0xac472641398272) (w 0x14ee3e488a68a6f 0x229a299c533114d 0x2ebc4534543913e 0x159e62788a68ac3)) (q (w 0x229a16dc2db114d 0xde44534285850a 0x66e158819a86f3 0x229a158c59d114d) (w 0x8e445342c5858a 0xe0c512860e8473 0x6400b8b428ae7 0x22ec2038d768aff))) (q (q (w 0xb4478458b9202 0x3d480f458d91ea 0x24ac1f989908b37 0x31a22cec66d0d5e) (w 0x20ec411883312d6 0x168e65481208b3f 0x169e06c8175136d 0x162a2e0ce051321)) (q (w 0x16122e2c1650196 0x178e22685cf8c7a 0x179e0d78253139d 0x34e4259827f1a5d) (w 0x3e6c37081db09ee 0x3d44d39071061a 0x3394069815301d6 0xfec1dd4153928a)))) (q (q (q (w 0x21f20edc6c11862 0x3342259c005015e 0x10f40f34601902e 0xc4405146118912) (w 0xc9c0bd87fa8147 0xd5e262835682f7 0x1e1449e8717010d 0x2d141ac80878f02)) (q (w 0x12de26384b709e6 0x12de25b8c3906b1 0x33dc30ccf1d1b15 0x1c7434a896b0fd2) (w 0x187e8648f6d0e26 0xc0a325c0c112b9 0x21e32580870c3e 0x4f64ff89490279))) (q (q (w 0x145230fc31d1081 0x19b47b446619c2a 0xd4c77083588cef 0x19fe32c883f0f16) (w 0x49c6848e4f1e09 0x240c2b688c6824f 0x1a0e47b890d1116 0x22da345c0af11d1)) (q (w 0x33247ae468d804a 0x10f42448f0507fe 0x1a4627d8f2a8d1f 0x1a564ff899f1149) (w 0x2b4a34cc5070e11 0x361a34dc0990c76 0x13c7b146c580c2 0x18ec6988ffc809f))))) (q (q (q (q (w 0x20044018ffc8da7 0x1b7655585ef0ef2 0x3b8a375c4c10391 0xc947e4472d8466) (w 0xadc4ee47498626 0x1bbc06588431c22 0xade14c8659107e 0x4212277c16509dd)) (q (w 0x101c45d474d84a2 0x15c02c440796ce 0x175c0c9857a80b3 0x2524541857a8ebb) (w 0x15ae2b582d08ed7 0x1a7e34f882907a5 0xd52300c31d0c01 0x13cc64447738d96))) (q (q (w 0xc0c06083ee8eef 0x42aa3c6c7170183 0x26b21f7c3ef1166 0x24f44b584f30bde) (w 0x24f427989ac8f57 0x3e7415f47b792d6 0x9c03f47b983ae 0x13b47ea407f8112)) (q (w 0x1f063a9839a8f7b 0xfd23e4c0471e61 0x124c30b47cf861a 0x109c10f449384be) (w 0x6260668188843f 0xea217ec2fd1321 0xea62468bd10886 0x1f4628085070765)))) (q (q (q (w 0x7f431b87991681 0xea23ccc6fd0d5e 0x259a1d4c02d0772 0x3892021caab0086) (w 0x13fa3ecc57b06fa 0xb423f1c453077e 0x28c3e847e7965a 0x36606c85728fdb)) (q (w 0x15ce0128623116d 0x17840c98c7d0d49 0x28023f7ca331302 0x2c08847f189be) (w 0x44620389428017 0xfec0b282d50a1e 0x4423f9c6c109ba 0x1212088c16505aa))) (q (q (w 0xfe40888d090a2a 0x13741fd87f30a8a 0x10e2088c0bf0d82 0x1a9c203830b0196) (w 0x44422f8647087a 0x137416a83fb02ca 0x1b3405b81118d82 0x67c05bc1110912)) (q (w 0x44479a88e68223 0x67e01688e28223 0x3e246b143fb91ce 0x15fc0758ca912a2) (w 0xc4c75986050076 0x83c3be86ef133e 0x20c44db883f106a 0x4441f282990cb6)))))) (q (q (q (q (q (w 0x2de05b88db01a6 0x23d2088c50b0775 0x1544734407969a 0x31ba3f9c60d0873) (w 0x376c31885b50c06 0x1aac211854d06d6 0x153626f86c10bb2 0x137c2ec8dcf0d55)) (q (w 0x196c41f86ef0d82 0x38dc43e47f58fe6 0x21ea3a3c3bb0e8e 0x1fee06986238c46) (w 0x135c1dd480b8fe6 0x15243148d2a901b 0x1444406838b0d56 0x24ec185880b02ca))) (q (q (w 0x20fc37780b70d82 0x1d1c53387f30cb6 0x196c41f877d0fea 0x18a63f980b70d82) (w 0x12245d48c9f0775 0x90c25447f58d82 0x3414102806f0c62 0x14dc1d5854d157e)) (q (w 0x337c635832f06d6 0x49c3fa8c6d02ae 0x3c14684843d0912 0x1374002838b11ba) (w 0x1b043f986530c52 0xc2c41c432f816e 0x55c05f83bb07ae 0x3c1421e848918da)))) (q (q (q (w 0x12ea1b5c0b70d82 0x20fc2e286ef1c46 0x194c002836b0cae 0x137414c86c105aa) (w 0x22221b5cee511ce 0x4c6098836b080e 0x12340cc80b50775 0x2dc09888e70d82)) (q (w 0x4c64ea8950816b 0x1b041dd84d71479 0x1bbc49d830b016e 0xe2e05a865b107e) (w 0x19c44181650a91 0x1aac2ef83d51c6e 0x119c360838b09be 0x1bbc49d830b0efa))) (q (q (w 0x19e05a865b107e 0xe2e26f909f0d55 0xe2c1dd84d70435 0x1fec36081650a22) (w 0x24ec18580670ab2 0x20fc377832f016e 0x38b2033c0b50cb6 0x594288838b0616)) (q (w 0x19c3a38e3710fa 0x2d432d883f0efa 0x299c1b580b70d82 0x8d2033c36b11b6) (w 0x163c2a481e507fa 0x240447f86570a26 0x3dc47d85b90776 0x16ec79485e1052a))))) (q (q (q (q (w 0x122425688931bf6 0x28cc0b281db091e 0x19c26e84610cf2 0x177c27040b58d82) (w 0x9dc11d85130776 0x122405a898106ee 0x19e45198dfb03b6 0x12b436084dd08c2)) (q (w 0x12b41bc806702ca 0x19c51986c102ca 0x9d42c540b589ba 0xb5477284b5017e) (w 0x2d4360806709ba 0x2ecc00740b591b6 0x342424483d70a36 0x118432380b51e0a))) (q (q (w 0x28cc36088db09ba 0x33431140b580ce 0x76c0b280b791ce 0x2f2c0338a33016a) (w 0x35a207bc6c102ae 0xb320edc0f70a1e 0x120210dc2a71466 0x19c222821b0162)) (q (w 0x152c16640b183b6 0x2c4070800f0742 0x2d422380671466 0x3dc26f81db0776) (w 0x7c2058c6c102ae 0x41b40c683cf0286 0x18cc31885d30b6a 0x1214562839f050a)))) (q (q (q (w 0x107405880090016 0x28cc16a81db0776 0x1b040ab80671796 0x35a2004c0f709be) (w 0x1b04004816517ee 0x1b9c32d400981ee 0x23c48c400b97ba 0x99c1f181a10352)) (q (w 0x39c005891d10e2 0xfe4449848517ba 0x5945ca84ad07fa 0x143c05a80671796) (w 0x55c00483bb017a 0x2dc36080f709be 0x239a004c0b51796 0x14f425a80bf0c46))) (q (q (w 0x2f2c36084ad02ca 0x812005c00900ce 0x22e1da8db30116 0x22c0c982290a65) (w 0x1a94322867b0506 0x1fc09b408b9466 0x1fe1dc80b301c2 0x358a047cbcb11cd)) (q (w 0x23840668d970b36 0x20fc41a871d133e 0x23c00588930cb6 0x2c61f284b1016a) (w 0xc1403f856b060d 0x22c1bb815b0506 0x21ec5b087ef0112 0x11341be8573085a))))))) (q (q (q (w 0x14bc29e84b108a6 0x28cc22380cd0a72 0x19c05889b90d82 0x23c0058009016a) (w 0x2626f84d70776 0x2d842128a590a91 0x196c419896b0312 0x1b0423086790cd6)) (q (w 0x19c005808f0012 0x2d405788dd016a 0x642df8d4c8013 0x2fba005c5650ac6) (w 0x20ac55540679dd6 0x176a03fc93f12d6 0x2fb2045cfd30dc2 0xfda057ccad12da))) (q (q (w 0x24f425285f90a06 0xd3417840b192d6 0x3b9a059c10f038a 0x2d62f78a1912d6) (w 0x1b5205bc4ab1125 0x24ba05ec0eb01ea 0xb0a07bc99f1292 0xe0c3a84137949a)) (q (w 0x22ea0a1cd8f06fe 0x2bfa0adc009004a 0x1c5c27f4189848e 0xc43c18785133e) (w 0x372c209840d0312 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,220453289377796),(4,139103321989175),(5,7220817623877866052297343509798918),(8,1013416031312355440),(10,16712081601),(16,841829453254155232924540739662),(18,139103321989303),(22,2040039),(23,68725785501749),(24,2292184661341127250972543258329108),(25,1121514519010779269),(27,8458299659199629918006480336232489),(30,1261029337617039367),(31,13209129821303330324487),(32,53330676457503),(33,170427993726983),(34,8120885333),(39,563012082741321788),(41,1720571877619720230),(42,16711688304),(44,896320791733747847),(51,4501514517374651056198),(61,4169401060402500108305),(62,30240126713875),(63,1860053720004730927),(64,1153027610968834064),(65,62870046294216368882516103),(66,1333127614860394513),(67,14647151695372124430377),(69,96724396038614726914228230),(71,123709488111736),(76,292766964819312662),(77,495449289016123423),(78,53199193144132843315757192),(79,68727664902209),(81,1842040971433844782),(82,72846082603469412171366536),(83,508962287592579113),(84,21460573363693539025027111),(86,1531274456545288211),(87,4612194980716456935455),(88,15237573611468198895686),(89,7932924208295196221575),(90,227056735281190),(91,1031427681042202664),(92,1139547059529613432),(93,77380144848943670346965168),(94,213858702778372),(96,1842190519443841065),(98,841837009335653207689404784646),(99,11363442076524734611462),(100,30240126787604),(106,106115153993840),(108,12545173134338767101957),(109,117107988783156),(110,117107988668468),(111,14020912673427523215380),(113,267425577478387965482737369108),(114,1032507282617142320124358205481),(123,15385147566806989971524),(125,170430141227027),(126,5838921759),(127,414377898384998420),(132,563012082741321820),(136,1013432526134952140),(137,136904298897601),(138,117659959279767),(139,9445746381770133438623),(141,1080943082923106385),(142,15091224735283811901481),(147,9335137992516717682876),(152,3456996642129799858842002299237185151463211014),(153,563016480385048607),(154,563012082741026876),(155,292766964684980244),(156,9335083923479846879284),(158,126035128867268016761905172),(159,4612194980716456894495),(160,8892371093253319286929),(161,2048763559051564549716088776482836),(162,3579091739246523285552),(168,16711024704),(169,2292167330180318911154172631334958),(171,9445872500154771898583),(172,136904298897472),(173,1139534415145738326),(180,207265525981278),(181,136904298913856),(185,13909308957866978517030),(188,454910294830161925),(189,4612194981816908029997),(190,13134568224772871004165),(192,86867928686645),(195,95119098552372),(196,4058720597063177510932),(198,92919806599220),(199,125905424130100),(201,125905692565556),(202,136903762042976),(203,125905155432500),(204,1139547610023682263),(205,127007955320885),(207,2039910),(209,1950088878577016873),(214,1396146124611772423),(218,292767513970909190),(219,6004321182253595113821105285267465),(224,141303956250748),(227,47833118335029),(228,37783101291044113534910550),(229,1026874047126208553),(230,4612194981816639873109),(232,14228103221),(236,77380587633869974691758132),(238,9335137995816192155860),(240,37783027504061769973211180),(242,1139537163924217958),(243,69219120722233432773116110),(254,216057927548972),(256,869295344537821319),(260,13578406981846893895725),(264,1139533865389334624),(267,8389402711),(268,12819341489),(271,77380144799411771899371665),(272,5839167553),(274,70126147164345635039248436),(275,15905955972),(278,37783101291041914310328400),(284,1031430429486719028),(292,210014305001551),(293,77379554463065167250063519),(300,5679763009678207895331547306328070),(302,175926222888977),(311,21476384833),(314,139104865656919),(316,1139543212245393585),(317,132503634845841),(319,194069977014277),(323,14362312789),(327,1139536064412590180),(329,1139547610493493464),(336,103366039478324),(337,12282388532),(338,12550823988),(339,12013690932),(342,1475820599486753849348),(343,1788082987250999300),(344,1085494519158644788),(346,68723168157727),(347,66524144902185),(348,27807507699143586621849612),(352,37782326446705681499455508),(354,626468995025186888999563993140),(355,98417364869172),(356,139103322153080),(357,103366039732276),(358,103366039601204),(359,97867541938228),(360,846774597487591476),(361,103365100077108),(365,959370085729984564),(367,14021056788617746849869),(368,6510256159),(369,169333179736117),(370,8191322751510859112615),(378,1396149423549374486),(379,68727597793372),(380,1270082716897075218),(382,5679312402225319528851175618551812),(383,1040449723704950919),(384,170427993604127),(385,1788082989532782610),(388,1697923586482249759),(406,106115557187636),(407,9335137992515239993397),(408,139100906020916),(409,106115557072948),(410,881511235427155532821632942089),(411,102769025258302657396310069),(412,139100905906228),(413,66526963572767),(414,207265324261398),(415,68725315657781),(416,102769025298838902803120148),(417,75264524615085071064031439),(418,9335137992517187469517),(420,871594416043331936725246484511),(421,105015642783903),(423,4612100396326712680468),(424,105015575683230),(426,104465886789684),(427,563012082338471996),(432,68725651284021),(433,544996034964021289),(434,69219305189674169868632270),(435,103366375022644),(436,563012081533067305),(438,13134568224772871299149),(439,4612235513111626752041),(442,103367253218159251729866791),(445,864777995712725047),(448,12544168821175965876229),(454,4612231015561796526140),(457,15938549880221713530900),(465,562996686692188172),(468,136904298946775),(473,224306412503116),(475,103366375276596),(478,824246153050751028),(480,13909408048608216727629),(486,100616321007668),(488,72846340956972236466946222),(489,139100905914420),(493,864791743836618804),(494,100617059221556),(495,1720513060862091414),(496,1031422181135917108),(503,1842126185061326889),(506,1387141674538803220),(509,983142),(511,972895731106570390),(512,34156250018198482298740758),(513,124807187562548),(514,1139516820878950452),(522,1585335794821341201),(525,106397868842561390946910224),(527,1139516820879081524),(528,1134993975838253151),(533,1044961021926613044),(538,188022595969046),(540,12952993904),(541,14351972260597132320786),(543,1026939476591665204),(544,968380035038961716),(545,1013430327178879111),(548,13208377720165357772847),(549,102762089251001896788328454),(552,27808430166961558508437516),(555,1139542110049198132),(558,104465886666804),(561,14020966716627682336813),(562,9445872508950931677236),(565,13209409044479287631951),(568,115465033909145139824680982),(569,105565801275445),(570,66526963736631),(571,9335183005420361007156),(572,1441220607819128873),(573,14363033721),(574,68725315903543),(575,1121518367436087494),(584,100615381483572),(585,13578244852260778025005),(589,871606505891877945367455080489),(595,1008928926910234782),(599,3320765255822176608260),(601,1139497575264215070),(603,3579087232898116845609),(607,13134545706772720951337),(621,9445872497402972512308),(625,391859901523484710),(626,8707894651364685422644),(627,138553499295951),(629,1878069770869030957),(631,1085491218207727668),(636,1585320400517718047),(650,83023128199221),(652,1878056575655616589),(653,990910679572701236),(654,8855504620655411175476),(656,117110606028852),(657,1585320401255948368),(660,1031430430359216180),(664,544971292731080726),(665,9335083949869669654580),(666,66526963572791),(667,10000326709),(669,1031441424602669108),(671,549501283858833449),(673,596759038729724023150413791284),(675,9445818456958974992544),(677,999917878962077875),(681,213861857525859),(686,68726859243568),(688,100616455241780),(691,70126147123832480853164084),(692,633901471333126026384050061423),(694,1013428127954034847),(695,11437445226701668032534),(703,102770058244427991660699653),(708,1612398075388420134),(710,116556286443604),(711,13909353997715435724841),(712,208923115102293),(716,33852062992223840661471248),(717,1261038134985129991),(718,115457027891610561595146270),(719,1697925786579361840),(721,14647975832658959728644),(723,4464494902046164852741),(731,66526963490847),(736,6896256978444272175831821391740948),(739,1139528367697477686),(741,210015110307927),(742,63140865378312755503447191163391819820),(743,1612349146651058214),(744,37480722248663321169739820),(753,886467830881747137868582928404),(754,128461577598983638876569647),(755,4169428067157797126191),(757,14647975868945192624151),(760,13208377720165559361615),(761,13208377720165357707305),(768,37783101241484723471327252),(770,8120606742),(775,11363649242107861958661),(776,69219305198682468769243342),(777,1711436585461653596),(780,945892579065248355538189008940),(783,68727597441077),(784,14832083009),(786,8486430124843791212694),(789,1085497268072390820),(790,1052364497245823182649096978446),(801,100062471135319),(805,6308945939),(815,1117010369560707136),(816,66498890031626626620629045),(823,1035927981531652233),(824,563009331411771440),(827,115457027923128060526034975),(830,1017933926738911410),(831,954831848600141889),(833,76166901860644766840438814),(837,8322211925),(838,139103321989174),(839,9335083949321189236886),(840,4169428086951824900127),(842,15384998935372755279892),(843,563016481458626601),(844,277332120254983152427275223071),(845,495431697165639702),(847,5132046388157991812474359244103732),(849,139096341798996),(854,12214525975),(866,544961945942654983),(869,118209782145156),(870,139102583955577),(873,554003234218762278),(874,213856219611140),(875,186923486978116),(876,216055242866692),(877,66526963736607),(878,508963386433118246),(879,213858904293420),(880,222652312633348),(881,3318039),(882,224851335888900),(884,15385147558008749203476),(885,37783101291044113534861397),(886,1265541735216627734),(887,3547445),(888,972895731106103391),(889,544992185599582249),(890,3252489),(891,3318025),(892,3350793),(894,25636487227),(896,3318029),(897,2211030262009598127979195036737580),(898,63145469517485875874379903688447328334),(899,68727597703255),(900,33854018585804027250196524),(901,3252503),(902,25993897505195122300600324),(903,3514653),(904,3350807),(907,3449113),(908,12581165902558564524052),(909,3514649),(910,3547417),(914,3416349),(916,3320765255823988736044),(917,3547421),(918,544996581498593327),(919,3547423),(921,3219749),(922,3252517),(924,3350821),(926,3252519),(927,3285287),(929,3350823),(932,2250750504112216006660),(933,14094915815910627065892),(934,13577312601638340780073),(935,3547433),(936,3579096234049386242052),(937,115464480452784681483092044),(938,217707194990636),(939,222105241501740),(940,224854020571180),(941,220458121805900),(942,8892375604548789968948),(946,167681563672652),(948,10603913239),(949,1032512118911036379212284657724),(952,7933045821429597528223),(953,968378385771298868),(955,4612194981816639914071),(957,47832447229974),(958,3547447),(959,1040435979809554582),(965,3547457),(966,1896240319893790761),(967,15385134050510213914643),(968,13577312605488041173069),(969,3252549),(970,3318085),(972,945894392933633653596022489132),(973,3252551),(974,3318087),(976,14757823148216879308818),(977,224307217989731),(978,4501501001627026997318),(979,216060880781411),(980,1878068121400131634),(981,15237519568273341603862),(982,3318097),(984,3320801285721727492102),(985,3318111),(987,1860047125753815062),(988,6247237189592697886953732162265092),(990,193522435891291),(991,562997787881906196),(992,7748160274177235508669432103231494),(993,7261795915662864183342369423376388),(995,8523260544995784310824),(996,21460573363691889757585447),(997,3449175),(998,1932095923027591238),(999,1387144423317872660),(1000,224306748031007),(1003,66524816048176),(1004,584377824689584567674401726524),(1008,4169428084750654242847),(1009,102769025258302657597653012),(1010,106389641527148867842260996),(1011,841856052795360005665344487476),(1013,762589200042650530363560067078),(1014,37782437086640476426453023),(1016,9445872508951267483836),(1019,3481957),(1020,68727597793333),(1022,33249260523574189116170278),(1023,1873557925038669862),(1024,549499634591391782),(1025,3481959),(1028,1126026365982359730),(1031,84627943580750642961260575),(1032,7464206541841105018671076584259600),(1033,990910129817288852),(1038,1724940787072729168),(1040,1661854653530554376),(1041,3481969),(1046,66526292402184),(1051,563017031751532604),(1052,544968543952085012),(1056,8120705084),(1057,11363649242107862130708),(1059,1126024165952250003),(1065,9445872508951535780027),(1069,197369719611414),(1072,115465034386599273395109975),(1074,8120705077),(1078,11806479219254303825961),(1081,115460385735011465050636398),(1082,1860180166660776015),(1094,222122824572993),(1100,1085494519158989007),(1105,68727597809758),(1108,963857191810539654),(1110,1540287703718486023),(1111,153937332576278),(1113,153937466695687),(1160,1035945576267456614),(1163,188573828309086),(1169,2892073),(1171,4612122919273994035222),(1173,25636610142),(1176,25636356179),(1177,3416421),(1179,68725986828348),(1180,1387155418836803634),(1181,1387155418501275701),(1182,3383639),(1183,3383607),(1186,46732935602198),(1187,210015110307871),(1188,3416445),(1190,563017030879158366),(1192,51509613221243524374061317447175159812),(1200,227055459819542),(1201,188572552847382),(1202,3579060199205389131798),(1204,186925366042709),(1205,3383679),(1206,3137917),(1208,47834460512287),(1210,4612194981816908087344),(1212,169333179719730),(1213,169330361245749),(1214,27918188638),(1216,106115691282591),(1217,69521204589670399349014662),(1219,2629753),(1221,4501501006575768625199),(1222,2531613),(1223,2793793),(1224,29017724957496355706208286),(1225,549499634189058140),(1227,13909408032113662918716),(1228,67076518060092),(1229,3449141),(1231,3416405),(1232,53332153114644),(1233,3514721),(1234,1585320400853245969),(1236,3449173),(1239,13134644792563942072388),(1242,3407993),(1243,544965795038658580),(1245,222105711386670),(1246,25636610158),(1248,8120705072),(1249,27649384496),(1250,563012082741026864),(1251,67077591801904),(1252,4612194981816908087334),(1256,68725181661206),(1258,1261074419808641029),(1259,1396146124410445839),(1261,15237433991081509568534),(1262,1387138925356941332),(1264,25636487219),(1265,9445872508951536042172),(1271,8560320698775009263749),(1272,175929981149229),(1273,104465886789779),(1274,77380144799411771899838671),(1276,210014305050718),(1278,9187514498681872752846),(1279,3416373),(1281,2793781),(1282,30528513261094473681895444),(1286,60479448293424),(1287,3514709),(1288,9335178533710866424028),(1290,37783396483985286208233492),(1292,3383655),(1293,1153027619224346784),(1295,25636356147),(1299,9445872513900143747292),(1300,72846562326919316090921136),(1301,8043753310768959438996),(1303,127008962437172),(1305,139101174472756),(1306,227055460081686),(1307,10134429749),(1308,10134429781),(1309,20871389244),(1311,8389402689),(1312,68725986746421),(1313,68727597662268),(1314,1391681012522254396),(1315,117107988676660),(1316,226507784724567),(1317,1153058408838643924),(1319,13221855373),(1320,208915598680117),(1321,208915598639164),(1323,1711436584052219964),(1325,127008961380404),(1326,68725651284028),(1327,27649384508),(1328,3121473),(1329,25569009724),(1330,18135842865286575351300104),(1332,1531274456545263635),(1333,1819630178901958709),(1334,102770058298488782059905044),(1335,9187478466036428349572),(1336,184668477859217416),(1338,3137879),(1339,9335016377178527531072),(1341,549490835277103142),(1344,126457864577158),(1350,153935319212039),(1351,4612235510914550038588),(1352,4612235510914415722556),(1353,1139536064413335652),(1355,206725099487356),(1356,1878069772278399036),(1357,3689754181594427990020),(1359,1585335794821406800),(1363,1720442135449018417),(1365,170427993727014),(1369,170429872791590),(1370,9445872482560169468049),(1372,33853944789819433645621292),(1373,64080189707044398033969284),(1374,11806461204855794360342),(1379,208915598770268),(1380,1531278304836354068),(1381,968374536339767428),(1382,1531277205324841013),(1384,436900847075991612),(1387,175929444278313),(1388,563017030878896188),(1390,210014908588079),(1391,1121528813736173783),(1393,226507784724574),(1395,1121517267924459668),(1397,1585329197751713809),(1398,3800322043399738040342),(1402,218254266122244),(1405,1531274456545517588),(1406,1261054627659563013),(1412,131956697178221),(1414,153934379532305),(1415,117658348167263),(1417,103366375145524),(1420,563000536660975669),(1421,1387155418165714980),(1422,855784546192687254),(1423,207263780757542),(1424,1711498158918287452),(1426,1711436586065436741),(1427,127005875298344),(1428,127004800630824),(1431,8560320698774942154901),(1436,207266331369573),(1439,14094915813161847996484),(1442,217709342736460),(1445,4169464099250867585028),(1450,139104932995304),(1451,139104932921537),(1452,13577312605485356417069),(1453,15237519568273140015145),(1455,79172421296209),(1458,77379554476576516424859807),(1459,100066162040855),(1460,18790916104),(1461,136903762026582),(1462,136903760986196),(1463,1396146124611698710),(1465,139103053717710),(1466,68725987065909),(1471,14020088513050473570349),(1473,138551351550127),(1474,15385071001762416197637),(1480,972895731307806868),(1487,1783455692431409196),(1488,136904768676053),(1498,563017030879060050),(1500,14094924823110016024646),(1501,1531292598487629844),(1502,3137895),(1503,140754200305877),(1504,20737663086),(1509,136904298913985),(1510,4612235513113841639501),(1511,8523409190731657134287),(1513,138552692973661),(1517,68725181661244),(1518,9664012297),(1519,1819489987478298665),(1520,106115557081140),(1521,11806208963691088494596),(1522,1860034479557894166),(1524,4095641104608263618604),(1525,8560329705974398378119),(1526,210015110225951),(1527,1612350795918647366),(1528,1657386792527913008),(1531,77380144799408473029337248),(1532,15238055566999353483319),(1533,1044962115263848503),(1537,222656809050118),(1539,6004321182253595136336352428212229),(1543,68727597604924),(1544,67103352950441142543171730),(1546,7261375016049396599701194888560684),(1548,8389599326),(1549,68725987049503),(1551,9445872513900143747260),(1552,1080990368634101844),(1553,1035945576267300947),(1554,1044962122310688903),(1555,12544348973407935283220),(1556,8523395679932774604932),(1561,66524144902175),(1562,13208364209366475989071),(1564,176478126530639),(1566,1711436586065502273),(1571,68725987008577),(1572,3375225),(1574,4612194981814492168240),(1576,1612345298226036774),(1577,4501514517374382620764),(1578,1139540462862303355),(1582,136904298922177),(1584,68725651284027),(1585,68725315903548),(1586,7748189990481018785880279144153132),(1587,14228299911),(1589,8892344074404938391697),(1591,139101174472878),(1594,1135033556780195901),(1595,16911966269),(1596,37783101318059662709923844),(1597,563003285440004149),(1598,1130533264211607716),(1599,4464621029224144510998),(1600,136905372770497),(1602,169336804188213),(1603,8892371100950639321294),(1605,986407080079646870),(1609,3136320334185749331972),(1611,31133566403653505653219348),(1612,53332018757654),(1613,6510329941),(1616,208915598639163),(1617,66526292402229),(1618,169333179719716),(1620,218256749289476),(1621,208919893876828),(1623,25636380763),(1624,1837530776884428881),(1626,67103020796430335752716433),(1629,1788082989398564895),(1631,18790817797),(1632,194070110986262),(1633,170427993702431),(1634,34156250045217882449068076),(1637,1720545488266518559),(1638,7932955736241568268447),(1639,188022327394323),(1640,1441214007528095785),(1641,4132476041012858945552),(1642,1720545485649223727),(1643,37480722248671019093557292),(1644,1531274456948449300),(1645,37480832969660160073408558),(1649,186925366026322),(1650,6510305365),(1651,13209309965288424874031),(1654,20804198419),(1655,968380035039117471),(1657,69219231389185426411004063),(1659,23623114843),(1660,193520556793941),(1661,8855482117502895767718),(1662,153937332396051),(1664,563003285909766175),(1667,1837662169597747281),(1668,1139534415213011077),(1669,1720568579890094159),(1670,13209454080476299665487),(1671,153935319130120),(1675,563017030140936257),(1677,972895727079120967),(1678,1468220762757849127),(1679,210014103674911),(1683,1288081174165708814),(1686,1585329197751697485),(1687,1585329197751640141),(1689,175930249584699),(1690,1333088032240345093),(1691,544997681681367081),(1692,222657614962764),(1693,7932964725840985636894),(1694,193520556802079),(1696,563003285574426655),(1699,77378373619193386508279909),(1700,1697913689065578537),(1706,25636356155),(1708,14228693133),(1710,153937332477957),(1713,841829755485587614731245502468),(1716,139103322218702),(1718,14094753691269427855407),(1719,8120352776),(1720,1720568578346590287),(1722,309519166071345247860969291820),(1723,8120352788),(1724,1603340847884836932),(1726,968361341193601156),(1727,10000211990),(1728,6308765755),(1729,1603336998922854436),(1730,193520556793943),(1731,544961945942654984),(1732,216195324518236168),(1733,115455884166449796097622060),(1734,1333091880732368901),(1736,217709812637772),(1737,15436669071),(1738,8523368657785120546951),(1739,1531279404817883141),(1740,436896996973273136),(1741,66526963810396),(1743,170428262178838),(1747,45633423876103),(1748,123709890928846),(1749,886432171481282684980134993958),(1750,66526963794000),(1752,563003283426557983),(1754,4612194984565821636688),(1755,139104932864216),(1758,1333127614860410897),(1759,68727597703262),(1760,10478165007368572076052),(1762,139104932790465),(1763,139104932995288),(1764,69521204589670402033369222),(1765,4169459609949858037808),(1766,66526963810389),(1768,3689691126247949647876),(1769,9335178527112722612397),(1776,824246153117843588),(1777,100615985488004),(1778,972895731307823254),(1781,139104932995301),(1782,1121528813736100033),(1785,1139547609352544449),(1786,1720437186371412047),(1787,7121298999747663880337),(1788,13208765033581937877033),(1791,7969961830873688367239),(1792,1603340847884836900),(1793,8389599342),(1794,1531276106215890964),(1798,106398017173120917380440084),(1799,1126026915805282482),(1800,1387141674270367764),(1801,68725987008567),(1802,990910679573217413),(1803,8389304385),(1805,18790916118),(1807,869295345343234214),(1810,436895897663053884),(1811,12684566593),(1812,76473450434700800018350225),(1815,8389599297),(1816,1607818055877165076),(1817,1121518367436087446),(1819,170427993727007),(1820,1261055728110698504),(1823,999917878962176135),(1824,8191327264457945768071),(1825,1121518367436087431),(1826,8523395679382683246727),(1828,1121528813937500375),(1829,9335137996365948010660),(1833,8191322758109539254407),(1834,8191322758108935544991),(1835,25301065793),(1836,68727597834343),(1837,227056735281222),(1838,193520556744735),(1839,10921215642202641129513),(1841,118209782268051),(1843,1013431426824708302),(1844,1135039063399170237),(1847,13577312605486631624745),(1849,68727597834341),(1850,66526292385823),(1851,1441218405574565910),(1852,68727597662261),(1853,139104932864084),(1855,9335137994716412084412),(1858,7261375016049396473581712483434500),(1863,131957436039345),(1864,1121518367771648213),(1865,1837528577726980174),(1866,1153058409375604949),(1869,1589824000480477237),(1871,563010433071169621),(1873,209465354625127),(1874,762589200042650530362150666244),(1876,8120885279),(1878,8892375605650314879142),(1880,8120868886),(1881,8120336392),(1884,10134659209),(1885,218255138676740),(1886,436899747094323220),(1887,153934379515921),(1888,66524144877606),(1890,250083534935786620391442776072),(1895,193522435891280),(1897,562997787881906229),(1900,72845455396146612939251857),(1901,544988887064780841),(1902,6896328780477671077391603794493444),(1905,66524144902182),(1906,139104932864213),(1908,1139534415213011092),(1913,1860048775423967270),(1915,1396163716931960851),(1916,15385147574503101579341),(1917,732948758531360015135107252228),(1921,1657386790648406055),(1923,15385071001762416369684),(1925,7464233777429770628539699872514124),(1928,1720563081526566943),(1929,1720441585491435542),(1931,3505273228957730586668),(1932,1387155418501308469),(1934,193520556818509),(1935,1139547611097530584),(1936,136904567357609),(1938,30829305680793252013326340),(1941,508963389520461862),(1943,30224768984008543076163590),(1945,210014103593039),(1946,139104932864215),(1947,9335083949870810767524),(1949,1612349146650796070),(1950,124833028351988749761298454),(1951,193521630584909),(1952,549495783079452719),(1953,999917878961954963),(1956,67103352950438941372235908),(1957,1697924137312157775),(1958,170434436194357),(1960,1657386792527462447),(1962,188022327492639),(1966,1031444175731146949),(1968,1396172513025007647),(1969,210015110439015),(1971,563012082741321776),(1976,1720437186975457367),(1982,1711471770639147109),(1983,13577366650333441073200),(1989,66526762164262),(1991,207263780880439),(1994,13577312605486698831920),(1998,31131795439656287464644612),(1999,563003285440045109),(2005,60479649800247),(2007,162179173105668),(2008,77380144848951916751347888),(2010,197370726719591),(2011,170436315242534),(2012,34156176249234388490338350),(2015,563012082741321798),(2022,68727597703221),(2024,1720442134777831503),(2025,153935184994309),(2027,13134536697925339521029),(2028,11806425163415264264257),(2031,6896247072203837765530578852036612),(2032,1657386791655301168),(2036,1720443784716410974),(2039,30829748429675369062522886),(2042,15385147574503235821645),(2043,1396146124611772457),(2049,1837662169597747294),(2050,116561924366473),(2051,1261055727171174407),(2052,66526292205588),(2053,66528037314601),(2054,123625283092460846325055492),(2055,15237452008780970213426),(2056,210015110160455),(2057,14094852772111974023247),(2058,14020088513049668362285),(2059,1387164214124494853),(2061,66526292115475),(2064,139104932765792),(2066,11474325221644538396692),(2069,153937466810421),(2070,11363649248705133223956),(2071,423386197755600918),(2073,210014909112367),(2078,106115691372716),(2079,869295345343234198),(2080,11363487112520941248532),(2083,59847953106111429574983815),(2084,1783494178157273166),(2087,762659319474357768217977749508),(2089,13208364209364596613161),(2093,98530332310453589293457414),(2099,9445746381771073093791),(2108,68727597441083),(2110,7121262956101197283358),(2116,66528037314607),(2119,77380587593335930254500013),(2121,224855832305670),(2128,1603372184301789285),(2130,3023169),(2132,896316943107244164),(2134,37782363340203724858834988),(2135,1585329197751697425),(2138,3579082729299831341076),(2141,197369921331294),(2143,13577312605487772336145),(2144,227056735281246),(2145,175929444278289),(2146,9445872508951536099516),(2147,66528037625950),(2148,175926222905385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a20e2c81d0d5d 0x11741aa800f0206 0xa642f3815283b7 0x404001806882a7) (w 0x86e25880ac83e3 0xd72114c9970cb1 0xecc42080a315ba 0x1e2c33684150f7a)) (q (w 0x268c419896b107e 0x224a051c659107a 0x14a43b941f583ea 0x8ee77c85cc846b) (w 0x21da0c7c18f1125 0x2d7c08d41338266 0x91e69e887a8237 0x2a62133c4c311b5))) (q (q (w 0xd6404c87830c76 0x23b427a887c8133 0xa0e264877684ef 0x414a142cf211125) (w 0xa562f78fe9177a 0x1c22182c6ef13b9 0xd36357830787e6 0x17421b5c63b143e)) (q (w 0x6dc6c343778786 0xde62648a90836f 0xe2e2e184c51b69 0x23921d0c02d11f9) (w 0x237a1d5c8e30212 0x10f471f800f1a12 0xee635e87f0876b 0xf3e45d80050b8d)))) (q (q (q (w 0x1aa2060c0c10765 0x145c72043d598fa 0xf8e4b4868a87af 0x2921fbc02d13f9) (w 0x318c34540a5884e 0x101e7fa868a87fb 0x262a20ac2a31c3d 0xc7409e44258bf6)) (q (w 0x11863368d6c827b 0x2c2240c6a10d3d 0x83438140b1872e 0x346068857e890b) (w 0x39201fc551007d 0x16bc4494037806e 0x9f613e889281cb 0x224a140c2811125))) (q (q (w 0x9c44494187830e 0xa26144889284e3 0x224a145c28b1125 0x16ac44944a58b5a) (w 0x12ae2d088928953 0x224a256c5a51125 0x9cc449428d851a 0x7a60f4889284e7)) (q (w 0x224a036c06d1125 0x634449406b80d6 0x6e60dc8892831b 0x224a0ddc1bb1125) (w 0x70c44941bd837a 0x62e0c588928387 0x224a0c8c1911125 0x7b444941bf837e))))) (q (q (q (q (w 0x7ae0f5889283db 0x224a0f9c1f31125 0x74c0e741ef83de 0x6760e9819c839f) (w 0x16ca148c1d30521 0x74c03844b583a6 0x74e0668e0c80e3 0x14c203ec0eb00f9)) (q (w 0x3c473b44bb8416 0x137e294835489af 0x7ca270c18f0aed 0x2c9c2cb44f58516) (w 0x14be25484e089ff 0x2efa29ccb2705dd 0x2b742cc453d8d86 0xa7c119836a8a93))) (q (q (w 0x1abc80a82d905ba 0xc0c5a2436b8cda 0x48400b82be8607 0xa456540cf819e) (w 0x300c53486e08053 0xec46b18dd08243 0xec0038721025e 0x103c03c40078156)) (q (w 0x1c6c881f90a4a 0x1b5c56683cb1926 0x24ec37d876f141e 0xec38686d515ea) (w 0x3a6c34a8715024a 0x24ea003c0ab01a6 0x1c386814d131a 0x1a5438a81250076)))) (q (q (q (w 0x1142003c0ab01a6 0x6400982b90c82 0x266c5364013802e 0x1c0a487271352) (w 0x1a5438a81250026 0x13dc35a400781a6 0x413c119834103f3 0x26a44cd8ff71556)) (q (w 0x1c8c393893f12d6 0x17f435a42b981a6 0x1b5c1e583371b22 0x1dd43be899f10be) (w 0x2aac0d783fa8683 0xc943aa84750682 0x8cc35a43418626 0x1eec3be896b1556))) (q (q (w 0xebc25083370f8a 0xd040a3812f0762 0x1d5438f80d30572 0x149215cc313064a) (w 0x1bfc6c880790126 0xcdc1e2852c866f 0x267c39587df028e 0x18e417c844d0f8a)) (q (w 0xc9406981250572 0x364435a42b98e3e 0x25441bf86390466 0xafc36b8acd1556) (w 0x27fc4cf893f12d6 0x1cc415c87150e26 0xa6465480bd0eaa 0xc4c06980eb01ea)))))) (q (q (q (q (q (w 0x128c09742b9864a 0x405c5018d9685f3 0xae400343258532 0xc944a282b981e2) (w 0x190431e80e2864b 0x38e0bb8719089a 0xcde42e88051771 0x3922088c50f0221)) (q (w 0x12341a1434181ca 0x17541c4857a8687 0xe9c02b877e881f 0x18d202bc4ff207a) (w 0x175414586c90952 0x134456343a78846 0x128e73a887a88a3 0x39c176864d10c1))) (q (q (w 0x25ac49e8b27146a 0x7b22a6cc490a4b 0x16f401b456b8322 0x6fc08782ee806f) (w 0x37941ff86248ae7 0xa7415f457f887a 0xdc4da458b8186 0xa3614681f4806f)) (q (w 0x27ba2cbcdc91bc9 0x64625585550322 0x13a424183950529 0xa5621e8e430216) (w 0x330a241c38f1721 0x20cc3be896b13c2 0x36aa2ccc657107e 0x27e443984e90342)))) (q (q (q (w 0x16862f78a1912d6 0x25ac4fc8d1b1cb5 0x25244b5836a8b4b 0x20fc41a88330efa) (w 0x42a46ff800e86d7 0x37401983cc8b57 0x13a485d8bee8067 0x16b66f28e33072a)) (q (w 0x168608685a11385 0x165a2d7c26515d9 0x1346f24597887a 0x8fc0e740498092) (w 0xaac0838e6305d6 0x16ce2f78bc0809b 0x7ca2dac18f0799 0xfd20f9cb27095a))) (q (q (w 0xfb423643f5862a 0x3945aa446d88de 0xba410c81ec88df 0xa36036828c8b73) (w 0x29922e2c5fb1379 0x22a0bac06502ea 0x6a436e408b8f06 0x2ee1fc80ba8b8f)) (q (w 0x10521fccfb1090d 0x17361998be10372 0x12c102818703e9 0x1240f545db8376) (w 0x1a9c0ec81bb08b2 0x37432482a5001e 0x28cc16d82d30596 0x2ec1fc40498516))))) (q (q (q (q (w 0x12b40de8eac83b3 0x177e51986a487f3 0x18c22f3c50f13e9 0xa46305908f0522) (w 0x22e22fec0090d19 0x188e4658009004a 0x1204312d0c51c95 0x150a240c4a9031e)) (q (w 0x18d2314c5d3145e 0x18ce25485d70502 0x18d6254818f0af5 0x7b231ec1bb00dd) (w 0x177431845db8bb6 0x2fdc1dd45dd8846 0x12240b2824b16ca 0xedc0c3903c8497))) (q (q (w 0x18c614585cd06e6 0x17862f0818b0ae9 0x87610e822303e9 0x1582111c187076d) (w 0x88a33cc1bf021e 0x126480742238672 0x1a360d081ec8933 0x42fa27cc40d09f1)) (q (w 0x17ac6bb469f84d2 0x17ae32c883f0e3a 0x4f61fa8ab90279 0x1f9a350c323181d) (w 0x15ec2ba837d0c9a 0x309a353c5bb0d4b 0x13044cf894914ae 0x20d41be876a8d57)))) (q (q (q (w 0x7aa114c6590452 0x1a9a10cc2e70432 0xdf407b42e78616 0x147416940f78b76) (w 0x15d42bb8b2f07b2 0x14762aa84ab031e 0x70c035810b208d 0x13c429541c3874a)) (q (w 0x361479f8fd9081a 0x90612081ce874b 0xd22353c1d7136d 0x2cba1a4cd2f09f2) (w 0xa9433e46b58806 0x13162628d2c8cfb 0x2f408c87311df5 0x1e2c1d240bd9a6a))) (q (q (w 0x196441f883d1346 0x14602882408233 0x9060328d8d1c71 0x2ae21c3c387089d) (w 0xe9634486870996 0x84e41b82130d09 0x1f5a2d1c5a30ea9 0x394a342c2570642)) (q (w 0x1b400746c18216 0x1214343406b80d6 0x121602e81ea80db 0x3a36acca916dd) (w 0x15ca36ec6cb13e6 0x1cb43594573868e 0x1bee0dc8c6e8dcf 0x1a7e86190a50d3d))))))) (q (q (q (q (q (q (w 0x343237fc6490d51 0x1fa4403885f1ae2 0x1c660728f1e8e07 0x385428a85370b2d) (w 0x145621e848b15ce 0x239c29bc02d04ce 0x12ac2ba45978962 0x1c9e25286648e47)) (q (w 0x12fa3a3c34b1639 0x33ca3b5c1771c62 0xb428a47738a2e 0x1bbc38187288a2b) (w 0x36243fe87b9034a 0x5e65f4817702f2 0x336c69c8f0712f9 0x2fa40bc824f17be))) (q (q (w 0x5dc09b8319061a 0x5e62d48f1e826f 0x2812186c4b10a6d 0xc660bb8c970c82) (w 0x14de49f8f4d0b49 0x132381c85713f1 0x23b2006c02d001a 0x13647485151e6a)) (q (w 0x15144b584e91255 0xeec81684230ece 0xd0c36183a911de 0x27122a2c48d15be) (w 0x1514479877784ca 0xd0409a88f28a8b 0x163447680cb0a8a 0x13628a804d063a)))) (q (q (q (w 0x814305827b0bb9 0x284423982910cf6 0xeec2ec84230772 0x66435c802d0686) (w 0x66679a88e8826b 0x12c402684cf11be 0xeea026c8e70b2e 0x1af41a281570bce)) (q (w 0x9ee330845e82af 0x199204ec2730139 0x17bc0e24273896a 0xa4618688de838b) (w 0xc3648f84c111e5 0x217438e89a30691 0x95430d434390be 0x8146378dd2868b))) (q (q (w 0xbbc32482a90372 0xd261a3810d19de 0x874013802b1025 0x16c463787470dfe) (w 0xbbc36e8b270372 0xd1c0868cef0ae6 0xa4614888e6843b 0xee6285850f0c21)) (q (w 0xe7c0078e8f0ad5 0x13fc5f58e630b2a 0x108e2558555164e 0xa4222fc5f71ae9) (w 0x13602688c9011e 0x9fc38e82b9023d 0x3c0c31642918fd2 0x32c14842b993ae))))) (q (q (q (q (w 0x8761a4821c8523 0x314a1a4c4491829 0xdca224c66d09f6 0x4341a382ef0df6) (w 0x13fe5228e1088e7 0x249c293827f1951 0x142e3aa87571a72 0x29ac6978d390a4d)) (q (w 0x1c6c38e87890fd2 0x267c3ef90ae8a8b 0x40400180ad00d2 0x2b601d86f70dc6) (w 0x27fc4cf80d11fbd 0xec0568a6b0f06 0x34c2a28125115e 0x324a056c0d31d7a))) (q (q (w 0x114c2968023077e 0x267c3f48b1b089a 0x34c38a871d13fe 0x267c6d3844c81a3) (w 0x32c408e871501a2 0x149c29684f71b22 0x34c1488d2f19ee 0x1c38a88ae81a3)) (q (w 0x210a003c0d30d2a 0x4764ff899f15f6 0x3954327805105e1 0x7474240519b26) (w 0x7625f855117d2 0x94c7528a030241 0x1e0c535835f04be 0xee40ab42538d2a)))) (q (q (q (w 0x79a12fc48909ba 0x10f41ff8c8b16e6 0x576028815c83cf 0xa4618d853714bd) (w 0x4b409581290039 0x38040a4814d042a 0xdfc50c87f70e1e 0x1dac3b3876d0ede)) (q (w 0x760bb80d70586 0xc745298a6110d9 0x238419288da81af 0x7a4177412991be) (w 0x22dc086834708e6 0x122c24684670252 0x4a635d86650e4e 0x17bc095c4fb0311))) (q (q (w 0x236c47288e310f6 0x122c01688df0196 0x4a64648129091a 0x236c18d8041000d) (w 0xec0098252800f 0x1a5438a811f024a 0x1c47689090636 0x54c05640138196)) (q (w 0x119c00981288083 0x239c246848b009a 0x4a61948378815b 0x26a400d8a9b0dad) (w 0xe8c1f484ed0826 0x264c094884b0582 0x7243368a510652 0x119c47188e90bde)))))) (q (q (q (q (q (w 0x2394473802d009a 0x239c24588db0196 0xc54193850a8037 0x4a633684ff1e82) (w 0x123446f80ad0035 0x694410401b91ce 0x22da056c74d04a2 0x232406886bb156a)) (q (w 0x21ec03d88690026 0x238c2f780d30256 0xc2009c8db005a 0x4a018c0d304ca) (w 0x4e233848b091a 0x1944cf8c790895 0x1d34056881f00c2 0x36d427b84ed0e52))) (q (q (w 0x572056c22d0716 0x22dc1a380d1821a 0x34c74f812909d2 0xc9c056841311c6) (w 0x4c4748c7b062a 0x21ec01888c902c2 0x17bc03d812b10d2 0x236c01688e301a6)) (q (w 0x123446f88e50916 0x4e473804d0036 0x6e1a3810d0afd 0x145427384a707ed) (w 0xb414888e280f7 0x239c6f988c911ca 0x16b40868180815b 0xb4471828511c2)))) (q (q (q (w 0x22da094cdf31192 0x239c4728129015a 0x371402088c8815b 0x13423380ad11b6) (w 0x239c01688e30026 0xa14470404191ca 0x10447481c9015b 0x238c009804d08ce)) (q (w 0x10647288e7005a 0x145c4018df908fd 0x14542b78b730ef2 0x26c43d81e701ce) (w 0x238c2f780410026 0x26e47288e7005a 0x1f8443d810d03cd 0x22dc6e288c904ca))) (q (q (w 0xb447180130136 0x26e473804111ca 0x198c35d80a71191 0x4c04d84b511c2) (w 0x23944738041005a 0xc46e288c88137 0x1342f7809b11b6 0x10447288e30026)) (q (w 0x23a2018c8e7005a 0x6c03d409b9482 0x26c45b802d0a3e 0x239406b88c903a2) (w 0x134020803111d2 0x2b200dc01311ce 0x238c6db88e90212 0x13446f88e5005a))))) (q (q (q (q (w 0xc600d801311ce 0x342426e83b914dd 0x143c73383b88083 0x23a47a183b480f7) (w 0x22dc50689c509d2 0x44c46485c704ca 0x238c47285ef11be 0x17cc2e8409b805a)) (q (w 0x39bc30b83c50c7e 0x1bf40a689392082 0x25ac39289ff1046 0x1e043c187871432) (w 0x34c2f7831b19a2 0xa4c25a855904ca 0x239401688e30d02 0x26c46d8c5d1192))) (q (q (w 0x4c018801b11be 0x313204dc04d11ce 0x99404d88e9063a 0x238c4728c5d1192) (w 0xc400d801311be 0x4da009c8e7005a 0x4741e487df19f2 0x7200dc0e30632)) (q (w 0xf44802401d8636 0x175c0c581f50af6 0x2322018c1ff0502 0x239c0098015802a) (w 0x7b433781f48137 0x2b61b088e8814f 0x2b206bc48b0e32 0x38e2d4848b1e3e)))) (q (q (q (w 0x1e0718467000d 0x1e0038adf11bd 0x38e46d8f9f11d1 0x1c62084c0d708de) (w 0x23b208ec109032a 0x4744748b190682 0x4a06bc10901ae 0x2b4473848b1b8e)) (q (w 0x6a084c09b009a 0x238c47088db01a6 0x1c306802d0d02 0x134473801301ae) (w 0x26c071809b0212 0x58c43d401b8212 0x4d46b4801d17ee 0xb447186b706a6))) (q (q (w 0x3b1200ec48d11c2 0x745ee886904c6 0x238446d817701a6 0x2b406b800711be) (w 0x239c009801b0212 0x15a003c09b009a 0x33ec2ca81ff0c0e 0x4e2aa84ab164e)) (q (w 0x19b41cb850300cd 0x3d5453a8fe88037 0x1f3200ec42f0a0a 0x13603383370c72) (w 0x40ba02bc5550e45 0x12ac2ca40678636 0x1d6204dc555164e 0x34cc1af8e93041a)))))))) (q (q (q (q (q (q (q (w 0x1e2452986870b8a 0x1c4c38d894912d6 0x812056c66d0e2a 0x9f42f440d784fa) (w 0x1eaa071c1f50aea 0x32c06441098d5a 0x43043898e1a8193 0xb447188e50ed2)) (q (w 0x400c00b900c823b 0x1f74161897b024a 0x245c86089ff0e26 0x3b4065831b0e06) (w 0x238c47284f300ce 0x23a2033c8c9005a 0x1c46e84f316ea 0x22dc389902a8253))) (q (q (w 0x2ad408e41098212 0x43043ee8aeb10d2 0x239408484f30d76 0x2374033802d11c6) (w 0x4a446f88e7000e 0x1c46e406791be 0x1a2c7728622800f 0x239c03388e9000e)) (q (w 0x47683e8d468213 0x1c084833f116d 0x23a401288c88213 0x44c1fe88da8253) (w 0x4a446488e70652 0x4260338109000e 0x42400381c7116d 0x23a43458e7a8253)))) (q (q (q (w 0x4d600388e7025b 0x25d40bd80a91f7d 0x123c14288e11392 0xff42d988db07ea) (w 0x238c16a80cb0636 0x2a64738007005a 0xfd47ce8cc51e75 0x28644ff904112f2)) (q (w 0x12f426887810f06 0x9943008cd102ea 0xb409a88e30152 0x2394065831b11ce) (w 0x19e08480670252 0x23c2054c0af1109 0xdd44ed40af8442 0x426279893d0f6e))) (q (q (w 0x56473801500cd 0x392a094c0f90ef5 0x199209aca270c8a 0x239c03380e581ca) (w 0x536769868a826f 0x239c03381c1026d 0x54c279802e82a7 0x1b0c46f8007002a)) (q (w 0xbe03388e7026e 0x2b42033c4610fd5 0x13cc18d8137896e 0x54e00a8007005e) (w 0x54e0a9902111cd 0x134407686e90115 0x22cc18e80cb023e 0x140c05683ef0766))))) (q (q (q (q (w 0x3a52045c31d09fa 0x2b62d488df0d86 0x19b418e808b1331 0xfec0178015000e) (w 0xbe46d815311d2 0x140c2fc83970f49 0x1c0a6802e8117 0x3fbc36a4007802a)) (q (w 0x16fc4c840158eaa 0x335424f8fe11ea2 0xc4c00a90330dce 0x20ec411883312d6) (w 0x196441f877d1c6e 0xae200ac20f000e 0x20fc3be82990e5a 0x20ec411883312d6))) (q (q (w 0x2d62017c0070cb2 0x148c21d414d8416 0x60c39885530f52 0x5762fa81f882a7) (w 0x4a0bacfcd000d 0x162417240138846 0x430417784e90342 0x28641a38cef021a)) (q (w 0x2194003417b8bde 0x62e0f2891a8303 0x168a0adc15b1199 0x656377871d07ea) (w 0x16120e0c62311ed 0x240a0e3c5830f92 0x301c57a415b82b6 0x9c406b41d18e7a)))) (q (q (q (w 0xd1c17483710552 0x796722800e81af 0x7a668486cb0d1d 0x17d422f8cd90e51) (w 0xfd43ac87d11146 0x193417f41f9800e 0x13d40f6802917d6 0xa659384ad0516)) (q (w 0x241c5938c8505d1 0x1892106c3470b96 0x13740ab42158952 0x17ec70141578912) (w 0x94e1e788c6845b 0x34213eca7711b1 0x83c18242818a22 0x1c32b8839107e))) (q (q (w 0x41c155903e841f 0xa4e24c85268523 0x2bac1358d070c39 0x20f44d185d11a72) (w 0x1c32e883b1046 0x7f43b087590eae 0x197441e89a31e7e 0x34e414942a9800e)) (q (w 0x1ce420985531962 0x60c0a987310e6e 0xaec15e801f0186 0x19d414d86ef1e32) (w 0x20d441f82a90626 0x197441e89a31066 0x3e54408401f800e 0x1c06585ea8187)))))) (q (q (q (q (q (w 0x9448a41538eaa 0x19cc3574293920a 0x185c13584110e52 0x20cc4b585d10c2a) (w 0x1c32e883b1046 0x1aca154c1fd0ec2 0x9448342ab8a12 0x22dc149809b1236)) (q (w 0x18c13580c28527 0xaac70d8eb31d76 0x17b415483ad075e 0x1d840a980cb0526) (w 0x1d640fe87550fb6 0x20cc4b5883f0e3a 0x1c32e883b1046 0x10c43d040c3803e))) (q (q (w 0x1e9c3d987a90a12 0x6cc39d87410e7e 0xfcc6768ee30086 0x20d46aa86fd1c6e) (w 0x20cc4b5883f0efa 0x19d414d80070cba 0xa4c2f686fc8087 0x25ac00f80c30086)) (q (w 0x7e003865d1066 0x13dc30b841319ad 0x1b9c66a802f0ce6 0x25ac41f877d00fe) (w 0x197441d88231066 0x2382021c5f7000e 0x26e45b88e30136 0x1bd4385841703e1)))) (q (q (q (w 0x18241f28b451e16 0x3acc01d860d0136 0x32c3028f3f19ee 0x20ec411883d1346) (w 0x10c68f80070cba 0x1c32e883312d6 0x10e00f85f70456 0x185c7f083c31321)) (q (w 0x1df466a8e37005e 0x208c419896b107e 0x17dc003865d1076 0x408080ce805f) (w 0x1ccc38881830006 0x26e28487d50fb6 0x3a40778f2f1d65 0x32c15f809b1c36))) (q (q (w 0x197441f86ef0e3a 0xa4c30483e5000e 0x18ec33986b3005e 0x8ac2fb80432066) (w 0x20cc4b5860d003e 0x20e200fc0070cba 0x32c30290170e92 0x1ea2021c299000e)) (q (w 0xc4c15e409b8ab6 0x34e480140c38536 0x3cfc06187590eae 0x20f44d180cf8196) (w 0x1c32e883f0dde 0x3d401e8b6e81d3 0x405c4db8839002a 0x1bbc38e877d0196))))) (q (q (q (q (w 0xa64003865d107e 0x2c2808258802b 0x36431f8a1f1f72 0x43078b8502fe) (w 0x20fc377871d0006 0x25ac41a8933133e 0x6003865d1066 0x18140a380ab15e9)) (q (w 0x18741358b6900be 0x1c741e383cb077e 0x20ec411883f0e56 0x2cfc06580070cba) (w 0x24cc3948fb90a12 0x1f6c419896b106a 0xabc0fe87610eb2 0x1bbc06580c30eaa))) (q (q (w 0x1c32e883f0e3a 0x2e01d8eb28007 0xf606580070c0a 0x1bbc41a809b057d) (w 0xacc2b2409b907e 0x18740a5809b0c7e 0x1cac20c826b00f2 0x208c41a8933107e)) (q (w 0x26c30e40799076 0x2bd40488093053a 0x1e45b4805f028e 0x127424b84a1070a) (w 0xebc33986b11c0a 0x1cac38e80010006 0x20cc4b58835133e 0x1e5c3aa883b1046)))) (q (q (q (w 0x1b8c38087590f6a 0x30c0fe87610eae 0x197441f86ef0196 0x2c08f4001800e) (w 0xe32e883f0e3a 0x23e2005c4af1321 0x17d4000407982b6 0x24e074801f002a)) (q (w 0x2bd426980ab028d 0x17c0488605089e 0x9ac30a8b690abe 0x3f841f49017057e) (w 0x1abc359863b0c72 0x20fc39586ef0e3a 0x20cc4b58835133e 0x1c32e883b1046))) (q (q (w 0x1f4c3b083b1075a 0x30c3ac81fd0eaa 0x197441f86ef0002 0x7044764001800e) (w 0x24c065800080bf 0x600f80e9002a 0x1a200ac4170689 0xecc31d86f90c1e)) (q (w 0x20fc37782492066 0x3acc01e883312d6 0x5441e89a319ee 0x20ec41185f70f22) (w 0x5606580070cba 0x2dcc43d821d116d 0x157c227805f0d06 0xf9428383e90c2a))))))) (q (q (q (q (q (q (w 0x1e430680070ca6 0x16fc1b6861480d3 0x20ec41188351266 0xafc03482fc8123) (w 0x20fc377871d0c1e 0x20ec4118835133e 0x32c00f80070cba 0x19cc359802f0122)) (q (w 0x40cc31d86370c72 0x7c00085f7002a 0x1c32e883312d6 0x3acc4ea82ac8003) (w 0x1c32e883f0e3a 0x60400088c8802b 0x275403e89508003 0x1df402180c3007a))) (q (q (w 0x197441f86ef0e3a 0x7e00389b70532 0x4bc2638077028d 0x17ac00a871f1b22) (w 0x20fc3be8e370e56 0x19cc67680070cba 0x7ec03f86e7035a 0x1df4419896b003e)) (q (w 0x32c003865d107e 0x232401488b6802b 0x233406a88ba803f 0x1c4728015003e) (w 0x237a00ac00111c6 0xa647488c9065e 0x7c46980d51181 0x1c00a80790052)))) (q (q (q (w 0x60c0800111ca 0x119c00ac19b0315 0x83a000c0070002 0x28dc29c40298196) (w 0x1c45b88c9207a 0x238c01482070302 0xd2c66640018002 0x415b80068053)) (q (w 0x1a628b8cb4805f 0x103414e884319ad 0x3d4468f861b0e1a 0x33dc7e982510bee) (w 0x386c0678f3f007a 0x25ac41f86ef0e3a 0x208c41e89a31066 0x119c00386591076))) (q (q (w 0x9446f800701aa 0xbc00080cb116e 0x1de0c088c8804b 0x43244074025804a) (w 0x1b140328fae80fb 0x1c12d81e3036e 0x1da03fc17103ee 0x1d3c45b807f01aa)) (q (w 0x196441f86ef0b16 0xbc0008171000e 0x38e2000c8e9004a 0x3e45b7871d0d4e) (w 0x1c32c883f0efa 0x400a8006804b 0x83c07581308003 0x386c01e80c3018e))))) (q (q (q (q (w 0xa642f280cb0086 0x1bbc38e877d1076 0x19644198a19107e 0x1d4c68e4015800e) (w 0x13e45dc8ef31e3a 0x3540bd887b09f6 0x23744648015116e 0x268c419896b1432)) (q (w 0x40038659107a 0x434586a28003 0x35445b4001800e 0x60400040159192) (w 0xbe34588da8003 0x17f446f403d91ba 0x140e040439192 0x1de1088079008a))) (q (q (w 0x14e2fd81a500a5 0x1e6435986371869 0x60402140798d5e 0x7a447040018002) (w 0x23a203fc8db116e 0x2460ba80018002 0x24e278846b0a55 0x252441f86ef01bd)) (q (w 0x5c386409b906a 0xb8c4bc8ca5053a 0x1bbc6bb8eb30076 0x1c0008659107e) (w 0x237400f88e2802f 0x5e0658016803f 0x236c43d86c90495 0x3df4470403b9192)))) (q (q (q (w 0x22dc0b2801301ae 0x238c46484a31652 0x252446f860d000e 0x1c6518659106a) (w 0x220410688bc8157 0x25ac41f86ef119e 0x30e00386591066 0x31e4648011116d)) (q (w 0x2ac0038ca30186 0x2ae00b80910002 0x35e2061ce59000d 0x237a067cb250b92) (w 0x4a400380d7818e 0x400b80ab0186 0x2c243fc40178122 0x238c46488b70026))) (q (q (w 0x4064860d000e 0xa2c5144013802e 0x2394064801e8157 0x31a009c0170026) (w 0x237c00fc0071866 0x24400080130186 0x39d40034013802e 0x4e0c080170026)) (q (w 0x22da00bc61f000d 0x1c43d856d1072 0xee413d8f488123 0x12c46ca8bcf1c2a) (w 0x22dc73c88e111c6 0x7c15a80370186 0x1c06583290122 0x5c46e843d0912)))))) (q (q (q (q (q (w 0x167a00bc0010026 0x5dc09e90ad04ca 0x25ac3e782c308c2 0x20cc04d878b0dde) (w 0xd3c265883f106a 0xc7400380d30cb2 0x6540eb8aaa803f 0x132c09040378efa)) (q (w 0x1d5c0fc806500c2 0x1422048d033024a 0x380c3d98e050bea 0x30e00387571256) (w 0x167c45183c10b81 0x35c06182510bee 0x20d44cf809b0cda 0x1bbc1fa883312d6))) (q (q (w 0x2c6a061c007107e 0x26c2d38ff7006e 0x20fc377877d01a6 0x30a01bc0070cb2) (w 0xfd401b80d70122 0x1c74377899f12d6 0x26c41f88351066 0x236c0698659003e)) (q (w 0x4c003851f002e 0x237a00bc0010cda 0x5c003801f9f9a 0xc7403340178002) (w 0x1b8403281d0806f 0x1d547b187a30f1e 0xfd43a787570eb2 0x25245bf871d200e)))) (q (q (q (w 0x20cc4b5866d106a 0x1c32c883f0dde 0x1964419896b2066 0xda033c66d000e) (w 0x1c743c590070136 0x20cc4b5883f0dde 0x19a01bc0070cb2 0x404a033c007142a)) (q (w 0x31a048c5031bea 0x32c0038025006e 0xde0008013002e 0xdc065802500cd) (w 0x7c0008013002e 0x3702000c001000e 0x11a472d400789a2 0x12e42ce4013a18e))) (q (q (w 0x13342e040178996 0x433e401f889a 0x3d7401bc205004b 0xac444c83f90a5e) (w 0x2592033c0010aaa 0x26e07c8d990976 0x33b416e80471695 0x1df407c833d1f1e)) (q (w 0x1c74132874f0482 0x3a061c65d107e 0x39a40718521184a 0x15c0c884e107b2) (w 0x40c785550956 0x12635f804880af 0x20cc19e80e70b49 0x14d446f40c78bde))))) (q (q (q (q (w 0x36c1dc83b48193 0x32e77484dd0912 0x32600080c90a3e 0x3acc13881bb0909) (w 0x79c22d8533040a 0x2fc06e800f0216 0xb2c169887b054a 0x28cc2db82db0806)) (q (w 0x23a406488c90086 0x3a064c001031e 0x19e42da853b01b6 0x22dc069c0010546) (w 0x32647486cd0192 0x145c3608d7d090d 0x19145b984e50176 0x9e451985df13c6))) (q (q (w 0x21ec29a88c90d7e 0x97c2e988df0b6e 0x2d6a05dc001087a 0x79206ccc7f0ea2) (w 0x37e21e838f0ee6 0x234303840b0811 0x8146d6839f0a2e 0xa9440984b116e6)) (q (w 0x10a2046c00105a2 0x39140b080830a2e 0x3c113886900ba 0x2fc06e8ebf1d66) (w 0x37c2bc8533011a 0x36447185551e6e 0x10f416d8f3f197e 0x20f44d188330a3e)))) (q (q (q (w 0x1c742db887b1466 0x20e000865d107e 0xb1408280690775 0x41c4857101be) (w 0x1a47228d7c811b 0x19ec6fb40698a2e 0x2dcc40982c71c1e 0x364471808d00d2)) (q (w 0x21a40b08f3f197e 0x64c0cb80851302 0x28cc43d808302de 0x1d3c4d188c90b6e) (w 0x20cc41e88e50e3a 0x10f432e8535107e 0x237a034c0010176 0x32447480690196))) (q (q (w 0x2840b640698002 0x1c40e78237149e 0x34402880591502 0x10f41c787731caa) (w 0xa8c014834b021a 0x1a4c42340518002 0x8dc2a7813b03b2 0x73c2c3815f0406)) (q (w 0x1b0420583951b26 0x2dcc6d687710a2e 0x14440984b109b2 0x4e41a580290342) (w 0x20cc50c82a3087a 0x408685d30cba 0x116c3b98e3e8053 0x36c06e800f087a))))))))) (q (q (q (q (q (q (q (q (w 0x11641eb40518002 0x36c06e800f16e6 0x64c23b40598002 0x14402c83d50d52) (w 0x37400780b307a6 0x21ec086802901b6 0x174c00a80d50612 0xa8c47188df0c1a)) (q (w 0x156403f865d116e 0x3240348a5b088e 0x1742014c00111d2 0x34dc5f88413029a) (w 0x99437e8e6f2192 0x20cc4b5883f0f16 0x17bc32e883b1046 0x101406e823480a3))) (q (q (w 0xa447280511192 0x296c45b88df11c6 0x111c2ac806900fe 0xa600080c911d2) (w 0xa601486cd11d1 0x16aa024c0010091 0x122c38c4051801a 0xa1202cc8e711ca)) (q (w 0x37424140698916 0xa403488e680e3 0x1060208ee880ff 0x16ba014c02911cd) (w 0x16840f388b701ce 0x238c13287e110f6 0x5e401688c911ca 0x10446f40838916)))) (q (q (q (w 0x1fc47480290106 0x107c0cb82348083 0x37cc014407f8002 0x4d2020c8e90082) (w 0x40c786bd0952 0x16e40df8a468107 0x63c15180b70b6a 0x16e2042c001094a)) (q (w 0x16d40ed83d3047e 0x12940c782a3016e 0x190c46f408d8002 0x2ce01680a191c6) (w 0x2374252842b011a 0x23a40148ee50082 0xcc4429408d8002 0x22cc3f240bb8002))) (q (q (w 0x1c4c3ee864b197e 0x238c27988e52182 0x37ac77288df005a 0xa402088dd011a) (w 0xd9c0ed402991d2 0x451984050a52 0x7d40b3863c8083 0x151c21581ed014e)) (q (w 0x19c254828b0d92 0x321a046c001031e 0x1522064c5130a1a 0x270423180a320f2) (w 0x102c0b08ed88147 0x7d40dd8ecf00de 0xa2c21581ed014e 0x63c254840f0052))))) (q (q (q (q (w 0x28c46440cb8002 0x238c43d8fd10196 0x237c033866d128e 0x20fc3c582d511ba) (w 0x20cc4b588351292 0xa432c883d1346 0x3964014406791ca 0x14d402b88c88147)) (q (w 0xa434088df11c6 0x19e033860d0146 0x28e15380db059d 0x19c0148e1311bd) (w 0x32e717802880cf 0x32c46e808d1191 0x1c2046c2d511ca 0x23403340718002))) (q (q (w 0xb742c088e280cf 0x19b43578bf917ca 0x25ac41f877d01f2 0xa425486591066) (w 0x238a033c06711ca 0x232402b808d9cb2 0x183401486811c5e 0x28a02bc8e700ce)) (q (w 0xd3449540678002 0x28e33690c91a66 0x3bdc667846d20b5 0x3e43cd8af5086e) (w 0x342c264870481a3 0xc0401d88df01b3 0x111c2ac88e30352 0x252441f877d0cda)))) (q (q (q (w 0x268c419896b106a 0xa44728659107a 0x36633680d881bf 0x3c45868c6b10d1) (w 0x237c01d84891b52 0x156406f889901b2 0x20fc38e88c9088e 0x20cc4b588351292)) (q (w 0x237432c883d1346 0x319201dc02911ca 0x33dc56382131942 0x25242ac84c50992) (w 0x268c419896b106a 0xa4336865b107a 0x23401d40d98076 0x110c007403b8052))) (q (q (w 0x1c46d483650a36 0x36446f8489179e 0x2374000803b087a 0x36a201dc0570196) (w 0x2f74052821f0112 0x3246b786c900ba 0x238c43d8e1311be 0xa407c88e51192)) (q (w 0x1142044c0fd0de6 0x3445a2808d8b86 0x1df4416806100ca 0x10d441a8949107e) (w 0x24f4044809101f2 0xa432c883312d6 0x239c01d80cb00ae 0x38bc464403b916e)))))) (q (q (q (q (q (w 0x2374804887b0402 0x34c0df85b5017e 0x14ec033800f0052 0x15e000818f0546) (w 0x403882351191 0x20fc3c5847911ba 0x22647280290cae 0x183406a8e571191)) (q (w 0x2392052c65d0052 0x20fc3c5802908f2 0x23240bd82468193 0xa426488dd11c6) (w 0x20f44d18833145e 0x15c32e80c911ca 0x222064c001014a 0x32446e88df0912))) (q (q (w 0x22601d8057014a 0x29630680d51191 0x3dc4060c0c11689 0x28bc048808d11c6) (w 0x252441f871d00ae 0x23944b5893d106a 0x195c41980cb014a 0x401d80890052)) (q (w 0x35f44c1403b91ce 0x31dc49b4057852a 0x226014868111be 0xea403d86211d21) (w 0x1ee01d80290112 0x2372044c2850075 0x37b4464407b80f6 0x237403d803b0916)))) (q (q (q (w 0x2f8413885da8123 0x3c3348567065a 0x129403388cd0856 0x401d818f00d2) (w 0x36c402b887a80cf 0x23945e581a911be 0x10f401688c911c6 0xec24580710916)) (q (w 0x1ec03380910052 0x2cc02bc8dd116e 0x19e01d8089091e 0x6a463b8a3b05b9) (w 0x15c34088e301f2 0xec0148067005a 0x1a649f8f3c80cf 0x2b8a033c067116d))) (q (q (w 0x3e401484f30212 0xec01688e300ae 0x1c608988de80af 0x19c02b803b1192) (w 0x311c46e4057916e 0xa401d85a91742 0x19e01d860d02a2 0x237203dc0850075)) (q (w 0x41518b6b00a2 0x15c03d82a30a76 0x2392028c0010076 0xb401488e30506) (w 0x14603380510076 0x19e02880ad0075 0xb4042c9c511c5 0xec03388e504ca))))) (q (q (q (q (w 0x232402b807b0052 0xa601d805100e2 0x411482e7158d 0x14fc0d486d28077) (w 0x1d8c13640518bde 0x19e01488da80af 0x1a92038c8b708ea 0x44cf89491642)) (q (w 0x47c07f86ec80f7 0x1b5c4c78fd88113 0xab413f80191a5e 0x47c09280eb01ea) (w 0x34bc7ec40198986 0x1c6c38e87890fd2 0x3dc2ba40198032 0x1c447340918aee))) (q (q (w 0x29631381f480e3 0x24416887751f6d 0x2460148b2f0002 0x23a2056c6b505a5) (w 0x32603880b39bd6 0x324065ca3f02a1 0x2b2064c8e500e2 0x63c25280010052)) (q (w 0x248c6de40ad8002 0x1a743ec40d3a15e 0xd4c306851f0da2 0x2b433280670616) (w 0x324038818f094a 0x67c06480510002 0xbe206cc8b700e2 0x840a487210866)))) (q (q (q (w 0xd5c54880cd0eb6 0x212c4d488510e56 0x574276866d0d12 0x25ac7f48d1f0dfa) (w 0x23a43368689108a 0x17bc4648b5717a6 0x2b418580670ab2 0xb44718029094a)) (q (w 0x37e03880c901b2 0x14fa071c3431a3d 0x1aec04040e98cda 0x130c069800111d2) (w 0x19c46485ef01c6 0xb447180e90352 0x364064807101be 0x41654071916e))) (q (q (w 0x34e00082ce8193 0xcca06cc0010599 0x416840df8002 0x3a600082d281c7) (w 0x37206dc00101b5 0x415140dd8002 0x3be00082a481d7 0x28ca07bc0010309)) (q (w 0x419c40ff8002 0x41600083b68203 0xef2084c00106a9 0x41e6411f8002) (w 0x4be00083668253 0xf4a098c00117c1 0x41ee41358002 0x4ee00083e08273))))))) (q (q (q (q (q (q (w 0x107a09ec0010809 0x458941478002 0x52e000843e8293 0x72a0a9c00108ad) (w 0x422e415b8002 0x206000808082bb 0x11920afc0010541 0x423b41618002)) (q (w 0x5c6000849082db 0x14820bac00109b5 0x429441778002 0x5ee00083da82f3) (w 0x28ba0bfc0010449 0x420a41818002 0x61600085428307 0xac20c8c0010ac1))) (q (q (w 0x411c41938002 0x65e0008440832b 0x1d720cdc00109dd 0x427041a58002) (w 0x63e000818e835b 0x6320d9c00109bd 0x40c3418d8002 0x6de0008628830f)) (q (w 0x16d205bc001016d 0x411a41bb8002 0x72e00082228383 0x12020e8c0010c69) (w 0x431841d78002 0x78e000867883b7 0xca0f2c0010b99 0x428e40338002)))) (q (q (q (w 0x600080bc83cf 0x118c320829f0475 0x352416b85c52022 0x1df43c5866d0352) (w 0x25ac41a8949107e 0x315205ec6571066 0x17b430186af026a 0xa42e981b703ba)) (q (w 0x6143018204836f 0xc1a0eec0290326 0x306470183110642 0x1c446f41e9871a) (w 0x35a420e81d683e3 0x852041c6bd0106 0x63c47486bd04de 0x248432c883f0f16))) (q (q (w 0x75e0f88adf0106 0x8142ea80250775 0x64c44c83f90c56 0x5c01d40258aaa) (w 0x267c4a4896b09ae 0x20fc41a88330f16 0x1c4014867f0cb2 0x2524655807a802f)) (q (w 0x385c47a403b8cda 0x119c01480170327 0x12a40c781f115be 0x9448c401783ae) (w 0x7c46d4025831e 0xb7416b80010c82 0x1df43a7899f1ec2 0x3e2c32e883f106a))))) (q (q (q (q (w 0xa42ac83630bf2 0x239c0d4846700e2 0x6dc474401f95be 0x1964419896b11c6) (w 0x2ec0ee41b7803e 0x246449085d30d7a 0x7e56f801f036e 0x25ac23180bd0145)) (q (w 0x20d4419878b1292 0x156433f8659107e 0x5c00f866d0052 0x2b7c014819303e2) (w 0x5e0f88017003e 0x170200fc02908f5 0x5c00f40a39df2 0xf6014803c8177))) (q (q (w 0x40944cf84070189 0x138c16e83990eea 0x1b0c39340bd81f2 0xf40148193018b) (w 0x6de0f880170176 0x10bc04581a90179 0xa42ac88db11ba 0x64c01688e30cda)) (q (w 0x2ec01e8029036e 0x90c0f64017802e 0xf614580ab014e 0x21f4055c05d1a1d) (w 0x232c145819b03ea 0x2ee254818f0052 0x66c0fa80ab1115 0x12a40c788d90516)))) (q (q (q (w 0x290c185807a8157 0x12a40c784cf0cda 0x1c7405580bb106a 0x5c0418659107e) (w 0x9c09d407b83e2 0x2a0403785410a96 0xf40258a1b084e 0x7b40fa80a70222)) (q (w 0x1b2414583a70afa 0x12a403d88d7004a 0x7c456f8017031e 0x232400488e8804b) (w 0x28a01ec01703e2 0xb5c2fc80010c82 0x1d3c7018c1905ba 0xc043368835133e))) (q (q (w 0x196441f877d0352 0x119c038855900ce 0x612000c03d004a 0x380c2f680290b22) (w 0x238c32c88351292 0x239c01e800100ce 0x222000c1f115be 0x3140d480cd099e)) (q (w 0x197c466828701f2 0x23d2012c0291196 0x7c02a890108fa 0x94014800911d2) (w 0x260f880170002 0x10e4469802d0cbd 0x400f80290012 0x12341424001802e)))))) (q (q (q (q (q (w 0x22dc00088e48013 0x5e559844e8003 0x24c2012d00b0001 0x338a01ec42d0de2) (w 0x20cc4cf8a190b9e 0x6bc03c404b906a 0x20fc3c580b50926 0x208c419896b1432)) (q (w 0x42f7865d1076 0x1b64849838080df 0x264428487d50fb6 0x18e4339858307da) (w 0x33b44fc80f50c6e 0x20fc3be8f130d5e 0x25ac50c8835133e 0x17bc2cc865d1066))) (q (q (w 0x20e02188e880f7 0x3964233806f00e2 0x2447388e30002 0x3bc071406f83e2) (w 0x27409a8089840a 0x135c434887b02c6 0x178441f878b2186 0x446488e90cb2)) (q (w 0xac6ac8b2f03e2 0x63c2ba83d90722 0xa40f38029035a 0x155425580010c1a) (w 0xdc1dd409d80de 0x164c2ca839f037a 0x54c0de8088806f 0x33ec11e81ee8113)))) (q (q (q (w 0x24842f080370112 0xac5978009013a 0x63c2ba83d90722 0x430681f10052) (w 0x1bc2aa84ab035a 0x1a1c81987ec8057 0x12e44a4885f0b3a 0x29ec3ba877d0996)) (q (w 0x23d446b82d70122 0x33ec14b81a11d82 0x17a473481ff02fe 0xf6401586810cda) (w 0x79c2ba81ad0b76 0x1bc2aa84ab165e 0x1c4014818f0012 0x119c0f880010c1a))) (q (q (w 0x238a012c0250057 0xde015800100a2 0x239a028c6d31001 0x9601b802d004a) (w 0x170201bc0710106 0x1be7018c190bea 0x19040d38ef91db9 0xc04676850715fa)) (q (w 0x19b460c80f11986 0x2340374089933e 0x267c2338071019a 0xa446d80891292) (w 0x20d441f877d0e3a 0x156401580370cb6 0x940b588e70002 0x7e00f802583e2))))) (q (q (q (q (w 0x94143847d1201 0x1a32015c01f00ce 0x232462680bd049a 0xc2c04587270d8e) (w 0x237405688e3085e 0x19b4015802d094a 0x15640c78067050e 0xae01281f10002)) (q (w 0xa1a01bc3a11201 0x4015806706d2 0x1d146de406f804a 0x6a42f7808100d2) (w 0x3e436388e312e2 0x237447388c9005a 0xac00f806700de 0x601281f10002))) (q (q (w 0x240421789d1050d 0x600088b6803f 0x12a409a81b90b71 0xa447988f7004b) (w 0x405b818f01d6 0x247401289208057 0x405b818f01d6 0x471380b680d3)) (q (w 0x4342108c9a80df 0xc410282fb0212 0x6e409a891f121a 0x1a400484a50b72) (w 0x604075802900de 0xac00080b7031e 0x1d1a015c02b050e 0x306c43e8069821a)))) (q (q (q (w 0x2447680310992 0x604014806f11ea 0x405b84a91706 0x1b2038c68106a6) (w 0x1e2c4a480b11a66 0x12f441f88351066 0x290c32c87d709a2 0x23c447585590cda)) (q (w 0x1b600081810052 0x23d4062821711d9 0x23cc03888eb00da 0x405b830b0052) (w 0xac350806d8056 0x2224319806880e3 0x1a041a98c1b0d9e 0x63c25485b90372))) (q (q (w 0x242c00080eb016e 0x1aac3ef8ecf0816 0x2fc185890b0982 0x1c4015806d0376) (w 0x742034c001016e 0x38401a8027014a 0x81417d8109020e 0x6e403486650062)) (q (w 0x3ac01484a90b72 0x6ec05b818f0302 0x1b4433240358002 0xd4c01a891d094a) (w 0xd6038802b0d02 0xa3433b807510e1 0xbac08686cb1112 0x69410282f305f6)))))))) (q (q (q (q (q (q (w 0x26a4229837d000e 0xe4c42588570e56 0xc2c529803b0746 0x60448c81bb017e) (w 0x12a42dc81b9099e 0x405b80eb031e 0xac01a8009123a 0x2a6a003c07100da)) (q (w 0x26a466986d700e6 0x13b41d1884b078a 0x2a445478a5307d2 0x2dc18585590982) (w 0x1b400081bb017e 0x23e201ac02b0cda 0x6ec05f80350f7e 0x4015806d000e))) (q (q (w 0x2fc3df8900806b 0x1c01580010376 0x23fa01dc06d00e2 0xd401d80c50f7e) (w 0x2fc015806d000e 0x7b2003c0010376 0xae14581310372 0xa447988cb0952)) (q (w 0x1c00080b7031e 0x235401288d8806b 0x2dc0c780eb03ca 0x422012c0070002) (w 0x81468082fb1a76 0xb5401488cf0062 0x1a045c1830b0302 0x79426788d50952)))) (q (q (q (w 0x940038001016e 0x303c46b4031806a 0xc2c0f280310012 0xd40038001016e) (w 0x26844674025804a 0x63c254802b119a 0x40dd80bf016e 0x23940128035000e)) (q (w 0x314015865e8063 0x2dc0c780290952 0xc401280070002 0x940f288d4804b) (w 0x1e00080b7000e 0x16e40dc81350da1 0x862012c4a50cca 0x4e417486cb004e))) (q (q (w 0x1bc49081350372 0x6ec05b818f01d6 0x1bc47340278002 0x2eec31c8c3c8057) (w 0xaa018c99f1292 0x2dc0c780eb004a 0x41a980070c1a 0xba475c8218804b)) (q (w 0x63c07581b90272 0xd600081bb016e 0xd409a8e5911ed 0x60401488f111ea) (w 0x240008007016e 0x3a8c5294035804a 0x9c0378919099e 0x6040128009006a))))) (q (q (q (q (w 0x400380b70616 0x9603382870013 0x9e2f780310ffd 0x153c01380af006d) (w 0x12942dc81a1165e 0x19c012802b0ca6 0x60407580290012 0x6ec05f80b7031e)) (q (w 0x2322003c0070002 0x1c00080b703ca 0x2fc40a68376800f 0x334486486fd0c36) (w 0x20ec3c5896b1046 0x9942ac883f1066 0x1f2004c5ef000e 0xd641ae8257061e))) (q (q (w 0x196441f878b0e3a 0x82012c00700ce 0x12c4296852709ee 0xf41ef830b0d52) (w 0x20d44cf85591082 0x268c67c883312d6 0x174c0338659107a 0x434014849511ca)) (q (w 0x23a4000802510f6 0xb84033402191be 0x28644b58798804f 0x1f743f1852c8057) (w 0x239a018c7130f76 0x10740ec40218042 0x39fc60f8d690c8e 0x21a201ac5d30d7a)))) (q (q (q (w 0x4041a5828102c6 0x6041268263006a 0xd74000810d000e 0x20fc3c5802510f6) (w 0x8447288e90cba 0x24471402191ce 0x2600081810cae 0x2fc430d83c30f61)) (q (w 0x2d472d88230356 0x1e043c386730a0e 0x9941ae89c7141a 0x2447340258bde) (w 0xc8c1d240098042 0x2524342866d0ab2 0x1e2c8648d33106a 0x1c0338659107e))) (q (q (w 0x10cc26583868043 0x156460186e10242 0x3dc01082650d8a 0x1d543ab87350f26) (w 0x267c69990c91aba 0x20d4342878b0e3a 0x19c2ac8659107e 0x264738009000e)) (q (w 0x1fa454f82df0835 0x1c5438e899f1292 0x2f7c3aa87ad1976 0x98c12b824f0982) (w 0x22010c4c118c2 0x237a01ac8e50166 0x1c01a80670042 0x241c2fc855c8043)))))) (q (q (q (q (w 0x237a01bc4c12092 0x268c65d80371a7a 0xd743c287890e2e 0x19c00081810042) (w 0x73a010c035000e 0x47c0c8813918ce 0x1c0c08029021a 0x8401ac87b0002)) (q (w 0x8456f88e48043 0x9448340218012 0x42338181004e 0x9e01a80070042) (w 0x9c79a808511d1 0x8400382650012 0x362004c0010302 0x2372010c0bf0616))) (q (q (w 0x361430c40098012 0x9e4b584f310ea 0x26842608021151d 0x19b400080eb09e6) (w 0x88400440218d16 0x35fc09d400980ce 0x424073810f001e 0x23d40bc81950522)) (q (w 0x3ac01488cb11d6 0x340201ac0090002 0x24464403797a6 0xec51c81b28077) (w 0xd601a88e70002 0x9dc32e816901a9 0x60401488f11196 0xf602280090002)))) (q (q (q (w 0x22241438d411215 0x119c014803d11ea 0x4304008403d806a 0x196443e88330a0a) (w 0x40c08911008a 0x7a008c02908ce 0x4447a888901e6 0xd4233803d0cbe)) (q (w 0x23aa008c0090052 0x401488cb032e 0xa432f401f8012 0xf601a84670012) (w 0x302033c00101aa 0x140c02f866d0782 0x17bc8608f7109e6 0x20cc38e896b00ce))) (q (q (w 0x604478865d107e 0xa400380010012 0x2601a8045006a 0x440cd80211215) (w 0x2447a803d006a 0x2a9c72f40118052 0x25ac86081051e2e 0xc5c19585c30e9e)) (q (w 0x2ed43e287bb0616 0x4448e83e317b6 0x60448c80070cda 0x10bc23382870002) (w 0xd4014800911ea 0x13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1876150),(1,8120336391),(2,139102516093015),(3,1876008),(4,2031845),(5,237713202851810145945258221572),(6,1121514516997365801),(9,15237555602568321359895),(10,66527970197558),(11,102770132031412535185162260),(12,18777313057048390539817497675362893840),(13,4612194981816908308559),(14,4612194981815968768031),(15,125904752394324),(18,4169428078703340232735),(19,15238595925285076844588),(20,1876181),(21,124825649622824724243791916),(22,2040039),(23,14228095063),(24,15200554016483765239828),(25,1121514519010926725),(27,9298113844996603346975),(29,1876160),(31,1612442605139566599),(32,1139536614168993975),(33,16979329088),(34,8120885333),(36,76473450389659854130413608),(37,13909408042010475667494),(38,4169428086951623974982),(39,563012082741321788),(40,60480052191270),(41,1720571877149499433),(42,16711688304),(43,122105640072451731046596624),(44,9335020892322960113704),(53,80274080735272),(59,9335016339795132284992),(60,115465624137406451854721068),(61,36574175471426734842880055),(62,792366253086255658372862124063),(63,1139536614236102839),(64,140750440611856),(65,8322285632),(67,14647151695372124430377),(71,123709488111736),(73,108211848903624906580353103),(76,4612172442925298802710),(77,544988887064780855),(79,68727664902209),(80,126458871070807),(84,569500175253344685573150531644),(88,1860055372493676623),(92,1139547059529613432),(97,4464621020428722692137),(99,13909817927301598076983),(100,12617924772),(101,136897587183713),(103,114861087508187283341484109),(104,983027765787542158171166523396),(105,11946721428),(106,106115153993840),(107,544997134005960758),(108,12617924756),(109,14295408787),(110,14295408773),(111,12953559213),(114,140754200436776),(116,12617810068),(117,1499315),(125,170430141227027),(126,5838921759),(127,16980123837),(130,12617965732),(132,12752183446),(137,136904298897601),(138,117659959279767),(139,9445746381770133438623),(140,544997683829071937),(141,131951059804241),(142,42539210820818770106483111925217935390),(147,9335137992516717682876),(148,12282265748),(149,4058720595963195678740),(150,136904298168407),(151,12617965701),(153,55011954526609400052490294),(154,16980091054),(155,3579091736497744216105),(156,12282355862),(157,125906027970693),(158,139101174423700),(159,4612194980716456894495),(160,8892371093253319286929),(161,2048763559051564549716088776482836),(162,3579091739246523285552),(163,139101174423716),(164,12617965716),(165,125358822826131),(168,16711024704),(171,9335137992517187461333),(172,136904298897472),(173,125350835830825),(174,12752183431),(175,12617924741),(176,1153060609002799277),(182,1139548706716352662),(184,12282151060),(185,13909308957866978517030),(186,1153060607593136293),(187,14295728275),(188,125907034955959),(189,105565398417556),(190,13134568224772871004165),(192,15504023735),(193,106115154411686),(195,11611185192),(196,4058720597063177510932),(197,1035945570361876582),(198,11074052136),(200,12282282134),(202,125907034849453),(203,118210453495967),(204,136904298913916),(205,132506252222623),(206,1026915284114505769),(207,2039910),(209,1950088878577016873),(217,125907034890390),(218,292767513970909190),(220,100617059360808),(223,100616522227752),(224,1031442525121339524),(225,8523364123394603802664),(226,549501284194771024),(227,7261375016049396473587210377330728),(228,37783101291044113534910550),(229,139100503253032),(230,4612194981816639873109),(231,1035923583015108649),(233,12988039205703236984917),(237,1153054008711503912),(240,37783027504061769973211180),(241,118209782013992),(242,106115557154856),(244,4612231015561796526126),(245,792724804889280552),(249,8892371075659052679208),(260,13578406981846893895725),(267,8389402711),(269,1531345375045279763),(271,77380144799411771899371665),(272,5839167553),(278,68727597752367),(297,963870384137904182),(302,175926222888977),(307,14227873885),(311,21476384833),(313,9445854494003337920553),(314,139104865656919),(315,8265096195010676318292),(318,7896071222853985009728),(319,194069977014277),(323,14362312789),(324,106114751537192),(325,132504104607784),(327,1139536064412590180),(356,139103322153080),(378,1396149423549374486),(379,68727597793372),(384,170427993604127),(385,84628128178813363584049170),(390,9298239993615932465245),(410,881511235427155532821632942089),(413,66526963572767),(414,207265324261398),(420,59485244996038140049791200065868980268),(421,105015642783903),(424,105015575683230),(437,933444572685569779638280314902),(439,4612235513111626752041),(445,864777995712725047),(465,562996686692188172),(469,1080990362795548764),(510,5839167548),(512,34156250018198482298740758),(530,549495786166476847),(538,188022595969046),(548,4612194981816639914015),(552,208915598770253),(559,37783101327068511701778476),(566,1540278906820091926),(567,139104932995112),(568,115465033909145139824680982),(570,66526963736631),(589,871606505891877945367455080489),(598,132506789404712),(601,1139497575264215070),(602,1080992019110461481),(603,3579087232898116845609),(629,1878069770869030957),(652,1878056575655616589),(658,15238051037009635106856),(664,544971292731080726),(666,66526963572791),(670,136905372737749),(678,8523219987312384073768),(692,633901471333126026384050061423),(694,1013428127954034847),(711,13909353997715435724841),(716,66527835906079),(717,1261038134985129991),(720,534855083486313030522329636912),(725,65289927318509008431759492),(726,616559429491437867761891336293),(731,66526963490847),(738,210015110357039),(753,886467830881747137868582928404),(760,13208377720165559361615),(777,1711436585461653596),(805,6308945939),(824,563009331411771440),(837,8322211925),(840,4169428086951824900127),(843,563016481458626601),(844,277332120254983152427275223071),(845,495431697165639702),(847,508967237542486033),(848,68727597604929),(853,15385147560759206051860),(869,118209782145156),(876,216055242866692),(877,66526963736607),(879,213858904293420),(880,222652312633348),(882,224851335888900),(885,37783101291044113534861397),(894,25636487227),(899,68727597703255),(900,33854018585804027250196524),(902,25993897505195122300600324),(907,3449113),(910,3547417),(916,3320765255823988736044),(919,3547423),(929,3350823),(931,824254400864444566),(933,14094915815910627065892),(935,3547433),(938,217707194990636),(939,222105241501740),(946,167681563672652),(955,563012082741026857),(958,3547447),(965,3547457),(966,1896240319893790761),(970,3318085),(974,3318087),(981,15237519568273341603862),(992,7748160274177235508669432103231494),(993,7261795915662864183342369423376388),(995,8523260544995784310824),(997,3449175),(1009,102769025258302657597653012),(1028,1126026365982359730),(1041,3481969),(1046,66526292402184),(1056,8120705084),(1069,197369719611414),(1082,1860180166660776015),(1094,222122824572993),(1108,963857191810539654),(1110,1540287703718486023),(1113,153937466695687),(1177,3416421),(1182,3383639),(1183,3383607),(1188,3416445),(1190,563017030879158366),(1200,227055459819542),(1201,188572552847382),(1202,3579060199205389131798),(1205,3383679),(1206,3137917),(1216,106115691282591),(1219,2629753),(1225,549499634189058140),(1228,67076518060092),(1231,3416405),(1233,3514721),(1234,1585320400853245969),(1236,3449173),(1239,13134644792563942072388),(1245,222105711386670),(1248,8120705072),(1272,175929981149229),(1276,210014305050718),(1286,60479448293424),(1292,3383655),(1293,1153027619224346784),(1301,8043753310768959438996),(1313,68727597662268),(1316,226507784724567),(1317,1153058408838643924),(1326,68725651284028),(1329,25569009724),(1332,1531274456545263635),(1336,184668477859217416),(1350,153935319212039),(1352,4612235510914415722556),(1353,1139536064413335652),(1355,206725099487356),(1373,64080189707044398033969284),(1374,11806461204855794360342),(1380,1531278304836354068),(1387,175929444278313),(1388,563017030878896188),(1390,210014908588079),(1393,226507784724574),(1397,1585329197751713809),(1412,131956697178221),(1415,117658348167263),(1423,207263780757542),(1427,127005875298344),(1436,207266331369573),(1442,217709342736460),(1451,139104932921537),(1459,100066162040855),(1462,136903760986196),(1487,1783455692431409196),(1498,563017030879060050),(1509,136904298913985),(1510,4612235513113841639501),(1511,8523409190731657134287),(1513,138552692973661),(1518,9664012297),(1521,11806208963691088494596),(1526,210015110225951),(1527,1612350795918647366),(1532,15238055566999353483319),(1533,1044962115263848503),(1543,68727597604924),(1544,67103352950441142543171730),(1548,8389599326),(1552,1080990368634101844),(1553,1035945576267300947),(1556,8523395679932774604932),(1564,176478126530639),(1566,1711436586065502273),(1571,68725987008577),(1576,1612345298226036774),(1594,1135033556780195901),(1595,16911966269),(1600,136905372770497),(1612,53332018757654),(1613,6510329941),(1616,208915598639163),(1620,218256749289476),(1623,25636380763),(1629,1788082989398564895),(1631,18790817797),(1632,194070110986262),(1633,170427993702431),(1637,1720545488266518559),(1639,188022327394323),(1641,4132476041012858945552),(1642,1720545485649223727),(1649,186925366026322),(1650,6510305365),(1651,13209309965288424874031),(1654,20804198419),(1655,968380035039117471),(1662,153937332396051),(1670,13209454080476299665487),(1675,563017030140936257),(1683,1288081174165708814),(1689,175930249584699),(1692,222657614962764),(1693,7932964725840985636894),(1694,193520556802079),(1699,77378373619193386508279909),(1706,25636356155),(1710,153937332477957),(1713,841829755485587614731245502468),(1716,139103322218702),(1719,8120352776),(1723,8120352788),(1728,6308765755),(1729,1603336998922854436),(1730,193520556793943),(1733,115455884166449796097622060),(1739,1531279404817883141),(1740,436896996973273136),(1741,66526963810396),(1743,170428262178838),(1750,66526963794000),(1759,68727597703262),(1765,4169459609949858037808),(1766,66526963810389),(1776,824246153117843588),(1777,100615985488004),(1785,1139547609352544449),(1793,8389599342),(1801,68725987008567),(1802,990910679573217413),(1803,8389304385),(1810,436895897663053884),(1812,76473450434700800018350225),(1815,8389599297),(1826,8523395679382683246727),(1835,25301065793),(1838,193520556744735),(1841,118209782268051),(1849,68727597834341),(1865,1837528577726980174),(1871,563010433071169621),(1876,8120885279),(1880,8120868886),(1881,8120336392),(1887,153934379515921),(1895,193522435891280),(1901,544988887064780841),(1928,1720563081526566943),(1929,1720441585491435542),(1934,193520556818509),(1938,30829305680793252013326340),(1941,508963389520461862),(1945,210014103593039),(1951,193521630584909),(1957,1697924137312157775),(1968,1396172513025007647),(1969,210015110439015),(1971,563012082741321776),(1976,1720437186975457367),(1983,13577366650333441073200),(1991,207263780880439),(2005,60479649800247),(2010,197370726719591),(2012,34156176249234388490338350),(2015,563012082741321798),(2027,13134536697925339521029),(2039,30829748429675369062522886),(2049,1837662169597747294),(2053,66528037314601),(2058,14020088513049668362285),(2061,66526292115475),(2084,1783494178157273166),(2099,9445746381771073093791),(2116,66528037314607),(2128,1603372184301789285),(2135,1585329197751697425),(2138,3579082729299831341076),(2144,227056735281246),(2147,66528037625950),(2148,175926222905385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2401d8c8111c9 0x2f4c22488f68023 0x23ac43e88ed00fe 0x440c0802911e2) (w 0x23a2010c0010076 0x401d88dd00fe 0x237c3408036806b 0xa40e0812f0616)) (q (w 0x3a7a01bc0010076 0x23f447c85ef161e 0x840008181006e 0x4643d8011006a) (w 0x240088bcb11b9 0x26a42f140118076 0x1a24422884b1432 0x19b418580bf099e))) (q (q (w 0x23fc097813b0bde 0x7c6f188fd050e 0x32040c0801119de 0x5e417481a10366) (w 0x407580090076 0x9dc5e989928023 0x32040c08c2111da 0xa402088e90cda)) (q (w 0x4004801108ce 0x52418583fd0076 0x57400884671152 0xec00081b302f2) (w 0x59c5ee8a70803f 0x5bc00f86c71436 0x6cc07388a90252 0x3ac17481cf0342)))) (q (q (q (w 0x5e40ae80070302 0x119c00080090076 0xc3485a401f8022 0x320401488f31212) (w 0x44233804101ce 0x40c007813b017e 0x5e40ae81b3003e 0x400480eb0076)) (q (w 0x23b43d58a488043 0x6cc073818111e2 0x402088e90042 0x4401484670076) (w 0x4bc185801107fa 0x6cc00f8103001e 0x401d817902ba 0x4436381168023))) (q (q (w 0x73c11b8195003e 0x1c0c080eb05d2 0x2401d817902ba 0x18c09240018002) (w 0x32a43af81b504da 0x14c43aa86df01ea 0xd6466a820b061e 0x1df438e896b06ba)) (q (w 0x1e41f88330f16 0x264738535116d 0x2322003c0070cb1 0x3a004c8df0012) (w 0x21ea008c17702be 0x374007401f8676 0x78c0bd802181b6 0xa6000810d02b6))))) (q (q (q (q (w 0x1d1c0e58e5711ed 0xa40ad86590272 0x7e000801f021a 0xa606e818d01a5) (w 0x1b2c00780db02f5 0x56c01ac1e30052 0x24075801f11ea 0x4d4008401f8002)) (q (w 0xd2c17781b9037e 0x240a01bc0eb0396 0x21fc6f180371cae 0x56c014833b0cb2) (w 0x3ac00f88eb1202 0xd200fc0010012 0x7c46f403581d6 0x23340ad8034803f))) (q (q (w 0x2400f88cb119e 0x74c45f40098002 0x267c41f871d08ea 0x196441e89a3106a) (w 0x1c45e401f8002 0x2f8a01bc009003e 0x1c743c58d5d151a 0x33b401b8659107e)) (q (w 0x20fc00f88bd0efa 0x5a01bc0090cb2 0xc3c3708fef0706 0x2414066888d002f) (w 0x27c407a800106b2 0x267c3be9089157a 0x196441f878b106a 0x22f43be8ced15ae)))) (q (q (q (w 0x1ec32c883f0f16 0x2401b801f117a 0xd7404b8122803f 0x33043c087130a56) (w 0x9fc4d2403792c2 0xc3c4dd87290dc2 0x50c712403b8986 0xdfc64c403d9936)) (q (w 0xc3c01d872901ea 0x268c0e9403b863e 0x1e244cf87170083 0x9b202fc7830f0a) (w 0x1b7c01d875f0032 0xc7c02f835d19aa 0x25ac676803d061e 0x326c27b8031127e))) (q (q (w 0x56c67280cd0986 0x7c46289131216 0x233a00fc0010012 0x7c45a88d708ea) (w 0x397443d401f8012 0xc632c883d1346 0x149c29684f70fc5 0xc2c0748bd3017e)) (q (w 0xd2c1ac81870396 0x268c018810d05d6 0x20f43c5871d133e 0x56c32c883f106a) (w 0x7c00480eb088e 0x27c403e40318002 0x196441f871d0f16 0x1e7c1cd8c508077)))))) (q (q (q (q (q (w 0xfc2b286e503aa 0x1bf42ff837f0aa2 0x141c2808815168a 0xd7467e8cbb0076) (w 0x286441a893315ae 0x1c746ae883312d6 0x196441f878b2192 0xc601888de807b)) (q (w 0x146460781e10095 0x19546d688d9106a 0xd2c46982070396 0x64417581a10f8e) (w 0x13ec27688791a76 0x233c0ad84c31b9a 0xb54004803111a2 0xc6000801f01d6))) (q (q (w 0x171469c809500ad 0x1e0c42b83c506b6 0xc8c35583a31522 0x246449086eb0cda) (w 0xd2c59382070396 0x222408682eb0322 0x3342618c9b09f6 0x235c489890b02b6)) (q (w 0x2400f80eb0062 0x267c020401f8002 0x20fc41a883d0e3a 0x240447d88f90cb2) (w 0x260008009003e 0x3fc14586bf06e5 0x7c0c38980803f 0x634074401f8092)))) (q (q (q (w 0x78c0f280108063 0x16dc43d401181d6 0x1f02008c011116e 0x1062a88bef1a1a) (w 0x70c274811b0a55 0xe402088e31c8a 0xe600088e111ca 0xc600780dd0061)) (q (w 0x268c4728f3f0072 0x20cc41e8a1912d6 0x3fc00f81770cba 0x24008843d11d2) (w 0x72c0af8aba8023 0x7e07f80eb027a 0x238a008c01111b5 0x17b42fd862f095a))) (q (q (w 0x2c24394828b0d5e 0x268c767840b0786 0xcac18b85bb12d6 0x13b427b8833107a) (w 0x366c32c8a4305ee 0x4400084c90cda 0x5dc01840118012 0x56c00888de8063)) (q (w 0x11d4008c8df0002 0x35409988c68073 0x220c309888a8083 0x20f44a489a31a7a) (w 0x10432a8001106a 0x21da020c44717a6 0x111c020801f0db6 0x7c0cb88b6803f))))) (q (q (q (q (w 0x237c00480110072 0xe6000815a803f 0x190437081a30ead 0x166c534832b1b2e) (w 0x303c2678ce31942 0x20fc38e890d019a 0x195c41a8949133e 0x1060008039120a)) (q (w 0x1261c18ac91fad 0xe41a980430081 0x106008801f0012 0x184c7a58cbb2091) (w 0x243433680d50b7a 0x20d44a4883f0e3a 0x10e00089050cae 0x358c6c1800b1d61))) (q (q (w 0x77c283850100c2 0x1b2c0c881a10e96 0x5bc05f804901aa 0x3fc0a3813d02be) (w 0x3ac0cb88810086 0x24cc4b58041117a 0x20d4419874f133e 0xe44828657107e)) (q (w 0x40048011003e 0x422004c8e711ba 0x32c474400b8696 0x82008c0090c1a) (w 0x238200fc2ed037e 0x13041d540398002 0x23a4016803916da 0x13240e440418cce)))) (q (q (q (w 0x4436880408087 0x21ea008c8df0012 0x13dc1f8872f1a4e 0xc41a4885f0216) (w 0xc7c1878bef00f2 0x6bc34d885b0616 0x16b42a8805101ce 0x22dc02c88e30bde)) (q (w 0xe42458653005a 0xd4464800911ba 0x62020c01111ba 0x43400540198d3e) (w 0x13dc00c88b70396 0x4ac0c4887b09da 0x99c47180cd0bde 0xb423788e511b6))) (q (q (w 0x2400888dd0082 0x238a005c8df1192 0x447088e90086 0x662de894c8023) (w 0x2c02a802d0021 0xaa008c8df0012 0x372c3ee825504c2 0x20427b8417215e)) (q (w 0x99c066812b0312 0xb447188db0bde 0x37cc02a80830d76 0xd4c00480110d02) (w 0x16aa004c8dd0016 0x2e24580eb0066 0x237c000815b0011 0x4625a8b568013))))))) (q (q (q (q (q (q (w 0x1a2c233809b04f9 0x10d41f587648057 0x258c295826d1e3a 0xdc105822f1982) (w 0x235c6cc8fab12ca 0xaa019c0f909e6 0xae00480331c26 0x3614013825d19a5)) (q (w 0x24c6738f1d0a56 0x1e2c49e8a191346 0x195441f8833107a 0x1446c8915004f) (w 0x232a019c00109e6 0xcc4748a93004e 0x434584f308ce 0x9c2a6818a804f))) (q (q (w 0x9e279846704a6 0x6e40df81350061 0xac01388e68067 0x1c1c00440278012) (w 0x345c46b402b804e 0x13cc013866d0056 0x11bc47440278012 0x2322013c02711ca)) (q (w 0x9c004802b988e 0xde6238008804f 0x4da020cf1d0605 0x512021c4f30616) (w 0x13cc12b831f096e 0x268c65780408093 0x1e2461c896b0e2e 0x1d5486487810f0a)))) (q (q (q (w 0x124279864b1b02 0x24020c4f3010e 0x235c00288d88093 0x9c0048049000b) (w 0x23d476d88ca8093 0x24013868b0092 0xdc6df88d68093 0x124025c00909e6)) (q (w 0x2416a80a08093 0x3ac02180d880a3 0x266418581048087 0x19440b0866b033a) (w 0x199c06e845508b2 0x1adc45b80eb0086 0x4016855709e6 0x2402888e911ca))) (q (q (w 0x2324024802d004e 0xba013c8c9006e 0x23240048027188e 0xde12988c4804f) (w 0x10e004827511d1 0x12602182170011 0x124028c02f0011 0x15402bc009042e)) (q (w 0x10047d54027804e 0x2427980f91b32 0x240028055804e 0x232c08c88f480b3) (w 0x24345802700b2 0x244c147891480b3 0x14940c5405f8002 0x2a5c863883300c7))))) (q (q (q (q (w 0x22b2033c4671242 0x27e40d888590f96 0x9d403340699e56 0x16401b802709e6) (w 0x14020800908ce 0x431c03140058012 0x268c43a849b08ce 0x20fc419883d0f16)) (q (w 0x1446588f50cba 0x119c3458059006e 0x12c013800909e6 0xde02a88c8800b) (w 0x1a4397823102a9 0x27e443d874310be 0xd2c07390031e56 0x430417482ed0fba))) (q (q (w 0x22dc07580330396 0x23a40cf84f30072 0x240138005006e 0x238c2f78a0c806f) (w 0x13cc01b88c904ca 0x1401680270012 0x144015c0090056 0x242338a4a806f)) (q (w 0x1a04368802b000a 0x16013860d006e 0xdcc02d824502e9 0x684258839503d6) (w 0x134144806b022a 0x21a40a786911a7a 0xc40bb808111c2 0x2bac47480ff0d76)))) (q (q (q (w 0x13cc23387ab0fba 0x238c00080f905aa 0x72c0c1402b805a 0xac47488b70066) (w 0x1401380090086 0xb400888e88057 0x9c306802b0086 0x2b8a002c001000a)) (q (w 0x4279890f2182 0x19b4024802d0032 0x9c00484f3000a 0x243a008c051000b) (w 0x6400088ef039a 0x443368057005a 0x242798027000a 0x11b41ce400591be))) (q (q (w 0x22cc0768437199e 0x3ac00f81708013 0x666aa803a8023 0x23ba00fc4e91995) (w 0x35a471440278d42 0x1ca2015c1630282 0x14040f48031819e 0x380c60c8add07e6)) (q (w 0x20cc4b589331382 0x405441f878b1a66 0x19b432b88351292 0xd441b940338072) (w 0x52c608403781be 0x1a6201dc001087a 0x332c864825705ea 0x3c44e0859906b2)))))) (q (q (q (q (q (w 0x25ac41f877d0f16 0x1df47b086571066 0x21ea020c657107e 0x1447481570a22) (w 0x5cc6548b9e8087 0x14c7eb82d705ba 0x20fc3be85510352 0x25ac50c88351266)) (q (w 0xd72024c6571066 0x1444015404b84c6 0x12c474887b10d2 0x10c46d804911c6) (w 0x195c41f878b0082 0x38bc01c8005000e 0x6601e8018800f 0x398c0b68b271011))) (q (q (w 0x57c0078445020e 0x407581e30396 0xc2c47488b7001f 0x195c41f878b06b2) (w 0x21dc28881568057 0x1c015403d9172 0x49c00c88da8057 0x141ac830b11d2)) (q (w 0x20cc4b5883f0f16 0x6601580390cae 0x10643d856d11b5 0x87a01ec8e9007a) (w 0xc434870d0436 0x35740668ebf1aee 0x1af401e887b0a22 0x267c015801911d2)))) (q (q (q (w 0x195c41f88350e3a 0x22da00cc007000a 0x1a8401980050082 0x20a003c019000e) (w 0xae00280198a3e 0xc43844033800e 0x8cc31f829f09d6 0xc0466185070a02)) (q (w 0x20fc3be85991832 0x195c41a89491266 0x21ea018c66d0072 0xc400288c90336) (w 0x52018c0070066 0x1e46e8031000e 0x270402e824d03e5 0x2c9c17680e71ade))) (q (q (w 0x1354515401581d6 0x30a45e780211c2a 0x122421e85111c8a 0x239c00388e48043) (w 0x12343618666800f 0x239446e8005000e 0x21dc5f68252800f 0x16047c7403188ce)) (q (w 0xc419e8b1f06d6 0xe432c883312d6 0x22d2018c00716ce 0x12cc445403386f6) (w 0x1c0198ea90062 0x62c2568bf88063 0x3c4c16e8f8f0b02 0x1df4233825301f2))))) (q (q (q (q (w 0xce419896b107e 0x1e54759816f0669 0xc2c4dd81b5020a 0x20d449980451082) (w 0x1e2c673871d007e 0x19644198a19107e 0x540c58039000e 0x1c32c84670066)) (q (w 0x1dc47440159c5e 0xf6233851f0067 0xe42128d9f0e51 0x14141168d8a807f) (w 0x2c4275803f10ee 0x20fc3be8551019e 0x25ac41a89491266 0x20cc49e84350cda))) (q (q (w 0xfe00380390cb2 0x3f444284ad17f5 0x3c4425685688083 0xfc02088771182) (w 0x1964419896b127a 0xdc0038b670d02 0xc414580050d92 0x2fb400340318002)) (q (w 0x21e436481da806f 0x20cc4b58005006e 0xc600a80310cb2 0x14018819b1191) (w 0x1400a803d002a 0x1f0a00ac8e7000e 0x32fc18781b52036 0x1e2c42089f106ba)))) (q (q (q (w 0x1c7445988331432 0x1e2c8648657107e 0x1c01c8657107e 0x1e7400486e08063) (w 0xc465f88411376 0x1c744598833127a 0x195c41f878b2192 0x12004c015000e)) (q (w 0x240038031807a 0xfe2e48450806f 0x3445a2850308e1 0x20b401f806100ca) (w 0x20fc3be80f9086a 0x25ac49e88351292 0x1c01c86571066 0xdc002851f01ae))) (q (q (w 0x2647380150012 0x1e14749878d1689 0xd6428184fd0b92 0x1c4cc8ad914ba) (w 0x5619180390cda 0x1400486c301c9 0x14f446d868b002a 0x5440038009000a)) (q (w 0x30f2003c8e50012 0x243c4778f6312da 0x26000866d000e 0x1424480c711c5) (w 0x1ec4714015800e 0x1428f801511b6 0x7c43d4015800e 0x1424480210076)))))))) (q (q (q (q (q (q (w 0x42244f88016803f 0x3341ac888d0006 0x15f400f88db000e 0x1df43c58ced002a) (w 0x25ac41a899f107e 0x22dc01c86571066 0xe47380072016 0x71a007c26f001d)) (q (w 0x154467382090dfa 0x286441a89330bde 0x20ec411883312d6 0x23a200ac0070cae) (w 0xc0038ad7001e 0x9a007c8e7130e 0x2ce40008353006a 0xc00780070cae))) (q (q (w 0x239c00780070d2e 0x3e0cc80048007 0x3ed40e283e70691 0x19b42f785511f7e) (w 0xb447180070b7a 0x16f456c83210622 0xc007866d000e 0x30f200bc039116e)) (q (w 0x4477832314c6 0x16f4336809e803f 0xd400f80070043 0x7e007866d06a6) (w 0x243c01285a11105 0x994002848d005a 0x1c0018017003e 0x117c7bf40258002)))) (q (q (q (w 0x23c44a488230c26 0x2b5c7b387830f0e 0x1c13285bd0ce2 0x2c012866d06de) (w 0x3c00b801f001a 0xe46e8003005a 0x1a005c0050032 0x2c006c0391ce6)) (q (w 0x23c00188c88017 0xe46e80050016 0x195c19e80131065 0x2e00385ef0006) (w 0x3dc437e8fb90b1d 0x25ac67380150be2 0x20fc419878b1432 0x17bc329805f0cae))) (q (q (w 0xc233800b000e 0x2e0018005007a 0xc00385f51e65 0x3c947dc817c801f) (w 0x17dc31f829f1fde 0xcf416c82dd008e 0x2c07c8f8f086a 0x3ec49e88351266)) (q (w 0x25ac007883f0efa 0x17c00386571066 0x30c329800308ce 0x119c01980070006) (w 0x3e00180050a3e 0x61c1a58ea910f5 0xba4420830b0192 0x3ac0028b27007a))))) (q (q (q (q (w 0x2c0c5800f04a6 0x1a005c00308ce 0xa005c00b2016 0x2e006800b0062) (w 0x36001813f000d 0x3e00582c90009 0x158c3d780230db1 0x24cc20c80fb135e)) (q (w 0x215c1348bcd0efa 0x1abc7b381c510be 0x16f433680050a3e 0xe642a885ef0036) (w 0x4e00180071f7e 0x23a200acc750151 0xe4003800f0042 0x4c63a8098801f))) (q (q (w 0x23a42de800301f2 0x385c4744013800e 0xc23380b911ea 0xa00bc00f0016) (w 0x88445c4019805e 0x6434080090026 0x3c0018017005a 0x2e00588e68013)) (q (w 0x2322007c42f1769 0x2c00281130012 0x232c2de800e8027 0x1c336800311a2) (w 0x3443d40178002 0x1401c8d4702ca 0x5c36388e3000e 0x36016802b000a)))) (q (q (q (w 0x2304363801d0239 0x3445a88b9117e 0xac005802d0026 0xc00380050a3e) (w 0x21f2004c0010012 0x308c5da400d801e 0x4b4002400f91e2 0x13a009c00b0006)) (q (w 0x4c340800718ee 0xc0038039002a 0x4c340800b005a 0x243c00e8882802b) (w 0xb4001800711de 0x5e00080130016 0xc2c49990a10209 0x247b1804f10ae))) (q (q (w 0x56400240198b7a 0x236a00ac0150016 0x4c0018007003a 0x34001401b802a) (w 0x5400b85bd0cda 0x3a006c013000e 0x5c2de800d0036 0xb40018467002a)) (q (w 0x1c009866d0016 0x440a58de0801b 0x3ac002848f0052 0x400680090016) (w 0x3c11088da801f 0xd1c83340038006 0x2c00286c703ca 0xc464800d0012)))))) (q (q (w 0xc3bb80068007 0x31d456c40098026 0x243c2de866d0d02 0x1c005802d0012) (w 0x9ca004c0010026 0x1c30680050d8e 0x4001800b005a 0xc00c88d08007)) (q (w 0x400980070012 0xb4004800311a6 0x16 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h31 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z2838⟩,⟨⟨(R Z326 u5 5),Z3972,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1221,(R Z2219 u123 123),Z3158⟩,⟨⟨Z538,Z4130,Z538,Z538⟩,(R u85 Z1484 85),(R u63 Z2398 63),Z3378⟩,⟨(R Z904 u17 17),Z1730,Z2613,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),Z2047,Z2893⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3204⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4165,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1515,Z2437,Z3446⟩,⟨Z936,Z1809,Z2677,Z3661⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1167 85),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4058,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R Z1313 u58 58),Z2341,Z3306⟩,⟨(R u14 Z688 14),Z1580,Z2479,Z3505⟩,⟨Z971,(R u37 Z1907 37),Z2766,Z3712⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3897,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1198,(R Z2167 u122 122),Z3095⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4106 u36 36) u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1378,Z2372,Z3325⟩,⟨Z811,Z1634,(R (R Z2562 u52 52) u58 58),Z3546⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1941 101),Z2797,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2009,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,Z1225,Z2250,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z555,Z4137,Z555,Z555⟩,Z1496,Z2404,Z3424⟩,⟨Z921,Z1755,(R (R Z2619 u52 52) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R Z2058 u100 100),Z2901⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨(R u14 Z619 14),(R u14 Z1519 14),(R (R Z2459 u16 16) u64 64),Z3456⟩,⟨Z945,(R (R Z1814 u97 97) u100 100),Z2684,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2135,(R u121 Z2941 121)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4067 u36 36) u100 100),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1331,(R u14 Z2345 14),Z3310⟩,⟨(R (R u14 Z694 14) u16 16),Z1587,Z2485,Z3510⟩,⟨Z981,(R u37 Z1911 37),Z2770,Z3718⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3906 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1202,Z2188,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u12 Z513 12),(R (R Z4112 u36 36) u100 100),(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1389 u92 92) u123 123),Z2382,Z3331⟩,⟨(R (R Z825 u76 76) u78 78),Z1642,(R (R Z2567 u52 52) u58 58),Z3564⟩,⟨Z1022,(R u37 Z1960 37),(R Z2803 u117 117),Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,(R u21 Z1083 21),Z2021,Z2869⟩,⟨⟨Z365,Z4019,Z365,Z365⟩,Z1229,(R (R Z2271 u76 76) u100 100),Z3186⟩,⟨⟨(R Z559 u76 76),Z4144,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1504,Z2415,Z3430⟩,⟨Z925,(R (R Z1760 u97 97) u100 100),Z2639,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u57 Z2070 57),Z2909⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2329,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨Z660,Z1533,Z2465,Z3488⟩,⟨(R Z957 u17 17),(R u37 Z1879 37),(R Z2694 u100 100),Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z474 12),Z4071,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1339 u122 122),(R u14 Z2349 14),(R Z3314 u127 127)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1605 u127 127),(R u57 Z2490 57),Z3517⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),(R Z2778 u53 53),Z3724⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3915,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1213,(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z518 12),Z4117,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1393 u123 123),Z2387,Z3341⟩,⟨Z894,(R Z1653 u92 92),Z2586,Z3570⟩,⟨(R Z1039 u92 92),(R u37 Z1971 37),Z2812,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R Z2033 u36 36),(R Z2883 u64 64)⟩,⟨⟨(R Z374 u16 16),Z4025,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3193⟩,⟨⟨(R u12 Z567 12),Z4151,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1511,(R Z2431 u127 127),Z3436⟩,⟨(R Z930 u81 81),Z1785,(R Z2645 u123 123),Z3644⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R u85 Z1157 85),(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1309 u28 28),Z2335,Z3302⟩,⟨(R (R Z668 u69 69) u78 78),Z1544,Z2472,Z3496⟩,⟨Z967,(R u101 Z1895 101),(R Z2699 u100 100),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,Z2156,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2361,Z3319⟩,⟨Z772,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2541,Z3525⟩,⟨Z995,(R u101 Z1937 101),Z2793,Z3756⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3966,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,Z2205,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z522 12),Z4124,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1467 21),Z2391,Z3359⟩,⟨Z899,(R Z1657 u92 92),(R Z2592 u122 122),Z3577⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u63 Z2823 63),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),Z2839⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,Z1222,(R Z2220 u123 123),Z3178⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,(R u85 Z1488 85),(R u63 Z2399 63),Z3384⟩,⟨(R Z906 u17 17),Z1732,(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z2051,Z2897⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R u121 Z1265 121),(R u37 Z2294 37),(R Z3205 u122 122)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u14 Z1516 14),(R (R Z2456 u44 44) u64 64),Z3451⟩,⟨Z941,Z1810,Z2678,Z3663⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z462 12),Z4061,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1314 u28 28) u58 58),(R u14 Z2342 14),Z3307⟩,⟨(R u14 Z689 14),Z1582,Z2480,Z3506⟩,⟨Z972,(R u37 Z1908 37),Z2767,Z3713⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3900,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1199,(R Z2168 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4107 u36 36) u100 100),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1379,(R Z2377 u78 78),Z3326⟩,⟨Z812,Z1635,(R (R Z2563 u52 52) u58 58),Z3550⟩,⟨(R (R Z1015 u28 28) u52 52),Z1957,Z2798,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2011,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,Z1226,Z2252,(R Z3182 u64 64)⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,Z1500,Z2409,Z3425⟩,⟨Z922,Z1756,Z2623,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R Z2060 u100 100),Z2906⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R Z3210 u122 122)⟩,⟨(R u14 Z621 14),(R u14 Z1520 14),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3458⟩,⟨Z946,(R (R Z1815 u97 97) u100 100),Z2686,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4068,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R (R Z1336 u92 92) u122 122),Z2346,(R Z3311 u127 127)⟩,⟨(R u14 Z696 14),Z1591,Z2486,Z3512⟩,⟨Z982,(R u37 Z1912 37),Z2771,Z3719⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,Z1203,(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨(R u12 Z515 12),Z4114,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1390 u92 92) u123 123),Z2383,Z3333⟩,⟨(R (R Z826 u76 76) u78 78),Z1646,Z2574,Z3566⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R Z2804 u117 117),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),Z2025,Z2875⟩,⟨⟨Z366,(R (R Z4022 u36 36) u100 100),Z366,Z366⟩,Z1230,(R (R Z2274 u76 76) u100 100),Z3187⟩,⟨⟨(R Z560 u76 76),Z4145,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u14 Z1506 14),Z2417,Z3432⟩,⟨Z927,(R (R Z1761 u97 97) u100 100),(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z2910⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1293,Z2330,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z663,Z1537,Z2467,Z3489⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2696 u100 100),Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨(R u12 Z475 12),Z4072,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R Z1340 u92 92) u122 122),Z2350,(R Z3315 u127 127)⟩,⟨(R (R Z748 u16 16) u31 31),Z1606,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3519⟩,⟨Z989,(R u101 Z1933 101),Z2790,Z3749⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3963,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1214,Z2198,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z519 12),Z4120,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1447,(R u63 Z2388 63),Z3351⟩,⟨Z896,(R Z1654 u92 92),(R Z2588 u122 122),Z3572⟩,⟨(R Z1040 u92 92),(R u37 Z1972 37),Z2813,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1105 85),(R Z2034 u36 36),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z375 u16 16),Z4026,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u57 Z1242 57),(R u37 Z2284 37),Z3198⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4152,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u14 Z1512 14),(R Z2432 u127 127),Z3437⟩,⟨(R Z931 u81 81),(R (R Z1787 u33 33) u36 36),(R Z2646 u123 123),Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),(R Z2086 u33 33),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),Z4055,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),(R u14 Z2336 14),Z3303⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1547 u78 78),Z2473,Z3500⟩,⟨Z968,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753,Z3707⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,Z1195,Z2158,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z495,(R (R Z4103 u36 36) u100 100),Z495,Z495⟩,(R (R Z1365 u28 28) u59 59),Z2366,Z3321⟩,⟨Z774,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2548,Z3540⟩,⟨Z1001,(R u101 Z1938 101),Z2794,Z3757⟩⟩,⟨⟨⟨Z285,(R (R Z3969 u36 36) u100 100),Z285,Z285⟩,Z1218,Z2207,(R u121 Z3138 121)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u85 Z1475 85),(R u63 Z2392 63),Z3372⟩,⟨Z901,(R Z1658 u92 92),(R Z2593 u122 122),Z3578⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R u63 Z2824 63),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),Z2842⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,Z1223,(R Z2221 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R u85 Z1490 85),(R u63 Z2401 63),Z3399⟩,⟨(R Z908 u17 17),(R (R Z1734 u33 33) u36 36),(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z2052,Z2898⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R u121 Z1268 121),(R u37 Z2296 37),(R Z3206 u122 122)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u14 Z1517 14),(R (R Z2457 u16 16) u44 44),Z3452⟩,⟨Z943,Z1811,Z2680,Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z463 12),Z4062,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1319,Z2343,Z3308⟩,⟨(R u14 Z690 14),Z1584,Z2482,Z3508⟩,⟨Z979,(R u37 Z1909 37),Z2768,Z3715⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3902,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1200,(R Z2169 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4110 u36 36) u100 100),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1381,(R Z2378 u78 78),Z3327⟩,⟨Z813,Z1640,(R (R Z2565 u52 52) u58 58),Z3551⟩,⟨Z1016,Z1958,Z2799,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2019,Z2859⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,Z1227,Z2255,(R Z3183 u58 58)⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,Z1501,Z2412,Z3427⟩,⟨Z923,Z1757,Z2630,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),Z2064,Z2907⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1280 121),(R u101 Z2322 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u14 Z622 14),Z1527,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3460⟩,⟨Z953,(R u37 Z1873 37),Z2688,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R (R Z2140 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4069,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,(R (R Z1337 u92 92) u122 122),(R u14 Z2347 14),(R Z3312 u127 127)⟩,⟨(R (R u14 Z697 14) u16 16),Z1596,Z2487,Z3514⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),(R Z2776 u53 53),Z3721⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,Z1205,(R (R Z2193 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z516 12),Z4115,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1391 u92 92) u123 123),(R u63 Z2385 63),Z3337⟩,⟨(R (R Z829 u76 76) u78 78),Z1647,Z2580,Z3568⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),Z2806,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),Z2026,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z369,Z4023,Z369,Z369⟩,Z1231,(R (R Z2275 u76 76) u100 100),Z3188⟩,⟨⟨(R Z561 u76 76),Z4146,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1507,Z2421,Z3433⟩,⟨Z928,Z1765,(R Z2642 u123 123),Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1154 u31 31),(R u57 Z2076 57),Z2911⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1296,Z2332,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨(R (R Z665 u69 69) u78 78),Z1539,Z2468,Z3491⟩,⟨(R Z960 u17 17),(R u101 Z1889 101),(R Z2697 u100 100),Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,Z2147,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z476 14),Z4075,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1341,Z2356,Z3317⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31),(R u121 Z2516 121),Z3521⟩,⟨Z990,(R u101 Z1934 101),Z2791,Z3752⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3964,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1215,Z2201,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u12 Z520 12),Z4121,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1452 21),Z2389,Z3353⟩,⟨Z897,(R Z1655 u92 92),(R Z2589 u122 122),Z3574⟩,⟨(R Z1041 u92 92),(R u37 Z1974 37),(R u63 Z2814 63),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1106 85),Z2045,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3199⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4162,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1513,(R Z2433 u127 127),Z3439⟩,⟨(R Z932 u81 81),(R (R Z1788 u33 33) u36 36),Z2674,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R (R Z1311 u28 28) u58 58),(R u14 Z2339 14),Z3304⟩,⟨(R u14 Z678 14),(R Z1550 u78 78),Z2474,Z3501⟩,⟨Z969,Z1905,Z2764,Z3708⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z1196,(R Z2164 u122 122),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z505,(R (R Z4104 u36 36) u100 100),Z505,Z505⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2367,Z3322⟩,⟨Z775,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2551,Z3543⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1939 101),Z2795,Z3758⟩⟩,⟨⟨⟨Z292,Z3970,Z292,Z292⟩,Z1219,Z2211,(R u121 Z3150 121)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,(R u85 Z1481 85),(R u63 Z2394 63),Z3373⟩,⟨Z902,Z1712,Z2594,Z3579⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1987 101),(R u63 Z2826 63),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,(R u101 Z2000 101),Z2851⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,Z1224,(R Z2222 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R u85 Z1493 85),(R u63 Z2402 63),Z3410⟩,⟨Z920,(R (R Z1735 u33 33) u36 36),(R (R Z2618 u52 52) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),Z2057,Z2900⟩,⟨⟨Z405,(R (R Z4038 u36 36) u100 100),Z405,Z405⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨Z618,Z1518,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3454⟩,⟨Z944,(R (R Z1813 u97 97) u100 100),Z2682,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u14 Z465 14),Z4063,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1322,(R u14 Z2344 14),Z3309⟩,⟨(R (R u14 Z693 14) u16 16),Z1585,Z2484,Z3509⟩,⟨Z980,(R u37 Z1910 37),Z2769,Z3716⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3903,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1201,Z2170,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z512,(R (R Z4111 u36 36) u100 100),Z512,Z512⟩,Z1384,(R Z2379 u78 78),Z3328⟩,⟨Z823,Z1641,(R Z2566 u58 58),Z3563⟩,⟨Z1021,(R u37 Z1959 37),(R Z2802 u117 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3816,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1081 21),Z2020,Z2863⟩,⟨⟨(R Z349 u69 69),Z4018,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,Z2261,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z558,Z4141,Z558,Z558⟩,(R u14 Z1503 14),Z2413,Z3428⟩,⟨Z924,Z1758,Z2636,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z2908⟩,⟨⟨Z429,Z4042,Z429,Z429⟩,(R Z1282 u81 81),Z2325,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R Z644 u5 5),Z1530,Z2462,Z3467⟩,⟨Z954,(R u37 Z1875 37),Z2691,Z3690⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,(R (R Z2141 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z473 12),Z4070,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1338 u92 92) u122 122),(R u14 Z2348 14),(R Z3313 u127 127)⟩,⟨Z724,(R Z1603 u127 127),Z2488,Z3515⟩,⟨(R Z985 u81 81),(R u37 Z1915 37),(R Z2777 u53 53),Z3722⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3914,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1206,(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z517 12),Z4116,(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1392 u92 92) u123 123),Z2386,Z3339⟩,⟨Z883,Z1648,Z2583,Z3569⟩,⟨Z1038,(R u37 Z1970 37),(R u63 Z2811 63),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),Z2031,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z372,Z4024,Z372,Z372⟩,Z1235,(R u37 Z2278 37),Z3192⟩,⟨⟨(R Z563 u76 76),Z4150,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u14 Z1510 14),Z2426,Z3434⟩,⟨Z929,Z1782,(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4053 u36 36) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u14 Z2333 14),Z3301⟩,⟨(R (R Z666 u69 69) u78 78),Z1541,Z2471,Z3495⟩,⟨(R Z962 u17 17),(R u101 Z1891 101),(R Z2698 u100 100),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,Z2154,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z478 14),Z4076,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2358,Z3318⟩,⟨Z751,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩,⟨Z992,(R u101 Z1936 101),Z2792,Z3755⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3965,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1216,Z2203,(R u57 Z3124 57)⟩,⟨⟨(R u12 Z521 12),Z4122,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1456 21),(R u63 Z2390 63),Z3357⟩,⟨Z898,Z1656,(R Z2591 u122 122),Z3575⟩,⟨(R u21 Z1044 21),Z1983,(R u63 Z2815 63),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),Z2046,Z2887⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R u57 Z1248 57),(R u37 Z2290 37),Z3200⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4163,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,(R u14 Z1514 14),Z2435,Z3445⟩,⟨(R Z934 u81 81),Z1808,Z2675,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3305⟩,⟨(R u14 Z681 14),(R Z1551 u78 78),Z2477,Z3503⟩,⟨Z970,(R u37 Z1906 37),Z2765,Z3710⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3886,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1197,(R Z2166 u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4105 u36 36) u100 100),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R Z1367 u31 31) u59 59),Z2369,Z3323⟩,⟨Z776,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2560,Z3545⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1940 101),Z2796,Z3759⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3971,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,(R Z2217 u123 123),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R u85 Z1482 85),Z2395,Z3375⟩,⟨Z903,Z1729,Z2606,Z3613⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R Z2829 u53 53),Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

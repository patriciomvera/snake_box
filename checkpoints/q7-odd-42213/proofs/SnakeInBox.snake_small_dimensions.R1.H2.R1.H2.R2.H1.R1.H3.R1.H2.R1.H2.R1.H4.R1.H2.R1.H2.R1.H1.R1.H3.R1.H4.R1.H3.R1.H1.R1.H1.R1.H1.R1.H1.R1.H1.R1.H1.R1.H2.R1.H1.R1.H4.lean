import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2752935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11275124776) (lf 155653) (lf 155653)) (lf 483375) (lf 8265082710607389065360) (lf 3522841)) (node (node (lf 84122371432581) (lf 835670) (lf 84122371432581) (lf 84122371432581)) (lf 101716973625493) (lf 105181121531399715726917660) (lf 3342661)) (node (lf 47830433718291) (lf 1564858) (lf 1603336999258325028) (lf 3342701)) (node (lf 123705863905425) (lf 745549) (lf 8389615675) (lf 10469425180))) (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 7315234853) (lf 119311307415701) (lf 3211559)) (node (node (lf 7674638247921714299016) (lf 876646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973658265) (lf 139103053717661) (lf 3178833)) (node (lf 10134634630) (lf 46734412161093) (lf 13208364209366475784230) (lf 3391869)) (node (lf 55528894341157) (lf 7315529805) (lf 140754468831420) (lf 442398))) (node (node (node (lf 2617368583) (lf 14227767363) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 14564368585) (lf 3211569)) (node (lf 29139004497941) (lf 68723570860085) (lf 69825364418639) (lf 3391835)) (node (lf 7969822190145161576596) (lf 125908377182341) (lf 16980484269) (lf 92368640737296)) (node (lf 56628003282983) (lf 5436465167) (lf 3187075) (lf 12080930868))) (node (node (node (lf 13745036271621) (lf 125357748158536) (lf 13745036271621) (lf 13745036271621)) (lf 3691421747) (lf 53332555817045) (lf 3391803)) (node (lf 117110136283283) (lf 139100905971869) (lf 123709890896033) (lf 3342691)) (node (lf 51131384569883) (lf 113263053914246) (lf 1153052362329948336) (lf 13087473688)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 3211529) (lf 1335398)))) (node (node (node (node (lf 1335429) (lf 11275321384) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 6107619411) (lf 3293467)) (node (node (lf 92919001391241) (lf 1032278) (lf 92919001391241) (lf 92919001391241)) (lf 101167217803412) (lf 123709890977949) (lf 3375433)) (node (lf 30238247673863) (lf 175926021685296) (lf 15839568068) (lf 3309935)) (node (lf 319523) (lf 12175328519692063703106) (lf 2072701) (lf 10469687324))) (node (node (node (lf 10000343173) (lf 13422362678) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 118761551593620) (lf 3375401)) (node (node (lf 1812127763) (lf 16912449643) (lf 1812127763) (lf 1812127763)) (lf 101716906541208) (lf 53332690034775) (lf 3391829)) (node (lf 1261021641035644936) (lf 55530236715013) (lf 876643) (lf 3506557)) (node (lf 88255274378863047984037892) (lf 5167947789) (lf 69827243532351) (lf 14227767326))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 123709622395033) (lf 3375413)) (node (lf 46732801155093) (lf 4094009373) (lf 105785658228184424664121374) (lf 3342685)) (node (lf 1269787) (lf 8412670172895966150788) (lf 69826438291535) (lf 9664380944)) (node (lf 56628540203047) (lf 14027448519) (lf 3260675) (lf 1597603))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 3691405331) (lf 51133398294557) (lf 3350935)) (node (lf 99516071190661) (lf 4228341791) (lf 9445746397716005191840) (lf 3457381)) (node (lf 10478164998020038557708) (lf 12101424440460528091144) (lf 1007699) (lf 123155503644696)) (node (lf 1333091880732491784) (lf 123709085573321) (lf 3490067) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 51132995510293) (lf 3522845)) (node (node (lf 6198790635083801870468) (lf 15772418144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34638307680279) (lf 123709890928845) (lf 3490121)) (node (lf 47832446984211) (lf 21475328048) (lf 129757741613220) (lf 3391859)) (node (lf 1368227) (lf 1925325) (lf 1711436586065690684) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 15301640246) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 1540282755446358086) (lf 3506473)) (node (node (lf 1220629) (lf 16912466044) (lf 1220629) (lf 1220629)) (lf 4228341811) (lf 69825498701911) (lf 3539285)) (node (lf 153933305774088) (lf 97926681079912863791333380) (lf 1941613) (lf 3408255)) (node (lf 125906229469349) (lf 15906513101) (lf 1720444884831944766) (lf 835614))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 6376104027) (lf 3506485)) (node (lf 46732801122309) (lf 68723570810925) (lf 1585320401457348688) (lf 3375457)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 16040714415) (lf 9664708624)) (node (lf 88859811120685952352403462) (lf 16040714439) (lf 3350935) (lf 14228414548))) (node (node (node (lf 79790579942186610048679940) (lf 125358553464916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 29140480991253) (lf 53332555767837) (lf 3473729)) (node (lf 117108525670533) (lf 8523341879) (lf 6913040483) (lf 3408231)) (node (lf 121508719763613) (lf 114912455614601) (lf 679987) (lf 15771828248)) (node (lf 101716705222793) (lf 14027432137) (lf 3211543) (lf 11274731560)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 12544200348022960848916) (lf 3522847)) (node (node (lf 9961593105863934074886) (lf 15301697636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1396149973036711958) (lf 123709890863261) (lf 3244363)) (node (lf 84022336846697872777953286) (lf 811075) (lf 1612349146651181126) (lf 3449251)) (node (lf 55528357437477) (lf 1794243) (lf 141304224653533) (lf 286750))) (node (node (node (lf 1543577607) (lf 16912449590) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 12617996332616565440534) (lf 3260715)) (node (lf 29139004465171) (lf 1548349) (lf 69825498701855) (lf 3473751)) (node (lf 101715631349897) (lf 125908377215173) (lf 13429720636300764741676) (lf 3539327)) (node (lf 8412526037914533249156) (lf 1695823) (lf 17249050849) (lf 1032222))) (node (node (node (lf 13745036271623) (lf 1597566) (lf 13745036271623) (lf 13745036271623)) (lf 11879686313) (lf 14967087323) (lf 3424567)) (node (lf 99516071190675) (lf 139100906021045) (lf 193520556802128) (lf 3514795)) (node (lf 102265051635858) (lf 56630687883271) (lf 17248690353) (lf 10939990040)) (node (lf 26940786663461) (lf 53331750412361) (lf 3514795) (lf 15033720928))) (node (node (node (lf 110510650499207) (lf 138552693194836) (lf 110510650499207) (lf 110510650499207)) (lf 1387137825643986964) (lf 68725718556749) (lf 3178821)) (node (lf 7822122132367603810436) (lf 69823216705567) (lf 55531981545509) (lf 3539303)) (node (lf 10551960982613777367054) (lf 972888033719779464) (lf 1777849) (lf 10469269532)) (node (lf 828759099802173576) (lf 15101206729) (lf 3408153) (lf 116559507521576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 5839167571) (lf 3162395)) (node (node (lf 110510650499205) (lf 876630) (lf 110510650499205) (lf 110510650499205)) (lf 103915996881045) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 17044108140551) (lf 1564846) (lf 13134568224772871192612) (lf 3211631)) (node (lf 88521156264080) (lf 876621) (lf 8523833435) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 12080627764) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 121510330671253) (lf 3227943)) (node (node (lf 1204243) (lf 1925222) (lf 1204243) (lf 1204243)) (lf 12416622761) (lf 139103053652125) (lf 3211601)) (node (lf 1253401) (lf 55530505183301) (lf 1925227) (lf 3416479)) (node (lf 55528357404677) (lf 5436448781) (lf 140754468700348) (lf 548894))) (node (node (node (lf 2617434119) (lf 14228676692) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 119311307448473) (lf 3309873)) (node (lf 46731190542357) (lf 4094074925) (lf 52232641437727) (lf 3490139)) (node (lf 7969822186296669536392) (lf 7822338331541218279556) (lf 139104127590605) (lf 9664118800)) (node (lf 30239321546759) (lf 6375989319) (lf 3195139) (lf 442403))) (node (node (node (lf 22541666164741) (lf 13422608456) (lf 22541666164741) (lf 22541666164741)) (lf 3959857203) (lf 68725987057755) (lf 3522875)) (node (lf 86321931657349) (lf 139100905906333) (lf 141302345474209) (lf 3375461)) (node (lf 51131384569877) (lf 1646665) (lf 140753461969072) (lf 109961363914776)) (node (lf 1333091880732508196) (lf 53331750363153) (lf 3293455) (lf 1335403)))) (node (node (node (node (lf 1597573) (lf 12080037940) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 5839151123) (lf 3326235)) (node (node (lf 110511187435657) (lf 125359358771296) (lf 110511187435657) (lf 110511187435657)) (lf 103366241058964) (lf 139103053766869) (lf 3408201)) (node (lf 47830433718279) (lf 21475344444) (lf 15839568036) (lf 3342703)) (node (lf 417827) (lf 1695949) (lf 68727732019293) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 14227767350) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 120960574849172) (lf 3408169)) (node (node (lf 82814444134824463330082835) (lf 16913358972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228358203) (lf 69825498701915) (lf 3424597)) (node (lf 153933305790484) (lf 55531042086981) (lf 1007723) (lf 3539325)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 69826438225983) (lf 704542))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 15101272217) (lf 3391797)) (node (lf 29139004465157) (lf 8389107757) (lf 14967062734) (lf 3211615)) (node (lf 17044376608787) (lf 1630279) (lf 69826438291503) (lf 123154966773776)) (node (lf 56628540137479) (lf 14966989007) (lf 3293443) (lf 13422362659))) (node (node (node (lf 40133852274697) (lf 13422805064) (lf 40133852274697) (lf 40133852274697)) (lf 92484965266054652776169490) (lf 68725718605853) (lf 3375425)) (node (lf 117108257235077) (lf 8523341883) (lf 9445746397716005126304) (lf 3506533)) (node (lf 88521223397525) (lf 1477220814650114056) (lf 1007667) (lf 125354526933016)) (node (lf 101716705222821) (lf 14027448521) (lf 3178773) (lf 1032227)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 1531274456545771588) (lf 3359007)) (node (node (lf 15944059559941) (lf 138553498501216) (lf 15944059559941) (lf 15944059559941)) (lf 30239992635415) (lf 139103322218709) (lf 3539273)) (node (lf 47830836371463) (lf 565315) (lf 61029808365639) (lf 3506547)) (node (lf 1351717) (lf 1695939) (lf 1711436586065559612) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 835638) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1540282755446358038) (lf 3522857)) (node (lf 15944596496403) (lf 94905178124558541550665754) (lf 53332690001951) (lf 3359063)) (node (lf 101715631349909) (lf 97926681115943859833552900) (lf 68726792429645) (lf 3441023)) (node (lf 125906229436549) (lf 14832738501) (lf 1720444884026638398) (lf 876574))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 6376087635) (lf 3522869)) (node (lf 83417800140907063963435012) (lf 68723570810909) (lf 193520556818524) (lf 3408225)) (node (lf 10404369013426501156891) (lf 47833655336967) (lf 131407344681134) (lf 85772107743256)) (node (lf 96218610196615) (lf 16040845519) (lf 3416479) (lf 704547))) (node (node (node (lf 79791760533807327459983364) (lf 14227914836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538661720085) (lf 68725987057741) (lf 3506497)) (node (lf 117110136348821) (lf 8523341871) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 10551816850382935736334) (lf 972891882211819716) (lf 1666398938913718322) (lf 138548666662936)) (node (lf 828759099802173604) (lf 15101206733) (lf 3277079) (lf 11274838056)))) (node (node (node (node (lf 1409359877) (lf 12080431156) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 1531274456545656852) (lf 3178789)) (node (node (lf 113809185431687) (lf 15772450916) (lf 113809185431687) (lf 113809185431687)) (lf 1396146124410372118) (lf 139103322218653) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 1614019) (lf 1612349146651181094) (lf 3187075)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 141304224522429) (lf 1335326))) (node (node (node (lf 2617319431) (lf 1032246) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 123709622493385) (lf 3309867)) (node (lf 46731190509587) (lf 4094124085) (lf 69825364451415) (lf 3490135)) (node (lf 119309428072601) (lf 117111478853765) (lf 13429788191944845393964) (lf 83572547584016)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 17249050849) (lf 11274616867))) (node (node (node (lf 22541666164743) (lf 116561655005256) (lf 22541666164743) (lf 22541666164743)) (lf 11879686289) (lf 14967070875) (lf 3473719)) (node (lf 117108257235091) (lf 139100906021021) (lf 123710025212065) (lf 3539297)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 140753462198480) (lf 92369177608216)) (node (lf 22542605918217) (lf 53331750412305) (lf 3547567) (lf 15301640227))) (node (node (node (lf 92919001325703) (lf 14228111444) (lf 92919001325703) (lf 92919001325703)) (lf 1387141674136010772) (lf 51132995575837) (lf 3227973)) (node (lf 1237015) (lf 69823216672815) (lf 59930162274341) (lf 3178861)) (node (lf 88521223381137) (lf 972891882211819656) (lf 17181638840) (lf 10940022812)) (node (lf 828759099802157192) (lf 123709085524113) (lf 3424537) (lf 11274993704))))) (node (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 876603) (lf 6107603027) (lf 3244315)) (node (node (lf 92919001325701) (lf 1925206) (lf 92919001325701) (lf 92919001325701)) (lf 103366442524836) (lf 123709890978005) (lf 3227975)) (node (lf 30238650343447) (lf 4228358193) (lf 1603340847750348836) (lf 3244399)) (node (lf 123156108116112) (lf 745551) (lf 8523833403) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 548918) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 120960776315076) (lf 3309863)) (node (node (lf 1543675923) (lf 16912449638) (lf 1543675923) (lf 1543675923)) (lf 12416622745) (lf 9298167940976811278492) (lf 3342673)) (node (lf 13745439023113) (lf 55531042054213) (lf 893035) (lf 3441021)) (node (lf 55528894275589) (lf 6241755205) (lf 139104060407996) (lf 1597470))) (node (node (node (lf 4764917767) (lf 704579) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 14564368537) (lf 3227955)) (node (lf 29138736029701) (lf 4094074909) (lf 69825364418591) (lf 3178845)) (node (lf 7969822190145161576584) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 109960827043856)) (node (lf 56628540153895) (lf 7449731143) (lf 3227907) (lf 1335350))) (node (node (node (lf 40133852209157) (lf 13422649416) (lf 40133852209157) (lf 40133852209157)) (lf 3557187603) (lf 53332555816989) (lf 3244349)) (node (lf 99516339658901) (lf 1135011022429847708) (lf 141302345375905) (lf 3391845)) (node (lf 10478164980977407000588) (lf 40136939708425) (lf 140753327751344) (lf 116558433779736)) (node (lf 1333088032240467976) (lf 12396576851988690042896) (lf 3358995) (lf 1925283)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 6107586579) (lf 3391773)) (node (node (lf 110512261177481) (lf 15033221216) (lf 110512261177481) (lf 110512261177481)) (lf 846777897163456660) (lf 121510733455517) (lf 3424585)) (node (lf 47832447000599) (lf 175926021685296) (lf 15369535652) (lf 3482023)) (node (lf 811043) (lf 1679555) (lf 68726792364093) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 704566) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 990910679573102740) (lf 3424553)) (node (node (lf 10403094675) (lf 1032299) (lf 10403094675) (lf 10403094675)) (lf 4094124083) (lf 53332690034719) (lf 3473749)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 1941739) (lf 3359103)) (node (lf 99517413531813) (lf 14027432133) (lf 1720444884832075870) (lf 15033171998))) (node (node (node (lf 13355786375) (lf 835651) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 14564270233) (lf 3424565)) (node (lf 46731190509573) (lf 8389107741) (lf 1843297) (lf 3318163)) (node (lf 50029859676187) (lf 47834058006599) (lf 13503516619794991923246) (lf 9664512016)) (node (lf 88858040197222780681601030) (lf 16040730831) (lf 3318163) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 14227783764) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 53332555767885) (lf 3408193)) (node (lf 117110136316053) (lf 4228309039) (lf 9445746397715736690848) (lf 3539301)) (node (lf 103914654638235) (lf 1477224663142154248) (lf 811091) (lf 10201382936)) (node (lf 97318121808009) (lf 15101206735) (lf 3227925) (lf 1335422)))) (node (node (node (node (lf 1597587) (lf 12080300084) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 1531274456545771540) (lf 3440927)) (node (node (lf 42333143965709) (lf 15033417824) (lf 42333143965709) (lf 42333143965709)) (lf 34638307581975) (lf 123709890928797) (lf 3162443)) (node (lf 47832447049751) (lf 581699) (lf 61029808365607) (lf 3539315)) (node (lf 29140078370853) (lf 1794255) (lf 14020088513050138345532) (lf 138548935098396))) (node (node (node (lf 1105927) (lf 876598) (lf 1105927) (lf 1105927)) (lf 3288719375) (lf 1540278906820018198) (lf 3162411)) (node (lf 29138736029715) (lf 12685107355) (lf 69825498701903) (lf 3408215)) (node (lf 101715094446217) (lf 117111747322053) (lf 68726792429613) (lf 3473791)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 14093884496544365527102) (lf 1925150))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 8255168603) (lf 3359031)) (node (lf 83418980732527781374738436) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3440993)) (node (lf 10404369013426366930962) (lf 56629748359175) (lf 17248919761) (lf 10200793112)) (node (lf 95668720124038) (lf 8781650092566125265038) (lf 3449251) (lf 1335382))) (node (node (node (lf 79791760605864921497911300) (lf 14227955796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387141674136125476) (lf 53332555702301) (lf 3522881)) (node (lf 117110136283269) (lf 8523341855) (lf 1876069) (lf 3457383)) (node (lf 10551960982613777399830) (lf 7969930299079227113608) (lf 2105561) (lf 10201579544)) (node (lf 792726454291169416) (lf 123709085556881) (lf 3293463) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 12080472116) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 121510599237829) (lf 3309861)) (node (node (lf 44533509398537) (lf 138553766936676) (lf 44533509398537) (lf 44533509398537)) (lf 1396149973036613654) (lf 139103053717709) (lf 3293515)) (node (lf 10201784466) (lf 1630403) (lf 1612345298024710182) (lf 3219847)) (node (lf 55528894308389) (lf 5436448837) (lf 139104127525053) (lf 11274616862))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 15101272277) (lf 3326251)) (node (lf 46732801122323) (lf 4094124061) (lf 52232909938719) (lf 3539287)) (node (lf 6789122479188201341064) (lf 125907571875973) (lf 16980484325) (lf 9663922192)) (node (lf 1368103) (lf 6376005711) (lf 2105569) (lf 11275624488))) (node (node (node (lf 40133852209159) (lf 13422477384) (lf 40133852209159) (lf 40133852209159)) (lf 11879653521) (lf 122060556427418) (lf 3506487)) (node (lf 99516339626131) (lf 103915996946589) (lf 123710025113761) (lf 3228003)) (node (lf 33537051025429) (lf 98531217821735768159698950) (lf 140753462198448) (lf 98966247473176)) (node (lf 26940786663433) (lf 53331750395977) (lf 3383707) (lf 15302156388))) (node (node (node (lf 110511187370119) (lf 15033172054) (lf 110511187370119) (lf 110511187370119)) (lf 103916265447589) (lf 68725718556701) (lf 3260741)) (node (lf 17044108140563) (lf 69823216672799) (lf 1603340847750594628) (lf 3244397)) (node (lf 123705863938201) (lf 972891882211803272) (lf 8523849851) (lf 92369446043676)) (node (lf 385069) (lf 14027399313) (lf 3473689) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 5704933395) (lf 3277083)) (node (node (lf 110512261111941) (lf 16912449622) (lf 110512261111941) (lf 110512261111941)) (lf 103366442524820) (lf 139103322218715) (lf 3342663)) (node (lf 47830836387863) (lf 175926021685296) (lf 130307497435301) (lf 3285391)) (node (lf 303139) (lf 876635) (lf 8255135803) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 1597494) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 120960776315028) (lf 3326247)) (node (node (lf 1812111379) (lf 1032294) (lf 1812111379) (lf 1812111379)) (lf 12416524441) (lf 1826911) (lf 3375445)) (node (lf 1261021641035644936) (lf 46734143692805) (lf 909419) (lf 3473789)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 1153060608667254972) (lf 13422362654))) (node (node (node (lf 4765048839) (lf 1597526) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 15101272265) (lf 3277107)) (node (lf 46730922074117) (lf 8389107765) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 7969822190145161560200) (lf 8412670170696942895236) (lf 1957999) (lf 116557896908816)) (node (lf 56627600613383) (lf 7449862223) (lf 3252619) (lf 1335363))) (node (node (node (lf 40134925950981) (lf 15772221512) (lf 40134925950981) (lf 40134925950981)) (lf 3959873587) (lf 68725718605909) (lf 3277117)) (node (lf 117108525703317) (lf 4228341815) (lf 9445746397716005191888) (lf 3424613)) (node (lf 10478164998020038606868) (lf 1477224663142154308) (lf 1007715) (lf 10201251864)) (node (lf 1333091880732508168) (lf 12396644407632502292496) (lf 3391763) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 1744981) (lf 3490077)) (node (node (lf 110512261243017) (lf 15033262176) (lf 110512261243017) (lf 110512261243017)) (lf 34638307680295) (lf 139103053766813) (lf 3457353)) (node (lf 47830836371475) (lf 21475344432) (lf 129757741613220) (lf 3359091)) (node (lf 1351843) (lf 1794253) (lf 1711436586065690716) (lf 10469818396))) (node (node (node (lf 11074183301) (lf 15033172022) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 52232641372183) (lf 3457321)) (node (node (lf 84672462880915) (lf 1925246) (lf 84672462880915) (lf 84672462880915)) (lf 8254890043) (lf 53332690001999) (lf 3490133)) (node (lf 153933305790472) (lf 97926090784102505085681668) (lf 1958123) (lf 3383707)) (node (lf 99517145063557) (lf 14832771277) (lf 1720444884832075838) (lf 15301640222))) (node (node (node (lf 13355835527) (lf 1597542) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 1008925627771322520) (lf 3473717)) (node (lf 46732801187861) (lf 33538661785629) (lf 53332690051153) (lf 3342687)) (node (lf 10404224882845128286226) (lf 56630151028807) (lf 13503584176538449985582) (lf 138548129792016)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 3326211) (lf 14227767331))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 33538661834773) (lf 68725987057749) (lf 3440961)) (node (lf 99516339626117) (lf 4228309023) (lf 9445746396616225063072) (lf 3359079)) (node (lf 103914654638229) (lf 1477224663142137864) (lf 811059) (lf 10201423896)) (node (lf 101716168319113) (lf 123709085556937) (lf 3277077) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 123157382692916) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 1531270608053633044) (lf 3490079)) (node (node (lf 1171471) (lf 15301656676) (lf 1171471) (lf 1171471)) (lf 1396149973036711974) (lf 139103322218701) (lf 3195211)) (node (lf 47832446984199) (lf 680003) (lf 61029808136231) (lf 3252619)) (node (lf 24741763391493) (lf 1925327) (lf 1711436585126035516) (lf 10470015004))) (node (node (node (lf 1006706695) (lf 1925174) (lf 1006706695) (lf 1006706695)) (lf 7449485359) (lf 1540282755446259734) (lf 3244331)) (node (lf 46730922074131) (lf 104466222637210) (lf 53332689936415) (lf 3424599)) (node (lf 119307280490633) (lf 125907840344261) (lf 68726792233005) (lf 3506559)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 2105597) (lf 16912449566))) (node (node (node (lf 1122313) (lf 1032259) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 193520556818512) (lf 3490145)) (node (lf 10404369013426501148690) (lf 56630687948871) (lf 17248919729) (lf 10200834072)) (node (lf 1384489) (lf 1712209) (lf 3482023) (lf 15033172003))) (node (node (node (lf 84122371432583) (lf 15772319828) (lf 84122371432583) (lf 84122371432583)) (lf 1387141674136125460) (lf 68725987057693) (lf 3547567)) (node (lf 6641530511650192507012) (lf 69823216705591) (lf 59930162520101) (lf 3506535)) (node (lf 10551960982613777399822) (lf 936859236700815496) (lf 2105529) (lf 10469228572)) (node (lf 828755251310133384) (lf 14027432081) (lf 3375385) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 15772057652) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 121510599237781) (lf 3326245)) (node (node (lf 97317584773257) (lf 15301853284) (lf 97317584773257) (lf 97317584773257)) (lf 11437260579116744491030) (lf 121510330736797) (lf 3342667)) (node (lf 10201784454) (lf 1613893) (lf 1612349146650951718) (lf 3375485)) (node (lf 55528088969221) (lf 6241787981) (lf 140754468831452) (lf 12080021534))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (lf 7449468943) (lf 123709622493337) (lf 3178801)) (node (lf 15944596496389) (lf 8389107771) (lf 69825364451359) (lf 3359067)) (node (lf 7969714099905612644488) (lf 125908377247941) (lf 16980484301) (lf 9663963152)) (node (lf 30239724216359) (lf 7449747535) (lf 3162371) (lf 12080021539))) (node (node (node (lf 40134925950983) (lf 123158724870216) (lf 40134925950983) (lf 40134925950983)) (lf 797232803100295312) (lf 1810525) (lf 3522871)) (node (lf 117108525670547) (lf 139100905971885) (lf 123709890961569) (lf 3309923)) (node (lf 51129237069845) (lf 113812943986823) (lf 130857723101360) (lf 10200989720)) (node (lf 26940786647049) (lf 44535388905489) (lf 3178761) (lf 835619))) (node (node (node (lf 110512261111943) (lf 15301640278) (lf 110512261111943) (lf 110512261111943)) (lf 103916265447573) (lf 68725718491165) (lf 3293509)) (node (lf 30238247673875) (lf 69823216607263) (lf 1603340847750594596) (lf 3309933)) (node (lf 123705863938193) (lf 647245) (lf 8389615707) (lf 98966515908636)) (node (lf 483373) (lf 15101206673) (lf 3490073) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10c2459c2ef0615 0x12bc21848b586a2 0x1c6436a48b786ae 0x22ee26988b98bf6) (w 0x22f607781af0519 0xbf445fc57d0b61 0x230e20184329183 0x23162c785690825)) (q (w 0x1b92463c5690b61 0x1acc21b48c98e46 0x4bc465c5f70bba 0x9da467c4b3119b) (w 0x1aca468c2610192 0x235634488d38e5e 0x197428e856f0535 0x1aec2eb85d90dea))) (q (q (w 0xd440e284370d72 0x235e39786548baf 0x4ac14c88d98bee 0x230246dc0c904c2) (w 0x1c8c39048dd8972 0x163c470c6d311bf 0x238e299847309a6 0x239602d80630005)) (q (w 0x81c17d81bf052d 0x171c30d86370352 0xc2df85c50b82 0x23a6086812a91cf) (w 0x109c29e80310689 0x562475c59f084a 0x17da056c16b015a 0x5ae219815991a6)))) (q (q (q (w 0x23b62d8856b0531 0x17542ec87330cba 0x10ca477c6b70d76 0x98414c48f18ae2) (w 0x100c20a48f3822a 0x23de397872c91eb 0x164c2d888f98e3e 0x10d247dc57d098a)) (q (w 0x10ca47ec403022a 0x100c08a84c511de 0x3d419d842891ff 0xb1406082769203) (w 0x14f443849038ae2 0x113442d490590f2 0x11043b24907888a 0x217a483c9070ec6))) (q (q (w 0x1da2484c44d0896 0x242e4848763088e 0x109a306c7230c19 0x1cbc353490d81da) (w 0x19b2488c6b3121f 0x14f42cf49138e46 0x245e38e8696922b 0x1cb448cc72f0da1)) (q (w 0x105a48ec4d71237 0x1c3c2b9491f9222 0x1c64326470f8bba 0x1bd438686b89243) (w 0x249646b86489247 0x1aa2493c56d0a01 0x24ae36989298e46 0x1b5a48cc9190d65))))) (q (q (q (q (w 0x24be339892d8db2 0xc1c498c9130c95 0x24d649684d49267 0x16b249bc7190d55) (w 0xcd421249398ad2 0xa9415387ee9277 0x6c444d8218927b 0x16c249fc18f035a)) (q (w 0xa8c2bd494185e2 0x2516397866a9287 0x4624a3c3f906f5 0x235c33545f18be2) (w 0x252e18782971293 0x25363bf80ed0f0d 0x10b24a7c44d1021 0x195414b4951866a))) (q (q (w 0x25561fc84ee92a7 0x1fba4abc26104f1 0x169a4acc7f901da 0x17342fa495b8a7a) (w 0x17d64a4830e8b9b 0x21ea307c5d90c1d 0x1a724aec82301da 0x81c1c4863b0d9a)) (q (w 0x258615c85a292bf 0x18f610385d10c79 0x14024b1c8c70861 0xb842d149658ade) (w 0x394073881292cf 0x1284213494d929a 0xde41d6837a92d3 0x25b6391864a92d7)))) (q (q (q (w 0x25be251853f0b4d 0x1abc4b8c6d90ca1 0x105c4bac27912e7 0x21724bcc26112ef) (w 0x1c34356497b889a 0x140420b897d8dd2 0x2606170828692ff 0x2514396498381e6)) (q (w 0x26164988310928b 0x1dca4c3c6d90d5d 0x5f43d6498988de 0x63c0c881f69317) (w 0x263e29885a6931b 0x1b8c4c8c72f0ddd 0x26562c185b09327 0x168a4cbc9930a39))) (q (q (w 0x18ec103499988be 0x266e24d89668c77 0x156a4cec3d10aa5 0xecc1cd499f876a) (w 0x13b427783cf08b2 0x2686463843288b3 0x1e963cd87a5002d 0xa6a4d1c9490615)) (q (w 0x1c924d2c5dd0caa 0x1c6439249219242 0x26a64908592934f 0xc424a8c49f12a1) (w 0x23e44a049ab848e 0x235c38f49ad8afa 0x15f41788593052e 0x1d941528812935f)))))) (q (q (q (q (q (w 0x1d7c152880a9027 0x26ce17882969363 0xa5a4dac66b0615 0x26e617889b79346) (w 0xc2c489c9130e41 0x18b438c866e9377 0x26fe17787a8937b 0x9d24e0c3390a19)) (q (w 0x15c413b49a99352 0xe2448b87029387 0x1aec4b149c58a9a 0x19742ea85d90e66) (w 0xbc425882970cb2 0x1ade38c86b692c7 0x272621889c78e66 0x258c2b585711282))) (q (q (w 0xbd418749638962 0x1a3638c868c9397 0x273e1b689cd8daa 0x1c6432c49d189ae) (w 0xa5c4e9c7330cb3 0x4543aa49d58b62 0x276638b85c493af 0x7ea4edc0030c6e)) (q (w 0xb7c10c49dd845a 0x18b638c862c85bf 0x1a6216fc2d905bd 0x27661c4800313b2) (w 0x164a4efc5310b21 0x98413a49e191c2 0x279638b869893c7 0x10c24f3c56709fd)))) (q (q (q (w 0x1c8c34549e98962 0xbc44a549eb8d52 0x254e2ee89529297 0xbc418749ed8da2) (w 0x150e2a1850a93df 0xa5a4f8c56f052d 0xb8c10c49f384c2 0x67428042e385b6)) (q (w 0x27de48d85b093eb 0x27e617a84b909ae 0x7ea2e7c5d10b9d 0xa8c0d8850b0aae) (w 0x104c2b684fc8ba3 0x1b962e986a90dca 0x1aea4fdc8d30e3d 0x27fe32e89fd8db2))) (q (q (w 0x11bc500c6d109a5 0x177435984309407 0x28162018a039406 0x78a503c0dd050d) (w 0x17745004a09833a 0x282e2188a018d66 0x27ca501c4b11405 0xbc44ea4a0d85e2)) (q (w 0x11c40678414941f 0x238647084d89423 0x284e269892f0615 0x234250ac65d0539) (w 0xb1c13b4a17858e 0x286e20184309433 0xc2a50ec9bb0b25 0x287e13b89319262))))) (q (q (q (q (w 0x156a4f0c9e109a5 0x10da113c563044e 0x89c2a24a2193fe 0x244c2c842278ab6) (w 0x289616383111447 0x289e13082c71371 0x10dc514c9ff0535 0x233a515c10d04c2)) (q (w 0x1b6434848cf820e 0x1802516c6310d23 0xc9420946018bb6 0x28c649b8724945f) (w 0x14c418f858f0836 0x1052519c50b0a1a 0x1c9435785930ad2 0x193432885d50bb2))) (q (q (w 0x171c2e280028bb3 0x175435584148c9b 0x9dc39285710bab 0x4c2355c5d90b26) (w 0x28de2e98a358bf2 0x100c20a891113d1 0x1006200855a9473 0x1aaa45dc8bb0261)) (q (w 0xf5c2ad4a3b858e 0x158c1d88544947b 0x1bc09843b18aba 0x12c450089e8947f) (w 0x28162588a049483 0xdaa521c069025d 0xc9440c4a4580de 0x32451d4a479022)))) (q (q (q (w 0x20c419288289477 0x292e1d3858e9493 0x197a319c5db0c65 0x3244ab465f8bb6) (w 0x176e2ed865292af 0x163a329c9db040d 0x273426c49db8a62 0x17662ec8276949b)) (q (w 0xb1c0648a4f8ad6 0x29462378a3b9476 0x105231bc637040d 0x159c27e4a539462) (w 0x1a6634c838894ab 0xb7616e82d70431 0x164a52bc3e30ea1 0x1c842098a598ad2))) (q (q (w 0x22c252dc5d30d52 0x15c0984a5d8b6e 0x298629e850a94bf 0x298e32587230bf1) (w 0x18aa532c8c90d15 0x8a41434a679192 0x29ae49289b294d3 0x158a536c0c904f1)) (q (w 0x1c343474a6f8b6e 0x105a538c5fd0d1f 0x15ac4a04a7393d6 0x177432a872d1366) (w 0x195626b86d10bbb 0x1d0253ac66f061d 0x105a3a0c06f00d6 0x41414e4a77863e))))))) (q (q (q (q (q (q (w 0x29ee2b585b094f3 0xa7453ec8d9025d 0x2a0649485f894ff 0x16fe2e085bf0005) (w 0x10522e0c2fd14f1 0x4ba541c5d30d52 0x234c3244a858bee 0x2a26386862e950f)) (q (w 0x56421a4a8b8bfa 0x2a36201810d11d2 0x10d2547c47109a5 0x176c5364a919452) (w 0x2a4e540812a94db 0x4240974a95882a 0x17144728003152f 0x162452e45c58b8e))) (q (q (w 0x17ee38c85fa8b8f 0x2a6609588e58cde 0x2c40954a9b861e 0x2a7e177829c953b) (w 0x2a8608681050f55 0x1e02551c40313d1 0x41c3d04aa588e2 0x2aa60328130954f)) (q (w 0x109a555c057025d 0x1e82556c0b108be 0xd042864aaf85ea 0x2ace2b884349563) (w 0x2ad618888e5025d 0x2ade2be82f11439 0x4c255cc2c70b21 0x6740f24abb818a)))) (q (q (q (w 0x2afe4d189f2957b 0x9dc560c56b0b25 0x174e2e9864b0e42 0x180a325c66d0615) (w 0xb1c55f46038e36 0x17fc4b882768e43 0x135a55fc12b12e3 0x4ba561c4371232)) (q (w 0x12c44044a7194e2 0x11c45204ac58ff6 0x1b643758504958f 0x2b2e2db88789593) (w 0x23fa566c72f0c51 0xbbc3dc4acf85fa 0x2b4e153857a95a3 0x176616980cf0bb1))) (q (q (w 0x9d256ac2ef13e5 0x2b5e16389319262 0x16c2500ca01086d 0xb4c4f04ad985ea) (w 0x98417789b695b7 0xe2448b86ca936f 0xa9c0478146922f 0x19cc1884add889a)) (q (w 0x1b5e26c86d70db2 0x10d256fc2510621 0x2b8e14f8ae193fe 0xa72572c1150f51) (w 0x15f44a04ae79346 0x9da575c4b115d3 0x252414e4aed924a 0x28dc3544aef861e))))) (q (q (q (q (w 0x1c342fe8130946f 0xed42854af18c5e 0x28b41b54af38a1a 0x2bd618f842c945b) (w 0x2a3257bc4950f2d 0x28c42094af98186 0x78a57dc3250b2e 0x17f40974afd8c66)) (q (w 0x18be0f3862f0e1a 0x1eb254cca990621 0x11f42ec4aff85de 0x2c0639786e28bb3) (w 0x13fa56cc4c515b1 0x164a581c2790ade 0x33c23e88f51462 0x29f453c4b0585a6))) (q (q (w 0x2c1e1788a7d820a 0x16d2584c06f03cd 0x10da585c5190ace 0x1462586c351098a) (w 0x1e02587c4350ada 0x124c2124b118186 0x2c5623e84149627 0xdba58bc7190e65)) (q (w 0x269c37349eb93d6 0x4a258cc591134f 0x294c2c941298c02 0x2c6e2be8a5388fa) (w 0x257a58ec7230de1 0x147258fc5490a96 0x23541b54b218ada 0x23d4488843491ab)))) (q (q (q (w 0x2302591c40306a2 0x15c421c48c1898a 0x2c9632d86b9053e 0x15bc36c86f70a39) (w 0x1aee21a8ae30d76 0xbf408a84c51649 0x1b9e38c86e6964b 0x13f2593c6d90dd5)) (q (w 0x14c42d04b2992fa 0x2c5e58b86f29657 0x2cb61eb84a709d9 0x1bd2396c90f0e59) (w 0x2c7435446f58e1a 0x100c52384168d53 0x2b34377490f86c6 0x22c426287b68ddf))) (q (q (w 0x2b243574acd910e 0x14144d385948d5f 0x1ba638686e89593 0x10d2386c5bd0af5) (w 0xd2c28e4b1d9642 0x2cc64e388c2965f 0x2202599c53d0b41 0x1aca59ac8730806)) (q (w 0xc9421a85011602 0x2302359c4f106a2 0x230608a84c51662 0x16ba580c0ed0851) (w 0xfe42b14b318e62 0x173e2e78002966f 0x21ac20183510d75 0x2ce641d887b1112)))))) (q (q (q (q (q (w 0xb9247dc2f511f5 0x25142d94b3b8422 0x2cfe278851a967b 0x482534ca690511) (w 0xdaa090c007000a 0x19dc33a4b4194e6 0x1472186c30d0ceb 0x10ca5a1c35109e2)) (q (w 0x2d162628ad9138e 0x15f42c94b478afa 0x2c9e59385fe9693 0x47608f800d0239) (w 0x1bca08fcb170b65 0x124c21346f38e32 0x2d2e0678b148e33 0x104a30cc6770c31))) (q (q (w 0x15f42d746af8d5e 0x2d3e223857a969b 0x1e025a8c57d15b1 0x1e3a5a9c839059a) (w 0x1e125aac8a5059a 0x19ea5abc869059a 0x2796198838913ca 0x2d663db81151071)) (q (w 0x2d6e3d881151065 0x2d7643483251139 0x154a5afc4c5117d 0xc741b045538a5e) (w 0xd2618d834886c3 0xd121a1c31b0685 0xc6c1a343458636 0x7560c881d4868f)))) (q (q (q (w 0x6da2a2c52d0a89 0x63c0da41b7831e 0x6e60c781b8836b 0x26720ddc18f0375) (w 0x16f45a7499d8a5e 0x14ee292853a96c3 0x73229cc5250a71 0x6240e841cd8312)) (q (w 0x73e0c481ce83a3 0xcca135c18b04d5 0xc4c19843338626 0xd7618a835c8663) (w 0x69a1adc31506b5 0x149c2a741a7830e 0xcbe189832e8a9f 0x13ca2a6c5270a99))) (q (q (w 0x61c0d444f38a52 0x6ae0c381aa8353 0x2a7a586c1071619 0xc6c22c4b63822a) (w 0x23ae1cc88ea88b3 0x2c7a56dc47715b5 0x61c4734b1f8a4e 0x172e2e5800291cf)) (q (w 0xa2e1c5c30005 0x179405540038b92 0x17962f380aa8b93 0x81a055c5e90155) (w 0x18e410345e78c6a 0x17a6322826a840f 0xaca135c64704d5 0x198c15946358cc2))))) (q (q (q (q (w 0x18e634a83888567 0xe22322c6970711 0x1a741c446478d36 0xe2634f83888cc3) (w 0x115a331c6bf08ad 0x1b0c22b46958d82 0x1a5e36e84f288af 0x13ca34dc6e109e5)) (q (w 0x1c442b944f38dbe 0x1a7e38a85728d3b 0x184a2b9c7130ae5 0x1cbc2e446138e5e) (w 0x198e39786628b93 0x18d22f2c7230bc9 0x1c8c34a46358e46 0x1a76391869c8d2b))) (q (q (w 0x185a2ffc6d90bfd 0x1b6405546178db2 0x115e36c84568157 0xaca308c6770c21) (w 0x1c6c2f342b38cee 0x18e638d86388bcf 0x19122e1c71d0b85 0x1c5c2f646458e3a)) (q (w 0x188e38b86228bdb 0x1a1233bc7170cf5 0x1c5c2f4467b8e2e 0x1a1638b86968bd3) (w 0xa33ec7070cf9 0x1c1c10340038e0e 0x191e3838646840f 0x18222f1c6cd0bc5)))) (q (q (q (w 0x1b3433f46098d9a 0x172e36685ca8cff 0x187a330c6cd0cc1 0x19a4305461f8cd2) (w 0x189e33486268c17 0x5a1c9c393002d 0xc7400b431b8636 0xe361c68016863b)) (q (w 0x5a1ccc399002d 0x212c00b46698fea 0x1afe41f80168d2f 0x5a360c843002d) (w 0x216400b46c390aa 0x1b6642380168d9b 0x5a36ec827002d 0x1d8400b46df909e))) (q (q (w 0x1c1e42480168dc3 0x5a388c80f002d 0x541cd40178f06 0x1c4e3e4839a802b) (w 0xe6a005c00b0735 0x1f9438940118022 0x1a6e0c6869a8737 0x1a12279c18d09e5)) (q (w 0x1ef43344685831a 0x1a5e3ee86968cd3 0x1b0235fc7cd0d7d 0x1fa436146c18fa2) (w 0x1b363f686cc8d87 0x1b7236cc7d50db1 0x1f8436f46dd8f8a 0x1b863ac86e08dbf)))))))) (q (q (q (q (q (q (q (w 0x1c42383c7d90e0d 0x1dec00b47118f82 0x1c4e1c788ea802f 0xc1a38ac19d1605) (w 0x1c5e17788f31292 0x9d238dc19d0a09 0x194a38ec19d12ca 0x66c391c26504c6)) (q (w 0xdf2397c27b04ee 0x6da3b0c3f90672 0x1dee1448a690056 0x1c764b688c90e39) (w 0x1e0e17781150531 0x1ce43e4c65f0531 0x1f960d882888fa3 0x149410f83a712bd))) (q (q (w 0x19323fac4ff0a02 0x10cc21b840b06a6 0xbd4177883a901f 0x20fe1308782904f) (w 0x1dfa421c1af0511 0x20a2423c2c7059a 0x1c5a424c7a705de 0x2bb44794717858a)) (q (w 0x230a425c2ef04c2 0xc7c215484f91de 0x21662c2894090ab 0xcba475c02f0509) (w 0x159c2c749658cf2 0x2c0e46488df09fe 0x2d96203840513b1 0x106a5b3c0c30835)))) (q (q (q (w 0x30c5b4c1311502 0x29341b74b6b88e2 0xa340c98500949b 0x106c20980b10ada) (w 0x1aaa5b6c9291192 0x3fc32646ab949e 0x26562558994949f 0x4c20a8c0a902a1)) (q (w 0x71459f4b6f817e 0x12b625684d296e3 0x2dce097829503cd 0x194a5bac99909a1) (w 0xa5c0cf8b7784ce 0x61c0f14b7983ca 0x18045b94b7b8312 0x4242e74b738c66))) (q (q (w 0x4c409780c7016e 0x3fc05b812a96fb 0x18c02d85ce96ff 0x2df65bf8b7d1703) (w 0x26545bfc91b09a5 0xa625c1c4610956 0x18f42e7826701fe 0x67c0cc81c3037e)) (q (w 0xa625c2c1e903ce 0x2e2607f8b8784d2 0x2e065c48b811709 0x134a5c2c4610825) (w 0x2e362308b8b8956 0x79c14984f90d39 0x12b2149c12f03d2 0x3f409544ad88c2))))) (q (q (q (q (w 0x231c20a40fd816e 0x1b4c368892911ee 0x15c414c44f989a6 0x24a446b8415171f) (w 0x41409585f90bee 0xb5410386669723 0x17be00185ee840f 0x2e2401180d70212)) (q (w 0x2dcc098812f03d2 0x199e31986010cbe 0x14725b9c4651715 0x2e041c44b8b838a) (w 0x197c3198b809727 0x2e5607984269703 0x2cc2e54b978942 0x2e6e39a85ac9733))) (q (q (w 0xa5a5cec6750621 0xc941b74b9f8ad6 0x443664ba180de 0x16c25d1c8af0016) (w 0x40c09742f985f2 0x4245274ba580b6 0x2e9e037812e949f 0x4ba5d4c1050531)) (q (w 0x23dc4764bab83ba 0x2eb623784d891db 0x149429585911151 0x2ec60588426975f) (w 0x164a5d9c52b0b1d 0x2c42144bb58b02 0x8cc11b85ae976f 0xc5c18984129773)))) (q (q (q (w 0x2ef637d853a9777 0x87c5dfc5250c72 0x8c45cf8bb89783 0x18e43504bc38466) (w 0x14ea5e2c3e50d43 0x14a427f4bc7843e 0xac42f486369793 0x14bc12282de8563)) (q (w 0x15bc28e45e98322 0x8cc118829c9797 0x2f3e0cf81e4979b 0x7925d9c5251765) (w 0x165a5e8c189030e 0xcac3724bd3843a 0xafc5da4bd58a66 0x35e2f780d6976b))) (q (q (w 0x2cfa2f7c0450a39 0x4c25ebc2370462 0x2d925ecc063018e 0x2eec20a841b0656) (w 0x2f6e1e385189777 0x2942e74bdd8786 0x77c0cf8131025e 0x17be02185ee83bf)) (q (w 0x13f25efc3a1178d 0xf6434c4be189e2 0x2f1c31e870097c7 0x149c2d64be58a4a) (w 0x16142d84be78a56 0xeac27e4be985d6 0x2fb627885ee97d7 0x167a5f7c3fd06ed)))))) (q (q (q (q (q (w 0xefc2d64bf18a62 0x2f225f9c4b509ae 0xbac1854bc98a4a 0x295652a859097eb) (w 0xc6a5fbc3c109ad 0xba41854bf98066 0x15040db42e9857e 0x2a5e02d8a9697f7)) (q (w 0x1a5a5fec02303c9 0x2ffe00580150022 0x4aa5e9c21f17a5 0x2a2c0f44c018bfe) (w 0x159c5f94a8b8262 0x2fe60c78bf89807 0x1532602c1930a09 0x14a427e4c078e0a))) (q (q (w 0x16142d74c098a4a 0xe741d088c49817 0x198437f8538918b 0x303e385854c981b) (w 0x2fd2608c2cb0ca5 0x93431d4bf5857e 0x4436c4c138492 0x305644280150016)) (q (w 0x273626b89cd06dd 0x305e33588f70b61 0x306618789bd03cd 0xa5431b8bcf0c99) (w 0x2a5c09782e701fe 0x19d430086330616 0x30625e7c5930e56 0xc2a60dc1bf05da)))) (q (q (q (w 0x273c26c4c1d8cea 0x307e60b830a939f 0xbac2c28483057a 0x308631c895f0d8a) (w 0x104a5f4cbe912bd 0x19bc1854c23880a 0x2e242e24c258bf6 0xc8c32f86010d32)) (q (w 0x136452686db0652 0x18045be45c580de 0x2fa41c48c210e72 0x2e4a610c24d0492) (w 0x592316c8d70c5a 0x239409841658746 0x239647b85b28747 0x2dc259ecb3d061d))) (q (q (w 0x235c4764b93823e 0x309e187866b11db 0x7142808a6703c9 0x2a5c1ae4c2989e2) (w 0x18044c88b710cf6 0x1b6c36885ab0d32 0x293426c85c50646 0x12ac25a806f139e)) (q (w 0x17160e281e48b57 0x16d42f187090a99 0x7140df856b0132 0x5e42e082990082) (w 0x17dc30988d711ee 0x10617e8105025e 0xe742c789a709f9 0xf1428e40998a66))))) (q (q (q (q (w 0x178e0e284f116e2 0x23724d3c2fb0c75 0x2cba46ec5c113a6 0xecc1a24b2f9322) (w 0x384615c4270852 0x26ec5a44c2d800e 0xc3c0ee85c09377 0x22fa0eec6750cbe)) (q (w 0x23645c44b7f96fe 0xe243268b7d11b3 0x91c5374b7d8d32 0x2f643264c2f8a8e) (w 0x2b225d2cba501fa 0x2b260cc82cb0a6a 0x1be2618c57d13c1 0xb3450e4c338cbe))) (q (q (w 0x288c1854a1d88ee 0x12d425586609447 0x2a5c0ef81e4986b 0x77e30086331702) (w 0x1a6260dc2491835 0xa4a61bc4b50956 0x99c30086331826 0x275439c87310ae2)) (q (w 0xf6434c8583132a 0x293c2e58c370caa 0x42407f83290646 0x2de2149c2f114fe) (w 0x199c32f8633049a 0x16ac1b784750d26 0x42407f8c1b07ba 0x16ae14982f114fe)))) (q (q (q (w 0x1a4c1b58c2906b9 0x19ec52781df033e 0x12ac2d58c370712 0xbc453f8109096a) (w 0x6645bc41df8526 0x197c31988c90a02 0x275439c87310ade 0x8744af45ab8b62)) (q (w 0x16142c189b91296 0xf641ee85ab0ad6 0x42414981df0caa 0x306c1788a7f01fe) (w 0x193446c812e83bf 0x302c6094293949e 0x1a4c3448b8111ee 0x19ec2a6835d148a))) (q (q (w 0x30d461b83890e12 0x16ae25584b505e2 0x199e2c2826713a9 0x184c36a8bf702f1) (w 0x41409785f70bf6 0x17ec1288a748dab 0x41436a812f0082 0xe242bf8ac88083)) (q (w 0x31c2e585cf0c76 0x2da41ec83dd016e 0x1b56192846f149a 0x2f3a46cc4051709) (w 0x11bc36a82bf0b02 0x2f7c5d04ac99836 0x196c464868f09fa 0x18dc13382970cae))))))) (q (q (q (q (q (q (w 0x30a40cf82930dfa 0x29fc084832509e2 0x254e4a9862896f3 0x2de431b81e704ce) (w 0x30a40cf82930332 0x2de653f8109064a 0x79c5c0c9bd060d 0x2de4100824905aa)) (q (w 0x67c0cc82930cca 0x29fc08483251852 0x2f4453385008403 0x2b22149c187031a) (w 0xc9414986d503fe 0x27341ec8c2083ff 0xc94149846d0b56 0x31c5be42d583fe))) (q (q (w 0x29345b483d907ba 0xf6431646659706 0xc3c4e6866b0cde 0x199423682d50b56) (w 0xa4e19282931706 0xb5645780151745 0x16ca2d5c8e50da1 0x2324604462d8e72)) (q (w 0x1b561778a7c8ccb 0x25ba472c92f09a5 0x802497c5b705c2 0x2dac0ff8293038a) (w 0x29fa0ffc2f1064a 0x7fe0ff81090386 0x1362100c46f09a5 0x11dc269429387c2)))) (q (q (q (w 0x2736237883892df 0x29365b682b914b5 0x299e07980f5002d 0x29f62be82f11439) (w 0x2b2633588d70531 0x28745b5c30b0ad6 0x77436d4b79859a 0xbf425c804109a6)) (q (w 0x776070831c8083 0x2df617784b911d9 0xde25c2c9130621 0x299a4b5c96b0692) (w 0xbc44764a6781c2 0x29d25d1c5f711db 0xff41bd4a758bf6 0xdca03cc079179f))) (q (q (w 0xdca016c37b005a 0xbc46134bdf8692 0x302e0e28aee97ef 0x3062610c0e10851) (w 0x24ac20a4c27838a 0xa1a61dc4d31873 0x30c54148eb91d6 0x11c44b387809507)) (q (w 0xae45954c3d88be 0x134c48d85ac9657 0x13561eb84d49237 0x1eaa61fc57d0b59) (w 0xb741434c418daa 0x7144404c4381e6 0x220c42287d303be 0xbc40ff887f00de))))) (q (q (q (q (w 0x1f4c136882d1836 0x21740378883108a 0x2cf20efc88910fe 0x2eaa0ffc4b905ea) (w 0x23745be8bf70bee 0x20b43d581050972 0x109a46ec8871112 0x11042bd85a304fe)) (q (w 0x11c44b3878896fb 0x16dc22f8b7d10da 0x222402087aa96fb 0x20b40ef88dd16fa) (w 0x23ac5fd82848083 0x1a1c1ae41df8b42 0x23765eb830e86bb 0x13f2475c34f17b5))) (q (q (w 0xa625bec3230a66 0xd125d5c10505de 0x2f7426b4bfb876a 0xcc433f86fe97bb) (w 0x261c2094c1b8a72 0x13f42b48c458dd6 0x2661ce85330132 0x311e08282ef02f1)) (q (w 0x312617681c9052d 0x293c625c1cb0535 0x313631d86370b96 0x313e1df83bb0a31) (w 0x1c0c2a74bdd97ba 0xb2c127831098a3 0x12de25b84d698a7 0x106a54fc105153d)))) (q (q (q (w 0x14e262ac32d018e 0x15ea62bc5e70df6 0xf8c26b4c598882 0x3176178830a98b7) (w 0xc0a62fc0e5050d 0xd82180c3010422 0x16ec2cf4303879e 0x6da631c53d18c3)) (q (w 0x1dec0a34c658066 0x31a6518841898cf 0x10ca635c35113a1 0x24642194c6d8ad2) (w 0x15f456d491989a6 0x31be2b489e095b7 0x2462638c081028d 0x1240a34c738966))) (q (q (w 0x19e419840498282 0x23842cb46798b7e 0x31d653481b691c3 0x2c8445a4c778512) (w 0x1abe19286ae98f3 0x31ee45a8911145d 0x1b442b488d30865 0x2d9a4fcc4d713f2)) (q (w 0x27dc2694b67864a 0x31f6491851c93ef 0x31fe278832512fd 0x10ec640c3390849) (w 0x234c4c88b0e9907 0x32161fc8564961f 0x105a58bcb170b5d 0xc9420d4c879652)))))) (q (q (q (q (q (w 0x322e27884fe9913 0x118c25484091231 0xb2c5e98310991b 0x2e240e48b7697a7) (w 0x13b25bbc29d0532 0x114c20a4c8f87f2 0x62c14b4c9188a2 0x43421a4c938312)) (q (w 0x325e1308276992b 0x109a64ccc010ca1 0x2ada64dc4250062 0x16f42744c9d88fa) (w 0x3286300812a993f 0x10e2651c2ef061d 0x106a652c4c511de 0x23ba653c0c308e2))) (q (q (w 0x2a3a654c4b105e2 0x25cc13b4a8f8962 0x32b646989e89957 0x10b2657c11518e5) (w 0xc2a078c0f10676 0xc546524cb1858e 0x2d22652c115062e 0x33c13b4cb3859a)) (q (w 0x32de11681b4996b 0x10a265cc08f0285 0x12842d24cbb8672 0x2f7e0168bde8b4b) (w 0x1bb23e4c7c90d79 0x126c2d14afd95fa 0x16e44cd4cbd8b72 0x10d40ac812a997f)))) (q (q (q (w 0x330e15282869983 0x1e8e1788ca50f45 0x329a5d4c2611751 0x1c62652c66d1252) (w 0xecc2144ca7887a 0x1ba42804cc5884e 0x2b241854cc78c9e 0xc3a665c2c71993)) (q (w 0x1cdc5744ccd84a2 0x112c3864ccf93fa 0x334e17885ae99a3 0x268a5d4c2fd1751) (w 0x185c32e4cd585de 0x2eac177817519af 0xd0c2864cd9820a 0xbc414c45438a86))) (q (q (w 0x1c6266ec26119b7 0x124c2bd85a304fe 0x168413e850a99bf 0x4ba670c53d0af6) (w 0x197c4d94ce380d6 0x7144b14ce58df2 0x33a6073896899cf 0x33ae1a483eb06f9)) (q (w 0x1a723d1c7a310ad 0xce42164ced84c2 0x3ec02b813e99df 0x32ae655841699e3) (w 0x1092679c69d0cad 0x43466e4cf5875a 0x20943d1884499ef 0x209616385968f47))))) (q (q (q (q (w 0x18b267cc2c704e9 0x23c3bd462d8cbe 0x33f62bc828699f7 0xa2267fc4b11169) (w 0x256a680c50d0842 0xce41b94d0385c2 0x14460c985109a0b 0x134a683c5510ab9)) (q (w 0x32dc2844d098966 0xfe41be4cb78a1a 0x36e06d8cba9a17 0x2fc2686c17d0281) (w 0x1a725f8c4fd08be 0x3b41444d0f84e2 0x58e0b1830a9a23 0xa22689c251060d))) (q (q (w 0x51268ac1b101b2 0x33ec0a14d17811e 0x1086210850c99f7 0xd22041c08306e9) (w 0xdd61b9802d076a 0x4400580150d81 0x3a43604d1990ee 0x2943294d1b81b2)) (q (w 0xa5c624829b05ce 0x347e0d882849a3b 0xd82690c3571545 0xdcc1be83d1009a) (w 0xc421183489a47 0xd440ed836a9a4b 0x11441c44d279686 0xbec4af4d298756)))) (q (q (q (w 0xcc0da4d2b85ee 0x34b628585090452 0x732697c5b71229 0x34c628c851d0476) (w 0x34ce237857d1235 0x34d605e80d10b9d 0x1b8269bc46f14b5 0x1dc40058011002a)) (q (w 0x2be07080ae9a73 0x235c08688f10531 0x173c6944d3b91a6 0x164c13b85910046) (w 0x1c8c13b4d3d84ea 0x23c22181468e47 0x24ee248893a9a7f 0xb4413a82210b2d))) (q (q (w 0xd6a6a0c8df12da 0x12c44d04d438776 0x2f3c39f4d4585e2 0x147412880570696) (w 0x2a2437a8b7b03ca 0x1fac3ef89b30cb6 0x6340c3818b0312 0x2f3e15187bb0f86)) (q (w 0x27f446184b30f31 0x1f4c086829b0cba 0x11043eb87998f9e 0x1d5c3e18bcf088e) (w 0x2f3e0c58189054a 0x1fac3ef835112c5 0x100c64a4d478312 0x19743ab87cf13fa))))))))) (q (q (q (q (q (q (q (q (w 0x26cc1a8844b087a 0x351c3f587df0fae 0x33e26a3c18b0312 0x230a67cc1870316) (w 0x4546a4c65d13fa 0xc226a6c8f31a97 0x100c3594d4f8cd6 0x2d0c49184368d67)) (q (w 0xb344f04d5186a2 0xd2c21b4d5388ee 0x3096612812a9aab 0x233e0378351119d) (w 0x6340c483510a39 0x35662228b009aaf 0x1402421c0f51085 0x110c4804d5b864a))) (q (q (w 0x357e29884fe9abb 0x4c249cc9390865 0x16e42bd4d6180d2 0x1f2a6b1c44b054a) (w 0x1f4c2238d479a8e 0x26cc3f54d658af6 0x6240f2862911ae 0xa8c3dd81870316)) (q (w 0x359e3e185b91aca 0x32fc3e98af90ef1 0x337c1bd87cf0696 0x1f2c39f844707f6) (w 0x359c02b806f00d2 0x1f0c6b282a30f76 0xfee2dc8d630eae 0x354239fc10d0535)))) (q (q (q (w 0x6243f587df0962 0x15ec680844e99bf 0x43466f87db0362 0xd8c09182a30f86) (w 0x1f6e3e983fb0fae 0x1f2c4a184410f31 0x1f0c0c581890fb6 0x355a3ccc3fb0fae)) (q (w 0xd4450d86b90dea 0x1f7c3e787cb0962 0x15ec222844d0fd6 0xa8c3cc87570fa6) (w 0x1d5a3ccc3fb0fae 0x10dc3e7810d088a 0x355c37b89fd1546 0x230a3edc4b106a2))) (q (q (w 0x1d5c3e7810d1452 0x1f6c3e5844d0882 0x1fac3e987df0962 0x1f6e0c581890af6) (w 0x1f0c1fd87d7179e 0x26cc6ab8888979f 0x79431488d71322 0x1f7c5e787cb00de)) (q (w 0x1d5c0c3818b0312 0x1e643dd87db054a 0x16dc3e183fb0fae 0x47e08f851a87f7) (w 0x28ca3ccc3b50685 0x16f46b247db8162 0x100c34e4bcf8f86 0x1f2a66fc18d0316))))) (q (q (q (q (w 0x355c1a58057128e 0x10f43ef851d17a2 0x6342be8cdf0f9e 0xa8c3dd83fb0fce) (w 0x196c37a8a890cae 0xa943ab810d0536 0x6243e18bcf0fa6 0x1cfa0c6c7eb0316)) (q (w 0x16b239fc18b0312 0x283a5e7c57d0962 0x6243f5857d0962 0x1f5c3e987c30316) (w 0x6361fd87e7031a 0x13621fdc46f11e9 0x25b467c48f587c6 0x1f0a507c18d0f7e))) (q (q (w 0x1efc0c487eb141a 0x283e5078657031a 0x1cfa5e8c44b0af5 0x1efc0c38957124a) (w 0x11244aa473f831a 0x255615c898e8893 0x324c5bd830504e9 0x1be432f86330bb6)) (q (w 0x1efc0c3818b1aae 0xdca3efc7df031a 0x2dd418f834b07ae 0x1f5c20989630962) (w 0x1de42d1849b08be 0x9e413a80cf0572 0x19744b68929125a 0x11343f58a0d0cae)))) (q (q (q (w 0x62c0c487df0f96 0x1efc39f8757030e 0x283c3f38403031a 0x1cfc3ab82a70f76) (w 0x15ec2268d468f77 0x1f0c39f87570f76 0x1cfe50787e70b6e 0x1d5e2d184a10ef1)) (q (w 0x1de625883511455 0x9d415c82c50ead 0x1fac4d9865712da 0x61c0c581890f86) (w 0x1cfc3e7818d0f7e 0x14220c3ca0f0fce 0x2c457a4189883a 0x1f9c2db81868317))) (q (q (w 0x176c37c4187941e 0x107625085a2831b 0xc2a39fc3cb09dd 0x160c34e475785ea) (w 0x120e1cf84828f77 0x1efe1fc843b09dd 0x2fcc1dd856913d1 0x1f2e4b984148f87)) (q (w 0x1f4a3e7c9ab1909 0x1cac2c94187830e 0xc7c5db47d38afa 0x15941e685528faf) (w 0xcc1a143cd8aba 0x14fc1f985648fbf 0x13ce18c84f28fcf 0x1a6a342c3190d09)))))) (q (q (q (q (q (w 0xecc69243198632 0x1fae0768d1a8d37 0x1d8206dc44301b5 0xebc67a47618876) (w 0x263e2928d28875f 0x34424d5c2a11a29 0x122c3894a0f854a 0x28ae23c8bd48e27)) (q (w 0x27e204cc4790131 0x11e446249f98962 0xde4018896a918b 0x1184236838895eb) (w 0x27d627889f496eb 0x2dee0c380bf1731 0x10725ccc49b1a05 0x343c20b4bb785c2))) (q (q (w 0x2942f7865297ab 0x9e413a82330556 0x176c4f9829b03c6 0x714130865f0c66) (w 0x87413a4653830e 0x18cc2ed865303c6 0x78a329c1c504c2 0x7145eb823d12a6)) (q (w 0x2942e5495396e2 0x140414d80250bde 0x25b446488d704f2 0x1e8c130862b0c52) (w 0x61c0e2819d09e2 0x194c00d827897af 0x194e3d182610bb6 0xcbc2bf84070d3d)))) (q (q (q (w 0xd941d38bc70b96 0x140427f87f5003e 0x78c01e86530dda 0x19fc37d8bd703ca) (w 0x178c3d1863b0bce 0x254c27881c50a3a 0x2dc4293819d04c2 0x103434f467f830e)) (q (w 0x2d9434f440d8b0e 0x2efc33b8581065e 0x254e0c383a70d32 0x1a7c2df840512c9) (w 0x19fc4a98587081a 0x13fc1b283a7043e 0x1e8c32986ed0a02 0x78c5b885270bc6))) (q (q (w 0x71428e81e5007a 0x1a12206c18709e2 0x8f41558637163e 0x163c45f85ad0446) (w 0x1a7434a87371766 0x230c35a89fd11be 0x1e8c1348111014e 0x18da329c1870806)) (q (w 0x16b4111823d0556 0x1cdc5d9858f117e 0x10d435a89fd11be 0x17b42df8353022e) (w 0x17b60c387a30bd6 0x22fc11182ab134d 0x237c39b8bb30b1e 0x1a560c386b513fa))))) (q (q (q (q (w 0x2f9c2c782230c6d 0x1a7438787310e3e 0x61c14882ab05f6 0x34c0ae845692a7) (w 0x1a745d9826f0712 0x16c4398873711be 0xd341a8831912a6 0x172c2e786950862)) (q (w 0x1e8c08b810d0c9a 0x315a0aec1870bda 0x22fc11182ab05f6 0x237c39b8bb30b1e) (w 0x57446186b513fa 0xc9c19284030ca6 0x1c3a0aec1870642 0x44414885cf0632))) (q (q (w 0x10cc45f835306a2 0x1e8c46988f70862 0x57420a426f830e 0x9bc38f86a70b26) (w 0x5762018325064e 0xbec111863d181d 0x164c1a683510556 0x22fc2d68be70b1e)) (q (w 0x234c47b87290862 0x57420986a7130e 0x9e20aec1870806 0x27ac209426f834a) (w 0x71c02d81e48523 0x115e0c386788633 0x17b62a0825b0ac9 0xae420a897304f5)))) (q (q (q (w 0x194e2cf85a108be 0x2d0a33cc48f12cd 0x349c28046958d52 0x1ab44c8868f0dd2) (w 0x13c42018a2f0d4e 0x4b40ac8c948d53 0x254e086806f06a2 0x142428583b30fbd)) (q (w 0x2dd23efc53d1a5e 0x61c51784171a6a 0x102c080843492cb 0x331c13c496786a2) (w 0x4ac0ac88c2934f 0x27ae0868b2282b3 0x15c42c98a311629 0xab414b4b238ad6))) (q (q (w 0x27c428d4bc78556 0x14661a8851893e3 0x4340964bd789e2 0x2ffe44d8bfe98af) (w 0x324e1fc843b09cd 0x10ca62fc2a118bd 0xd5c4ec4cc78202 0x61c46184310202)) (q (w 0x191436584c893b3 0x337e1a884348d97 0x33d65a18c330535 0x104a0eec0f503b9) (w 0x173c22b838908ce 0x9a414d4cf9830e 0x292c2094d018222 0x292e46f892908f2))))))) (q (q (q (q (q (q (w 0x104c2c980251821 0x61c46f8929082a 0x16fc2f580d29823 0x86c0d540d3830e) (w 0x31c60748c708357 0x31d60768c751a21 0x340e25c84b31111 0x340c3d584b10f71)) (q (w 0x131417e89a09a07 0x1cfc2744d11822a 0x44408b80d28e7f 0xb2c2c94d15821a) (w 0x98456483089a37 0x10c08d4ac985e2 0xa7208dc299052e 0x20a692c2fd022a))) (q (q (w 0x12f421940838676 0x1a1c1ad4d29820e 0x12ec260895e8d0f 0xe7c2694d47830e) (w 0x61c58f4d5189ae 0x1cbe0c3872e963f 0x16fa3fac1870fe9 0x61c00145bf830e)) (q (w 0x170e0c385c28007 0x173a5b2c18716c9 0x61c32645cf830e 0x172e0c385ca8c9b) (w 0x18f231dc1870c75 0x61c31b463d830e 0x179e0c385e68c6f 0x2eea407c187101d)))) (q (q (q (w 0x61c5f44bbb830e 0x257e0c3895e97d3 0x304a158c1870561 0x61c1034c13830e) (w 0x2e960c38ba4840f 0x2f9206bc18701ad 0x61c5274be5830e 0x31360c38c4c949f)) (q (w 0x34725bbc18716ed 0x61c6954d1d830e 0x1c8e0c387229a57 0x34d269ec1871a79) (w 0x11143b34187830e 0x12e453d8a1e9a6b 0x18940e74d5785ea 0x191c3634d638b96))) (q (q (w 0xfc2e74d658906 0x57c05c817502ee 0xfc0bb415f8196 0x2f40c3815502ea) (w 0x182c362815f0906 0x35441df83890c72 0x184c29384d309ae 0xfe339892d0cd6)) (q (w 0x7320afc5cb0c75 0x2942f785cb0c4a 0x2f14127895e877f 0x359e69a886c8907) (w 0x355c18587a3007d 0x22fc4ca85b10b0a 0xfe25c82f50b66 0x24c26abc0c9143d))))) (q (q (q (q (w 0x6743fd4d69833a 0x23c0fd4d6b90fe 0x35be60e87389adb 0x14ea01fc2f5007e) (w 0x13c44fa84ff074e 0x16fc2ef4d71833a 0x172c30e407580ea 0x118461d4d738352)) (q (w 0x4340ac4d758952 0x2c00887069aef 0x156a6bcc891002a 0x34ca6bdc53f07e2) (w 0x173c1c44d7d8962 0x29402283bb1aff 0x230c26880250656 0x24b420a84130862))) (q (q (w 0x1ccc39b89290d6e 0x360625884030e62 0x360e251848f1a71 0xc2c18882e71825) (w 0xf641a683669b0b 0xa6c2b7851a9b0f 0x14f42b24d899322 0x36360ce82789b17)) (q (w 0x7ca6c7c53312bd 0x17626c8c1f90056 0x35ca582cb050ad6 0x35ce13a82770046) (w 0x17c2139c2730a09 0x41c0ac45f18b86 0x12bc25486989b27 0xbbc66a82989b2b)))) (q (q (q (w 0x365e1628cb499ab 0xa626ccc3211afd 0xd6a6cdc261021a 0x5721adc6990cf6) (w 0x27ca0aec57d0962 0x45c6bf467b838a 0x71453c4d9d8222 0x22fc25f8b1e94f3)) (q (w 0x88c33f44bf8b5e 0x98433d827505ee 0x18a44c888d712da 0x67431588c909fe) (w 0x2bf427f422389e2 0x367e19286a895fb 0x78a63acd5d18e9 0x173c34342238446))) (q (q (w 0x22ac2d287928d0f 0xa6c2b88c948b4b 0x3576296859e8f27 0x156a6d0c1110865) (w 0x368e44885bd07fe 0x369620980251a29 0x2fde258810d17ed 0x369e2588ca9086d)) (q (w 0x34c234847b0d31 0x24fc28540d38c9a 0x14b410b82131136 0xb1416385a4927f) (w 0xd822d2c52d0572 0x8c0d34da980a6 0xd9c2de8a3c9b57 0x366c40f893f064a)))))) (q (q (q (q (q (w 0x1af435c865f0d1e 0xd4441b82f1192a 0x1dc444288670806 0x10f4225844710ee) (w 0x228c457852d0a5e 0x36b65fb8884927f 0x22ac12e85b70801 0x22144338351140a)) (q (w 0xe5c1c8852f089a 0xe4644888a30a5a 0x91c1c88dad0ee1 0x24fc41b88771122) (w 0x231c45a4391915e 0x20da1cbc8d311ee 0x1006442877117ee 0x24fc4488391088a))) (q (q (w 0x22421c8c8af048e 0x22145fb893f8b7a 0x36be1238dad8af6 0x235c4b6826f1899) (w 0xaec16180ff0392 0x236c4a5866b0cda 0x2144291830f1aae 0x32413088a3048e)) (q (w 0xa8c285881f1136 0x226e2968daf03d6 0x169456481050f69 0x252e41b8247103e) (w 0x21dc4a582a31b59 0x91c41b82f11136 0xb9244dc8af0722 0x51c143859b02e2)))) (q (q (q (w 0x283c076890d03da 0xa9c2bd8217041a 0x2ba42608d3c83db 0x98442885230afa) (w 0x85c2db88aa842f 0x45c47b896d11be 0x2b24335866d0222 0x7b440f85a50612)) (q (w 0x91c442883705e2 0x263a0f6c2a70af6 0x2d240e58549030e 0x16bc4a082770b22) (w 0x23dc4b688df13e6 0xc24335866d11ae 0xb1c2be82f104c2 0xa2407282e4842f))) (q (q (w 0x23043da4523850a 0x20dc44285b71156 0xa9c2bd81ed10ee 0x22bc1c8889b0ee2) (w 0x7140ce822283db 0x219c045837a8447 0x2fdc1a583510ee2 0x1564448888512c6)) (q (w 0x228c123857b0b7a 0x224425886548723 0x22142ad83d707fe 0x14b429783910aee) (w 0x714109820d04be 0x7b441b88051146 0x156c22f84d48723 0x22ac36885b71aba))))) (q (q (q (q (w 0xd4445a8a0511a6 0x221443384b10806 0x14bc222844d10ee 0x91c20088a30a5a) (w 0x14b42978da30722 0x84c10681ed04be 0xafc165895e83db 0x84e2a58636841b)) (q (w 0x2c721c8c35118f1 0x22ba200c359022e 0x119c2c741ed83da 0x2f2c14b45a58afe) (w 0x201632f89910cab 0xe42428c1071199 0x251a1c8c8d31322 0xfc3da48678876))) (q (q (w 0x22464d18d9a8f6b 0x14b429781ed0ab9 0x23c43e885b29137 0x12c408682f11952) (w 0x105c19689d89297 0x263e2db889a92c7 0x109c39b845f1269 0x1114076883715d2)) (q (w 0x263c2af83d71156 0x12c4296852f03da 0x20da49ac8af110a 0x134436888f715d2) (w 0x22ac49a887708de 0x7b44c7855f07ae 0x2214258852d0a5e 0xb1c3da41ed915e)))) (q (q (q (w 0x207c457898f1156 0x7b644d893f03da 0x1892296c1bd1419 0x2752297cd310b96) (w 0x32a46d388f10a2e 0x434178894b0962 0x20dc442893f0f6b 0x226c457857d1146)) (q (w 0x7b43b8898f1156 0x1dc62318b1e83db 0x1bcc45a856d0a31 0x12c45e787330d6e) (w 0x207e20184128a33 0x20de27e8a6506cd 0x109421480e70949 0x2216472831090ef))) (q (q (w 0x23bc3e8c8f10fa1 0x228e086889b95d2 0x28c451748ab85e2 0x9d2472c58f115f) (w 0x24d6130867b124a 0x309a49fc19d04e9 0x26f40f4494b85e2 0xc9420b498f8622)) (q (w 0x26f605a8c4c9347 0xa5a518c0ff0255 0x15242d64a6584ce 0x12a42694ac9896a) (w 0x187630e81a6963b 0x2f2e19284671845 0xd4420484bb0861 0x1bee2f386fa979f)))))))) (q (q (q (q (q (q (q (w 0x2fde0cc824d03d1 0x1402350c6a107cd 0x1362611c19f065a 0xdbe1ee836f074a) (w 0xf741918beb09b1 0x1742e18640984f 0x1932626c25300ca 0x193263cc6370386)) (q (w 0x42c2e74d3d8816 0x11b426c4d578202 0xf401d87929abb 0x11c2e74793821a) (w 0xbcc175863a9b47 0x36be2018a4a9b5b 0x1e0a6d8c5670a35 0x36ce259811511e2))) (q (q (w 0x1932149c4730525 0x7644f94db5822e 0x72c20041d98612 0x8e411e851a8803) (w 0x46c00185f28473 0x17ce19289268237 0x1a5a493c0d10c99 0x10d26dbc0ef01ba)) (q (w 0x36e66ab85cf06b2 0x2fae1958beb0825 0x14ac102826b0e1d 0x27641ab8bda840b) (w 0xc32682050d32 0x8164c888d30806 0x9ae32386c70901 0x4ba323cd430861)))) (q (q (q (w 0x16425edc10b00b6 0xcac2094dbb8a6a 0x34042938d7e9b7b 0x7426dfc1c516e2) (w 0x7460f281e90462 0x2e626e0c04703c9 0x6ac0f34b998b76 0xd944f241ab83ca)) (q (w 0x10d409683c3003e 0x105c1d288c31922 0x9ea1b2c403082a 0x16ca648c19d058a) (w 0xe1c2404dc38a2e 0x15f46d78388870f 0x9ea6e2c4bb0982 0x36b26e3c2c30342))) (q (q (w 0xb2c6dd4dc997ee 0xc9c1a68d7e9b77 0x37362e78b749b97 0x169c14585311809) (w 0x2ff600d8bfc980b 0x373e29585290e1d 0x37460ca82c304f5 0xe2217cc58505f1)) (q (w 0x16cc2d883c50b06 0x161415585b09ba7 0x143e29e850e9bab 0x18e433e834d0661) (w 0xe9424086c50d8e 0x12060be84488663 0x1a621c1c383070d 0x1e321c3c47908ce))))) (q (q (q (q (w 0x1c3a31cc88b0936 0x115a2c3c6370b0e 0x19f620a8417074a 0x1b1619083531b95) (w 0xe2421a8113030d 0x2f420183210d8a 0x372e24d84808d8f 0x79201ec03d1b81)) (q (w 0xf421a80430072 0x37066d6830a807b 0x79a6ebc06d0ea1 0xb3c13d4dd980ae) (w 0x44405542cf832a 0x165c1d385388157 0xd4c02f836a9bb7 0x377e0e2851e9bbb))) (q (q (w 0x2e1a2d4c5a90e1d 0x9a42d4870f8222 0x8660f682188b53 0xec222cc1ed08b1) (w 0x7b417143b183da 0xb760f682dc85c7 0xb7a113c1ed044d 0x7b400542df83da)) (q (w 0x460f680108017 0x310a00ac1ed0029 0x2942f841ed83da 0x2c3884b878f46) (w 0x3786176863a9887 0x378e00580150db9 0x1b0a6f2c4c50ea9 0xfa416a4de7802a)))) (q (q (q (w 0x4436f43e987de 0x28ba1f7c00b002a 0xef41b34de99252 0x244466f4deb8786) (w 0x540088c429bdb 0x37be0c782889887 0x1b2a6f8c0fb0281 0x11562b3845511d6)) (q (w 0x13261bf83810991 0x23ae00580150cd1 0x9d26f9c5ef1a61 0x368c21a4df58ad6) (w 0xbbc08a8b630e1e 0x379a6d1c6cb0712 0xc226f3c00b0022 0x37de13a8d730436))) (q (q (w 0x37e615d82c30c75 0x205a6fdc2cd0ef9 0x164a6fec7690192 0xd4c21a4df59bea) (w 0x380627885009bff 0x37fa701c7830f71 0x262c3bb4e05822e 0x381e1308e029317)) (q (w 0x38263bb817b0e79 0x7e2705c2e30b45 0x41c0954e0d84ba 0x11bc22886cb1c1f) (w 0x96410c4e1188f2 0x38560fa8e1384aa 0x2e1a6ffc1131bfd 0x4400b4e1781a2)))))) (q (q (q (q (q (w 0x1d7a70cc00b002a 0x3bc3704b119622 0xdda70dc75301ba 0x68413a4e1d80fe) (w 0xe1c2094e1f8586 0x388e10d83109c43 0x378a475c01111d5 0x11c43cb4de38022)) (q (w 0x30c4c087969c4b 0xeec1c44e278162 0x135c5c68d511aae 0x2e3618a84b1018e) (w 0x277e28582b913bd 0x36620e7c23b039d 0x13143ce4d99864e 0x2dc06385ce9c53))) (q (q (w 0x105c19283649c57 0x38be71584169c5b 0x355a4efc9df0519 0x38c62338389018e) (w 0x232449484f117d5 0x33c4c5813c9c67 0x2ee4184413d8162 0x34432683869c6b)) (q (w 0x38de20b8413017a 0x38e61a888d50861 0x38ee4f981cf0b65 0x2d0a71ec4f10f75) (w 0x337a71fccdf1246 0x30c3ba4e419246 0x2d742804e438f2e 0x30c3bb4b5d913a)))) (q (q (q (w 0x30c3b447778eaa 0x2e342184e458f16 0x100c4fe892d1186 0x391e0838b46971b) (w 0x100c54784711871 0x15f41668a529873 0x39262ac81f894a7 0x243e40c8695121d)) (q (w 0x392e28e85671465 0x11f4726c8af1691 0x38147154e4f859a 0x24a46e289fd082e) (w 0x394620186570cba 0x3832729c2671a8d 0x333c4614e55811a 0x2c44bf4ccf8962))) (q (q (w 0x395e14282870326 0x100c20b8a8111d1 0x396e12a81fa9cb3 0x2c5263ecc7d1929) (w 0xffc2774a939526 0x9aa72fc5bb1cbb 0x38cc6e94e618656 0x12c46c08a410da6)) (q (w 0x100c1788a8f1706 0x2fac6e94e6388e2 0x159c2e789291192 0x29042d880cd0da6) (w 0x2a3c5c184b11b02 0x11c420182f11872 0x12c465488c28b63 0x100c6f68a2e9ccb))))) (q (q (q (q (w 0x17fc4fe83649bdb 0x399e32b865d1252 0x7ec12082df1a3d 0x6c40478d1f83ee) (w 0x39ae1788c249cd3 0xa22457c8af0b25 0x34443db4e6d81ca 0x363a688c8d311ee)) (q (w 0x8bc2bf85810a6a 0xae416e88af15f6 0x393a6c7c0e5051a 0x13c44194e6f8806) (w 0x1e8c6c781930a02 0x29343458d870f8a 0x100c51786ad0dd2 0x39bc41d4d8f88de))) (q (q (w 0x29244178d8f0f02 0x334427a88391052 0x576237815c9b1f 0x23043d388c10f5a) (w 0x39c66c78cd11cdf 0x39ce28084f1114d 0x11bc51786ad0dd2 0x21ac2018325112a)) (q (w 0x33447388e6d0326 0x574727878a9ce3 0x45c2d84e4f8806 0x217c66781111ceb) (w 0x393e3d18e4f0f0a 0x39de45782b90509 0x741b58351114d 0xe2429a861f034e)))) (q (q (q (w 0x15fc27e8b7d0a02 0x1e8c0eb8e770ace 0x100c51786ad0dd2 0x11bc526868b1b0e) (w 0x64c73941a7864a 0x28bc35686e9034e 0x100c192889508de 0xe2420085ce834f)) (q (w 0x69c435461f916e 0x363c6688e711c9e 0x21403d86c2834f 0x1adc5ac88c29c9f) (w 0x39c625889410e66 0x159c5ae8d110dc5 0x39b40c984f51ce2 0x8c68a4b5d9126))) (q (q (w 0x2d765ae88b09a23 0x24a43698a8f1161 0x2d743ca8471145e 0x363c0d388691126) (w 0x39b20d3c40319a2 0x227a5aec8310362 0x33447378e6d0362 0x392a5aec1a716ba)) (q (w 0x7dc41981bd06a2 0x1b74353807b1322 0x1f9405880e9162a 0x1e040d889ab08fa) (w 0x1ee20188291062 0x294e3c68a53113d 0x1e642854b158806 0x2c562078b150a1a))))))) (q (q (q (q (q (q (w 0x363e445815d113d 0xa2405880e91629 0x1eba58ac1a716ba 0x2c540d8889f1182) (w 0x1ee0d38b5d00f6 0x2c5607282dd0519 0x2d7622585d10af5 0x224c2388a391161)) (q (w 0x2c4452835116ba 0x90458a87950fca 0x26ac72781fb03ee 0x1fa4434889d0362) (w 0x33aa03dc1a700f6 0x1541b081a78716 0x6bc12a896b03f2 0x39462f828905ba))) (q (q (w 0x7524d5c08f131a 0xa241208af500aa 0x11340478d6d03ee 0x229c46087b095eb) (w 0xc7c4bf84f11066 0x113420184e506fa 0x223450188a696bb 0xdf418f897f09e2)) (q (w 0x11342018b5d0ab2 0xdf2501c40314a6 0x224c4bf84e5063e 0x22c44528c3909e2) (w 0x2c45018795113a 0x14c0fc8cfb028a 0xd2c0d3836100aa 0x2bd40c981af12d6)))) (q (q (q (w 0x11342bd85d11356 0x100c207807b011e 0x263472d82de80a7 0xa142db857b026e) (w 0x6c069407b8512 0x286c1b58a2f1bd6 0x1bac4698691130e 0x140408881170dc6)) (q (w 0x13c41a88c7f0d66 0x1402069c3250806 0x24ac5174137988a 0x39d20a2c471151e) (w 0x2d0a272c9190176 0x3343718991077e 0x13c463f86b30a02 0x1e8c20188330f02))) (q (q (w 0x51444643bf864a 0x34c453878f19a2 0x1e8c0eb8403077e 0x8bc17081930246) (w 0x63c029828705be 0x217c484870c828b 0x2ec1ac85ce877f 0x30e47318a0b019a)) (q (w 0x1e141df84b108e2 0x514414886310d6 0x1e8c201828705c2 0x217a05dc05300f6) (w 0x51643587851872 0xefe3c78c391119 0x5142018c7f114e 0x2ec05880e519a2))))) (q (q (q (q (w 0x1ee029807b0326 0x1e346688ac71115 0x100c14382e10177 0x51644b8351113e) (w 0xd440a280e50175 0x1ec430889f112e 0x347a03dc0530806 0x150a05dc1b1131a)) (q (w 0x1ec0d880bb010a 0x1e3203dc053081e 0x15ea0a2c88b158e 0x1ec22685438b6e) (w 0x248c5eb405380a6 0x217c0868cce80f7 0xd9c2a38a3c8ba3 0x1532484c35117ae))) (q (q (w 0x1c242d782dd045e 0x119c3308d2b0f1e 0x3254457834d08fa 0x229c3f0876d0afa) (w 0x14d429989091066 0x1e8c2018a550a62 0x32522a6c3250572 0x1dcc452870986a2)) (q (w 0x1ba4394854d1072 0x234c4c888f70d1e 0x105c35386ad130e 0x39aa2a6c403064a) (w 0x24ae05889238572 0x20a43b1886b021a 0x2c414285bd0a9a 0x2dda2a6c0530512)))) (q (q (q (w 0xd41788309043e 0x105c2c88db7064e 0x197c49488df0f1a 0x1af435a847d0cea) (w 0x15f40868cdf13d6 0x227444f876b112e 0x1e8c20188611062 0x20ca4d5c0b10572)) (q (w 0x280e41d882f19fe 0x1c263b487091119 0x11bc45389eb0ee9 0xd445514a3d82ba) (w 0x1c2451e88b1114a 0x105c35388d31406 0x21aa384c403064a 0x20a43b188690ba2))) (q (q (w 0x26ac2a687090ba3 0x14c14282890162 0x1c26069876c8a9b 0x1a1a4d5ce2b0711) (w 0x195c14c4a03808e 0x294e0868c00947b 0xe1c563c32b026d 0x31c715864d0712)) (q (w 0x17446a4b5d816e 0x8bc6b18e0506a6 0x394414e828705ba 0x1af246ac10d0806) (w 0x119c10241298252 0x29406386e308f2 0x31fc28081370216 0x1d7c41984f10d66)))))) (q (q (q (q (q (w 0x2dde19287a30806 0x1e3c17888d51155 0x2c406180b7018e 0x16bc0e7829e91ab) (w 0x14cc1c48d2b0c4e 0x14141a684bb0a6a 0x1ba47028c951186 0x15bc32f88d311ee)) (q (w 0x25fc35886a70d5a 0x229c2be88d5082e 0x2ddc384810d0d66 0x64c0c787a30806) (w 0x43435941cf864a 0x73c41c8773114a 0x1bcc20041cf8326 0x12ec3998b5d0d6e))) (q (q (w 0x151c45585af0982 0xb5c70983b105e2 0x2c406182870f0a 0x13c4434857d0806) (w 0x9a45298572853f 0xd5c25d83891b72 0x4342018c951186 0x2c7c66947098afa)) (q (w 0x13fc13384670a6a 0x232434e8737082a 0x1c2435a89fd1252 0xa7c4bf832b065a) (w 0x21ac431857d09e2 0x73c414876310d2 0x1e8c0eb84030b7a 0x6b40c9818f00a6)))) (q (q (q (w 0x3664717429f8a9a 0x130425d8dc50396 0xbc44a08b89053a 0x27f432f89290e6e) (w 0x15f466f86bd0d6a 0x1dac44f8897021a 0xa7c4308831113a 0xa7e02987a30806)) (q (w 0x14c2a681d7039d 0x73e029829f0ba2 0x21844188d8f1139 0x297a0e7c29f039e) (w 0x64c35881fb0c02 0xb6463f84171c26 0x100c65f8e571622 0x13c43af87c5064a))) (q (q (w 0x113c2a1429f9066 0xa7e207829f0a9b 0x1e3c2e8c0c31cb1 0x1c26192876d197e) (w 0x14ea46ac0b10511 0x741d085cb0dfe 0x337c1b583670222 0x884469868f1c0a)) (q (w 0x105c64386a70d5a 0x100c069819311aa 0xd4427883250b12 0x25063d180530e12) (w 0x64c49488d5082d 0x43464a86b30d6a 0x100c38483511282 0xa7c2a6832500a6))))) (q (q (q (q (w 0xa7e0e78053081e 0x1c260618cbf0f09 0xe2446b85a90b9d 0x114426085f706b2) (w 0x35dc4748a8d152a 0x16a6196810d0806 0x32fc3c285d10656 0x1c2443184f110d6)) (q (w 0x235c4698da291ab 0x2a542fb835708d2 0x100c4748d77151a 0x1e8c46a4469821a) (w 0xa7c3b1854d1052 0xa7e0e78053081e 0x23560618cbf0f19 0x4342dc89230b45))) (q (q (w 0x32fc234878c91d3 0x117c1d2832711d2 0x24a426689eb082e 0x43444b8cdf0d6a) (w 0x1dac2a688d50806 0x73c14f88611062 0x73e02987a3081e 0x143428580310f31)) (q (w 0xa7e0d880318512 0x2d840e7c40f039e 0xd640e586ba874b 0x1a1c1968a4c88d3) (w 0x281457483c50e62 0x45c08884b108de 0x2ed460847999afa 0x15f4574873111be)))) (q (q (q (w 0x44408b87990a96 0x100c66784b11afa 0x1d7c0e783630f46 0x1da43b9846f0ed6) (w 0x14c3ba83a500a6 0x100c23884e48f33 0x26043a944e58962 0x387246ac0b109ca)) (q (w 0x386c474c35f07d6 0x19e414383491a72 0xb8445e85b7125e 0x2354491cc390ea6) (w 0x1e643ba876b081e 0x14c3d1875f0ed2 0x22fa3ccc3a5039e 0x23dc608894185e6))) (q (q (w 0x1b440858101057e 0x80448c89e10da6 0x12c42be846f0806 0x1e8c41c882f149b) (w 0x2dde16e828694bf 0x173c529865d1711 0xbc447f87ac9803 0x297c0868e6511ff)) (q (w 0x20ec52fc799074a 0x193417384689823 0x14d42998d9512be 0x264430f4c45895e) (w 0x238438f809911a6 0x13c423784030b2e 0x257c0c98ac68133 0xae415f82cb051a)))))))))) (q (q (q (q (q (w 0x12bc6468c450132 0x13c4201846f1232 0x172c30e8b5c8133 0x2640fe82ed08d2) (w 0x31c05b80b109e2 0x11bc48c84af191a 0x75c453810d0806 0x297c44a8c110f46)) (q (w 0x31cc3d783a50f32 0x3044086840308de 0x1e641d28a5f112a 0x11a61ab8ac28133) (w 0x26652f80991161 0x12cc3db846f1529 0x100c04c861d9aee 0x4341d28a5f112a))) (q (q (w 0x391204cc7991822 0x2c4252fc0b11302 0x3992563c0b11302 0x297c5638b5d821a) (w 0xcac1d58c8694bf 0x9ac2d485d09823 0x100c44684f11822 0x12ec54a888b0b12)) (q (w 0x434178884f0982 0x16a63d18403105e 0xddc313834b1a61 0x2f7418f83d716ea) (w 0x1bd4368841709ae 0x1ad435c88d31252 0x321c0d18bbe86ef 0x34844ec832d12fe)))) (q (q (q (w 0x35d4258846d06ee 0x30ec0d1c4f10806 0x1b7401a807f1066 0x1e0417088bd140e) (w 0x75c20188311872 0x35dc25885890f46 0xdde52f85a90962 0x9a42e482e702a5)) (q (w 0x1b3401a864d1802 0x182c17088bd140e 0xcb45ba87971b2a 0x12bc2fb847108da) (w 0x2a5472c8d750966 0x4347138d770256 0xddc44f883b112a 0x1e6404c87a30806))) (q (q (w 0x2660e78053074a 0x237c20a80b113bd 0x12c445f87311252 0x11bc20182f10afa) (w 0x1d7c3b987690eea 0xa121bbcb610362 0x1fc0fb81d305ba 0x1e2c06e80ef0e0e)) (q (w 0x20bc3ec810d1526 0x3be05884031126 0x1e8c41c8a4d1075 0x6c45b087e501de) (w 0xe94086861c874b 0x6c4201837701de 0x14c3f280b116c2 0x2d3a077c099039e))))) (q (q (q (w 0x11c450943778b72 0x386c17887690962 0x1dd414287e50572 0xa121d2c1b10ebe) (w 0x225408687e51256 0x1e022d4c1b1105e 0x1e5a2e4c6dd01ba 0x43473286cd01ba)) (q (w 0x24c22b40dd8b92 0x24a40b4841b012a 0x1b6c369810b0c22 0x1d0c2588a8f1232) (w 0x11c43d184031076 0x32bc73287b88127 0xa1415c8093021a 0x56c23880f90146))) (q (q (w 0x2c4201840f01ba 0xddc1d285a90fca 0x2ec03f8087011a 0x26427a81b101de) (w 0x14e02981cf06c6 0x1e7a049cb290825 0x2564058823159e 0x361c5ba405380a6)) (w 0x173c494868f145e 0x38e400e86b50d72 0x26620180d3116a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(22,972891882211819653),(24,8449563658843489476772),(30,103374078441400680801665031),(31,572010483016966175),(32,8412530502476195242009),(36,7969822190145161560199),(41,6789162985742096048180),(58,178283314408939000453610389508),(60,972888033719361671),(61,12654961887155390701641),(65,65289853509024612403519621),(73,32644723813301223768604740),(74,98961885667380),(76,649855192304293958194313976330793541261914214946624913414),(85,1062178850868946647605405974547),(86,102265387180181),(87,959366236768223379),(93,9335083926778918805640),(105,144296839433662436528356027766922681810968),(107,207993875794555023565875363844),(109,1031441426146336915),(120,8117540287063193264261),(126,1261054626988498963),(141,421964425521710937570674693505602948218884),(142,1245335),(143,38387453520385336395939878),(144,1237125),(148,1544748417559986184),(155,30528992921485734199197732),(158,3732342222063664866699353446924309),(162,4624944033922973595396185338298438),(168,10404368998033204142103),(172,3468379745755899019284),(174,38388006895679902000422967),(175,262463237744553761983627837444),(177,1441203012210237461),(178,85837127758382136922685460),(181,1265563178176757782),(195,15089819494550180372486),(196,1062975420973654229),(197,990910679572062229),(198,2941237),(209,82693434270679236586377632358061690330212602214084653693972676614),(211,68916741666350639430566020),(212,10773348923201055662084),(213,732948758531360015135107252228),(218,810742502202318980),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(230,10846928735012546469894),(232,732949363068065805943653335046),(234,11678310534),(236,792375319181330021054232731685),(238,7859209291242790887558),(239,77380587534761645697310888),(246,7859141737249185743005),(255,572017632325533727),(256,1585335794821480533),(258,309052699733092755996385035154167713193690406538231812),(259,307041168527758110209454997532),(262,309517049676330112222436499502),(265,119688342114800850189107244),(267,314474552710761668426156384304),(268,102266259734690),(273,38387195256937462955900969),(275,9445868003702574022860),(284,1612345298024652847),(309,2515281263158786803703400460992540),(311,11363649242107861958661),(313,107598382897322867665838101),(328,27808430166968156451012616),(329,1585335794821341201),(335,8449563658843489476777),(344,262462330902642123870004674578),(345,130870721258093759498174490),(359,11363433064927097757716),(362,119860593524862),(366,851279847053607069),(367,1139514621721690274),(369,1139514621251829917),(372,175930249535519),(380,1720444882952609823),(384,191),(385,14966907014),(390,238048428654640),(396,10920936384940078211079),(397,887298196832829572),(398,896305396087570564),(407,11953868503918762827780),(408,1382790498649770401601173323471359296974061572),(409,11953940565911115702276),(417,954875284611965060),(418,1026932878649892996),(419,1026937276696404100),(420,1026937276964839556),(429,2150187984958800258232302042628102),(430,15053002578593220976646),(432,13826056326),(434,465562775817001839479646700767038520082452),(439,12987985061900783788040),(442,71637267500358471861739718),(443,139103322054840),(449,12839492380485957165084),(451,119688268305299409180672066),(452,15053020595190753755202),(454,923326993851793540),(456,15237474527328594370598),(457,932334193106534532),(459,124826276812127629019258942),(460,986377388634980484),(461,119860593524899),(465,176473294143496),(466,38053695094711079422088062148153090072),(471,118761551700173),(472,9445868003702573760684),(479,67705601854583464771887124),(486,140753327489198),(500,1013429776953188478),(503,119860593524838),(509,12544348973408069525524),(512,13209409044479287418887),(518,59488956659663841706005026728650768388),(526,1153060607123488925),(528,1031443625974988949),(548,9445746396615218036889),(554,487305287266716347775416693389886440882206),(556,77379554463061318557016224),(564,31133418946813199999688726),(576,9445746396615218012313),(577,17614096561584327188257083268694155310),(598,1585320401255964703),(603,1585320400517718047),(607,519972560685230346670207241320874834755615),(612,12913288357932668919838),(618,1585381974309847132),(626,21103644618596734156301656859059920917),(633,222108194734179),(636,38386973864503724162400276),(647,139103590449316),(648,129757741613093),(652,38388006954235494054682697),(657,76169189653278906742243481),(662,1396207702229049397),(663,59485042142221567771490256506192969732),(668,1639370194458083372),(669,1639378441399271468),(673,16980312248),(674,1135037413527748780),(678,9335061424175219933336),(679,1648386740299874350),(681,16040706222),(697,1927607717301207090),(707,8377615646859404097766704512614444),(722,1711436585126027349),(725,1589840494832894014),(728,172881056715544446208423172989418872127494),(735,1751936540138848260),(736,11437553313091718209561),(737,1769950938648330244),(738,10920936392636995239944),(739,17249050750),(741,1823994134176776196),(742,3318039),(743,1842008532686258180),(744,3210116312180875042841),(745,15385147558008749203476),(746,1896066026362781716),(747,31133308234815862091358230),(748,562996686222671901),(749,3547445),(750,1860056471401062438),(753,13208332683068297371689),(754,126033542186047456325828627),(755,1751958533056086060),(756,1139542110049312935),(758,1153060606787821713),(759,1612345298024325127),(760,163424406791147737239764647940),(761,13134536690778379984932),(762,20871364656),(765,3449113),(767,3514649),(768,3547417),(769,3186971),(772,3318043),(773,3350811),(774,3416349),(775,3514653),(777,3383583),(779,3514655),(780,3547423),(783,32704912707004740883904877098631510030087232831492),(785,3252519),(790,1400689310483333182),(791,1771072099553237975048),(793,3547433),(794,126035017979635242799349786),(795,1783483730447679532),(796,9335079443514820132892),(797,1819512527466643500),(798,1842030525603495980),(802,14499618272979467206722),(803,6937391252185562132846348513902598),(805,27917795388),(806,1787965337157812228),(809,633901773379451379886420426772),(810,108210298300744259745538086),(812,3449143),(815,3547447),(816,14942340130748496445506),(817,124826092304153396034289690),(818,229255355867204),(819,4685896367176019271718),(820,756685010740740136),(826,3547457),(827,3252549),(828,1153060607526084765),(829,11437445230550093045801),(830,56494218272293882079899336603882012676),(831,886396201694690895436865437737),(834,218259904036963),(835,252563344724350999821138575364),(838,3449161),(839,3481929),(840,3514697),(842,12581143384562709635110),(843,1026900988382969956),(844,14610298737421724516418),(845,125359158239381),(846,1878068121400131634),(847,1945622115810689074),(848,262472305868950137102397882384),(852,255046176864326375480163336233),(853,4612100396326377136148),(855,32644723786275777512284196),(857,31133566489239492302766102),(859,3449175),(861,255041945254946268964603609110),(863,900800198816596040),(864,954843394345042004),(865,1134987379439861884),(866,2150158273491421285300415744196626),(867,3813571723627890767800320986483685151341797397),(869,2555846082366163931527589801771038),(870,80273342496894),(874,247718872306884616),(875,436899746759016496),(876,80273342496854),(878,80273342496822),(879,80273342496870),(880,684627416702812184),(882,15385071001765033975876),(883,3449189),(884,3481957),(887,2941225),(889,3449191),(890,3481959),(893,1643872141999194156),(899,1008886589873487968),(900,626465669335268569740485009429),(902,15101264056),(903,1396163717401862163),(904,810728206269186100),(905,9445872496856035664072),(906,107605761626495690282967060),(907,3209981195945246973981),(908,1139534415280119956),(909,13134568224770857803817),(910,15385039458423552778281),(912,562984041973194790),(913,51177427936563469212387987540404125700),(918,3137877),(919,51177427936563469212387987541813526534),(927,9445746396616225054880),(928,756683907134595081),(939,175930383761439),(944,1031448024021803144),(952,21104030009139818081447655068085469228),(955,702645110458007573),(956,2576121064631516120094526006411289),(957,8412544059460069523593),(961,1396163716932059167),(969,103374594950219900188172295),(977,67),(978,80273342496798),(986,38387896242242555199545369),(989,15385156568508619440178),(991,9445746396616023679136),(993,945892588104301574292467490895),(996,1544768760739938326),(997,1391662868097286164),(999,11807069258436193099836),(1000,115767265224433358701256726),(1001,1945624866401779772),(1003,118761550553109),(1005,69217054376098769127833685),(1007,139103590580424),(1011,1153060607928934576),(1013,815235655193903188),(1018,59152694578462176571797440854736879652),(1026,130881457447797740938911782),(1031,983027757818548728225922727940),(1033,954864831465685016),(1039,1531274456680013892),(1042,1711436585126035509),(1043,516127),(1051,32644723813294625893433412),(1055,1396163716932083743),(1057,959367887847760005),(1059,98966516506685),(1060,13422362687),(1061,3210003715043230998548),(1063,38386863152510234679238678),(1064,3468379737509964488712),(1066,120960574455877),(1068,1720444882952609847),(1075,1013427027637223560),(1083,623989487689483388551498858649),(1090,436900847075950640),(1096,3210012724991399206937),(1101,38388006882169101574660118),(1105,38388006882169101574660121),(1109,4686035996358532849689),(1111,309521885785499995704404811836),(1113,175925887426591),(1114,12618036868861838114889),(1115,12618036870511105556559),(1116,2892057),(1117,3579091739243838603272),(1118,6936804533563372576901),(1119,1720444885033271358),(1120,4686035992510107934751),(1121,1540282755446382614),(1122,14021056788617746849869),(1123,1720444882952806462),(1124,3416421),(1125,1265563178176659478),(1126,3468379737509561810952),(1127,31133418915280303409061913),(1128,11363577188362450542617),(1129,3383639),(1130,189333885380549499045745804357815066226529011534856213),(1131,3383607),(1132,1531277205727518788),(1133,3136225745947647483926),(1134,13209309965288424849455),(1135,3416445),(1136,4612172460519632535612),(1137,4612235513113774637133),(1138,309521886043794948981476966473),(1139,28318010464902690997973752619012672195767316824068),(1140,932355636939006087),(1141,981897982156013608),(1142,1860056471401062422),(1143,12655038443398636167190),(1144,1540282755446104086),(1145,11437373172956055117855),(1146,1585320401322975249),(1147,3383679),(1148,3137917),(1149,4686035995259021262879),(1150,12617964806318856790047),(1151,8264713354956952477751),(1152,972894630990749829),(1153,1387154318519672857),(1154,1067469668241670228),(1155,119302649348120),(1156,7261914804153029003698800670875716),(1157,119303454654488),(1158,990910679572979865),(1159,4624835079179773564950567679475732),(1160,2810197),(1161,3121473),(1162,140754468774108),(1163,12950091770787864870978),(1164,3579091739247999860758),(1165,4686022494356415168604),(1166,210562987049040),(1167,1544781406935744532),(1168,3121461),(1169,189337904855780414422182846188016509000359820216434708),(1170,2548021),(1171,119989023840511190087385094),(1172,3416405),(1174,3514721),(1175,139101979713693),(1176,279256165802983460),(1177,169878707732528),(1178,31132127521588059002183716),(1179,3449173),(1180,115465033918161135642271766),(1181,1013428677710029001),(1182,101715093651496),(1183,11363649245956354228265),(1184,1720444885033271343),(1185,140751985352873),(1186,3137857),(1187,1013428676904665224),(1188,2629943),(1189,4685936895723636596744),(1190,689132662241525788),(1191,977380085454143540),(1192,7969952819276588228756),(1193,255041945254959775914255392788),(1194,1153060607592603709),(1195,11363577185613537116185),(1196,6198795141428650868776),(1197,1153060608197492924),(1198,689132665060360244),(1199,262470492037476332793191841836),(1200,140754468700221),(1201,2096708327793159494998872281430406908870143827015645691910),(1202,3791270980257251462960290220463081835398078470),(1203,12618036865012607426579),(1204,1139529467276009620),(1205,68916741666347340694356100),(1206,3416373),(1207,1585335794821480477),(1208,1265544484197122068),(1209,2793781),(1210,1535756613347213332),(1211,25692699239112873404039188),(1212,25692699239113973116993556),(1213,119307279974472),(1214,2924885),(1215,30528992889958886600376340),(1216,1139511872942481556),(1217,1139527816062607517),(1218,20737130544),(1219,3514709),(1220,9297843613625530097688),(1221,725163659088871452),(1222,101166412488840),(1223,270242368673054728),(1224,3383655),(1225,2941285),(1226,1720444883154198590),(1227,1607841698397339686),(1228,140754468438109),(1229,1153060607928737949),(1230,16040648878),(1231,1153052360450875589),(1232,115465033918152339079282710),(1233,12544240880419607224340),(1234,1860016886029533206),(1235,30528992813381748808515604),(1236,37783433282875301464260644),(1237,2150158272886700134584116373004294),(1238,1715941285405900855),(1239,38388006873147058443141158),(1240,101708449873944),(1241,1396185707164614694),(1242,27649359932),(1243,270246217769074719),(1244,571990141716283430),(1245,572025878327312444),(1246,28317776302989068642130713966038496449290116964356),(1247,116553870204983),(1248,125908377215140),(1249,1387154318989631508),(1250,274854729019115366590001463342),(1251,3137879),(1252,1724930340168548422),(1253,175930383663135),(1254,1134960438653132854),(1255,3579082725450735730696),(1256,3579091732649990471688),(1257,3137847),(1258,38387896201690914952200230),(1259,684594975807307799),(1260,31240779577655527425639675988981227375052806209540),(1261,1711498158918287452),(1262,8744585450038398099592),(1264,4612235510914550038588),(1265,1387141674270367780),(1266,2150183033198643116711202311913476),(1267,1603349094557589540),(1268,12618144956902162448454),(1269,255043456596755788029891911700),(1270,1589804757013643302),(1271,175930383720496),(1272,108210298332287599078989862),(1273,1396149973036736550),(1274,13134545706772720951337),(1275,4686022487209388245054),(1276,4685909891720205819926),(1277,3121495),(1278,3514711),(1279,2810167),(1280,3579091739247999762454),(1281,252563344724350999822547959812),(1282,4686035998007800537158),(1283,846777897163399315),(1284,10920927384338698674214),(1285,3579091739247999860806),(1286,1396185707164639270),(1287,117110136406169),(1288,12544222866021097578525),(1289,436900847075967036),(1290,1927574729066332182),(1291,11363757346091440709657),(1292,1387177408264028180),(1293,1540282755446382662),(1294,563017030140674077),(1295,279256165802983444),(1296,1400671166997774358),(1297,563017030878871612),(1298,563017030878797872),(1299,572025875844210726),(1300,1544764912113598486),(1301,1878069770868924493),(1302,1337609226201628680),(1303,12544240884268099321929),(1304,1261038133911388179),(1305,69217054268010726790176788),(1306,228700096462856),(1307,187468410421256),(1308,38386973855493776128655380),(1309,563000536660877337),(1310,1873531533537984534),(1311,1261048030589820948),(1312,4685909894469455069254),(1313,1261030437330010129),(1314,12101392913613734617113),(1315,8412616116498780954676),(1316,1026930671908069430),(1317,15385147574503101579341),(1319,14647012062339038109700),(1320,563003285439946777),(1321,1932092072588943380),(1322,114861087508179586625601596),(1323,648587622084124745),(1324,1711436584052219964),(1325,15385147558010427047996),(1326,17248010364),(1328,16980418724),(1329,2531609),(1330,1396149973305188390),(1331,959366236432547868),(1332,101167217877140),(1333,1391682107537244198),(1334,15975263202941212065817),(1335,139104194527408),(1336,180871340670984),(1337,1481731012152557588),(1338,18858098736),(1339,1531332180906229780),(1340,93695551328666361425813529),(1341,1720444882952634419),(1342,572025878662799389),(1343,2287643984011888607240),(1344,2793753),(1345,15384998935374231478297),(1346,226501073223688),(1347,2810165),(1348,3481897),(1349,1771072098453726330888),(1350,3210116313280386637844),(1352,26297162157928486757777430),(1354,3394583760612538630164),(1355,1261038134985170951),(1356,270242367599198228),(1357,279249566853939220),(1358,153941627314198),(1359,1396146123605008409),(1360,3691192343),(1361,12618144956902162473030),(1362,702614874425565238),(1363,47832379891735),(1364,1261048029516038149),(1365,153940822007830),(1366,118761550749717),(1367,8523341878),(1368,125908376912005),(1369,1540278906014556182),(1370,270242367599198216),(1371,572025878327296055),(1372,1711436586065690677),(1373,1261037034399662085),(1374,10920927384338228887560),(1375,2213848007114865426452),(1376,1711436584052031539),(1377,3579091736498750930966),(1378,92365487071272),(1379,76471347307679521557626901),(1380,14093884496543895789647),(1381,141301472264276),(1382,16912449631),(1383,572004987136565279),(1384,8456233015),(1385,140751985254553),(1386,1396146124611698719),(1387,562984041838952484),(1388,1720444884831887391),(1389,4686035998008270037021),(1390,905316444572688532),(1391,175925887311889),(1392,1400667318371532822),(1393,215426352397781691466688806934),(1394,954810955395948567),(1395,279256165937102870),(1396,1720444885033271351),(1397,14093884498192760496183),(1398,1400652473018236948),(1399,279253416688271382),(1400,163279154610184),(1401,15369609380),(1402,564564738398992860180081049753),(1403,1013431426488451100),(1404,3210116313280386670617),(1405,309517654545131344502293340220),(1406,32644723813277031559643172),(1407,123151745278007),(1408,972894630655205529),(1409,15385147566807594008612),(1410,562997787881807901),(1411,4685720713594532995080),(1412,10920801280799883444249),(1413,945894393560854486646461612094),(1414,103367843513964111937658905),(1415,15237506057473788264470),(1416,702645110458204181),(1417,1139534415280120004),(1418,55617266207344130883035289),(1419,1616862093402554430),(1420,1607853794636169276),(1421,38388006841633956014825492),(1422,1585320401323122775),(1423,314470321470415540720478142508),(1424,1612345297018077222),(1425,37782326446705681365180436),(1426,128150822743997068924469279),(1427,2924825),(1429,140754467790909),(1430,9445746394413442785361),(1431,1860096054423994406),(1432,1873567272162672702),(1433,140754468774076),(1434,14227914835),(1435,1153052361591693488),(1436,64080447704715012138647574),(1437,1135011021691650204),(1438,572017632124321840),(1439,1612349146651205670),(1440,25692699261640218597556232),(1441,13208332683068834390054),(1442,4686022481711024300054),(1443,4686035992509906411542),(1444,1711437685778513980),(1445,12544348966810663952413),(1446,1720444885033402430),(1447,140752589496504),(1448,1720444885033213983),(1449,138548934582326),(1450,138548934918205),(1451,1135017067729715261),(1452,138546787311639),(1453,6845816855),(1454,4685909891720541560857),(1455,14093884498192089202719),(1456,15101141176),(1457,1396163716931960863),(1458,262468981064678267941168398340),(1459,102762421323924269040902169),(1460,3394583752915957219336),(1461,553976843054014486),(1462,1032498819066746063026261762116),(1463,1261023840260128773),(1464,13208364209366676987945),(1465,1585336894333083677),(1466,123314344747336099095494722),(1467,6789217066326053593236),(1468,4612122901679794528278),(1469,14942159953224739758086),(1470,13134644785966536564809),(1471,4686035998008270356542),(1472,163281637965872),(1473,572010485097603134),(1474,25568968752),(1475,16321605477540953281576964),(1476,1396149973036507155),(1477,13208332681418425950249),(1478,8701468188776658409987367395074069),(1479,1396161518378606614),(1480,27808430076882417189330964),(1481,314470019239010186554421731369),(1482,990910679572979869),(1483,1139529467276206237),(1484,1139536614907093149),(1485,1909596069181636702),(1486,29058629680),(1487,1396183508611162150),(1488,99135643833552435346219033),(1489,1265581320588156950),(1490,119996218156275477900419097),(1491,1261048030589820950),(1492,11437553313092724842521),(1493,1396146124410314777),(1494,1585335794821406800),(1495,208924121587772),(1496,120960776314901),(1497,208915598762076),(1498,208915598639163),(1499,1153060607123431581),(1500,1720444884831576111),(1501,6896281739058667973788143892611076),(1502,1747464832456163372),(1503,37480722203628425615786028),(1504,37480722203628425615786033),(1505,14094708658021262041135),(1506,262470492148165809933201719312),(1507,1396149423549374502),(1508,195720251220004),(1509,12544348975607361216585),(1510,1396146124343336982),(1511,12618144960200965808201),(1512,140752589357209),(1513,1711543788650594349),(1514,8458606640825314068308624958464037),(1515,13208364209366677250121),(1516,1261054627659587589),(1517,1261055727171215367),(1518,13209454080476299665487),(1519,68916741666351189388239046),(1520,1603340847884836932),(1521,980480551227314684194674253890),(1522,37480722140567033904218156),(1523,210015244607582),(1524,63473212927221098099327446318045315116),(1525,107606942186589563183054925),(1526,1612345298225651719),(1527,905332389907144840),(1528,107603843818133973478645828),(1529,14094897809210108289103),(1530,175930384293947),(1531,1333121018059104264),(1532,108312969494662),(1533,1067478469435760772),(1534,1333088032240345093),(1535,1026940575633997924),(1536,8295720949409932527180504333598724),(1537,14094897809208564785231),(1538,7221171720672784290419942993207364),(1539,1783486482179801134),(1540,195720251220036),(1541,3800308532600855928854),(1542,269902968788186869195566759980),(1543,1837529677708247086),(1545,1819512527466668073),(1546,119860593524822),(1547,1445725307562344510),(1548,279249567927812104),(1549,32946918275626545650696196),(1550,29058646076),(1551,572024229194088508),(1552,972894630655205523),(1553,13134536697925339521029),(1554,279256163923705876),(1555,107607384908447333017559113),(1556,31133566403654604560826376),(1557,8412688192242478907524),(1558,8412688192242479177875),(1559,139102180466737),(1560,4686035998008270356540),(1561,2941239),(1562,122408425186410819356295234),(1563,119688342092277903713206338),(1564,4685909891720541347860),(1565,3579091739247865643028),(1566,77380587323042429324140598),(1567,1720444885033402462),(1568,387339807073968136),(1569,981897982156111924),(1571,10551960978765486694414),(1572,1396172513025081391),(1573,11437445226701466550279),(1574,12130544221903226470881691335905116169),(1575,1612345298024800335),(1576,1765480330611507246),(1577,175930249420817),(1578,12544240884268098854917),(1579,10330568524683177787400),(1580,140751784190136),(1581,1585320401457192977),(1582,175930383761463),(1584,139104060448988),(1585,139103590686940),(1586,1026929028479910053),(1587,564565946697609658356819239060),(1588,14056833362067144081428),(1589,31133418946813199999639560),(1590,1540298698834763798),(1591,4612122919274464043068),(1592,65288783476248604302254213),(1593,3579082729299630088214),(1594,68916630936333955546546329),(1595,8412544059460069523588),(1596,17613609726801645310645872814238875652),(1597,255046176938135870873455444041),(1598,255045269985471697525504524313),(1599,31133566480230643780583444),(1600,1031445275444158665),(1601,1031448024491663561),(1602,1153051262080065712),(1604,12544240884268099248148),(1605,1603340847884836900),(1606,563003285842878486),(1607,9445746397715736633504),(1608,11363649242107258052628),(1609,9445746397716005167305),(1610,12617964804669589348377),(1611,1387141674270367764),(1612,169876224393236),(1613,120960776315013),(1614,4686035991408918585373),(1615,1013431976714764448),(1616,238045945315348),(1617,175925551824927),(1618,11843246591219194896409),(1619,139103322153108),(1620,12655038445049581330454),(1621,25692699239116721896177684),(1622,15237582615368918777926),(1623,3579082729299630284831),(1624,175930249560117),(1625,1711437685778513949),(1626,11363577188362316300317),(1627,1031432078888337540),(1628,65289410679062857111486612),(1629,1031443076219478164),(1630,139103321948317),(1631,139103321890973),(1632,3210102802479491235860),(1633,103366240968852),(1634,118761551667348),(1635,12617996332616565071891),(1636,279256165937201174),(1637,4611965271844411818006),(1638,175926021529617),(1640,15101001881),(1641,1720444884832075831),(1642,270246217567690774),(1643,2547999),(1644,3468235611326772363289),(1645,1396185707164614678),(1646,1396185707164639254),(1647,12618036865013211799574),(1648,1153060608197460149),(1649,1261048029516054545),(1650,1616862088905768998),(1651,38387195238940657773371433),(1652,1139529467276009625),(1654,15385134050509878386741),(1655,8449599696438547783828),(1656,7969714099905477402633),(1657,1400686560898859058),(1658,255046176679795867854066466838),(1659,11437553330685045284889),(1660,31058303734152935824407730688187686110136752979972),(1661,564565947324812474808181899412),(1662,119309629563028),(1664,1396163716931960851),(1665,794719),(1666,8449581680390435315910),(1667,1153051260871901359),(1668,1585320401323089951),(1669,1013428676904648840),(1670,68010047175511386971357332),(1671,126035018141776923609833493),(1672,215421516141055864845348560917),(1673,1441185969645887505),(1674,215421516141055859897210675204),(1675,65289410679062857581273238),(1676,981901280825409620),(1677,1711436586065559597),(1678,421967749342159458715783104809592705564676),(1681,1076479072157638852),(1682,11437553330685045162015),(1683,7261914757906635710466344683380773),(1684,12617982821817683009561),(1686,1062975418825867432),(1687,16980418780),(1689,4686036005155297280085),(1690,119311306506264),(1691,15385147560759206117436),(1692,981897982155882520),(1693,15237433991081979469849),(1694,14647106653327127003140),(1695,64382716314351885700243604),(1696,15385147558008279416877),(1697,12027736547755672788998),(1698,115465033918153988346667030),(1699,2576128491667288936085707345477676),(1700,1400671166997897238),(1701,11474298200046774444063),(1702,28412966877252667945951263),(1703,226503556562992),(1704,193520556818509),(1705,563017030140936221),(1706,1540340480276619286),(1707,15089828501747556081668),(1708,117111143178393),(1709,13134536697925339783204),(1710,1585320400853270605),(1711,1603411766250586148),(1712,1261030437329993745),(1713,252559716987521837668862312452),(1714,20605184100368234344513846969725632540),(1715,119302783664152),(1716,3726521559055132409897),(1717,1026913079789002789),(1719,25703202876),(1720,901327947572958998693593579561),(1721,51177306242105847302383458256748167174),(1722,3579078225700204462100),(1723,3468379745757912309780),(1724,1008926177124515936),(1725,1153060608801349833),(1727,262470492037476332790507159556),(1728,63639366426696328461942222926344003650),(1729,9335047910074916995096),(1730,14906410421716219519017),(1731,12101501009351378804804),(1732,124833028351988749761298454),(1733,1153060608197394608),(1734,11363649242107862130708),(1736,828759099802173573),(1737,3468379745756301697044),(1738,119687567288493311217205314),(1739,1387155418031472669),(1740,2150158272886700121074969509773318),(1741,11437373172956055117849),(1742,2150158273491163044391432973639684),(1743,31133566511758590756855849),(1744,12617996332616565317651),(1746,462799306899207946952516221462738133770261),(1747,4685909891719534927894),(1748,13826056343),(1749,10773132750418941878293),(1750,1819524075560099884),(1751,15385147574503235821645),(1752,1612356293946564646),(1753,12618969115633971027999),(1754,119989097627488584571437060),(1757,1711436586065633325),(1758,12544240884268099321933),(1759,32704555890997843541900107150508521062232009785348),(1760,14906410433264178659372),(1761,115457101710114251841454119),(1762,8458775002182810373307018299220034),(1763,1387164214124453908),(1764,1000345016939189176489713410056),(1765,9445872500153563455641),(1766,2150175606465360032561454028734468),(1767,227056332455986),(1768,1387137825308483604),(1769,8276168942867201469388755357417534),(1770,1720444882952626235),(1771,648587620473184265),(1772,1333140809469730854),(1773,940944446718610369150523506732),(1774,12101455965657785245703),(1775,13208364209364596613161),(1776,14905446627756328017964),(1777,119860593524790),(1778,684616968724733976),(1779,1135026966690889852),(1780,15385039471619370270793),(1782,31133566511758590756855830),(1783,101167217795220),(1784,7969822190145161560087),(1785,886453927976544622506294968343),(1786,114859316620739711664037924),(1787,435612606965043339685143058709363996901382),(1788,1819512527668027438),(1789,756690507694317608),(1790,8264952076524132671509),(1791,12617964804669790478343),(1792,1603338098971279396),(1793,1396185159556325426),(1794,12617964804669790674951),(1795,1396185159556325429),(1796,725163654659670032),(1797,9445872497402972487837),(1798,828755251309977736),(1799,1261055726500126740),(1800,3122275850878552997594601889804449985849401364),(1801,102266461036706),(1802,6862949995027451101320),(1803,210466129132569437224426446854),(1804,981897982155915292),(1807,1387164214124494893),(1808,8032676040055618502021884586524738),(1809,175925887344677),(1810,702630817612669013),(1812,756674562762661928),(1813,15089819494548301324294),(1814,3813890259492879036830220177704968389874860052),(1816,170158797617892902265995985950585531850773),(1817,15385048483766427336781),(1818,115464222261428487344062511),(1819,56494725384528362084999568864028565510),(1820,31133308234820811101863944),(1821,520002970203373528736757681221962320642054),(1822,126035202631746106753171506),(1823,31133566489237843035340822),(1824,13245226163519336554518),(1825,702645113209921557),(1826,8264843990133075779605),(1827,4686035992509906411545),(1828,9482567807375242477704),(1830,314474552637006227775882338364),(1833,21103644603738430964414112925221240876),(1834,905324691513983121),(1836,3210116312180875010068),(1838,9445746396616224669841),(1839,9335065932173967360145),(1840,168797668312490710580357389383408701423644),(1842,4685909891720541560854),(1843,6308091860250353609142682482032660),(1844,626466878297995236099029745817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752935,get4 s2752935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202a051cbf10825 0x11c50a40dd96ba 0x9ac57c8a531802 0xcac19684110712) (w 0x1e4c09640ef821a 0x28bc4888e0481f3 0x1ca42c741cf8806 0x104c04989870ace)) (q (w 0x4ba22bc5330656 0xa8c02945a994ea 0x1cdc5854053812a 0x10c435c89fd0dea) (w 0x2561ab84c10a92 0x24a2e4ccd1105d 0xc9427889090a62 0x1ab434786a71322))) (q (q (w 0x2602308c403145e 0x12ec077461d81ca 0xa7e151829e81df 0x15ea313c3250125) (w 0x125c6214793889a 0x24a45ea4799890e 0x100c66f86b30d6a 0x1402359c4f1064a)) (q (w 0x232434e841704e2 0x381471b42719252 0x1974260892913fa 0xbc414c884f0cae) (w 0x6944bc47e584c2 0xe2432681871223 0x24ae2338479070e 0xd3457489c71435)))) (q (q (q (w 0x45c49589818982 0x100c3f2492b8222 0xc94201892a8fcb 0x271e1798e349257) (w 0xde41be83c906c1 0xbc408688da8793 0x2b740be879693bf 0x9da50ac0b1019e)) (q (w 0x337c3424a4d91e2 0x12ec34e89fd0d32 0x195c32e83210982 0x100c14c87e5109e) (w 0x1a16178857d04c2 0x1f9633a85db1bed 0x38dc5a484671b31 0x26043f286b10e56))) (q (q (w 0xbc434281170222 0x1a1613082c70806 0x9dc2798401030d 0x36bc37a89fd0cc2) (w 0x12ec4b68dc50d3a 0x195c32d865d0982 0x15f41788299109e 0x13ce13082c70806)) (q (w 0x234c2ff898706c9 0x1ee21b2c6490ca2 0x391c3d34a5f9096 0x2a3e72387a094eb) (w 0x61c3458d870711 0x22bc0e78d370afe 0x100c2378457064a 0x9d427d8824839f))))) (q (q (q (q (w 0xb1c4b688df1a6e 0x187a549c26108de 0x34405e8403163a 0xa6c1e18a028c3f) (w 0x280e20184351186 0x365450d8d4309a1 0x22545a387ac95bb 0x2d244fd88c2963b)) (q (w 0x340c63987b91653 0x2c762018b1d08de 0x2f564188e4d1075 0x57435581cf113d) (w 0x11bc163840317aa 0x11bc2588b2897ab 0x14c1638b1c9653 0x9845014b1d81f6))) (q (q (w 0x2c762de8b1c9407 0x1143928e170ba9 0x100c502803f1692 0x16422eac46f058e) (w 0x237c34e827509ee 0x24ac45744f792da 0x7e4047885f115f 0x26cc14c8247037a)) (q (w 0x13dc33686570612 0x2254130857d05e2 0xb1c201882f1116 0x2c4355492b8f46) (w 0x21ac226808f0286 0x17525f8c2a7058e 0x12c45948b49135a 0x14c1638bd517e2)))) (q (q (q (w 0x24ac23781230f46 0x2c7415385bd00a6 0x217c4858d169257 0x2c7658b8b3e935b) (w 0x100c44a8e470f59 0xf0c7084b3f8b7a 0x16f459f876897ab 0x17545944b3f9256)) (q (w 0x2bac3ba45d5858e 0x29443af8a930e62 0x2cfc528876b00a6 0x22d2495c0531256) (w 0x33c61c407b80f6 0x2cfe2018c7a9653 0x224c4588b591cc9 0x24ac41c85bd17e3))) (q (q (w 0x25ce4b98d969257 0x22d2508c2611422 0x30062018325123e 0x17dc49488d312c5) (w 0x68c02b81310bf2 0x100c6ba81d708da 0x32425881590216 0x22520d1cc3b00a6)) (q (w 0x14c27a80fb09e6 0x16f441787a31256 0x1a144c589ac92c7 0x9842ec81d71182) (w 0x13d415388950246 0x4341b248c180a6 0x23046fe876904ee 0x9b4417826112c6)))))) (q (q (q (q (q (w 0xb1c49584f50b7a 0x7521b2c7a300a6 0x175441d48c18482 0x10c3f287388bab) (w 0x289c73282f115d6 0xb1c35580bd04c2 0x175465787b908de 0x11bc3d181d70806)) (q (w 0x14c27a85d594a2 0x26b6657875492c7 0xd96495896306c9 0x12cc495c2ef1a99) (w 0x104a608c7b712c7 0x265431e8d9916ea 0x1cdc16182bb1892 0x27f43f2865f1252))) (q (q (w 0x44408b86bd0d6a 0xbc46d38aa3012a 0x14c13081d70806 0x304441c4c4586a2) (w 0xd942de8c119126 0x119c4af436580a6 0x1bec29c4c5f88f2 0xd343628e368df7)) (q (w 0x119c49486b70862 0x43c08987310e66 0x2d1c5a884c511f6 0xa6427b8656821f) (w 0x15f4163840309e6 0x1a12279c2f104c2 0x15f41638403115e 0x37b42c584fc89ef)))) (q (q (q (w 0x232427883250d66 0x1ace2018cdf0d6a 0x27f43638dff1c6d 0x197426184bd1252) (w 0xbbc4798d4d0cae 0x1b1e16384031096 0x22be13089731695 0x25ce5a488f915d5)) (q (w 0x170c326868315b9 0x1bc430f8a03022e 0x115c32b86b50da6 0x34405e84031526) (w 0x115e163846f0d56 0xc2a30fc64709a1 0xa9c66843a38746 0x280e08684f28c8f))) (q (q (w 0x1d7c3aa811509e5 0x280c54744f38f46 0x13ce27987a30806 0x1ee406482c71095) (w 0x14c27987751076 0x111c64744f38c8e 0x230c5ea84149527 0x234c2ff8987192a)) (q (w 0x23c256ec6490ca2 0x234c2738277094e 0x17e42fb845f12da 0x20e25a3c12b152a) (w 0x4ac2fb88d7107e 0x1dcc06487b7020e 0x13ce029864709e6 0x23f647e89ff0f05))))) (q (q (q (q (w 0x2b72553c10d154d 0x236a56ec10d0806 0x264422a48db85de 0x1a2c34484c904e2) (w 0x1b3c02b836b1c72 0x45c6558187027a 0x1b1c27880fb09ee 0xc94359835104c2)) (q (w 0x217c417888d054e 0x1e8c0eb84030ed2 0x1aaa09ec053058e 0x73e23782c7039e) (w 0x1bc40e789091065 0x2bec69b85310d16 0x1e8c1b28403064a 0x73e2378053058e))) (q (q (w 0x4f40e784571051 0x1e4a09ec7a300a6 0x115c3af41cf854e 0x4f41b181cf0ed2) (w 0x4f602987a306ca 0x73c42f86851129 0x1e8c0eb8769105e 0x9c42ea805284e3)) (q (w 0x4f60298365027a 0x20bc5018add11a1 0xb1c09e80c914a2 0x4f63d184f300a6) (w 0x4f402984f31821 0x100c25881a2827b 0x7ca0d1c0530192 0x21820c8c18f0322)))) (q (q (q (w 0x2182138c76b039e 0x20a21b2c88b169e 0x35fa22ac82f169e 0xdaa22bc35906ae) (w 0x1a3c473801d803a 0x1ab416182bb0cbe 0x25e420b8cab0d62 0x188471d44c984c2)) (q (w 0x19242e188d711ee 0x9844bc8279064e 0x8fc5f444f385e2 0x1cdc0bc85b30782) (w 0xe7c35e89fd0c32 0x100c4fc8c731186 0xf0617a8b830962 0x9e433e8027082d))) (q (q (w 0x1e0a27bc96d1252 0xa622eac4b31a92 0x4542ea45f58bea 0x54c301861a8bab) (w 0xb0c15d81a908c2 0x105400081110bca 0x24a427b827704f2 0x100c508826112da)) (q (w 0x105c73084148003 0x54e4b689291b2e 0x105421a80270661 0x27f46cb8279082e) (w 0x195c32e896d1252 0x6a613084030532 0x2442198c7bb0e61 0x145c65645e5865a))))))) (q (q (q (q (q (q (w 0x104c2d98e3b0d4e 0xc22301c4031b02 0x19d4464853b04e6 0x1ce439881fd0462) (w 0x2dd404a8e3b1ac6 0x100c506860308da 0xbc409e858903ae 0x170c31081870e02)) (q (w 0x2f40688e65022e 0x11b46e9427380a6 0x27f439c84131546 0x195c32e865f1252) (w 0x1cb446c453b8806 0xbc429d8273132a 0x14c7328117030e 0x38ec4ff89e884e7))) (q (q (w 0xe246c080951ba6 0x14ee02981d70806 0x161a301c7c91185 0x387c30f84f10392) (w 0x176c46986d3052e 0x1ac435389290cbe 0x145c71d458784c2 0x234c47b8aa30b66)) (q (w 0x197c2e18a0d0c42 0x25e435886a7034a 0x45c1788403082e 0x105230fce650222) (w 0x54c51e45878b0e 0x100c26084bb05e2 0xd64548467d84c2 0xb0c1e046858396)))) (q (q (q (w 0x184c0bb43c1807e 0x14ea309c1550cd6 0x9cc19584111706 0x172c312818705e2) (w 0x9ce02980bd01a2 0x6a229dc2e71bc1 0x24520d4c4bb05e2 0x384c68346b388be)) (q (w 0x2ccc363c2db05c6 0x13146c946cf8a7a 0x1eee22f8c3a8e5b 0x6a23e4c0c91aed) (w 0x19f608681a98cfa 0x2c2a46cc5b70279 0xbe46a882c3163e 0xbe601f82f5095a))) (q (q (w 0x1d7a473c5d50f71 0x2232484c82f0c8e 0x2446153857b0896 0x19744fe8cdf0eda) (w 0x324484840319ba 0x50422587ac92f3 0x33c05882a71316 0x25e407d81418eaa)) (q (w 0x32425888d9098a 0xa9c2a1497980a6 0x25e4485875513f3 0x12c402980c9027a) (w 0x4540a04979898a 0x984178860301f6 0x25e402980c91212 0x1cdc17c87a08283))))) (q (q (q (q (w 0x234c4fe86f50da2 0x20cc1a888b50d72 0x2d6a17cc7a30806 0x399408b8273188a) (w 0x25e402987a305f2 0x17543d342f98282 0x23640e7882904c2 0x280e17c814100a6)) (q (w 0x9c43678d831229 0x1d7c732811704e6 0xbe450187590ea6 0x1e8c06788d9027a) (w 0x5044bc80530192 0xd9c1ef80708283 0x1a2c2ef838906d6 0x17940a985bf0b9e))) (q (q (w 0x9843d18d990992 0xbe6485854284e7 0x45c088842f04e5 0x100c26084bb0352) (w 0x4f42c4805303ae 0x2832217c7a30282 0x1cdc34e85b50a2a 0x1ad44fe85830cbe)) (q (w 0x25450d82730d7a 0x45c088891106a2 0xbc417c842f0c06 0x48c15385c904c2) (w 0x162402981d70806 0x9ce0a088d9027a 0x1e8217cc42f1211 0x14c17c867d098a)))) (q (q (q (w 0x4f43d181410b12 0xbc46a6875485f3 0xbe4139890900a6 0x1cb43e487a0885f) (w 0x50402982f9085e 0x29843f3834885f3 0xb41b981ef03e2 0x54a217c3f9128e)) (q (w 0x286c35a84f71c7a 0x45c088842f0696 0x1db404a8de50c06 0x24242a1826105e2) (w 0x103c3b4890b0ec6 0x23642c480530806 0x9cc09e87a30282 0x1cb43d0415385f2))) (q (q (w 0x9cc33e87c884e7 0x5042c4805302a6 0x20c20a9c13d0f46 0xd446008a390d66) (w 0x50446c84b11066 0x187a17cc153027a 0x225a264c4b1064a 0x3114279819314c2)) (q (w 0x399408b81110992 0x14c0eb840305f2 0x12c409e87a30282 0x73c3af42f982a6) (w 0x245441844c99052 0x20a441981a309e7 0x30ec22f87a30b12 0x4f446c82f90992)))))) (q (q (q (q (q (w 0x100c0a081530962 0x1db40e78862827b 0xe220d1c4b10f92 0xcac3418b750b0e) (w 0x187c2e185cf0c9a 0xbc425884030bca 0x13267328111022e 0x1cc45068dc31435)) (q (w 0x132400086570d6a 0x5040eb8403012a 0xbc417c84b10f46 0x399408b82610baa) (w 0x68c09e805302a6 0x14c0a982f9027a 0x36046e9400191b2 0x24a446480a2827b))) (q (q (w 0xc942018cdf0d6a 0x441d40a389e2 0x54e32387748283 0x98447341a3912a) (w 0x14c00081410346 0x43446d87b88347 0x40a081a305f3 0x63c530400180a6)) (q (w 0x68e4c8840c8283 0x1a12264ca290865 0xc944bb4515822e 0x25d420a4583833a) (w 0x70c1a98a908b0f 0x1b8c31981a28b6b 0x13c40ce84ff0dda 0x253c2bd41a384c2)))) (q (q (q (w 0x291c35445c983be 0x2ce22eac3631032 0x15bc4bf45df822a 0x6744ab45838b06) (w 0x179632b8e6712da 0x160a094c1291185 0x36622c1c19d064a 0x43471f461f8626)) (q (w 0x206c4058811038a 0x131417e86028cfb 0x176c37487148c07 0x1cba341c6b10d5a) (w 0x179414d42cf859e 0x1c522f2c10d04c2 0x1792342c27b12aa 0x111c41445e58192))) (q (q (w 0x2d84408469d905e 0x1f2c13746a9902e 0x454301426f81a2 0x45c0e184c88c07) (w 0x1cbe13086028993 0x1a1c1bf83850279 0x143209ec0d1030e 0x263219ec33d0366)) (q (w 0x2aa1bfc7cd011e 0x105427b827702c2 0x24a41308403019e 0x1bd4611840c8157) (w 0x195c32d88c91512 0x586130819d09e2 0x362a27bc1c50bc9 0x4435f45e587f2))))) (q (q (q (q (w 0x9ea343c0150016 0x9742b247cb94c6 0x236629f85648fcf 0x387c0df8dd50c75) (w 0x176c39b8a0d04ea 0x27a435e89fd0cbe 0x9bc2e58587027a 0x12c426482f1033a)) (q (w 0x3994088840304c2 0x272c11f8612827b 0x304c31d860703fe 0x2e0c08985cb0006) (w 0xfc1e082c30576 0x34459484b105ea 0x9042ae4003817a 0x7fe53d82788227))) (q (q (w 0x8fe43584471129 0x20ec13081611c05 0x906411889f114e 0x2e1a137c0c91875) (w 0xf446184150006 0x1bac31988d3130e 0x9bc3d186ed0dc6 0x19ea001c4030962)) (q (w 0x1db401ec2f102c2 0x1a0c20a43c18ebe 0x228409e88328993 0x20d4001413d8f46) (w 0x4f427881a309fe 0x100c0ce84c901a2 0xd2c1f58374827b 0x11342478ce717fe)))) (q (q (q (w 0x225c3b5878d1062 0x14fc22f826f027a 0x103c2d085a30a62 0x2ca425885b70806) (w 0x218c01e8828827b 0x32f43c7426f90c2 0x372c4174587911a 0x161c0d186078f02)) (q (w 0x32406780d10782 0x168c298845f0992 0x19ea264c5b70b42 0xbc46cb8613924a) (w 0x225c418863904c2 0x9bc09e85a30992 0x4f612085b70806 0x18cc47b8dc91ba5))) (q (q (w 0x42c6ab81250b96 0xcac36d86d1016e 0x30ec48c8a41065a 0x14c422f809309a6) (w 0x12c420185a10b46 0x123c1f58c428993 0x1dfc2d085a306ea 0x253c2a385b11af6)) (q (w 0x47c08b81110696 0x12c47328ce70eba 0x20742db840f01ba 0x71417884f1101a) (w 0x37640888191016 0xc7c54981391a15 0x117c3cc8093079e 0x16842d1853106ea)))))))) (q (q (q (q (q (q (q (w 0x1aa422383f90552 0x206c27880dd102e 0x90409e88111032 0x24e2db8403081e) (w 0x193c29886e91915 0x3760ce827b0ca6 0x11b4230845713d1 0x100c371800311a6)) (q (w 0x156a001c0bd01a2 0x4e61f5811f8aa2 0x78a089c2450225 0x3474327824d1512) (w 0x584068851504ea 0x20ec06e8261038a 0x1e8c2db8403115a 0x227c15c813d833a))) (q (q (w 0xfc3d84161914e 0x123c09c8de28483 0x322c298859f0946 0x20d43c0800305c6) (w 0x67459487a30f8a 0xf420182b901ba 0x1ebc15c85b70482 0xe13782b9007e)) (q (w 0x4e6419872f0f61 0x33c1e0803d0c0d 0x100c09c80dd0192 0x1e344b680aa81bb) (w 0x19ec6e586570cba 0x984178876b0a2a 0x2264418888b09ee 0x9bc00180dd112e)))) (q (q (q (w 0x16dc20187a302c2 0x2f72001c0930572 0x1a6436886b90dea 0x100c326820513b2) (w 0x67c196897e8127 0x42c080846d0126 0x100c0ac8d751876 0x251453d409389e2)) (q (w 0xbc44dc830b0157 0x13146a58d2481bb 0x202c0e288230f3e 0xc32001c0031036) (w 0x34b45994139848e 0xc0acc5b70a7a 0x1fc4397879c8007 0xe00187ef1012))) (q (q (w 0x5863c78d9f0f19 0x1eba102c19d0d5d 0x160c120c83112c6 0x266410242458806) (w 0x9042d085b70a62 0x20d2137c5b70806 0x377413a896504c2 0x1a2c2ed89871b0e)) (q (w 0x141438e86ed0dd6 0x1e8c201819d064a 0x4dc2b7827485c7 0x173c3588b750bb6) (w 0x1a2c6c38ddd12ca 0xc94171871d0a4a 0x3443d18403033a 0x91415c8241017a))))) (q (q (q (q (w 0xd44673413784de 0x243c6888e3e8483 0x17540e280d308e2 0xd8c201881b0cfa) (w 0x2064405881d0f46 0x184209bc003026e 0x16dc2d1858708be 0x9162018583019e)) (q (w 0x58622f849b02c1 0x91415c813d114d 0x223209ec003026e 0x6744178261081a) (w 0xae438e86f10c56 0x28c0be8cf084df 0x304c419878103d2 0x176c13a826304c2))) (q (q (w 0x81438d83830dda 0x112c0b0859f0a62 0x2c40ce85890782 0x172c31580cf0192) (w 0x61c36480d1017a 0xc9438e868b1bba 0x9bc20185830f46 0x34412282b9027a)) (q (w 0x16dc2018583064a 0x1eba051c003026e 0x28c418889f0e5e 0x16fc5de84fc8147) (w 0x45c088847b1192 0x2d0c71f8d150de2 0x7140cc819f121e 0x19f42ea80d309e2)))) (q (q (q (w 0x2064523880b1036 0x100c051881d101a 0x28e00183630b12 0x28a069c5b71665) (w 0x23f43ce40a382b2 0x1fc4130880106a2 0xc05187ef026f 0x28e425879c8007)) (q (w 0x30ea09ec5cb1bf1 0x22c39e41618806 0x81601f87a68117 0x100420a8c231b99) (w 0x24a4464870f116e 0x19b446b88d31322 0x13c420183090cd6 0x9be4ff8432848b))) (q (q (w 0x376209ec1110279 0x23dc5f342e38c66 0xe0e69d85f6861b 0x287a1e0c19504e9) (w 0x45c2da40ab8156 0x11862dd8dca8803 0x1792236c5bd1525 0xc5c5b244f78b76)) (q (w 0x141610f8be4862f 0x17c22c1c4091a51 0xa8473445878f46 0x16c66f78b768543) (w 0x27922dac47d1645 0xc541ad43138626 0x175618a86c486b7 0x236a18ac31508ad)))))) (q (q (q (q (q (w 0x6742064457820a 0x10be2dd842e881b 0x36fa2f2c31719f1 0xb8450345e38bc6) (w 0x16e421e857a8be3 0x18460868a948c0f 0x178a31cc06f18ad 0x235c4c88359065a)) (q (w 0x17dc5468e591c66 0x35dc09584a90bf2 0xdca2f1c10d0806 0x1744546831f0696) (w 0x8fc1fc8cbf0f2e 0x8fe43585e3112a 0x11341528a5d0af5 0x162444f823f0eea))) (q (q (w 0x1acc54a423f90d6 0x100c086858914ba 0x32bc3dc423f847e 0x18743cb84710bc7) (w 0xa943c985b9112a 0x100c435823f0eea 0x20ec41385de847f 0x71411f83630f72)) (q (w 0x103c45388091076 0x268a11fc0030f46 0x256a2efc4030d2a 0x100c17085b70f76) (w 0x12c43d180931062 0x30ea049c26d106a 0x100c049878108e2 0x1e02049c4b11066)))) (q (q (q (w 0x1d7c4d88c390c3a 0x2d82049c26d0126 0x24c41782731362 0x1972049c26d1052) (w 0x1ec40e2829d14a6 0x24c396810d05e2 0x9b415285c884e7 0xabc4ea45c98b6e)) (q (w 0x6642e5863b04ce 0x14c41228afd033e 0x152c537855b048e 0x45c0888b930a8e) (w 0x16dc17884b11cca 0xfac3b484f1038a 0x1db43b7876b1a72 0xb8449786790b92))) (q (q (w 0xa943c942458b6e 0x91665f8244855f 0xd2c4948a7706e5 0x275c14e86bb0cae) (w 0x30e4485876907f2 0x1e8c20182450ea6 0xabc3b681c505e2 0x8fc04982730b6e)) (q (w 0xb842d042458006 0x33822e4c53d0b6e 0x17243a98c391216 0x9cc2db82af048a) (w 0x1e9a122c003047e 0xc11f8093159e 0x16dc1574093848a 0x9ce567879c848b))))) (q (q (q (q (w 0x24e11f80930fe2 0x1f7c1b18a491681 0x100c207883306a2 0x17522e4c06f06c6) (w 0x1c3c64a84171142 0x12ec49488d711a6 0x254c09485f90bee 0x1724178810d0c72)) (q (w 0x177a094c40300de 0x76e2018c7f03b6 0x38e20a2c4030289 0x292441984b103b6) (w 0x103c3ef882f1062 0x1d7a0edc3630806 0x26c40ed85b917a2 0x1db20edc12904da))) (q (q (w 0x222a20bc7690482 0xa9430e45c98482 0xd442ef81448bab 0x1f7c2ea83bf038a) (w 0x76c1b1840f082e 0x7142ef41458252 0x2f421dfc76d0ed6 0x5142dc83bf054a)) (q (w 0x103c3ef812903b6 0x2b3c3aa412986c6 0x9cc09487f0828b 0xc11f80930252) (w 0x4a641a80008127 0x14a0edc2f91045 0x76c3ba423f903a 0x76e41d8093054e)))) (q (q (q (w 0x9841bb88e71129 0x20ec0ed882310d6 0x13342dc845483b7 0xbe63b7800084e7) (w 0x1a7a1dfc1290125 0x6a432f852b0a52 0x100c13087c91b36 0x43473287a305e2)) (q (w 0x16240d4c72d0f3e 0x1e9c2db81ce88ab 0x1154130860305f2 0x177e04981db077e) (w 0x1d74153894f0a85 0x76c1df84550bbe 0x22b402941db8126 0x30f461d43bf84da))) (q (q (w 0x115625884030b6e 0x11542efc88f00a5 0xa8c139826d077e 0x76a139c09303b6) (w 0x3ba1dfc093077e 0x2be46bb8a950786 0x9b42ef40ef8ba2 0xa8c1bb810d1cca)) (q (w 0x32fc077878488ab 0x217c2dc829f06ca 0x434732845510ca 0xa8c201840f0b12) (w 0x248a077c2f10f46 0xd96151840f048a 0x504150807f0749 0x133415183650176))))))) (q (q (q (q (q (q (w 0xd9643280528177 0x177a05dc0bb04da 0x2ec485857b0b72 0xa8c13983bf01de) (w 0x2ee04981db04da 0x2077c8ad0001 0x268c35686e91812 0x1d7a0edc403064a)) (q (w 0x22640004273854e 0x22b40008092874b 0x11560358130877f 0x4a22e8c3ff0fcd) (w 0x2f9a0d4c5890352 0x223c67684b10e62 0x42958529103a 0x24c1df81290806))) (q (q (w 0x180e1538bd08a53 0x6a429485b905f2 0xe920d4c093077e 0x103c1b1829f03b6) (w 0x24e04980bb0352 0x2ee4c88a890819 0x6a63b183770ed1 0x76e35888050d4d)) (q (w 0x17da17ccc330a39 0x25b40ff4377934a 0x7fe335866d11ee 0x3992055c0ab0615) (w 0xb546f183a59a2a 0xefe06180c70f46 0x20c441984f10991 0x345441d88350fe2)))) (q (q (q (w 0x132606180c70f46 0x1bac22f84111809 0x20c42588b8d1232 0x2c4201883b106a) (w 0x1e041d287968a53 0xe9606180c70f46 0x27f418a84bb0865 0xa7432b865d1c66)) (q (w 0x372329c1c50d76 0x1dd43b684b1038a 0x2c4472283a50eb6 0x2c467e82b905c2) (w 0x15bc548467d84da 0x1dd2341c10d18fa 0xa0a2c75f028a 0xdf233ec0930cfa))) (q (q (w 0x15040db802b0066 0xfac59985a10516 0x16dc4978679077e 0x9b41d282e10162) (w 0x1a42d44145828a 0x225447f882e877f 0x19f400181450b53 0x71471f41458126)) (q (w 0x2024435889f114e 0x34c26485291cca 0xe9417084030b6e 0x105c3af44c984da) (w 0x13243b1875b0eea 0x24c0a280030b52 0x5141228002828b 0x367c30e8e24848b))))) (q (q (q (q (w 0x103c3ef88a7113e 0x1326404886b054a 0x20c46cf861d1549 0x2182294c8291066) (w 0x19e6432878509ca 0x22843c784e5112d 0x14a42ea86790482 0x103c15287df0f46)) (q (w 0x45c192809889cb 0x1fdc40087f10ffe 0x1e8c05284e51006 0x1f7c258826d0246) (w 0x39942944099881e 0x29473287f0814b 0xa9420787df0132 0x91400185a90992))) (q (q (w 0x275a04cc093028a 0x37a444b40a5821a 0x282c26983510da6 0x32fc58841458806) (w 0x91604980990006 0x29a40a18121036d 0xa94225877b0512 0x1d6c061877c8993)) (q (w 0x1e34329878e89cb 0x30c05b810d0f22 0x3492294c403018e 0x1ddc262811504de) (w 0x1394294876d038a 0x13241228e4305e2 0x24c0588403197e 0x2c42122c0030132)))) (q (q (q (w 0x6f453f426f9732 0x139656787b08993 0x2e647218acf0eed 0xc04c809304de) (w 0x1e4c3ef426f848a 0x103c122826f054a 0xe00180990b72 0x195204cc1071689)) (q (w 0x1af435c865f0dea 0x152c3168c48848b 0xd642c3426f85e2 0x16a607780028a53) (w 0x2094c1290005 0x4a439780030f66 0x4a6001823f0b52 0x4a404982a3158d))) (q (q (w 0x1dbc46a423f8006 0x391472183a504e2 0x33f414482e10362 0xa8c13685b70a86) (w 0xc09480930162 0x153211fc23f0f46 0xa8c207823f06c6 0x25aa11fc0030252)) (q (w 0x2bd40d781a71b52 0x113404782a10286 0x103c1b282a31bde 0x24c058800304da) (w 0x5120d3c23f0252 0x1e44029414588e2 0x18742ef84b1028a 0xd8c14f82a304da)))))) (q (q (q (q (q (w 0x8fc0d380ef081e 0x6a2077c0030252 0x133404987090c06 0x16e409482a3169e) (w 0x1bc2049c00301de 0x22645eb83250cca 0x24c00085271142 0x3bc2dc8b4f053e)) (q (w 0xc09482a3081e 0x24e07285b08007 0x60a077c2df0b45 0xaec282408d811a) (w 0x1b6c13d871506de 0x9244b688c90d1e 0x2a2c2fc85fd0c02 0x4a6037819d0262))) (q (q (w 0x6744b688c90d09 0x5ae0b5812a828b 0x9e20d3c1ff061d 0x6a613281011932) (w 0x36b46fc89851ba1 0x6a40d385cb05e6 0x69e031805b0962 0x5ae205810102d5)) (q (w 0x1c8a0ffc8cb0255 0x8fe6e3827b034a 0x23aa138cdad0155 0x25a213cc48b093a) (w 0x51451a42a181be 0xdbe45c812a86cb 0x1d521d2c02f0859 0x10743a945058eae)))) (q (q (q (w 0x364411681ba883b 0x124c2d1454d83e6 0x16c617a80aa8b53 0x1284245849d1c31) (w 0x124c24d87868bab 0xaf4164863a8bbf 0xb0c711827a8c5b 0x195617788908ca7)) (q (w 0x107615c82c50839 0x33ba332c4a11c15 0x5418d46798876 0xd0419f839b0022) (w 0x203c1e28c06867f 0x23321e2c4371272 0x19f6085805d06a6 0x24e4219823d118d))) (q (q (w 0x4346a243c5878a 0x7460ce81d08d0b 0x26820f0c19503c1 0x3374654869593a6) (w 0xf1234fc4b105e2 0xf1654288d311ee 0xc4418582eb1825 0x16fc2f580d48d53)) (q (w 0x102c6d040d58f46 0x135c5b98be28bd7 0x102c21946af9aa2 0x257a359c0d5170e) (w 0xc6c58946bb88ea 0x4400580150736 0x13bc39f871307e6 0x16ec21f84930892))))) (q (q (q (q (w 0xfce1628c5c8737 0x51438e80b110a9 0x1c740c5827a828b 0x112631e8c0e8317) (w 0x24fa362c0cb0b95 0x98449f46c99266 0x7141bb812a8e13 0x103238ac10d04c2)) (q (w 0x2a2437a8d8d0196 0x98432b865b12da 0x4ac5318c968e37 0x1cb60608abe8e47) (w 0x2932397c261021a 0x17e42fb896d11a6 0x30438a473f8256 0x1dde0e283908e2b))) (q (q (w 0xbf408a8a2111e5 0x45451087828ef7 0x234c6d9477f84c2 0xb143c0479191ae) (w 0x9a40538cd88f33 0x326c5fd8424814f 0x2ff46c647bb8b3e 0x322c37686330bb6)) (q (w 0x714130819d0346 0x1f16060873e8347 0x234c49f857113d1 0x1f2637686e30bb6) (w 0x9840d18b2b127d 0x1dd4467886a8fcf 0x1bbc55e48058f72 0x1f2c09846ef9686)))) (q (q (q (w 0x203616280c10f97 0x21ac130810d19e9 0x1daa407c83b0eea 0x20c4430889f0ef2) (w 0x14f40c48d2e8ef3 0x206622289f88313 0x4ac70f82e71379 0x197c30085db1b36)) (q (w 0x10dc46686bd00ca 0x20761a8810d04c2 0xdb242ac5790f75 0xb1439648b994e2) (w 0x15b417c472d84c2 0x15ea17cca910536 0x1dd4465c445054a 0x1a0c2b882f891ab))) (q (q (w 0x236e0e28b428d07 0x35e2473c10d0e45 0x1dea47ec48b093a 0x52c6bf477b898a) (w 0x99c0af414b829a 0x1a0e0868682829b 0xd4434148ff838a 0x2bb46cd4909838a)) (q (w 0x243e0ce880c9217 0x2b4a488c3511119 0x68c4084923888a 0x124c42a492f8fee) (w 0x4cc38c49338c0e 0xe6e21e81338736 0x383a49cc4a70e7d 0x1f9a1c1c2ef0706))))))))) (q (q (q (q (q (q (q (q (w 0x337a4a7c6f90bb6 0x1e0e08a87830ae2 0x1f9a428c4c510a1 0x18b46c246138c26) (w 0xf7423a84d892a7 0x256e124830e92af 0x26824a9c95305da 0xbf408a88ef0fa2)) (q (w 0x23be3688d088fa3 0xbcc4ad49638f22 0x95e12b821892b7 0x32ea2f5c5eb01a9) (w 0x18c5b749658886 0x25e60318aba92eb 0x23dc46987c309ad 0xb2412683108f87))) (q (q (w 0x15b46f98436930b 0xe224c6c8b506a2 0xbfc2d9499987ba 0x268601180d485ff) (w 0x10243118ac90d31 0x234c45a898d0ad2 0x188e47b8be71322 0x36d24c6c4431971)) (q (w 0xec32649a58222 0x149c5eb88a0937b 0x191411d8c509397 0x275e4e58bd71686) (w 0xdb41b3801f0665 0xccc33b8d948667 0x31405a85ce8667 0x279610d8d7293b3)))) (q (q (q (w 0x29124fcc18f1381 0x15a445a49ff86a2 0x23dc4698ad9098a 0x161e20585869407) (w 0x281e1be804d06e5 0x337a508c95d0ee9 0xe845df4a21971e 0x312a514cbe106ce)) (q (w 0x14ec31b85cb134a 0xfc40054a3585ce 0x102c6634a3987d6 0xd444b3852e947b) (w 0x259e2498c628a5f 0x264458782950a3d 0x2dec55485ca852b 0x85410880ee8a3f))) (q (q (w 0x7d413e81f8948f 0x253e4a788da84fb 0x1df417882c51425 0x29363fe8ac51012) (w 0x294e45381a3113d 0x24c22e4c1a30b91 0x1e3c0ce8931858a 0x294c17885c9112e)) (q (w 0x208a2e4c261149a 0x206c40b87ef0482 0x21822e4c5c914a7 0x117c2e48863125e) (w 0x11142bd885519d2 0x222c120889e8b93 0xbc46b4492f929e 0x293449788a7112e))))) (q (q (q (q (w 0x184a497ca5304c2 0x1fdc408886b05e2 0x24bc4a7c86310c2 0x1684674845f0572) (w 0x14c4222857b10aa 0x161a2e4c5b70b92 0x22d421b8bed00ce 0x280c1cb830503d2)) (q (w 0x1f2431988d31322 0xd440ce86ed0dc6 0x2f045ce45878962 0x1ec23286bd0a92) (w 0x12c41a88a4113d2 0xbac17987f4925f 0xee40558409110a 0x1e046f180b1125e))) (q (q (w 0x128424e84290f32 0xc8c298859f08be 0x322c2db8713063e 0x67425885870a02) (w 0x20a4418883b09e2 0x20bc419880b0fe2 0x1e8c2c485c9088a 0xcc44ca45c98246)) (q (w 0x172c4a943318812 0x22142048bc08f33 0x1fba497c92f0772 0x206c3ae88111212) (w 0x2024137881c9407 0x200c3ff875b158a 0x207613087a31002 0x714120880f0ef1)))) (q (q (q (w 0x203e086869e8ef3 0x20743bc88a70eda 0x1ff448487688ef3 0x17244a78779111a) (w 0x1de62e48a030b6e 0x1b4446989910a5d 0x274426b805d00ca 0x179c31f452f86a2)) (q (w 0xbac179863f84a6 0x13fc18583110342 0x167c2d185310572 0x1b4437184d308be) (w 0xf741f186230cd6 0x2b1440484f10a5e 0x200c3ff87f30eb6 0xb1449746239002))) (q (q (w 0x122c24e87531a72 0xc8c2cf845f0942 0x161c64585010a62 0x1dd4278819d0962) (w 0x161e2c487a30ed6 0x35c435e863317ed 0x37e420487c913d2 0xf641ee86fd0d32)) (q (w 0x7044e8864d0b96 0x12c405a80c5038e 0x20d441d81290dde 0x1bc1a887a31062) (w 0x18aa0e3c5890b0e 0x18946fc81d1028a 0x382c085822f0b96 0x3143c783c50942)))))) (q (q (q (q (q (w 0x12c4037880d016a 0x229c3b6819d0252 0x213445087e1112e 0x4a62c48623038e) (w 0xd4403788510f59 0x22343fe88950ed2 0x16dc3bc85c90252 0x5166fc82048253)) (q (w 0x219405a80c50b96 0x382c1b2822f107a 0x1f3448787850942 0x382c1178144838f) (w 0x2d43c285cb0942 0x1f34432885f0182 0x9c20a2c86b107a 0x92412685cb1bf2))) (q (q (w 0x18c0a281a70352 0x67441e8865038e 0x217c43584b10ec6 0x16c1ac88cc828b) (w 0x21ac25881450216 0x1fdc431885f0ec6 0x16dc09485c910c2 0x10242328a0a8253)) (q (w 0x51605f8d570712 0xbac5fb8b73163d 0xe5c54486db17ae 0x17dc2fe86011322) (w 0x1e7a0a2c1450262 0x205c40887ef119e 0x1724094881b0eba 0x69e2dd89328253)))) (q (q (q (w 0x215430341298252 0x232c3ad41c78b72 0x2354673875e83a3 0xd440e888cb0ed2) (w 0x4346d341d18252 0xd443fe88090fe2 0x9c60918804840b 0x1e8c41a81450f01)) (q (w 0xf741ec88cd11fe 0x1bc1a884b113a2 0x20bc0948bb704e2 0x744102835111fe) (w 0x74410288ff1062 0x35120a2c5b706a2 0x229c2fb8ca911ee 0x232c3b6810d025e))) (q (q (w 0x1db4037888d1066 0x51409488011196 0x32a463641458b6e 0x746258810d0f6a) (w 0x20a2102c2eb12bd 0x1d8c435827183a2 0x218c094885f1196 0x24cc094c5b7028a)) (q (w 0x1fc2094c1290b76 0x1f420a2c80905e2 0xc8c5144365898a 0x231c2d98095163e) (w 0x1b8c344835110b2 0xca46ce4095872e 0x2f5c2a48a290646 0x387c04a87330de6))))) (q (q (q (q (w 0xe5c32486890dc6 0x12c4178869f0662 0x256278835104c2 0x25fa191c17f09d5) (w 0x67419289a70ae2 0x1ba43938ab88663 0x14ac292819d1792 0x14ae1928c08878b)) (q (w 0x1c7a2c3c8f91571 0x270c20a430d861a 0x6fe0df8c788b93 0x1a641c3846b01a9) (w 0x224a06ac7a30c9a 0x19b44c246238b7a 0x22743b088688c4b 0x2c723aec89310f2))) (q (q (w 0x38b217dc2fb0392 0x100c2ff898713fa 0x66c19389768ef3 0x2f8459384548337) (w 0x220443f80c3064a 0x1e2442e87490ece 0x121c2cf853118c6 0xc9c389886c864f)) (q (w 0x5b422e432787f2 0xffc193416d89d2 0x121c27385a302da 0xa9440a416d8006) (w 0x220429881a30af6 0x191c2cf882d0ff6 0xc0b68c6310fe 0xad4056416d890e)))) (q (q (q (w 0x2b6243871908ba 0x1adc39b88c70871 0xd440ba86150c2e 0x52417e84c5022a) (w 0x117443d882b10e6 0x2b43d4886d10b6 0x5b424384e90b46 0x2b624384e707f2)) (q (w 0x5b63dc88b31075 0x34620bac32517c1 0x106a15acc150006 0x18040638131003e) (w 0xc9e36989290db6 0x6e097801b0255 0x11760e583590d05 0x185612682cb131d))) (q (q (w 0x1c4e16582bf1a8d 0xec6238cd716c5 0x80406b8037806e 0x1b44053801b025e) (w 0x12cc3c883830bee 0x27426b47b5821a 0x34ec2fb86d1025e 0x26f4097409d821a)) (q (w 0x18045c4829d0036 0xe2414986db0cbe 0x18dc31e809d095e 0xc3c16582bf0496) (w 0x2760868c8d0616 0x4bc149803b1afd 0x2e2414e84af0036 0x235c69d85fb125a))))))) (q (q (q (q (q (q (w 0x274335866f0ce6 0x2eea01dc10d191a 0x315409581310072 0x51c04587a6813b) (w 0x51e16883c08117 0x2ac21e0c5eb0d65 0x118c1c445eb8366 0x92e1258bc48d67)) (q (w 0x1f2641680031055 0xfa3f7c2c5007d 0x2e040f4480d858e 0x27420f4c25100da) (w 0x114c4eb481787c6 0x234c4c88b7d19be 0x17e42fb83bd1192 0x13c4466812f1172))) (q (q (w 0x984485445386a2 0x234c4818cde903b 0x4ac2fc85f712da 0x15b44d1483d8182) (w 0x67456b484d8662 0x148a463c2f104c2 0x148e10a818f0416 0x24d2467c2ef0f35)) (q (w 0x23e60ce88d585e2 0x242e33d8c3311b5 0x2541cb82c71a9d 0x6443ec82470962) (w 0x242c3de82a70c8e 0x2563f187c705e2 0x3c00480130db9 0x19a446387e88323)))) (q (q (q (w 0x4c3c9837f0b6e 0xdfe3e6800f0012 0x93415d86f50cfd 0x19ec11188d50cb6) (w 0xdfc1538669033a 0x3c0048013012a 0xc3f5409585e2 0x3c15282890a46)) (q (w 0x642111c7d5031e 0x1c443ea87ed012a 0x4c004800f0446 0x72c6fb40958fc2) (w 0x176c506870f0cf6 0x164439586750cbe 0x644178857d04c2 0x1fa416386df0fda))) (q (q (w 0x1f7428585310a7a 0x1f543e3818f012a 0x2400782230e22 0x131a04ac7590026) (w 0x63c2854223922e 0x313c1a7836686ff 0x148e6628344898f 0x88a287c18f0a1d)) (q (w 0x34408d46698a92 0x249a08dc261017a 0x299c1454711817a 0x63c57947598f82) (w 0x1f06064884c8f7b 0x98432480bb0c9d 0x1f1e5438c948177 0x1d623e6c8cf061d))))) (q (q (q (q (w 0x3c15c82c7059a 0x984665418f831e 0xa6402e814c8eb3 0x1964097801b1712) (w 0x31c2e5414d8bf6 0x12542124659816e 0x18e454089a28fb3 0x111443b46398806)) (q (w 0x10d62b484348fbb 0x189e2b485670c4d 0xc3e609853b061d 0x1b623f1c0eb0851) (w 0x1b62074c0d901d2 0x170a03bc08100ee 0x8e446e4081816a 0x1f1c468423989e2))) (q (q (w 0x32ec11347c78806 0x16f42bd82a903ba 0xf442c484470fda 0x12441f482d506be) (w 0x242441d47eb890a 0x21de444884d914e 0x176c463c8df1be9 0x24fa467c6db0da6)) (q (w 0x23564b688df1582 0x164a463c96d118d 0x11bc45848dd8ace 0x104a493c003122f) (w 0x17ce49488c90be6 0x10a2497c5b71195 0xa9463b89338066 0x340c2eb4935888a)))) (q (q (q (w 0x28b40f245d781f6 0x22542eb814300ae 0x20ec1a881c50b7a 0x32ec18f886b1112) (w 0x64c49a88a71ab2 0x232c4048445054a 0x84402881d48baf 0x5c417281851caa)) (q (w 0xd1469f898d09c6 0xa1c4868d59198a 0x14622282a51246 0x5c622285231ab1) (w 0x6c40d781ad00a1 0x21ec4ae892f0bae 0x8e44af40519046 0x16043868895116e))) (q (q (w 0x14d429985690afe 0x264439385970b26 0x1b8c374867511a6 0x215c45685010dda) (w 0x166c18f88b109e2 0x109c21482b908be 0x229c2bd8889050e 0x1fd20c2c89f0546)) (q (w 0xb9c46486db17ba 0x2a642fc860105da 0x13c409582cd184a 0x20ec0868857191a) (w 0x328437c42119112 0x4342de88950422 0x64c52e88891076 0x3cc3cb857b114e)))))) (q (q (q (q (q (w 0xa8c0c981850162 0x275a0c2c1b1113e 0xf742fb84a91322 0x22e409788cd07b2) (w 0x38343a8421186a2 0x6f4108805700d6 0x1dd442b810d0d06 0x10f444a88230546)) (q (w 0x21ac4448351113e 0x229c41d887b0882 0x208c43d81b1030a 0x1c320c2c0510eea) (w 0x21dc4354211887a 0x175e40484410a47 0x1c9e1ee847309b1 0x35a2ebc5d70ee9))) (q (q (w 0x29c54b801b0f32 0x34ec1c1866b0bee 0x41442b88ad0966 0x1443ba88271112) (w 0xdea3ccc83b1012 0x2424435492f80ae 0x8b41e64935914e 0x1ee2112c209044a)) (q (w 0x24ba1e6c1850f32 0x1fac44f8c2907d2 0x32ec458831f090a 0x229c6538429084e) (w 0x64c140883b1012 0x229a2ebc5d716c2 0x148a3ccc8891212 0x20241e688950bae)))) (q (q (q (w 0x208c0288775030a 0x1e64404405190f6 0xcc0dc41859076 0x6e21e6c42d0cf2) (w 0x10f41e6802f1906 0x10b619c81b8879b 0x10f43f58373005a 0x124c458848507d2)) (q (w 0x1dd40c2886b079a 0x1c5441d402d84da 0x20243cb8889114e 0x34243dc41858eea) (w 0x231c3698889079b 0x61425088b1058e 0x117c01688950326 0x109464d842c830b))) (q (q (w 0xce01983a487d3 0x109c05882c70f95 0x21ac0378d2f1162 0x61401981b907d2) (w 0x1dd4404826d0326 0x225440288a68067 0x20242208889005a 0x3ac499402d8066)) (q (w 0x9b411281b48067 0x209c56b8a5c830b 0x6143dc883b04c2 0xd4417c41858326) (w 0xcc0c241b9838a 0x2b5a016c02d088a 0xce41d8261104e 0x206445841858f72))))) (q (q (q (q (w 0xb60168193030a 0x234c39584350b1d 0x2b0a0c2c6490bb6 0x4ba112c4af07b2) (w 0xbe602e81cb06ee 0x15b437a82370a41 0xbb4571865b0bea 0xe9608681c91892)) (q (w 0x20ec41389611121 0x12843ba85c71112 0x22c21f4c7b9005a 0x1ee40c983e90066) (w 0x25b4336816c8067 0x3040c982c504f6 0xb43ba80330f2e 0x1712016c87b00a2))) (q (q (w 0xf1c2a7403380de 0x5b61e1835a80a3 0x134a1adcb7b12a5 0xfa649683c39a06) (w 0x109a216c33b0fc5 0x7144cb4435891a 0x22c2291c4f113ea 0xb1c162879719d2)) (q (w 0x148c19480ba8b8b 0x287a291c261127e 0x16ba2e3c2610182 0x23dc06a8ae9078e) (w 0x19ac01180b90086 0x2b5c50f8cc908fe 0x9844dc8ab70616 0xb3417885c70afa)))) (q (q (q (w 0x1bd459084388baf 0x201c0e28b25048a 0x10e61a88115098a 0x17d61788261143d) (w 0x346c29c46798162 0xe2c1ca84a48e2b 0x1f2e2588c30872b 0x117c23b894d084d)) (q (w 0x274c69247e3881e 0x201658b8b708fd7 0x209e39286e702e9 0x288a497c2f51375) (w 0x60472e493396d6 0x34042058cf2929f 0x34ec477440b84d2 0x254e49686ea91df))) (q (q (w 0x197c0e28b9f1009 0x31624aecb710df2 0xbc44ae49778b6e 0x13143e8880a92bb) (w 0x13163cf8823102a 0x28da1fbc3f711b1 0x1407b479f80de 0x197c37989f08fa3)) (q (w 0x208e1aa836a9017 0xdda0b0c46f02c1 0x15c454b81090386 0x1ce440587328387) (w 0x12c445143778b5e 0xdbe1b784d89017 0x176032805d0c99 0x292a451c8b712bd)))))))) (q (q (q (q (q (q (w 0x334c14c8b1f0ae2 0x312a46cc57d05e2 0x34f434c45ef8bde 0x25fe2588549116a) (w 0x1f4211dc23b0c75 0x293c34c400d801a 0x263661b86ae8fa3 0x333225bc3d9096d)) (q (w 0x237c52a498f85e2 0xa9c3b949979192 0x31404049a7900e 0x1f0e25887c28103) (w 0x26f63b380c10f11 0xca42048bed12fd 0x2df428088b5086e 0x1ccc46486b70de6))) (q (q (w 0xd4427884b10e62 0xca400e45018a32 0x2df4021840912fe 0x2d0c45a8bd7086e) (w 0x232425883510a02 0x1bcc34686b70e62 0x241a00ec4f10e66 0x12c439b892d0402)) (q (w 0xca44e5801c8653 0x7639986f30f46 0x32ea194c01f065d 0x776682835f03ba) (w 0x5cc3618149015d 0xf5408e80970136 0x14742a3834b0106 0x197437a861716e2)))) (q (q (q (w 0xbbc54f81050cb6 0x379c27084db0f6e 0x7142788491090a 0x1dcc45288071072) (w 0x138c26f89431196 0x138c24a88cb0306 0x1edc38b88868107 0x207204bc2511072)) (q (w 0x22c444380c105e2 0xb142bd8839134e 0x841d4814a8137 0xc644fa816902ce) (w 0x194454486e90c1e 0x1edc0608c910c9e 0x25c3a781810ee6 0x2084162809b033a))) (q (q (w 0x214c4548083114a 0x1e5426f84e308be 0x12146f383b9092a 0x180454e40218922) (w 0x1d9400187668107 0x1fe400187fa812f 0x176406785b48137 0x47619f8508815f)) (q (w 0x165c11983a112bd 0x2f4c5da83110616 0x25d45ed864c8293 0x59e483808a8297) (w 0x5a622f83ff0645 0xb2c184821f0b21 0xc244898b4882e7 0x434570829c8303))))) (q (q (q (q (w 0x124c47e41838806 0xcbe2dc85a88647 0x1f6219fc43b1275 0x110468243a9887a) (w 0x5060a086ce87ab 0x1122057c2d3015d 0x98420644498a4e 0x12462bb8854881b)) (q (w 0x8920b8c0ed02e1 0xc942f94225869a 0xefe12883be89bf 0x35920d4c0b50351) (w 0x80c12544e1873e 0x92e25988ee8407 0x66a0b3c12302cd 0x42417c419b81a2))) (q (q (w 0x80e101848285f3 0x52208dc7a30235 0x14c428841499766 0xc7c2088825118e) (w 0x3882208c2c711be 0x1eda241c31f0c9a 0x89a271c83906ca 0x82459d4501933e)) (q (w 0x15fc22885928a23 0x21fc00188708aef 0x2d444a287568b6b 0x17ce2de8e5c8bb3) (w 0x13fa307c3dd1ab9 0xaac14c46178436 0xa9466842ab855a 0x1b3e1788376855b)))) (q (q (q (w 0x334a156c2ad1021 0x109a379c2f11ade 0x5b4219471781be 0x4b20b6c10d192a) (w 0x6fa031c063018e 0x99c2b5828f02e6 0x160c34c412d84d2 0x28ac2ff89fd174a)) (q (w 0x16c2134c6570cba 0x1ec465382b90162 0x13a425385a3114e 0x2edc40d843d0936) (w 0x220400188730b72 0x2b41f683ee851f 0x16e41d7828f09ba 0x22040018873087a))) (q (q (w 0x13bc0b7832e851f 0x10f424d85b9051e 0x109c440800310e6 0x22040018873087a) (w 0x305c3ab428f8936 0x4b414e432f85ea 0x4b63d182f10532 0x1a5226ecba90f6d)) (q (w 0x1a5632e89fd094e 0xf4c2a282090aa5 0xf540f88227190a 0xf5619f83f910ce) (w 0x137408682f10d29 0x208a26ec7731042 0x131c34c831700ba 0x337a34ac405080e)))))) (q (q (q (q (q (w 0x23a7c403123e 0x1eda3cac8791152 0x100c4d147d988ae 0x221c3ca88069023) (w 0x2c343db42118422 0x1d740f789c08f2b 0x11b46498021113a 0x19744fe879510d2)) (q (w 0x22c445284dd19ee 0xa8c41082a710f2 0x84441c89a7110e 0x1f6440384cd0c46) (w 0x269c15188211072 0x2292010c8070422 0x840eb87b70872 0x10e641c821185e2))) (q (q (w 0x20e45ac82fd109d 0x22c44438acd0f6e 0x1d7409a8cba89bb 0x4d643c8869113a) (w 0x4d46c68bfd0819 0x1bd426e88a5038a 0x195c32d896d1512 0x1334443843911e6)) (q (w 0x22c417e844b0042 0x208441c82610f6e 0x332209accd1054a 0x84444344398572) (w 0x151c11342119162 0x379a3aec4f516e2 0x22740ee8c83090a 0xa7432d86f50eba)))) (q (q (q (w 0x229417881c5067e 0x43431183f91162 0x10f43b984cd0fd2 0x8444348b610552) (w 0x221c01081d7026a 0xdcc1d98bde83bb 0x1a6034862e8c47 0xd2c2ff8aab06f5)) (q (w 0x43414e81830cba 0x229444382f1038a 0x8422383f91162 0x77443c81350ee6) (w 0x8410888688043 0x3634062840c8043 0x1bd4544865712da 0x77614d81358cb6))) (q (q (w 0x8462018a7313fd 0xcc4358856f14d9 0xcc6064819d0f82 0x762010c0211071) (w 0x1f0a0ecc65f0cea 0x1d762fb86010db6 0x28d2189c39d0625 0x845f847959892)) (q (w 0x117c4b147c19072 0x224c41c890d0f6e 0x1f0443c8021088a 0x8444947b7910e) (w 0x206e1288aee8fb3 0x105420284070c3d 0x137443c48218836 0xc5e611831689bb))))) (q (q (q (q (w 0x29142b681c30776 0x232434789a31742 0x17e42fe847b1252 0x1bc192813116d2) (w 0x208e5d587aa8387 0x15b44d186b10cbe 0x14c419284fd0ade 0x70c3c482e10b4e)) (q (w 0x213e19888151106 0xeec1cf840504d5 0x2e84522841b1346 0x213c3758691130e) (w 0x20b40e187890936 0x220c42288870b72 0x48c22784cd064a 0x1a82427c363081e))) (q (q (w 0x2f2c1dd86a188f2 0x35845d08a450836 0x1bac3008691130e 0xf9a429c3250dda) (w 0x293c351853b077e 0xeec1c386450cc2 0x11e41928ba1148a 0x19d445987aa90ab)) (q (w 0x8842c688550d26 0x15b427e8c231ab6 0xc9420d89a31796 0x211444184cd10a6) (w 0x1a8623386a090a7 0x113c3cf88531059 0x213c20783630246 0x304c0df8b088f3f)))) (q (q (q (w 0x10141f38290837f 0x5441c2838108ce 0xc94128812f020a 0x38ac35280c30c02) (w 0x31c05b864d0c0a 0x99c159830900de 0x220c29d81bf0b02 0x13d419888150082)) (q (w 0x1bc3198bf70cea 0x211432c80c7016e 0x6fc4164291905a 0x211432c8291057e) (w 0x1bc3198bf71106 0x20b20dfc0c7016e 0x4c430081bf152e 0x28fa0dfc60100de))) (q (q (w 0x32fc3c442918c02 0x6fc44382910186 0xcc440a804110fa 0x32fc43e41bf89ea) (w 0x30c40a87890082 0x9aa148c4f50192 0x291420283bb07be 0x24a434789a31742)) (w 0x4c45b485f90bfa 0x2114266806f064a 0x221c0ad82911106 0x4d7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92915846799445),(1,16979255381),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,153933305790469),(14,7768700182563646550120300613918744),(16,16913277052),(22,11073994836),(24,8449563658843489476772),(25,89464311009554755215458329),(27,28412966742127634680979463),(29,2535563673064448460006931931799569),(30,38387195256953955764576297),(31,572010483016966175),(32,8412530502476195242009),(36,7969822190145161560199),(40,1648386740300013614),(41,761166616981053492),(46,14647043593583743614985),(49,10330559509787341668357),(52,1771072099553237975057),(58,178283314408939000453610389508),(59,689131017068421206),(60,972888033719361671),(61,33249260523596731722121289),(64,14499438108649850052614),(65,238054266839062),(69,534845713462633787397194891280),(70,7416352314489421627529),(73,828761848916713625),(74,1335320),(75,139102449238040),(76,4686022481711024300057),(77,139102449369128),(78,6896712543703828633564471602913300),(81,50778094427529468568731668),(82,83568722632727),(83,3468235600881009205267),(85,4685896367176086364180),(86,9445872500154973249752),(87,68725181423645),(93,93393320049403090404974596),(105,16980418748),(106,20771337599837721755763337266649415684),(107,207993875794555023565875363844),(109,1031441426146336915),(110,572008833749540902),(116,815235655193903190),(119,9445872497403442348194),(120,8117540287063193264261),(124,6937351691901245574964989965533191),(126,1261054626988498963),(135,172884213733421723996520405304915253436447),(137,140753327480999),(141,51509329334359951176778211917119528966),(142,1062975420772294862),(143,1153051260939264175),(144,1237125),(148,9335079439123485098071),(150,63144820938417884861338463624692416516),(153,9335065929974742982809),(154,770029838001851637697752670233),(155,6198497868668134137896),(156,238056146190396),(158,17614035677212176345102210519787421700),(160,9445872502352989462685),(162,11274805288),(163,11363757328498919055401),(164,7708107968795103873711117114556476),(165,983009019209995691254937231378),(166,69952773394358380187960934883754450966),(168,10404368998033204142103),(169,123706400555032),(172,139103590318248),(174,38388006895679902000422967),(175,262463237744553761983627837444),(176,4612122919274128515092),(177,1441203012210237461),(178,85837127758382136922685460),(179,455610297135174791814160039952),(180,9445746397711776751709),(181,423386195406520339),(182,465523892287816603229916375061739807645702),(184,8412674674295496188036),(185,14020966716627682312237),(186,13134568225872584286281),(192,4686035995257343541296),(193,26297272838396777641328665),(194,93394131737687874263891990),(195,15089819494550180372486),(196,139103590621397),(197,69292256807205571728195901653097193508),(198,2941237),(199,117108928127037),(200,1335350),(205,25692699261630871540932613),(209,3984960646211910934569),(211,1139536065151541448),(212,391842307055493139),(213,732948758531360015135107252228),(218,810742502202318980),(219,1026915284316102788),(220,31133049917338539434254358),(221,1026919682631049348),(223,130869946602942799588696089),(225,2150185507567379850920091256561684),(227,9335079445721897410760),(230,10846928735012546469894),(231,140750978621593),(232,4685936918815998140441),(234,11678310534),(236,130868507639794965915443237),(237,12581143367518601535526),(238,2089338269688743300257584777469974),(239,77380587534761645697310888),(240,89462466222551896017911816),(244,2693503890926592098321),(246,7859141737249185743005),(255,3468379737509561810964),(256,1585335794821480533),(257,2150158271677774314972788484948017),(258,2576128490155799620174094440710188),(259,307041168527758110209454997532),(262,309517049676330112222436499502),(264,255041945365640247503338283028),(265,119688342114800850189107244),(267,314474552710761668426156384304),(268,102266259734690),(273,2150173131189928875084353894891550),(274,436896997912944662),(275,9445868003702574022860),(284,1612464595372122159),(285,14905469169393964777511),(287,6247244631740855176926266120110086),(288,38387195238940657974698025),(290,12654930343813439741990),(293,29319845718411576177057817),(299,837766849014022289),(308,423332035787267096031237719812147538812953),(309,37387722026798190530618537631776186385),(311,4685936917164583174191),(312,60450976917650274733588505),(313,101716167409688),(316,9335047913926496157736),(318,6973684508163130572936),(327,139103321694310),(328,76468284720284484579303445),(329,1585335794821341201),(330,124825649622825273462874167),(335,1031440876323643561),(336,1139529467276009619),(341,1396149423549374486),(342,1013419877589385268),(343,140750978719897),(344,262462330902642123870004674578),(346,1139530566720929996),(359,51177427936563469212387985891740778502),(362,119860593524862),(366,851279847053607069),(367,1139514621721690274),(369,1950133958419488806),(372,175930249535519),(380,3800358072196891090951),(381,38387896273771052065546287),(383,14093884489946221633567),(384,191),(385,14966907014),(390,209465488793694),(391,122113314174698170788184105),(393,262473514794769751731304177668),(394,262474421489161483201370275844),(395,59152795997940253175832060721264664582),(396,10920936384940078211079),(397,887298196832829572),(398,896305396087570564),(401,1139532216055480416),(403,1589821251701121029),(404,11953868503918762827785),(407,572024229194072095),(408,3726625148993387438105),(409,3657466508899914249398273591088798048700645442),(414,125907571744901),(415,123709353992393),(417,954875284611965060),(418,1026932878649892996),(419,1026937276696404100),(420,1026937276964839556),(429,6490633536406168386434417777876998),(430,15053002578593220976646),(432,13826056326),(434,69824827285535),(439,3579082725447514112020),(442,71637267500358471861739718),(443,38387896273771049448300582),(447,15839568035),(449,3468379729263627280404),(451,119688268305299409180672066),(452,15053020595190753755202),(454,923326993851793540),(456,15237474527328594370598),(457,932334193106534532),(458,1135030266232430748),(459,124826276812127629019258942),(460,986377388634980484),(461,1139534415078563993),(465,279256163923689480),(466,31133049903827740552192025),(468,123709353918621),(471,118761551700173),(472,9445868003702573760684),(479,279245718563242001),(480,56826403581734852208456436321410400260),(481,23623114844),(482,563008784071827497),(484,972888033585070214),(486,1585336344577278039),(490,5192920848324933020746045862650025),(500,28790497372),(503,119860593524838),(505,1441221703438344221),(507,1153060606586519697),(509,12544348973408069525524),(512,26297162171439285639913479),(517,4501446954581060010003),(518,886454532439467932373360123908),(520,126038965866607537734197269),(523,554643081466860567089119567896),(526,77380587467187851822014488),(528,1031443625974988949),(534,972894630990520453),(535,626465669925704055467770585257),(538,986407079945412756),(540,851214418124881942),(548,4095636594410358423596),(553,20937876489859058136833828505528745992),(554,1261048029516038161),(555,382836208453279769),(556,77379554463061318557016224),(558,463918594066161671),(560,1139534414273028249),(564,31133418946813199999688726),(566,123709957939360),(576,9445746396615218012313),(577,462816753787436183301046310123763551748100),(584,9335079442972648472761),(598,1585320401255964703),(603,1585320400450560031),(607,519972560685230346670207241320874834755615),(610,1474612),(611,108210962383546307593183300),(612,6161491774034134876168),(618,1585381974309847132),(622,16913170556),(623,15385039471619370197028),(624,2515281262251981731508037960089628),(625,138546988941399),(626,572013233608237111),(633,1153060607592529974),(635,1139536614907257008),(636,38386973864503724162400276),(640,9445868003702574022853),(642,1441235452165586968),(647,139103590449315),(648,138551150108828),(650,3800421137435417001991),(652,38388006954235494054682697),(655,1002816059322052934992117514246),(657,255046176163273525740431646761),(660,2089303612203383391475212316983300),(661,1603340297994674249),(662,1396207702229049397),(663,140212620182001502745039476981979731525657),(668,1639370194458083372),(669,1819512527802261548),(673,16980312248),(674,1135037413527748780),(678,71637267356225689452093606),(679,1648386740299874350),(681,16040706222),(697,1927607717301207090),(699,1711436584253612092),(705,1540281106178498585),(707,1724947384947802165),(722,1711436585126027349),(724,1153060607929000124),(725,1589840494832894014),(728,4685896366076104794132),(730,139103523471460),(735,1751936540138848260),(736,11437553313091718209561),(737,1769950938648330244),(738,7969952790684251955253),(739,2287666511357753401369),(740,102770058275970783923052564),(741,1823994134176776196),(742,3318039),(743,1842008532686258180),(744,1153051262079803537),(745,15385147558008749203476),(746,1139532216055480348),(747,4686036002953455116317),(748,572025877991751711),(749,3547445),(750,1860056471401062438),(751,1139534415614607388),(753,4649016406322035966007),(754,3791296842547965798876687812898302277837701124),(755,1751958533056086060),(756,1139542110049312935),(757,125908377051269),(758,1153060606787821713),(759,108210298300759652438523911),(760,1139511872942481555),(761,1013430876934242449),(762,571990141716307988),(765,3449113),(767,3514649),(768,3547417),(769,140752589234329),(771,139103322153144),(772,3318043),(773,3350811),(774,3416349),(775,1585320400853246025),(776,27808503967456348474646548),(777,633901768472689502878735704105),(778,562974695184695304),(779,13134568224772871036973),(780,3547423),(782,1139511872942481561),(783,262470492295739760873408970758),(785,68916926151808524284928198),(786,228701438812189),(787,4538385486423817625673),(790,1819512527667970077),(791,1771072099553237975048),(793,3547433),(794,126035017979635242799349786),(795,1783483730447679532),(796,250090185208498719256916205588),(797,1819512527466643500),(798,1842030525603495980),(799,32038674262801896899411984),(802,14499618272979467206722),(803,15100879001),(805,27917795388),(806,1787965337157812228),(809,1441321209106374676),(810,3210003715043230998553),(812,14942245541958624911366),(815,3547447),(816,14942340130748496445506),(817,124826092304153396034289690),(818,9445872493554681790621),(819,4685896367176019271718),(820,172881887584468717800025651669693069017118),(826,3547457),(827,3252549),(828,671106167493550133),(829,11437445230550093045801),(830,423386198627786759),(831,886396201694690895436865437737),(833,3800421130838347137049),(834,115465033918153988346667033),(835,981897982156275784),(838,3449161),(839,3481929),(840,3514697),(842,32704756601788351189812915342715224059542629457924),(843,1026900988382969956),(844,14610298737421724516418),(845,125359158239381),(846,119303454654518),(847,4685909891718528278550),(848,2535563672762438451610998977085456),(852,14906410433264178659369),(853,4612100396326377136148),(855,8032705751221024315005589015511069),(857,1010196854899879905402200621122),(859,3449175),(861,17614238568165740544017971682778382365),(863,900800198816596040),(864,954843394345042004),(865,1134987379439861884),(866,122406174444905658178486278),(867,633901773380000877872617373853),(868,30527664611779644701933609),(869,2555846082366163931527589801771038),(870,80273342496894),(871,4686022494356817502246),(874,247718872306884616),(875,436899746759016496),(876,80273342496854),(878,80273342496822),(879,80273342496870),(880,684627416702812184),(882,15385071001765033975876),(883,3449189),(884,3481957),(887,255046176679795866753950859272),(889,572024230267813943),(890,3481959),(893,32947139744644019507281964),(899,1008886589873487968),(900,11363649245956488470569),(902,15101264056),(903,1396163717401862163),(904,14647097636781151133702),(905,2576175536713622981926657091674158),(906,940944446718709457690255130700),(907,990910679572783251),(908,1139534415280119956),(909,93997782959210404992327709),(910,15385039458423552778281),(912,562984041973194790),(913,2213857015963387609108),(915,1585335794821341257),(918,247727118509875222),(919,3210003715043230982169),(927,28412966764657727445843988),(928,756683907134595081),(935,31133049971391631775154196),(939,175930383761439),(940,562984041973194774),(942,1265581320789745743),(944,1031448024021803144),(952,21104030009139818081447655068085469228),(955,124825391327875845084078121),(956,8701416189552167964401422949335060),(957,4685864846376405737503),(959,3468379737511575330847),(961,103374595022295089633746975),(968,1860039978256883743),(969,140750978744473),(970,421967749342211455522458759613479662010372),(972,567493688914419737),(975,537296505600023135474176696340),(977,67),(978,80273342496798),(986,2535541387120651961329219939827737),(987,138550613057660),(989,77380587534779240031101128),(990,15369609379),(991,9445746396616023679136),(992,138546787311701),(993,15238595941778422685775),(994,28412966764657727714304022),(995,26297272838395678129823769),(996,16980279350),(997,4686035998008136097852),(998,175932799639600),(999,11807069258436193099836),(1000,2150158270771006118240176891420676),(1001,1945624866401779772),(1003,118761550553109),(1004,16912449632),(1005,69217054376098769127833685),(1006,76170591758968490332553369),(1007,139103590580424),(1009,65289853261284844677865524),(1010,71946493676245762537683182017566621702),(1011,762648444786766013192722620457),(1013,14130777965446639697951),(1015,572010482547023901),(1018,59152694578462176571797440854736879652),(1026,314473646274732458521425010729),(1029,38388006895679900456771609),(1030,572025878662783007),(1031,4685909891718528278553),(1032,12544240881519320178708),(1033,954864831465685016),(1035,3579091728801498013704),(1036,139102516486297),(1037,2287643985662028464145),(1038,26296424243129542303227924),(1039,1531274456680013892),(1040,841831266642862133021270769670),(1041,1396163167176245273),(1042,1711436585126035509),(1043,14056905429558061867081),(1051,32644723813294625893433412),(1054,31133049917337438513209366),(1055,1396163716932083743),(1057,959367887847760005),(1059,98966516506685),(1060,13422362687),(1061,3210003715043230998548),(1062,567501386703773721),(1064,4685864846374794895368),(1068,1720444882952609847),(1075,1013427027637223560),(1083,69274131832857),(1090,436900847075950640),(1096,3210012724991399206937),(1101,38388006882169101574660118),(1105,3813571725788089097428966604677465285943738412),(1109,4686035996358532849689),(1111,4612068869479382556701),(1113,175925887426591),(1114,12618036868861838114889),(1115,12618036870511105556559),(1116,2951807853050911178760),(1117,3579091739243838603272),(1118,6936804533563372576901),(1119,1720444885033271358),(1120,11879637126),(1121,1540282755446382614),(1122,14021056788617746849869),(1123,15385147558008749203492),(1124,3416421),(1125,140751784026265),(1126,3468379737509561810952),(1127,13023964316573926596644),(1128,11363577188362450542617),(1129,3383639),(1130,126035128835757662777286697),(1131,3383607),(1132,38094646287240815666656592817443839610492536848406),(1133,108202661339699891323461673),(1134,1711436584522055740),(1135,3416445),(1136,4612172460519632535612),(1137,4612235513113774637133),(1138,309521886043794948981476966473),(1139,3210003715043230949396),(1140,932355636939006087),(1141,981897982156013608),(1142,1860056471401062422),(1144,1540282755446104086),(1145,11437373172956055117855),(1146,1585320401322975249),(1147,3383679),(1148,38387195256940211869229097),(1149,4686035995259021262879),(1151,3800421130838347161625),(1152,972894630990749829),(1153,1387154318519672857),(1154,1067469668241670228),(1155,119302649348120),(1156,3800421132487614603289),(1157,255046176679795871702692831273),(1158,990910679572979865),(1159,3726481016211514793992),(1160,1008859098928193607),(1162,140754468774108),(1163,1134976381840236629),(1164,3579091739247999860758),(1165,4686022494356415168604),(1166,210562987049040),(1168,3121461),(1169,140751783927961),(1170,2548021),(1171,567506885604466773),(1172,3416405),(1173,3468379745757912539167),(1174,3514721),(1175,572025878327296031),(1176,279252317310844957),(1177,4612172441276031361046),(1178,7379265130869316460569),(1179,3449173),(1180,67400824447229518330118164),(1182,101715093651496),(1183,11363649245956354228265),(1184,1720444885033271343),(1185,140751985352873),(1186,3137857),(1187,1013428676904665224),(1188,2629943),(1189,4685936895723636596744),(1190,689132662241525788),(1191,9445746396616224612497),(1192,7969952819276588228756),(1193,2924897),(1194,1153060607592603709),(1195,1585320400316342301),(1196,6198795141428650868776),(1197,175930383654953),(1198,4685968447312864141353),(1199,262470492037476332793191841836),(1200,140754468700221),(1201,436899747228737567),(1202,1031441426146336916),(1203,139103590686933),(1204,1139529467276009620),(1205,68916741666347340694356100),(1206,3416373),(1207,1585335794821480477),(1208,1265544484197122068),(1209,38388006895682650913603639),(1210,1261030437598470149),(1211,139102516748472),(1212,1261037035473543173),(1213,119307279974472),(1214,2924885),(1216,38388006850642805812437047),(1217,1139527816062607517),(1218,175924880678941),(1219,3514709),(1220,9297843613625530097688),(1221,725163659088871452),(1222,8032705751221024314995693410861085),(1223,1441221703438245905),(1224,3383655),(1225,2941285),(1226,1720444883154198590),(1227,15385147566807593812028),(1228,1010191112170163810792387452994),(1229,1153060607928737949),(1230,16040648878),(1232,25388807397082652290990086),(1233,12544240880419607224340),(1234,14647106643980540108804),(1236,37783433282875301464260644),(1237,2150158272886700134584116373004294),(1238,45942760228085208269119512),(1239,38388006873147058443141158),(1240,101708449873944),(1241,1396185707164614694),(1242,27649359932),(1243,270246217769074719),(1244,571990141716283430),(1245,572025878327312444),(1246,702645110525304853),(1247,116553870204983),(1248,125908377215140),(1250,274854729019115366590001463342),(1251,14094753694022032130095),(1252,1724930340168548422),(1254,1134960438653132854),(1255,3579082725450735730696),(1256,3579091732649990471688),(1258,38387896201690914952200230),(1260,15089733919008555704326),(1261,1711498158918287452),(1262,8744585450038398099592),(1263,4685864854622742945817),(1264,4612235510914550038588),(1265,1387141674270367780),(1266,419244492735331101101125312557280397508614),(1267,1603349094557589540),(1268,12618144956902162448454),(1269,255043456596755788029891911700),(1270,1589804757013643302),(1271,175930383720496),(1273,1396149973036736550),(1274,13134545706772720951337),(1275,4686022487209388245054),(1276,125908377215139),(1277,3121495),(1278,3514711),(1280,3579091739247999762454),(1282,4686035998007800537158),(1283,972891882211803271),(1284,10920927384338698674214),(1285,3579091739247999860806),(1286,1396185707164639270),(1287,117110136406169),(1288,671105619348324376),(1289,436900847075967036),(1290,557133772436545375752388255765),(1291,11363757346091440709657),(1292,1387177408264028180),(1293,1540282755446382662),(1294,563017030140674077),(1295,279256165802983444),(1296,846844682422641374280125177878),(1297,563017030878871612),(1298,563017030878797872),(1299,572025875844210726),(1301,1878069770868924493),(1303,12544240884268099321929),(1304,1261038133911388179),(1305,69217054268010726790176788),(1308,119860794826885),(1309,563000536660877337),(1310,1540282755445891091),(1312,4685909894469455069254),(1313,1261030437330010129),(1314,12101392913613734617113),(1315,1153060607593242805),(1316,1026930671908069430),(1319,14647012062339038109700),(1320,563003285439946777),(1323,648587622084124745),(1324,1711436584052219964),(1325,15385147558010427047996),(1326,17248010364),(1327,4648971352731428495380),(1328,16980418724),(1330,1396149973305188390),(1332,101167217877140),(1333,1391682107537244198),(1335,139104194527408),(1338,60450977016723968642056217),(1340,93695551328666361425813529),(1342,572025878662799389),(1343,2287643984011888607240),(1345,15384998935374231478297),(1348,3481897),(1350,3210116313280386637844),(1351,4686035992509906599961),(1354,3394583760612538630164),(1355,1261038134985170951),(1356,270242367599198228),(1357,279249566853939220),(1359,1396146123605008409),(1360,3691192343),(1363,5838675991),(1366,118761550749717),(1367,8523341878),(1369,1540278906014556182),(1370,270242367599198216),(1371,572025878327296055),(1372,1711436586065690677),(1373,1261037034399662085),(1375,2213848007114865426452),(1377,3579091736498750930966),(1378,92365487071272),(1380,14093884496543895789647),(1381,141301472264276),(1383,572004987136565279),(1384,8456233015),(1386,1396146124611698719),(1389,4686035998008270037021),(1391,175925887311889),(1394,954810955395948567),(1395,279256165937102870),(1396,1720444885033271351),(1397,14093884498192760496183),(1399,279253416688271382),(1400,163279154610184),(1403,1013431426488451100),(1404,3210116313280386670617),(1407,123151745278007),(1408,972894630655205529),(1409,15385147566807594008612),(1410,562997787881807901),(1411,4685720713594532995080),(1414,103367843513964111937658905),(1417,1139534415280120004),(1418,55617266207344130883035289),(1420,1607853794636169276),(1421,38388006841633956014825492),(1423,314470321470415540720478142508),(1430,9445746394413442785361),(1431,1860096054423994406),(1432,1873567272162672702),(1433,140754468774076),(1434,14227914835),(1435,1153052361591693488),(1438,572017632124321840),(1439,31133566520768538924982345),(1441,13208332683068834390054),(1443,2854801675435523449551236626755902427147452436),(1444,1711437685778513980),(1446,1720444885033402430),(1447,140752589496504),(1448,1720444885033213983),(1449,138548934582326),(1450,138548934918205),(1451,1135017067729715261),(1454,4685909891720541560857),(1455,14093884498192089202719),(1456,15101141176),(1457,1396163716931960863),(1459,102762421323924269040902169),(1462,1032498819066746063026261762116),(1464,13208364209366676987945),(1465,1585336894333083677),(1468,4612122901679794528278),(1469,14942159953224739758086),(1470,13134644785966536564809),(1471,4686035998008270356542),(1473,572010485097603134),(1474,25568968752),(1476,1396149973036507155),(1477,13208332681418425950249),(1478,8701468188776658409987367395074069),(1480,27808430076882417189330964),(1482,990910679572979869),(1483,1139529467276206237),(1485,1909596069181636702),(1488,99135643833552435346219033),(1489,1265581320588156950),(1491,1261048030589820950),(1493,1396146124410314777),(1494,1585335794821406800),(1495,208924121587772),(1496,120960776314901),(1498,208915598639163),(1499,1153060607123431581),(1500,1720444884831576111),(1501,6896281739058667973788143892611076),(1505,14094708658021262041135),(1506,262470492148165809933201719312),(1507,1396149423549374502),(1509,12544348975607361216585),(1510,1396146124343336982),(1511,12618144960200965808201),(1513,1711543788650594349),(1515,13208364209366677250121),(1516,1261054627659587589),(1517,1261055727171215367),(1518,13209454080476299665487),(1519,68916741666351189388239046),(1524,63473212927221098099327446318045315116),(1525,107606942186589563183054925),(1527,905332389907144840),(1529,14094897809210108289103),(1530,175930384293947),(1532,108312969494662),(1534,1333088032240345093),(1537,14094897809208564785231),(1541,3800308532600855928854),(1542,269902968788186869195566759980),(1545,1819512527466668073),(1546,119860593524822),(1548,279249567927812104),(1549,32946918275626545650696196),(1550,29058646076),(1551,572024229194088508),(1552,972894630655205523),(1553,13134536697925339521029),(1554,279256163923705876),(1555,107607384908447333017559113),(1557,8412688192242478907524),(1558,8412688192242479177875),(1559,139102180466737),(1561,2941239),(1562,122408425186410819356295234),(1563,119688342092277903713206338),(1567,1720444885033402462),(1568,387339807073968136),(1572,1396172513025081391),(1574,12130544221903226470881691335905116169),(1577,175930249420817),(1578,12544240884268098854917),(1580,140751784190136),(1581,1585320401457192977),(1582,175930383761463),(1583,2535563671855448907461402672087084),(1584,139104060448988),(1586,1026929028479910053),(1587,564565946697609658356819239060),(1588,14056833362067144081428),(1589,31133418946813199999639560),(1591,4612122919274464043068),(1592,65288783476248604302254213),(1594,68916630936333955546546329),(1595,8412544059460069523588),(1600,1031445275444158665),(1602,1153051262080065712),(1604,12544240884268099248148),(1606,563003285842878486),(1609,9445746397716005167305),(1610,12617964804669589348377),(1611,1387141674270367764),(1614,4686035991408918585373),(1615,1013431976714764448),(1617,175925551824927),(1618,11843246591219194896409),(1619,139103322153108),(1620,12655038445049581330454),(1623,3579082729299630284831),(1624,175930249560117),(1625,1711437685778513949),(1626,11363577188362316300317),(1627,1031432078888337540),(1629,1031443076219478164),(1630,139103321948317),(1632,3210102802479491235860),(1633,103366240968852),(1636,279256165937201174),(1640,15101001881),(1641,1720444884832075831),(1642,270246217567690774),(1645,1396185707164614678),(1646,1396185707164639254),(1647,12618036865013211799574),(1649,1261048029516054545),(1650,1616862088905768998),(1651,38387195238940657773371433),(1652,1139529467276009625),(1658,255046176679795867854066466838),(1659,11437553330685045284889),(1661,564565947324812474808181899412),(1662,119309629563028),(1664,1396163716931960851),(1665,794719),(1668,1585320401323089951),(1669,1013428676904648840),(1670,68010047175511386971357332),(1671,126035018141776923609833493),(1673,1441185969645887505),(1674,215421516141055859897210675204),(1678,421967749342159458715783104809592705564676),(1681,1076479072157638852),(1682,11437553330685045162015),(1683,7261914757906635710466344683380773),(1687,16980418780),(1689,4686036005155297280085),(1690,119311306506264),(1691,15385147560759206117436),(1696,15385147558008279416877),(1703,226503556562992),(1704,193520556818509),(1705,563017030140936221),(1706,1540340480276619286),(1707,15089828501747556081668),(1708,117111143178393),(1709,13134536697925339783204),(1711,1603411766250586148),(1715,119302783664152),(1717,1026913079789002789),(1721,51177306242105847302383458256748167174),(1730,14906410421716219519017),(1732,124833028351988749761298454),(1734,11363649242107862130708),(1738,119687567288493311217205314),(1739,1387155418031472669),(1741,11437373172956055117849),(1743,31133566511758590756855849),(1746,462799306899207946952516221462738133770261),(1748,13826056343),(1749,10773132750418941878293),(1750,1819524075560099884),(1751,15385147574503235821645),(1752,1612356293946564646),(1757,1711436586065633325),(1758,12544240884268099321933),(1760,14906410433264178659372),(1767,227056332455986),(1771,648587620473184265),(1773,940944446718610369150523506732),(1775,13208364209364596613161),(1782,31133566511758590756855830),(1784,7969822190145161560087),(1786,114859316620739711664037924),(1788,1819512527668027438),(1789,756690507694317608),(1792,1603338098971279396),(1795,1396185159556325429),(1796,725163654659670032),(1797,9445872497402972487837),(1801,102266461036706),(1802,6862949995027451101320),(1807,1387164214124494893),(1812,756674562762661928),(1813,15089819494548301324294),(1816,170158797617892902265995985950585531850773),(1817,15385048483766427336781),(1824,13245226163519336554518),(1828,9482567807375242477704),(1830,314474552637006227775882338364),(1833,21103644603738430964414112925221240876),(1839,9335065932173967360145),(1842,4685909891720541560854),(1843,6308091860250353609142682482032660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac3a4817f1cbd 0x221c148879f0936 0x1e240e1882c84d7 0xa44020887d04d6) (w 0x205427a8883110e 0x11454c41c38662 0x13f42e782510b1a 0x101c1c486a11846)) (q (w 0x2f2c1dd839f0ada 0x2e8452289a30836 0x6fc34986b10dda 0x70c1928883108a) (w 0xcc440a84f50082 0x15b45be831684d7 0x19341c38a2e8523 0x29141dd80450522))) (q (q (w 0x1a4c35886ed1742 0x211405b80c7037e 0xa460e183251106 0x13c41aa8b7d1355) (w 0xc5e715835c8567 0x2df423c856d145d 0xf9c128862e86ab 0x11c1aa86450d46)) (q (w 0x2f2c1dd82b3062e 0x1ac43768ba1148a 0xa440df80410d26 0xcc440a81c304d6) (w 0x13d4441884500de 0x1bc45d4047864a 0x14cc23c88e4837f 0x9ae25888aa8387)))) (q (q (q (w 0xa4615f82671991 0x235c4698ab30531 0xc5e0f88c848567 0x89a12bc25b04ad) (w 0xc5c685425b87a2 0x18ea18bc3b3076e 0x23dc46c43318cb2 0xbd425c89f686ab)) (q (w 0x1ce433a898e86bb 0xe162be835c8703 0xb2c1268b851b75 0xeee4a2895a873f) (w 0x19ac339892d0f85 0x65e0cb861487bf 0xf9e16684770dad 0x15bc2b88e411715))) (q (q (w 0x11bc40f44058372 0xe061c08aea880f 0xd361ec834d13a1 0x15b625484091415) (w 0x4c409781031c55 0x3f41c4869900ba 0x173e1ec84d68207 0x12b430784b70205)) (q (w 0xb340a484d88207 0xe842c744b788ee 0x179a268c47309a2 0x12c0ea45e785da) (w 0x121c24b8c1483ab 0x11e023886c890f 0x161413382f70c69 0x1086210828c85ef))))) (q (q (q (q (w 0x109c21584410689 0x12c44788cc88857 0xf1c60644979952 0x1cac45f85af1572) (w 0x181632485db11ee 0x7662ed81d913c5 0x77220ac46f0829 0x4d433d41dd838a)) (q (w 0x293c61b413584c2 0xc0c0268d0a8c1f 0x1122026c3f908b2 0x12c40b04459963e) (w 0x2224001887a82c3 0x8f4022815e8c2b 0x3444fb82d10582 0x1f2c6998919017a))) (q (q (w 0x12c40b08a410afa 0xec2022c46f0806 0x15a44fb423d8a8e 0x772160c4b11232) (w 0x8c1e041dd84c2 0x18be1d38c1a8783 0x15121afc35f06e5 0x88413d43b7876e)) (q (w 0x18d63db87728443 0x1aa2349c4730ee1 0x1eaa350c95b1bf2 0x233c26946a5901a) (w 0x1b5e2be8a248d53 0x1ea23b8c56b1571 0xc43e479f8bb2 0x21b43cf887a902b)))) (q (q (q (w 0x207e51e814a8f3f 0x169a1fac3f509dd 0x9b415445a78936 0x213e165863c8553) (w 0x214e0be80e518cd 0x1e223b8c77104ed 0x62a42ac7870006 0x23520c5c19d12da)) (q (w 0x35a449c18b08be 0x4ac46185691aa6 0x1b6c30089190036 0x134c36888d3147a) (w 0x49e4b881269153 0x1eaa020c0410989 0x14c43e748bb807e 0x176c336872b1572))) (q (q (w 0x1f3e163857d12da 0xb1c467c5d90f41 0x23966a9878091b3 0x22fa477c35d0ea9) (w 0xf3247eccb1128a 0x29443e043cd8da6 0x100c2f149138006 0x5b2493c927123f)) (q (w 0x235c46985ff01f2 0x1924328847908ce 0x43406488d11476 0xc3e082c70806) (w 0x5b61a989aa81f3 0x1f021a9c2611431 0x381a49dc00307f6 0x1ee24a2c64911ae)))))) (q (q (q (q (q (w 0xb9c148496392c6 0x45c01185ca92e3 0x9d413b8e1f0a76 0x176c4f9829b1a02) (w 0x25fe13087a30cbe 0x2296c65f0a59 0xd743d5499f9b9e 0x10c08d49a78afa)) (q (w 0x26ae00187aa8237 0x24a47328da507f5 0x2bac4b98731058e 0xfee23784030f46) (w 0x3372477c57d11dd 0x2d24395865f0236 0xb1c1788a27007e 0xa6408d82969387))) (q (q (w 0x2054437411b84c2 0x9243648538902b 0x19844e286ff03fa 0x16bc22883ab078e) (w 0x2d245d7859115d2 0x15f40ec872b0e72 0x14e616382610f46 0x14e2364c2870989)) (q (w 0x330c262453985e2 0x272e4f38ab8938b 0x34da29cc5890a71 0x274e2378b6d0572) (w 0x1fe24ebc3650f51 0x1e224f3c7f7064a 0x18c09649f18942 0x19ac38f85f70cbe)))) (q (q (q (w 0x43464a82b30d7a 0xb02031c40305e2 0x37ec403412d85e2 0x27fe1b287ac8583) (w 0x2ada501c2cd0f11 0x4340964a1988be 0x11e023887e825b 0x4ba1fac17f07e9)) (q (w 0x2f640af4a25820a 0x2fd44ad8b89152e 0x1e8c33a865f0c02 0x91c577415f85e2) (w 0x17dc0b1812a9453 0x28d6135886c945b 0x179251bc44110b9 0x21b251fc0b7018e))) (q (q (w 0x16ac2694a41946e 0x171e16285c68b57 0x176c374872b1395 0x272e16382750c9e) (w 0x5ca522c2f10eb1 0x176c302866d0e56 0x234423c846712da 0xbc42be82c70f46)) (q (w 0x16444908c968c0b 0x248606082d30b23 0xb1c468899f0c91 0x100c00187c104c2) (w 0x216c000885c933f 0xa8c262400190ca 0x621e80009497 0x234413b8a150ee9))))) (q (q (q (q (w 0x2eac3dc4a1584c2 0x285650a892504c2 0x34181808d10cd 0x109c2d187bf02de) (w 0x14fc1a4408d8926 0x1fc63089151a16 0x1341b084db000a 0x191c046842f079e)) (q (w 0x16f4223894316c2 0x20ec50a8774809b 0xae43cf86d7011b 0x38540fa82b7048e) (w 0x8432385310a0e 0x3c4a184c5009a 0x1fc4a380551a16 0x5be22385bd0602))) (q (q (w 0x5bc2b281eb0a15 0x2d841a4801108b6 0x342c00285bd07f2 0x26720b7c44700fe) (w 0xed428085650486 0x342c4a3816f066e 0xfe422385bd00fe 0x191c046416f809a)) (q (w 0x111c4a184c5058e 0x23602680210b7a 0x2342be85870b59 0x131425382c70f3e) (w 0x16f402680211286 0x32142a38531088e 0xc0c4a381f1166e 0x111c2de8b6102de)))) (q (q (q (w 0x251c0f88b36811b 0x2d8404683cf07a6 0x3212046c5bd088e 0x5be12182090a8a) (w 0xfe45ef8227133a 0x14040f88d0a83d7 0x154a0f8c3f90ac6 0x1fc3b081f102de)) (q (w 0xf5418183cf067e 0x111c5b0804d011a 0x259c248404d8b7a 0x1ce457487d90926) (w 0x4342628cdd0cbe 0x1c3442e88290546 0x21ac25384cd087a 0x23602686470ec6))) (q (q (w 0xc2018a750041 0x1d8c046885b10ba 0x136323804d10d6 0x21ac42d840314e9) (w 0x217442d80030042 0x5be3238762811b 0x2ec440e408d811a 0x171c3c2885d092a)) (q (w 0x13140468001058e 0x21ac41482f10546 0xebc1f6868683e3 0x16e424980ad09ce) (w 0x13426681f10fb2 0x1c32046c08d0002 0x60b7808d0002 0x2362dc8603012d))))))) (q (q (q (q (q (q (w 0x23401082c71375 0x842eb8752815b 0x117c0568493092a 0x9cc27384c505e2) (w 0x16f438683f91286 0x111c02686470ede 0x14a056c1530002 0x54e05688ad133e)) (q (w 0x5be00084471a15 0x21ec0a9c1531111 0x124c12d82d483e3 0xfe44a38c93090a) (w 0xcd419c84470b7a 0x4026816f03e2 0xa8c070828882df 0x96e24a871683e3))) (q (q (w 0x304093810d1111 0x98412d8797058a 0x21ec01681f1098a 0x21c03f86cd02a6) (w 0x2b4223816f00ae 0x139a093c83b0002 0x1c341fc81eb062e 0x28ca0a9c4470b7a)) (q (w 0x139c13d845f0326 0x16f41fc87cf02a6 0x134010857d058e 0x3240938001088e) (w 0x2a8421c4153815a 0x9842e38855197a 0x49c0a987c905e2 0xa8c3864153815a)))) (q (q (q (w 0x111c0a984c502df 0x111c0b741538002 0x177c162889082df 0xbc40868a450fb2) (w 0x16f41fc84e71056 0x111c266816f098a 0x4026815310da 0x2aba056c127015a)) (q (w 0x125442389bb156e 0x16f4649894308be 0x40568447024e 0x124c6494127809a) (w 0x2b409387d90b72 0x6000804d099a 0x28a026c2e70bcd 0x25940588959058e))) (q (q (w 0x1c32051c7f90fe2 0x2b62258137127a 0xfd2093c17f0be5 0x128407841378932) (w 0x5be46584c482a7 0x96e0e481cb0661 0x32720a4c5770291 0x9ce2c4877d0582)) (q (w 0x3092151c2c70be9 0x235c1aa42b7820a 0xb2c2fc85f708ce 0xadc148812b1722) (w 0x9cc072875b020a 0x2c43f982a3098a 0x3092139c80105fa 0x291426280f30582))))) (q (q (q (q (w 0xbf40588589020a 0x1d6c15189588523 0x9cc3fc80b10522 0x3cc26242739012) (w 0xa4608687f081e7 0x228a151c4630ad9 0xc442b882630466 0x9dc32984631962)) (q (w 0x25b42e988d30ce6 0xb1c2fc85f70bfe 0xb5665787f0856f 0x1aaa072c0e50989) (w 0x9cc3f84301858e 0x11cc2e942738f3a 0x201a18bc5f9056e 0x22ac3f8427384e6))) (q (q (w 0xcd66378a0a8663 0x1d6c15c893d050d 0xd445008291066a 0xa1e26288010fee) (w 0xcd626284451219 0x278215bc2b70261 0xb5219bc57f08c6 0x31d216ac40308de)) (q (w 0xcd422f82870146 0x1fe426284b3127a 0xd6445440a385aa 0x1fc2143c4b31402) (w 0xa4414384770f6a 0x20043f980a30eb6 0x28c40688088147 0xe5c4da40a38f3a)))) (q (q (q (w 0x14cc1f088e0850f 0x9cc05187fa8523 0x4540dc40a3900e 0x6b60d684c484e7) (w 0x1312152c2a50989 0xa242624285850a 0x3b607684c48513 0x1312145c28b0989)) (q (w 0x22f4262428d851a 0x3de13680f685ab 0x131206cc0d90989 0x9fc26240e181c2) (w 0x3d607a84c484ff 0x1312140c2810989 0xb5c26241af835e 0xb6616c84c485af))) (q (q (w 0x13120d8c1b10989 0x9b40da41b38366 0x6ee13681ba836b 0x1312141c2830989) (w 0x243426242e185c2 0xb7616e84c486ab 0x13121d7cb010989 0xb7c26243cf94d2)) (q (w 0xf565cb84c485bf 0x13121facc2d0989 0x17a4262442f9202 0x7b60f684c48873) (w 0x131222dc99b0989 0x210c26241df83be 0x124667d84c4890b 0x131226dccfd0989)))))) (q (q (q (q (q (w 0x31c42624507941e 0x15b65db84c48a8b 0x13122bbcb150989 0xa7c26240318062) (w 0x161e4c184c4853f 0x13122e3c61d0989 0xabc26245e78be2 0x5661368158855f)) (q (w 0x153219ec33d0989 0x31d4262454d84da 0x9f613e84c48bd3 0x13122f8ca470989) (w 0x17ac26240ef81de 0x17ce1368cb68bd7 0x13120b8c1710989 0x31dc26246039ab2))) (q (q (w 0x1a1e61084c48c3b 0x1312006c26d0019 0x18d4262426d8f6e 0x3a607484c48c6b) (w 0x1312049c0930989 0x214c26244218842 0x1d864e984c48d57 0x13123cfcb950989)) (q (w 0x4ec27541f183e2 0x98465a413b89ce 0x22fc1e38222898b 0x2d9a111c57d0b5e) (w 0x14c422f817512fa 0x167a275c5a10b46 0x1ea22a6c5790a9a 0xc44045799356)))) (q (q (q (w 0xb5c14547b590e6 0x1efe15f884e8f6f 0x19bc46985fb103d 0x26146d6481d8cd6) (w 0x198434c881d0616 0x207623a84650962 0x2f6c3268b7b02d5 0x25d41758dad0c6e)) (q (w 0x1d74185898512b6 0xf7e258881d07be 0x354a059c0b302d5 0x237c3b8475d8ad2) (w 0x15f425f477192da 0x11ae2358668897f 0x19a622582a50e19 0xe403382ed0279))) (q (q (w 0x1bbc4858cf50a46 0xe613081c506a2 0x1e1c43d871b1419 0x21d401c885b08c2) (w 0x191c3fc81c51082 0x191c0ac887110da 0x15bc5c540398cd2 0x185a09ec991052e)) (q (w 0xae450c4297843e 0x15be00187c088c3 0x172230bc0b10511 0x33222e4c96d1252) (w 0x1362334c261058a 0x182423a815702ca 0x12e425a862d12be 0x235c4768bcd1712))))) (q (q (q (q (w 0xaf42fc85f70c1a 0x220c612812b0592 0x265436d80b1108a 0xbc43c480830e72) (w 0x20e17880b11536 0xaac2b88415040d 0x24a446b8299179a 0x2a6c10e85f90bee)) (q (w 0x3cc4368c250256 0x55e0ad88830162 0x6d20b2c8bb1111 0x1424214802f045a) (w 0x27c4443402f8a1a 0x21b2103c2c7058a 0x8761b18a411976 0x117c4438a03156d))) (q (q (w 0x1424212882d0b32 0xd8c520857b1112 0x21b410e80f30672 0xa6414089c08533) (w 0x289a10ec86d043a 0x28e41be4299838a 0x166615282888557 0x235c306cad50f55)) (q (w 0x222450685988ddf 0x7140f3862911ae 0x15c4408251105a 0x21403b87490ff6) (w 0x1e00380290056 0xae22581210285 0xb1c3c485a7110d 0x1c2403bc2b9058a)))) (q (q (q (w 0x16f40d180bb0a62 0x220401582a5105a 0x6632387fb0032 0xae0be8121027d) (w 0x1bbc32441218896 0x4fe0e282611b2e 0x6cc2cc45a79102 0x4843c485a70367)) (q (w 0x1fec653886d105a 0x48600c887f0c8e 0x131443683410851 0x112c306865712da) (w 0x1fec0e2801910fe 0x221c16688810c8e 0xac3c441218242 0x6cc225882d0242))) (q (q (w 0x20b200cc01910fe 0x21b43c48881027e 0x6407180eb01d2 0x1c00286470ff6) (w 0x79400f89f4800f 0x2ec54486e90033 0x14c403b87090c9e 0x16f441681c50346)) (q (w 0x21fc44087fb1ad6 0x17a4615401f8c8e 0xae152844b01da 0xfb435881390ac1) (w 0x167c22f84870832 0x1d2433a8d1281c7 0x16740ba894f0dda 0x353a074c2b90a62)))))))) (q (q (q (q (q (q (q (w 0x26cc2b088d7048e 0x38c243857107da 0x77c15c80e90b3e 0x151c19281c505e2) (w 0x38e43f87fb12ba 0x26bc5a4857118d1 0x38c4438a0308fa 0x16f45b0885d064a)) (q (w 0x1aac30e87890162 0x1fec0e2802b10da 0x1c22588810c8e 0x20b4152888910fe) (w 0x33946d84007803e 0xbc400fc3770ad6 0x7144db87aa8057 0x56444382c71102))) (q (q (w 0x1fec66882a5105a 0x3a60e286ce81c7 0x1e32380e3000d 0x269a071c9c30601) (w 0x11bc07140eb88de 0x3ae075886c81c7 0x9540498a030301 0x269c43e4093848e)) (q (w 0x11bc4364121800e 0x15d443e81210fc6 0x1c43e86a5000e 0x38c491886c8273) (w 0x38e003887d0246 0x2242ae89dd0761 0x23d42d787490a8e 0x1d8404986d30e62)))) (q (q (q (w 0xa7c237887f064a 0x2174071892310da 0xbc42be8139039e 0x1c43e8589054e) (w 0x22ec43e40939112 0x14b437640e3800e 0x14c470981750a9a 0x168c2cf878905b6)) (q (w 0x16dc3ea845f08e2 0x4e6440887f1112 0x261c08d85ef1041 0xd7432b86f10772) (w 0x189c37282b50dd6 0x14c429f848f02ea 0xb142d085a30f12 0x98409c80e30572))) (q (q (w 0x21f42db81231106 0x13c444482f1000e 0x1f7c43f83251102 0x150c4bd840f089a) (w 0x64c30b40e3854e 0x24a426f841b0237 0x1e2423883c30da6 0x21fc19280e30b8e)) (q (w 0x150c4bd844d0fbe 0x103c153800710fa 0x21b2071c093110e 0x24c44380e31032) (w 0x15ea071c82d0127 0x4e62db87df1a6a 0x36344fa80250819 0x56443f413f84c2))))) (q (q (q (q (w 0x232454486f5027e 0x283432b865b12da 0x220441681c51112 0x38e07187fb027f) (w 0x26444f982e70cfd 0x1c2429a864911ae 0x34da0c0c1c50346 0x11bc18082c70822)) (q (w 0x221c35288888367 0x38e003887d01c6 0x24a426f811b1911 0x256c4c282048237) (w 0x1b4c1e141df8616 0x5bc43684710236 0x4e4003887d10fe 0xa943c9885d0246))) (q (q (w 0x271208dc5b701c6 0x4e607182e101ca 0x221c09c811b0f11 0x21b46b384268237) (w 0x117c23b846f129a 0x484003887d0246 0x38e08d888901c6 0xc7208dc4650d75)) (q (w 0x4861be837300fa 0xc741bc808f0be5 0xce41d780db13f2 0x392209cc443085a) (w 0xebc01781cf054e 0x27e406d842d0242 0x110c03e837900aa 0x47203ec1390672)))) (q (q (q (w 0x316206dc4a50a7a 0x27042aa811d83de 0xa404883390a12 0xde41b983fd1976) (w 0x158a090c07d0672 0x32ea09cc4ed013e 0x401740298052 0x156a017c33906c6)) (q (w 0xbc1ca853d0b6e 0xf241b0837107a2 0x32ea017c3390242 0x109403e802f001a) (w 0xfac1af400d8672 0x474048402f8022 0x270428483fd0aaa 0x37c18e837906e6))) (q (q (w 0xbc03e89f91976 0x34640849f091a 0xa415540df8672 0x34640848d01be) (w 0x3cc65d400d8672 0xfe406d4029801a 0xe341c98373084a 0x3434389f9063a)) (q (w 0x281a014c0290672 0xa4017c02f07e2 0xa6006833d0672 0x36e5538aa11059) (w 0x1424140855518b1 0xe6465d8a071382 0x34343833d0052 0x2292006c33913f2)))))) (q (q (q (q (q (w 0x47c16f402983a2 0x15442af40df8b36 0x47e169872e823b 0x32090c2030621) (w 0x28c3fe400d8882 0x172c42c863a839f 0xd443a088b883df 0x139c3fb83d707fe)) (q (w 0x200408385bd1926 0x41e3ce843d0ff6 0x1fc417781150cd1 0x1d6c19a817d0efa) (w 0x327c3ce87fb020e 0x17644044107887a 0x124c24a88070582 0x41e3fd879d020e))) (q (q (w 0x1fec40081d10fe1 0x32c0d081ee840b 0x19ac2fa893111ee 0xc2c088811704de) (w 0xb1433482610ffe 0x5142db816f02b2 0x2b14102875b0fe2 0x1fec3f988031012)) (q (w 0x41c3fe80a31002 0x316467482a88197 0x15b448a81290882 0x1df40acc4a10b6e) (w 0x41c3fe80a30196 0x74440440cb8ff6 0x329a083c7fb1002 0x124c15485a304fe)))) (q (q (q (w 0x1fc408387fd0c0e 0x156a083c75b0b6e 0x245413c83cb07a6 0x7be2db80cb0a7a) (w 0x23dc4d288590c6d 0x287c33580230342 0xb1418589310cd2 0x5bc130826f04c2)) (q (w 0x1fc40ac81070efa 0x7bc3ff8809028a 0x1fec3f988030b6e 0x8e06584a71002) (w 0x325c13a85d70781 0x197c2ed86b711e6 0x275439c87330396 0x20240a2857d117e))) (q (q (w 0x129c3fd840f1006 0x201c16388010196 0x5bc3f882610046 0x22ac40441078246) (w 0x1fec3f880cb094e 0x8c40381070eb6 0x41e19887fa8197 0x72c32f870f0fc9)) (q (w 0x98457489d50e72 0x5663f88145058e 0x28c3fe85bd0195 0x63429040238046) (w 0x1fec0ac82a48197 0x15f43fe844b0e1a 0x1fcc69788070146 0x201a0acc75b09ea))))) (q (q (q (q (w 0x20240ac8d2f020e 0x5660648454820f 0x63601180ad0ff1 0x278a083c1071001) (w 0x8c46d841ef8436 0x38a440442059772 0x15ba083c1070ff6 0x1c343fd82a5160a)) (q (w 0x1df422580230ff2 0xd4457c87f08463 0x1fe4118875b0ff6 0x20043be87f70046) (w 0x9be16285f48463 0x6363fb818d0ff5 0x187c2bf87150b49 0x24a446f84130642))) (q (q (w 0x2dc32c86b50dfe 0xd4420189eb192a 0x200c3fd87f108ba 0x23ac1dc84f50fe6) (w 0x201c40084990912 0x41c22f82310936 0x1fe43fb818d0eb6 0x1624051418d8046)) (q (w 0x1fea0c6c18d0ffa 0x8c3fc818d0ade 0x8c66528c5c831b 0x28e05180230135) (w 0x52213cc3fb0add 0x1f920a4c3bd058e 0x26bc39580bd0396 0x9843e78b49192e)))) (q (q (q (w 0x2643ce4281858e 0x514140893d0eb6 0x15f45b085bd0fe2 0x15bc20188011012) (w 0x13d401187f90fe6 0x1ff40c6810708be 0x231a04cc7fb0146 0xb1c4128d3709f6)) (q (w 0x7aa051c8df08de 0xe3c0f541078b7a 0x2640118106828b 0x126426584e6820f) (w 0xfe40a281070716 0x16f404d8099088e 0x1741c341078046 0x104c1b584c7016e))) (q (q (w 0x24a434786f51022 0x100c2b786b50d72 0x1fc20a2c35109e2 0xd443ad8145192a) (w 0x200c3fb89e7015a 0x1fe440084030fe6 0x2643ff87fb0046 0x8c04d81cf020e)) (q (w 0x100c06186108137 0x2022056c56f08fa 0xc16084031636 0x1df401187f90ade) (w 0x39343fb41078136 0x33c1528b611012 0x1ffc056875b020e 0x73c16084030132))))))) (q (q (q (q (q (q (w 0x1fe42b7847d0006 0x1fc404d877d0046 0x242442d40238ff6 0xe448480968133) (w 0x26e001885b10e6 0x33e432852b1131 0x21b4275845b0f11 0x21ea083ca4b0c0e)) (q (w 0x181c083800306ca 0x292c30387b51496 0x23452586070af2 0x16ec52586070b6a) (w 0x41e5258606811b 0x51618582f110f6 0x28820c6c107012d 0x41c439887b05e2))) (q (q (w 0x51433588d711a6 0x634001810d0572 0x11ec34a4145811a 0x4c45b389a300ca) (w 0x18044c88691130e 0x13c437686e30dd6 0x7ca0c6c0c3064a 0x14c40c98e130226)) (q (w 0x13c40c681751ab6 0x292c083888110da 0x1f5444187a30b72 0x21fc3c4876705be) (w 0xb8416c81450faa 0x24e0498113811a 0x1c62083c1070af1 0x1e0c439843f01da)))) (q (q (q (w 0x22cc33588d711a6 0x44c04682b9020e 0x7fa046c0930006 0xd8c0e34093821a) (w 0x115c3d541078926 0x1ea43bd887a8227 0x21b20a2c00306a2 0x191c04b81450226)) (q (w 0x23604681070f6a 0x25c02389090f69 0x2340118363034e 0x1c094809a808f) (w 0x2340118363008e 0x11e0ae856e800f 0x26e4bc85cb0d41 0x16fa083caad0b25))) (q (q (w 0x20aa07fc0ff0212 0xb1c0874145939a 0xc3a4410f8806 0x2a0c336415d8e8e) (w 0x26e418588550ae2 0x63617882b905c2 0xaa42da8b4f0fbd 0x71e2dc81d7026a)) (q (w 0x1f542ce80df090d 0x141a48a06839f 0x139c29f83750606 0x16e422383f90b3e) (w 0x91c171837c8503 0x1474537869b0df2 0x73c1a583d10516 0xfe414084870c46))))) (q (q (q (q (w 0x1c278885d088e 0x22040e38a610b6a 0x342a0e7c0e30ece 0x13dc1fc85ed18ca) (w 0x15c42e8749088e 0x794019824704a2 0x38c3b3888103c6 0x78e0c985b703ae)) (q (w 0x78c3118b2f0c51 0x13c40e281cf0502 0xfe4223888110fe 0x168a0e7c00710ba) (w 0x73c38c849304fe 0x217409a8b61088e 0x16dc440800710fe 0x2cca0e7c0e30ece))) (q (q (w 0x121c0e383ed01be 0x73c29e8d2f0926 0x38c3b387d505e2 0x71e44488810b6e) (w 0x17fc0ac85d10e91 0xa7c03b88d10ca2 0x23429e896710da 0x71c011800106c6)) (q (w 0x20b42db80e30ece 0x236154857a80ef 0x180431983190135 0x75c09f41598cea) (w 0x1d9c5308040827f 0x4fc03b887d01c6 0x1bc5788032838f 0x22240c680d2839f)))) (q (q (q (w 0x34bc22f800d043a 0x21f407187670082 0x4fc41681c500ee 0xd6c3c440d39102) (w 0x19c454b87df0942 0x73c3188a890bfe 0x64c069885d0066 0x104697882d038e)) (q (w 0x22044228883027e 0x1dc43e80e30ece 0x309c3e8829c8067 0x12d446b88c9125a) (w 0x19ac33686730956 0x1b2415c8c5d01ba 0x34e17880b1017e 0x255c0328a4f1319))) (q (q (w 0x17fc49681310256 0x2f1c2a487f4827f 0x31744f789950a36 0x1cdc37586f70472) (w 0x34c09f86730cba 0x168a069c4f105e2 0x4ba0c6c4db083e 0x255c5ee80bf0fa2)) (q (w 0x24b409f8057132a 0x9f44c888f70bf6 0x954335866f0ce6 0x63415c82df18ba) (w 0xbc427880d3037a 0x222443f8789146e 0x292c0d8856d0af6 0x16dc3ea88451106)))))) (q (q (q (q (q (w 0x20b4440807710fa 0x38c3b380330046 0x81c2d140d38326 0x63606985b70572) (w 0x193c2cf86e91abd 0x220443f84f104ea 0x63441682610b6e 0x16dc48a819301a6)) (q (w 0x192446b8822838f 0x12844de827b039f 0x34c130818d038e 0x38c3b3882d0326) (w 0x1d9c0e7882c81a7 0x26f450f418d81c6 0x292c1788261040e 0x38c41685431112))) (q (q (w 0x71e01980230942 0x81c4de818d04ed 0x1284071882d04c2 0x6345258288831b) (w 0xcc01181c7083e 0x74c36c418d81a6 0x3bc709848503e6 0x1f5452581f10be2)) (q (w 0xae40b240ef8b6e 0x1dc43e85b70b46 0x8c069818d01de 0x16dc2d140d38066) (w 0x596089882c81df 0x38c3b380d310da 0x1ba41958502831b 0x2eec52786ad186e)))) (q (q (q (w 0x140a0e3c109096a 0x315419686ad0dd2 0x71c0ab8082839f 0x16840c98531039e) (w 0xa1405882f109f2 0x63452586c90c2a 0x16dc422888309e2 0x22040198023105a)) (q (w 0x38c3b380d310da 0x3bc22f807710fa 0x2ccc43f40838572 0x20e2db82b90106) (w 0x55e29e83b30a11 0x2224284831f0461 0x21b4071876710fa 0x5042478c14831b))) (q (q (w 0x24540ab818d0f12 0x20b403b85b70a7a 0x20c06980330046 0x1f5436385a08283) (w 0x55e01980230b6e 0x19442fc89870139 0x27606488d10b92 0x1a6c36c88e9089d)) (q (w 0x1b2416a85e70af6 0x55c2ce809d1496 0x128c2478c150772 0x8c41685b71106) (w 0x1d9c069886d0066 0x21fc041807701c6 0x183a019c45f0282 0x13e4612832b065a))))) (q (q (q (q (w 0x222406182f10462 0x117c0198789013b 0x1d9c41688451106 0x20c03b887d01c6) (w 0x34c436814110fe 0x220c238809c8067 0x34c436882d108a 0x1dc43e80e30ece)) (q (w 0x1de0a0887f0106 0x1dc3c4811305c1 0x34c436803301de 0xce41680e30ece) (w 0x8a03bc1fb0045 0x36414440838362 0x30e6198b8a813b 0x325a069c4070add))) (q (q (w 0x3664b688df020e 0x3be418807d1051 0xbe245869b005d 0x1f82083c1f70045) (w 0xc6c01186bf1212 0x158c12387cc8227 0x19ac39c85af0a8e 0xbc414e88d70cbe)) (q (w 0x1b7c0e286cd0afa 0x43408983f90b7a 0x44e18d80230db2 0x83c2de85530ab5) (w 0xed41d6838b0636 0x63c2ec879a8283 0x1c620abc31b0db2 0x404685a304fe)))) (q (q (q (w 0x1fa42dd849316c2 0xd8c21d86cd02ae 0x2540918141068a 0x1644525408d8636) (w 0x63c2be80b10226 0x1b0c29884270dba 0x2fe43868a6106fe 0x506046831b012a)) (q (w 0xb94145857d1241 0x1b0c29886dd002e 0x29841bf84950846 0x82c5fc843d0282) (w 0x23418d8095042a 0x1b7200bc31b0fda 0xd0c1b180010226 0x1b0404a856f0f7a))) (q (q (w 0x23618d86d9002e 0x13bc12f809f06f5 0xed4000856506c2 0xfe4223838b0766) (w 0x2341a3834906c6 0x83c10580170b7a 0x25418d40178636 0x1b340e88190811b)) (q (w 0x1c1c046831b0dbe 0x1c1a00bc6d9002e 0x2c4c36e845f025a 0x4a422086cd084a) (w 0x25400b850f0db2 0x1b042b786d8811b 0x2046c6c3011a 0x1b340e88707000e))))))))) (q (q (q (q (q (q (q (q (w 0x23436c86df0dba 0x1b0c00b850f012a 0x1c6c50686cc8003 0x1b7434b85d5038a) (w 0x111401185f3084a 0xe4c00b83ef1032 0x1b0c000838d0732 0x1b32046c0170c06)) (q (w 0x44e36e809f83a2 0x1b8421e81298e0e 0xe4c1cc83ef011a 0x1b320a0c001071a) (w 0x117c19186dd025a 0x1b8400b8141084a 0x41c986c3011a 0xe341cc82b50db2))) (q (q (w 0x636180010726 0x15ba046c4570f49 0x5842b74141940a 0x586100856e82af) (w 0x1bea0c6cdaf0add 0x152c17d418f8a4a 0x6c62928c0c8323 0xd320e3c2f1092d)) (q (w 0x26042b741cf895e 0x7c611b820483c7 0x2e320fbc2c70ee1 0x1142b741fb8962) (w 0x8162be89c6808b 0x37a09cc3ff0271 0x87c60640df8b3a 0x82e1538022840f)))) (q (q (q (w 0x162c687420f8af6 0x14c2788ded02ea 0x1bd43478d270046 0xd8c27a80cf0d72) (w 0x1ad44648e010e9e 0xc942b7840319be 0x33e12c802280a7 0x8a0d6c1ad0045)) (q (w 0x954011421584ba 0x2260448022843b 0x8a047c08f0045 0x1fc0114085810a) (w 0x6be0d7802280ff 0x8a0e9c1d30045 0x292c0114087810e 0x7ce0f98022843f))) (q (q (w 0x8a0fcc1f90045 0x75c0db402383ea 0x6d60eb81b4836f 0xaa2048c1d70121) (w 0xb1c18b41d783ae 0x8c6041850c83eb 0x1424286822d0369 0x2d0c4c98d5a836b)) (q (w 0xd743d2422d89e2 0x334211cc6cd0afa 0x11bc11c42558416 0xe3411cc7dd0d82) (w 0x2541cc8589002e 0x412a87070246 0xd440a086cc84b3 0x1b6438386bf0d82))))) (q (q (q (q (w 0x1b7c225844d088a 0xb1c0c0869684bb 0x415286dd036a 0x60612c86df002e) (w 0x6d613c82cd12e5 0x15ec2de82390e0d 0x42c480170302 0x48c04a8399071a)) (q (w 0x3dc214400184ba 0x5c1d48001002e 0x3de6298dc0812b 0x1b8204ac43d0129) (w 0x25438380010226 0x238204ac6d90dbe 0x44e1ee84730a6e 0x1b8404a808d0d81))) (q (q (w 0x4e2046c6dd0002 0x348c1b980910606 0xfe4223821f06fa 0x234000801716c2) (w 0x242436e40918b7a 0x24435f80010dc2 0x43402940958dbe 0x25411886970dba)) (q (w 0x1b8400b80910d7e 0x4a436f808d0002 0x5e36f80010dc2 0x4370809f0dbd) (w 0x242410f857a812b 0x10f42de80910d7e 0x437080950e0e 0x5c36086df011a)))) (q (q (q (w 0x18fa000c6d90dba 0x87410c40179772 0x11bc412408d819e 0x176c3948df48123) (w 0xdea04ac6b1130e 0x2c000409f811e 0x4d2005c0150022 0xae4146401185e2)) (q (w 0x16e02d81e6802b 0x1fe043807f0001 0x264439588dd1715 0x772043c6490bb6) (w 0x30c33d40cf821a 0x4a6152857a8187 0x141a09ac5b7041d 0x155c28541398106))) (q (q (w 0x8ac0dd418180ee 0x13c02a80230142 0x141fe8079042a 0x20bc4ff8894800b) (w 0x1dc4608106809f 0x1be43198a0880f3 0x242c46d8523060a 0x1652050c351038a)) (q (w 0x142c1e38531070e 0x1bd42b38a1b1bbe 0x196c061824511be 0x347429d81930cae) (w 0x7141a9814713c6 0x30e2b782c704c2 0x312450d80511bbd 0x192446b88d31322)))))) (q (q (q (q (q (w 0x2992028c0c304c2 0x30e1268c130a76 0x2d320c9c3ab031d 0x13fa0eec2f30a96) (w 0x14d458c85350342 0x6b403b422b85a2 0x12e0e9804b0432 0x29820bac8c902e9)) (q (w 0x1f5c13d41ad8106 0x1be437885db0e3a 0x12c0f94219833a 0x8c6027887c8097) (w 0x12c03b80850001 0x3942bb87b7043a 0x216041893d013a 0x204ec17f0e79))) (q (q (w 0x260098009001e 0x24a446f8a590829 0x15403c400f88de 0x186c0d54013820e) (w 0x1565fe80ff024a 0x1e66a0862f0121 0x34da07fc3a7031d 0x41e23788df1bb6)) (q (w 0x34dc2cb80250c5d 0x3e23788df001e 0x51a012c05f0c3d 0x2ed407f405f84c2) (w 0x237c23780911a6e 0x19645184091858e 0x26a207fc7a30b96 0xb1c0ec4125858e)))) (q (q (q (w 0x63e0358c4c828f 0x5520d5c48b0015 0x2a60bc81770152 0x961b3802506d9) (w 0x55658f82ff12bd 0x19cc2fd892d0205 0x176c32941038cde 0x186405441778cea)) (q (w 0x55459e8739046a 0x2f72054c1fd0a96 0x1b6c37c87391806 0x5e611b844882ab) (w 0x1cc20ecc10519a9 0x180404d41fd81b2 0x1fbc3d8409b8cea 0x8de147888c846b))) (q (q (w 0x23e201ec03d0c09 0x1d920d1c1a312aa 0x245c43d42399312 0xf6448e8ac884b3) (w 0x174527812e84bb 0x127c246800a84bf 0x134c0a484d884eb 0x180446f86730db6)) (q (w 0xb7213dc5f90bfe 0x2416f427d8012 0x7b600481ec8503 0x1992147c0091c15) (w 0x2412b429f8012 0x37e00480de84af 0x232042c0090109 0x24025408d8012))))) (q (q (q (q (w 0x231c0ca81068013 0x7040f881e68097 0x70615c8abe832b 0x1e3a0f3ca3b10dd) (w 0x51c3e941f1846a 0x1da0a3c2f1058e 0x20820eac1f303aa 0x243c3c742358d62)) (q (w 0x229211bc897046e 0x762153c87314a2 0x98443c87a9058e 0xaa629c88a483b3) (w 0xb1437a867f0f19 0x26e432d82c30576 0x98417881c50cf6 0xad615488328557))) (q (q (w 0x8941c489d90e7d 0x7d409542bb8cfa 0x1744ec82b68583 0xa8c2578d950712) (w 0xb143e242b786a2 0x234c36588c28587 0x285c3e3864906ae 0x22d2168c56f058e)) (q (w 0x17dc4b688d31206 0x36b41cb42d38bf2 0x1abc36d86d102ee 0xb4c098851f00ba) (w 0x40408580c10962 0x7d455d4177907a 0xaec6ab89d900ca 0x97433e84730712)))) (q (q (q (w 0xb1c2be84b10f96 0xe244ec81be80cb 0x1af20dfc3dd09c2 0x4040df8bcf0136) (w 0x12c433e88cd13a2 0x1bc0e783510ade 0x194c11f81928137 0x25b42e981f70ce6)) (q (w 0xb1c09885f90bfe 0x64e23982908203 0x16602c89d90712 0x35443e18b730241) (w 0x25b4496866d09ae 0xbac11f86490ca2 0x2ae16280ab05e6 0x19b436b896d0441))) (q (q (w 0x172c31b80f7049e 0x18616380610c9a 0x233456183db00b1 0x27242d64059866e) (w 0x172c11d85b28243 0x2e4021858511ee 0x307c33581a50342 0x24c413780dd0cd2)) (q (w 0xbc413082c507e6 0x2e625882868087 0x1b603683e318d5 0x68623b875d1415) (w 0x8cc126819d0121 0x284c44286a90da6 0x15bc163846f02c2 0x28bc0ce80948123))))))) (q (q (q (q (q (q (w 0x14ec2c08a1c812b 0x34a0b0c66112be 0x80c392839d126e 0xc4426c82e70292) (w 0x11bc33686d31962 0x12bc254856f058e 0x296c051807881a7 0xc0406882c711be)) (q (w 0x26941c3407988de 0x104c5e7861e8293 0xd4420181db048a 0x20a40bb8832834b) (w 0x1e8c060826f106a 0x1dcc03e889c837f 0x73e071876680fb 0x4ba0edc033110d))) (q (q (w 0x27644cc407580ea 0x24c17c82251586 0x18da049c261021a 0x2d432682b70226) (w 0xbe41d28971018a 0xb1c130810d11ce 0xa4413d80748227 0xb1c1ac831508e6)) (q (w 0x153c0654075991a 0x19343818e1f0396 0x9846ca864512be 0x197c3ca40cb89e2) (w 0x6144128e1f0e56 0x4be13084730a66 0x61623983dd139d 0x1d7a0e5c26104e5)))) (q (q (q (w 0x43452240ef81de 0x7de035845283eb 0x80e43d89131129 0x10c2110c2a71119) (w 0xda2119c4330a52 0x365430f807107ba 0x22d445b88f50952 0x100c34586b50da6)) (q (w 0x41a038c5c30bc2 0x1c0403880a31a82 0x98428a81870e22 0x2f452882c70806) (w 0x1cc0f0407181a2 0x178456f8d1d0186 0x170c33686570c56 0x14540e280790b96))) (q (q (w 0x2944163840304c2 0xb42039c0d1017a 0x19543d186491b9e 0xb1c1308a17021a) (w 0x28ec23384790806 0x714535835280f3 0x12d412e410784c2 0x78635281da830f)) (q (w 0x20b417880d90c95 0x15f40f0887d087a 0x222443681db058e 0x75c5b0416582ca) (w 0x1ae035881683c3 0x1a144468b0d0f59 0x19744fe865f0e72 0x1e2a11dc16519ee))))) (q (q (q (q (w 0x4ac05880c112d2 0x4ac0fa87d88257 0x21bc11d885f0882 0x17fc4fe87390d0a) (w 0x43467b865d0cbe 0x340c0ff412b82ca 0x4344538351112a 0xa54324423b82ca)) (q (w 0x14ec48a889f1c3e 0x1c2c6fc854f1122 0xbe411289d90b96 0x22543cb84a1074a) (w 0xd4413088b1115a 0x3140b2810d107a 0x1e8c43d823b016a 0x702112c12b114e))) (q (q (w 0x12844b485a30162 0x21ac220872d0f2e 0x59408682611162 0x706095822510f6) (w 0xd440898c8d0125 0x1e8c45388ad112a 0x7241294093821a 0xc1c6718d731686)) (q (w 0x19ac2fb86490dea 0x14ec6cd82b30cb6 0x98417c8351021a 0x89604981648227) (w 0x4bc50083b90195 0x109c03a845f04ea 0x31405a889f05da 0x25c464687970162)))) (q (q (q (w 0xb04220800d0eb2 0x22b444a886b023e 0x59408687a3114e 0x7042c481d9044a) (w 0x36c0ff411f8256 0x20bc41983510962 0xa5c188412b82ca 0x13c41c8866b0dc6)) (q (w 0x7341438dad09e6 0x2042e586211bf2 0x8bc09580c5016a 0x5dc3c084a1051e) (w 0x20d441987a30cfa 0x4ae0b2882f0962 0x8740e981bb0045 0xa7c03f80010412))) (q (q (w 0x8e00681530542 0x304161810b0155 0x3441880230f02 0x12c409588290882) (w 0x20bc41a81650f46 0x47c41588391076 0x4040b580608157 0xd400280b10e86)) (q (w 0x1c5c03f8001084e 0x20a4220800d01e2 0x117c17982eb00ca 0x1f2c47e83370f02) (w 0x1e8c002c4b115b6 0xb1c41a883302ca 0x20bc41580ab1076 0x124c2cf4035823e)))))) (q (q (q (q (q (w 0x245441e85de80c3 0x1c29e80610f6a 0x195a030c165021a 0x33dc2be807f81b2) (w 0x2c447340ab858e 0x20f43cb8495084e 0x43421e80ab114e 0xc1a078c2c702ca)) (q (w 0xacc335864903de 0x172c3208113137e 0x1c8c06280b50102 0xb1c086826105f2) (w 0x3c4439835110ea 0x13343d180610fb2 0x324a030c165006a 0x1eec15c80b11272))) (q (q (w 0x124c48a85a3194e 0x2060108165087a 0xd404089d710f5 0x10aa040c165021a) (w 0x297c05880c115ee 0xcfc1138d230676 0xb443589c107f2 0x16240b2843d0156)) (q (w 0x291443d40c1858e 0x2040608165021a 0x1e82030c03500c2 0xae464984a70b62) (w 0x24542d180b10f76 0x10f441d8493194e 0x20446c87d88103 0x1334030882b1076)))) (q (q (q (w 0x1e201ac165006a 0x103c417822103ea 0x5942b78a510006 0x17644ef87a080c3) (w 0xd40b2856f058e 0x1de403c80f88103 0x43432486511b9e 0x3242018261142e)) (q (w 0x330203cc56f14a2 0x324201835101b6 0xd43d180791066 0x2d1a060c08102ca) (w 0x20a434e83f9154e 0x294406484030182 0x1e4030856f058e 0x2040b280350f46))) (q (q (w 0x20e440787d8806b 0x2040fa88328103 0x3060b280350b6e 0x1961a882a300c9) (w 0x20ac41a8005105d 0xb1c03087a303ea 0xd42db85bd0102 0xf92002c0c102ca)) (q (w 0x32c3518ac300b2 0x1d41dc812f0c8a 0x254421a889f0016 0x2d4220800d05da) (w 0x33243cb80b1018a 0xb04646886b12e2 0x98408680930e5a 0x225445388ad058e))))) (q (q (q (q (w 0x1452e887b1076 0xd42de87a300c2 0x19404d400582ca 0x6fc4078833106a) (w 0x1f7a01ac3630f46 0x223415a82370c0e 0x1bc1b1812303ae 0xd60b28005006a)) (q (w 0x15bc3ec86071055 0x21443d04059905e 0xd4484835100c3 0xd6002816500de) (w 0x218c2db8c590f69 0xbcc5f44065856a 0x8ac39c8155066e 0xb1c2be88fd11c6))) (q (q (w 0x13c404081a902b2 0x316441885b7033a 0x20d4414882b001a 0x1e8c25881d10122) (w 0x75c01a806502ca 0x217a03ac0050246 0x2062db860718b2 0x20440a8b6110b5)) (q (w 0x222a040c56f0fb2 0x20bc42f8011001a 0x10f405588288023 0x204032801116c2) (w 0x140eb803500ea 0x79a008c1650246 0x223c417886f007a 0x20a44ef885a807b)))) (q (q (q (w 0x204008803d16c2 0x75c01a806500ea 0x4600281650246 0x21340b24035914e) (w 0x227a01ec011000a 0x20ea032c86b001a 0x440b28065019e 0xd601a8005007a)) (q (w 0xd4008820302c9 0x20a403c885a80eb 0x75c01a807516c2 0x48c3d18011007a) (w 0x482002c00502ca 0x46260854906ae 0x15ea01ac4a9066d 0x1114107403d8312))) (q (q (w 0x9dc4d089e280eb 0x45c324807984c2 0xbc434f83970222 0xd4425881a1058e) (w 0x1d7a048c005039e 0xd94419409380ea 0x1a7a04dc8a70f62 0x73c03a8093014a)) (q (w 0x2443d040ab800a 0x2ac2db84e3101a 0x20ea048c005039e 0xd4404887b90efe) (w 0x140e78d030136 0x1ea41b2882a8123 0x140e7809110f6 0x1db4120875e8123)))))))) (q (q (q (q (q (q (w 0x2ae00281cf0137 0x192423188f717d1 0x272c49f81250a66 0x140e784b10f46) (w 0x2d60ce857d058e 0x27a434988d50d69 0x8ac05a857104c6 0x140e787a309e2)) (q (w 0x15242a5857d058e 0x21cc120882a8183 0x39c4b488a4818b 0x1ec40f88445101a) (w 0x1e02064c0050eda 0x11143d087ef19d2 0x1427181ce8197 0x39e40687a0819f))) (q (q (w 0x90405580cb019e 0x73c04880c50192 0x298444f40ab800a 0x73c458883b0142) (w 0x33e002802d114e 0x17c16786c50a75 0x11dc390808705da 0xcca02fc1c5058e)) (q (w 0x1a3c2398777099e 0x1e4324864f010e 0x6e4088811700be 0x22b43d182610142) (w 0x140e788a706a2 0x24405580cf058e 0x7f202fc0ab1076 0x21e57482c70afa)))) (q (q (q (w 0x2463b1800d0ed5 0x24409a807d10d1 0x10c011875280fb 0x16dc3b787630eea) (w 0x8e00287a3026a 0x8c055c4e31161 0x8e002807d039e 0x8c3af81351071)) (q (w 0x176c03c4023800a 0x2ba408881170e72 0x1dd404880430d3e 0x73c02f87a30ede) (w 0x27a021c2c7000a 0x23c03b80130ab2 0x83c043802d10d6 0x340c01180430416))) (q (q (w 0x4e02f8005120e 0x8c00980e71075 0x1402f89071a06 0x20ac572869e8027) (w 0x140e7801310f6 0x16dc0eb857a8027 0x229a011c0050ee6 0x12843c640438192)) (q (w 0x1e415c8b330b46 0x235c4b6866b07e6 0x26cc1ac81110cae 0x17c0328ce70d3e) (w 0x71400281cf04c2 0xaaa03cc5b70026 0x1f627a81a30942 0xb9c3cb86250cfd))))) (q (q (q (q (w 0x1714674821912da 0x1e403e87e70c26 0x241c01180430b6e 0x2ac02f8013000a) (w 0x20ea021c005039e 0x241c00980230196 0x20e4002805f0086 0xaa445340438086)) (q (w 0x1bb4315801880f3 0x1c244bf88930176 0xa644568065033a 0x73c1638079038a) (w 0x662c48005120e 0x1734132811911e1 0x3046d680b506b2 0x81461f88bf1592))) (q (q (w 0x12c4406857d0456 0x13c400281cf058e 0x1ad4398883b078a 0x20cc07788930cda) (w 0x241c0218019058e 0x66009800500be 0x1d1c2a383fd0ab5 0x184c4c785b3120a)) (q (w 0x235c32f866b0e72 0xa644d98acb10f2 0x73c43d84b105e2 0x1441581c504c2) (w 0x4c00c885b10e6 0x1dec3aa401380be 0x1db41a887750ebe 0x6611881cf04aa)))) (q (q (q (w 0x19b42824043800a 0xae4002876b0316 0x16f424989670b52 0x6740f4405f887a) (w 0x1e843a1883105ea 0xae4067805f129e 0x124c4b385a9000e 0x8c421e85bd0fb2)) (q (w 0x72c14c87b880bf 0x162400281cf00f2 0xb1c467883a80fb 0x10c0e7805f00fa) (w 0x20fa021c0050026 0x225c3d88709124a 0x329a02fc005039e 0x16f4002841d0cf2))) (q (q (w 0x151c06c8b3080fb 0x1f6411382c70afa 0xfe4178833f00fa 0x9543b18775001a) (w 0x14118843d0b7a 0x204099802280fb 0x8c421e81cf0fb2 0x1d8a011c07d000a)) (q (w 0x26ca043c00503c2 0x10f4032857d00fe 0x714163823104c2 0x1fe03e858900f2) (w 0x1fc47c89450e11 0x8c2c48079058e 0x1400981cf00fa 0x9543af40238086)))))) (q (q (q (q (q (w 0x2d44449873080fb 0xe6c3ec883b058e 0x3bc41487a116c2 0x10c011807d0ebe) (w 0x4c11881cf087a 0xa6443d4023800a 0x1d9412a88731056 0x129c09d4043800a)) (q (w 0x51c2be845f13aa 0x1f6203ec26105e2 0x1d9441580390086 0x4c118802310e6) (w 0x1c41804013800a 0x1e8c45388ad06a2 0x73c023856f08de 0x3612011c013000a))) (q (q (w 0x172c163804b0cda 0x1c4437e819b017a 0x1e8c2b7846f0602 0x100c13080230802) (w 0x228400281cf0026 0x22dc2a78dde8073 0x1ad437883511892 0x25402580390cae)) (q (w 0xc0438886fd0e0a 0x11c0118401058e 0x11bc20187a304c2 0x4c00281cf0ade) (w 0x229c40687b08047 0x140e780130ade 0xd440a0883a8073 0x140e780390087)))) (q (q (q (w 0x14a011c0230026 0x8c00c4047814a 0x22b40284019800a 0x172c2b7829906a2) (w 0x269438284010222 0x100c130819b0372 0x1e8c0e780130032 0x1e40e587af000a)) (q (w 0x4c00c81cf0006 0x28402f404b800a 0xb1c00c804b09ea 0x140e780130ade) (w 0x146002875f0097 0x1e5a02fc04b1065 0x1e8c0be898b021e 0x1411881cf0ade))) (q (q (w 0xdb40878dd680e3 0x22d435c868f0f42 0x13a427784a707ae 0x12c20187a300e2) (w 0x11f400c805f06a2 0x253c0e780130ade 0x14422585bd08be 0x1c600280230462)) (q (w 0x2f3c45a8b2d0049 0x1c9405e88d30d1a 0x2bc180898b0e3e 0x15f408780111692) (w 0xb1c2de84030f46 0x14422580130ade 0x73c1a880230462 0x20ec00c805f000a))))) (q (q (w 0x66025883500e2 0x8e3d180450461 0x140e780130ede 0x2f428a89e4804b) (w 0xd4c4f18261042e 0x942de87cf0ebe 0x1d8c3b684030f46 0x4c2b78019058e)) (w 0x143ba8005039e 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,16979255381),(2,434201),(3,1139536065150394423),(4,56221839806623085169639464),(5,14631420108),(6,15369674953),(7,1032479775385655817067420942380),(8,4686022490507453284431),(9,688181),(10,828752501322260532),(11,7748194942241065057763209997778960),(12,598069),(13,153933305790469),(14,7768700182563646550120300613918744),(15,4685968447310246895654),(16,16913277052),(17,8264713360454510616629),(18,83569595031592),(20,76167012667216046179409945),(21,572017632728244262),(22,11073994836),(23,626466576804554228172527411335),(24,8449563658843489337396),(25,2072662),(26,563003285842878524),(27,28412966742127634680979463),(28,6845898805),(29,2535563673064448460006931931799569),(30,1153060608197435576),(31,572010483016966175),(32,8412152194057900466201),(33,3800466176182483230774),(34,38387305919405101037404213),(35,45942981629546489631547447),(36,7969822190145161560199),(38,1751958533391704108),(39,15033172055),(41,3800484190580992712726),(42,49183464248426962298819205536252354581),(44,828730507600257078),(45,10920688686960707051527),(46,14647043593583743614985),(48,4685864846376338399240),(49,2576175536713327825010979210862617),(50,117106444894280),(52,1771072099553237975057),(53,3579091728801498079249),(54,31133418946813199529615377),(57,1393940871747516479144096104493105580448489493),(58,140751783796776),(59,828759099466383400),(61,33249260523596731722121289),(62,348486532483621718965602692700923683479590),(64,828730507600257096),(65,125905154768936),(66,1031410636598706216),(67,1013393483874345001),(68,84122371432488),(69,534845713462633787397194891280),(70,12483698728),(71,110511187370024),(72,959350290225102872),(73,1153038606219411480),(75,139102449238040),(76,524947026748403106550892535833),(77,45943867055247628374974488),(78,1013398437380734992),(79,7969930299079226761256),(81,15385147562959034818613),(82,83568722632727),(83,3468235600881009205267),(84,211029054255711108461383086262315783094457576611635228),(86,391859900516638745),(87,68725181423645),(89,423386195674996755),(92,38387195238940657974755388),(97,122112945239815046927032358),(98,64077754349467066734026793),(105,69122005956422695287758840697180315701),(106,20771337599837721755763337266649415684),(107,207993875794555023565875363844),(109,204823),(110,572008833749540902),(111,9335047911177784369204),(112,117107988783156),(113,1253462),(114,86321931657268),(116,4686022494356817502249),(117,954832948380311638),(118,117108257234996),(121,117108525670452),(122,117107988668468),(123,122113314269310600025178129),(126,1261054626988498963),(127,122414069795498687861932036),(129,794789545334485120562950823961),(131,38388006922683905430855700),(141,2150175606465101724096830399414301),(142,1062963875161702575),(147,1013430876934217873),(148,140751985123380),(150,4685909894469454848025),(155,9445746394416463192209),(156,1031441422924283944),(158,1022632168001088806074351689766),(159,71282427402458384919758670520064876564),(160,572010484829167686),(162,1135023660840230966),(163,4686035995256873721897),(164,20771337599840442171142082630437232644),(165,983009019209995691254937231378),(166,69952773394358380187960934883754450966),(168,10404368998033204142103),(170,1945624864925425743),(171,572010484829167636),(174,139102449172496),(175,8782597832933994735695980168290329),(176,170158797699029966205144363584085859598365),(177,1441203012210237461),(179,455610297135174791814160039952),(180,9445746397711776751709),(182,144294679154210597713272559296924237373461),(183,140751783796788),(184,8412674674293616967732),(185,14020966716627682312237),(186,15385071002865149583433),(188,4095636594410358448172),(192,9482657879367454097448),(193,26297272838396777641328665),(194,4612122909927340032008),(195,4686022490508124348489),(198,1878068120661958733),(199,1480779323962796200058800211902473),(200,4686022490508392587311),(201,4612140935321234145297),(202,945894399795930544750801002504),(203,562974695184465925),(208,4612122919274128392221),(210,11601851326021187094426532133323506778350739931142),(211,1139536065151541448),(213,1139532216055480524),(214,139103589269544),(215,90718635196456),(216,32946918338680239438708780),(217,15385615950514420883509),(218,38388006895682650913808439),(219,1026915284114505769),(225,37783433323421443952320585),(227,4685909891718863839254),(231,704536),(232,4685936918815998140441),(234,828759100137701416),(237,1015894),(238,1720444885033345071),(239,53171695959886790715772456505453125661),(241,4685864854624353722423),(245,633901470853479148675556540617),(246,959367887377899572),(249,828759099600830504),(251,20937876489859058136833828505528746001),(252,828759099600601128),(253,1062190941012775680964485652501),(256,1585335794821480533),(259,269902968788186869195566759985),(261,12416393256),(262,309517049676330112222436499502),(264,255041945365640247503338283028),(265,119688342114800850189107244),(266,11879456808),(270,11879702568),(271,12415565864),(273,519972560685190730473846523740230540312606),(275,9445868003702574022860),(278,31133566489239492302782500),(280,1835104),(281,56826586140753354236428767221982052356),(282,1069612233871372103602709626886),(284,9298113859840010592280),(286,9445867998201525928047),(288,38387195238940657974698025),(293,29319845718411576177057817),(298,15100747816),(299,12483698833),(300,1135023662786420829),(301,17614360242809067532637432951517421589),(303,983009018693486864887382687748),(308,423332035787267096031237719812147538812953),(309,4686035998007800291353),(310,138548733771828),(312,60450976917650274733588505),(314,121510330744989),(316,4685909891720541560860),(318,103915527053364),(319,103916265185332),(320,139100905914420),(321,103914923008052),(322,103366442385460),(324,101166076821556),(325,103365100077108),(326,846777896022474804),(329,1585335794821341201),(337,563003285842878534),(338,12416393268),(342,1013419877589385268),(343,140750978490420),(344,262462330902642123870004674578),(345,15237402456538739040278),(346,1134976931931267113),(363,103916399468596),(364,139100906020916),(372,175930249535519),(379,15385156547615750807578),(384,563000536660877332),(390,209465488793694),(391,122113314174698170788184105),(393,262473514794769751731304177668),(394,262474421489161483201370275844),(403,1589821251701121029),(404,11953868503918762827785),(407,572024229194072095),(415,123709353992393),(426,990910679572750388),(430,572024229395660831),(432,13826056326),(434,69824827285535),(439,3579082725447514112020),(448,38388006895679899986894865),(449,3468379729263627280404),(450,572025878663102495),(451,119688268305299409180672066),(452,15053020595190753755202),(458,1135030266232430748),(459,124826276812127629019258942),(463,563017030408970281),(465,279256163923689480),(475,1135037413527888044),(477,210564999929897),(479,279245718563242001),(486,1873566720728989783),(487,101166680801332),(490,1139529467276009524),(495,21103644608692004916113428338297774105),(499,563003285104361501),(500,28790497372),(506,8412688192242478899252),(507,1153060606586519697),(514,31133049917346786107006998),(517,4501446954581060010003),(523,554643081466860567089119567896),(528,69219010019235597269631028),(533,8412706206641256824964),(535,972894630990356532),(538,986407079945412756),(540,1139542110049198132),(556,2576140869556192473976843096408108),(560,995399430021554231),(564,31133418946813199999688726),(565,11602063193991935350354824634216382410221104119837),(566,123709957939360),(576,9445746396615218012313),(577,462816753787436183301046310123763551748100),(584,564565947324812459414817767476),(598,1585320401255964703),(603,7708187255893969360900892949757981),(607,63473212974265539158703144723340951583),(612,6161491774034134876168),(616,114860939934234693262360653),(618,1585381974309847132),(622,16913170556),(626,572013233608237111),(635,1139536614907257008),(640,9445868003702574022853),(643,117108995465268),(648,138551150108828),(650,3800421137435417001991),(652,38388006954235494054682697),(655,1002816059322052934992117514246),(663,140212620182001502745039476981979731525657),(673,16980312248),(674,65288783381669163299807284),(681,16040706222),(694,1153060607123234868),(695,8322211925),(697,1927607717301207090),(705,1540281106178498585),(707,1139527816062410804),(716,90170222346292),(725,4685968444013859799102),(736,11437553313091718209561),(741,1823994134176776196),(743,1585320401457242185),(748,572025877991751711),(750,1860056471401062438),(753,4649016406322035966007),(754,3791296842547965798876687812898302277837701124),(757,125908376657972),(765,3449113),(767,3514649),(768,3547417),(772,3318043),(773,3350811),(778,16980279422),(779,101166076035093),(790,1819512527667970077),(794,138546787024920),(795,1783483730447679532),(796,250090185208498719256916205588),(797,1819512527466643500),(798,1842030525603495980),(799,32038674262801896899411984),(812,14942245541958624911366),(815,3547447),(816,14942340130748496445506),(817,124826092304153396034289690),(819,4685896367176019271718),(826,3547457),(827,3252549),(830,423386198627786759),(833,3800421130838347137049),(841,2576175538225075449395465035399212),(844,14610298737421724516418),(857,1010196854899879905402200621122),(859,3449175),(868,103366442254388),(874,247718872306884616),(883,3449189),(889,572024230267813943),(890,3481959),(902,15101264056),(904,14647097636781151133702),(905,2576175536713622981926657091674158),(915,1585335794821341257),(939,175930383761439),(968,1860039978256883743),(969,140750978744473),(972,567493688914419737),(975,990910679572783156),(977,67),(986,16980279398),(991,1842040974185308206),(996,16980279350),(997,4686035998008136097852),(1004,16912449632),(1005,69217054376098769127833685),(1007,139103590580424),(1009,65289853261284844677865524),(1013,14130777965446639697951),(1026,314473646274732458521425010729),(1029,38388006895679900456771609),(1032,12544240881519320178708),(1033,954864831465685016),(1037,2287643985662028464145),(1043,14056905429558061867081),(1051,32644723813294625893433412),(1055,1396163716932083743),(1060,13422362687),(1061,3210003715043230998548),(1062,567501386703773721),(1083,69274131832857),(1090,436900847075950640),(1101,38388006882169101574660118),(1109,4686035996358532849689),(1111,4612068869479382556701),(1113,175925887426591),(1122,14021056788617746849869),(1124,3416421),(1126,3468379737509561810952),(1127,572025877991751734),(1129,3383639),(1131,3383607),(1133,108202661339699891323461673),(1135,3416445),(1136,4612172460519632535612),(1137,4612235513113774637133),(1138,5755947168027521040438),(1142,1860056471401062422),(1143,5608382224286366793752),(1147,3383679),(1149,4686035995259021262879),(1151,3800421130838347161625),(1155,119302649348120),(1156,3800421132487614603289),(1160,1008859098928193607),(1164,3579091739247999860758),(1165,4686022494356415168604),(1167,4649016406322035990583),(1171,567506885201797175),(1172,3416405),(1173,3468379745757912539167),(1174,3514721),(1175,572025878327296031),(1177,4612172441276031361046),(1178,7379265130869316460569),(1181,1531277205459083284),(1184,1720444885033271343),(1188,2629943),(1189,4685936895723636596744),(1190,689132662241525788),(1192,7969952819276588228756),(1193,2924897),(1195,1585320400316342301),(1199,262470492037476332793191841836),(1200,140754468700221),(1201,567506885537357879),(1203,139103590686933),(1205,68916741666347340694356100),(1207,1585335794821480477),(1208,68723436609558),(1209,38388006895682650913603639),(1211,139102516748472),(1218,175924880678941),(1219,3514709),(1222,8032705751221024314995693410861085),(1224,3383655),(1226,1720444883154198590),(1227,15385147566807593812028),(1238,45942760228085208269119512),(1240,101708449873944),(1241,1396185707164614694),(1242,27649359932),(1248,125908377215140),(1250,103364361879604),(1261,1711498158918287452),(1270,1589804757013643302),(1271,175930383720496),(1275,4686022487209388245054),(1277,3121495),(1278,3514711),(1279,1008876141962518583),(1281,85770296279101),(1283,972891882211803271),(1288,671105619348324376),(1289,436900847075967036),(1297,563017030878871612),(1298,1261038134314082312),(1300,797171222596337686),(1301,1878069770868924493),(1302,124531165755382831260049430),(1306,64077754475573353858392089),(1307,119311306506312),(1310,1540282755445891091),(1311,3791296842547965798876687812898302278307586054),(1313,1261030437330010129),(1316,1026930671908069430),(1323,648587622084124745),(1335,139104194527408),(1340,93695551328666361425813529),(1342,572025878662799389),(1343,2287643984011888607240),(1348,3481897),(1350,3210116313280386637844),(1351,4686035992509906599961),(1354,3394583760612538630164),(1355,1261038134985170951),(1359,1396146123605008409),(1360,3691192343),(1363,5838675991),(1370,270242367599198216),(1371,572025878327296055),(1381,141301472264276),(1383,572004987136565279),(1384,8456233015),(1395,279256165937102870),(1396,1720444885033271351),(1397,14093884498192760496183),(1399,279253416688271382),(1407,123151745278007),(1409,15385147566807594008612),(1411,4685720713594532995080),(1423,314470321470415540720478142508),(1433,140754468774076),(1434,14227914835),(1438,572017632124321840),(1439,31133566520768538924982345),(1444,1711437685778513980),(1446,1720444885033402430),(1447,140752589496504),(1449,138548934582326),(1450,138548934918205),(1451,1135017067729715261),(1454,4685909891720541560857),(1455,14093884498192089202719),(1456,15101141176),(1457,1396163716931960863),(1464,13208364209366676987945),(1465,1585336894333083677),(1468,4612122901679794528278),(1470,13134644785966536564809),(1471,4686035998008270356542),(1473,572010485097603134),(1476,1396149973036507155),(1480,27808430076882417189330964),(1485,1909596069181636702),(1489,1265581320588156950),(1491,1261048030589820950),(1494,1585335794821406800),(1498,208915598639163),(1505,14094708658021262041135),(1506,262470492148165809933201719312),(1509,12544348975607361216585),(1511,12618144960200965808201),(1513,1711543788650594349),(1515,13208364209366677250121),(1525,107606942186589563183054925),(1527,905332389907144840),(1529,14094897809210108289103),(1541,3800308532600855928854),(1545,1819512527466668073),(1548,279249567927812104),(1550,29058646076),(1551,572024229194088508),(1557,8412688192242478907524),(1559,139102180466737),(1562,122408425186410819356295234),(1563,119688342092277903713206338),(1568,387339807073968136),(1577,175930249420817),(1578,12544240884268098854917),(1580,140751784190136),(1581,1585320401457192977),(1582,175930383761463),(1583,2535563671855448907461402672087084),(1589,31133418946813199999639560),(1602,1153051262080065712),(1606,563003285842878486),(1614,4686035991408918585373),(1617,175925551824927),(1619,139103322153108),(1625,1711437685778513949),(1641,1720444884832075831),(1645,1396185707164614678),(1664,1396163716931960851),(1668,1585320401323089951),(1670,68010047175511386971357332),(1674,215421516141055859897210675204),(1681,1076479072157638852),(1682,11437553330685045162015),(1689,4686036005155297280085),(1705,563017030140936221),(1706,1540340480276619286),(1707,15089828501747556081668),(1732,124833028351988749761298454),(1743,31133566511758590756855849),(1748,13826056343),(1749,10773132750418941878293),(1750,1819524075560099884),(1757,1711436586065633325),(1758,12544240884268099321933),(1784,7969822190145161560087),(1792,1603338098971279396),(1796,725163654659670032),(1816,170158797617892902265995985950585531850773),(1817,15385048483766427336781),(1833,21103644603738430964414112925221240876),(1843,6308091860250353609142682482032660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6cc3698d090ea9 0x94043823108de 0x4c2b780190ed6 0x1a62012c005039e) (w 0x1c4449483871b7a 0x212c25e84c30cae 0x14543aa892b107e 0x100c3d1875f04c2)) (q (w 0x15bc163876f0eda 0x9400281cf0026 0x12c435a8232804b 0x21ac0d98279007e) (w 0xb1c00c840310c2 0x34405e80af0072 0x73c2b7846f0602 0x34a01cc013000a))) (q (q (w 0x246444f883b0366 0x23c0a180fb008a 0x100c3d18039089a 0x2c4012820b0032) (w 0x73c2b7846f0602 0x20d201cc013000a 0x11bc01c88ad12e6 0x73c009856f058e)) (q (w 0xad44534039800a 0x140e780130006 0x2d244fd8232808b 0x100c41d803f0962) (w 0xc0406880bd058e 0x140e7856f08de 0xfe01c80450026 0xfc0a388ad00e5)))) (q (q (q (w 0xc0400c87a3008a 0x73c2b7846f0072 0x73c0278013000a 0x8c0094039800a) (w 0xf32011c005039e 0xe42b7846f0146 0x140e78013009e 0x2d2418680228073)) (q (w 0xb1c23780390962 0x73c009856f009e 0x11412a4023800a 0x35201cc0250046) (w 0x145405e80d108f2 0x9541308107028e 0x100c0088023004a 0x73c009856f0afa))) (q (q (w 0x21ac414803f800a 0x6601c801910ca 0x120422f88fb0f41 0xb1c01f80af0f02) (w 0x140e780130ade 0x8c2de80190072 0x24ac3dc403f804a 0x1e5c0be846d094e)) (q (w 0x100c2b7883b115e 0x6400281cf0026 0x1f2022c0250046 0x11401f8835038a) (w 0xe400c879307f2 0x140e780130ade 0x9401182550b7a 0x4e4b38006800b))))) (q (q (q (q (w 0x661b98a0706c1 0x7ca011c7a3027d 0x960de8751042a 0x2dcc61a85cf0cc1) (w 0x12740d5403992ae 0x21742b7885a807f 0x12e23986b2808b 0x15fc3318a3d029d)) (q (w 0x14646984a90812 0x22a02fc2430aa5 0x140d640719c12 0xe431681de80e7) (w 0x1e600281388073 0x1f600285b702dd 0x9b203fc3650f61 0xf52043c00500fa))) (q (q (w 0x255c01c408b800a 0x1b6c0aa819516e6 0x264447b8a890ce6 0x17dc2fe85ff0c02) (w 0x22940e888b08073 0x1dcc0ed88390fb2 0x16dc01e4095810e 0x26c2050c005043e)) (q (w 0x259c01e82310482 0x1db427a80910b6e 0x21c0ed80050142 0xf60438775012a) (w 0x21e00280831381 0x246431827110bd 0x2cca051c0a10129 0x1592055c00505b2)))) (q (q (q (w 0x31ac3a183d704ae 0x2be037890900da 0x43405acba3174d 0x2be25880af1066) (w 0x2bc4468909105d 0x342db80910156 0xf405189670a7a 0x21aa051c09503b6)) (q (w 0x28c00680a1109a 0xf60ed8095007a 0x4f204ac7bf0095 0x38414440a191ae) (w 0xc2c393820c8147 0x19cc36d81dd132a 0x17dc2ff860111ee 0x28a055c57d030e))) (q (q (w 0xacc4da40a3800a 0x2ee1d081b0815f 0x24b406187271869 0x18a431888d70bba) (w 0x2ac53f813100aa 0x1bc3d181c51296 0x288a02ac00505e2 0xf1c23f8451040e)) (q (w 0x3a455b80dd1832 0x7143d182cd05e2 0x12e419740ab8afa 0x182c05487be817b) (w 0x11cc231804b057e 0x12e417a835d017a 0x149c07440a98afa 0x75202ac57d00aa)))))) (q (q (q (q (q (w 0x142c07985110aae 0x87c142857b0512 0x1401e85890106 0x30624a879e817b) (w 0x2ac3c4805510fa 0x3442e888900de 0x2204441803d09ea 0x73c41680bd000a)) (q (w 0x17430b83a280ab 0x24b45c48727186e 0xc2c335867311ae 0x22242be82f1183e) (w 0x20c10f803d1106 0x87c21082b9000a 0x28dc41687a30106 0x73c02a843d10fa))) (q (q (w 0x1bc620405d800a 0x28dc02e80ab838a 0x73c416888100aa 0xae417880b880ab) (w 0x1db410f80830842 0x8c403c80870ec6 0x1d7c3ba8005087a 0x17605e807900aa)) (q (w 0x71c0488911015d 0x2203cc10d05e2 0x1413e82d7043a 0x85452b83e6815f) (w 0x1e5c28881d5048e 0x13d40328895015e 0x10f4210803d0b12 0x20c0518001017a)))) (q (q (q (w 0x196002821f0bd6 0xae4043805500f2 0x20c210843d00ba 0x176002821f017a) (w 0x12c40d080af0f01 0x20a4417806506a2 0x10f4000805d1066 0x2f405184210bd6)) (q (w 0xf4041821f010e 0x59a02ec00500aa 0x1d8c15280659c12 0x140e282411a4a) (w 0x5ec6f8889a80f3 0x1e43b6874d054a 0xbc4207815b01e6 0x1ce432f84b10702))) (q (q (w 0x1e1203cc00515d6 0x3172043c24114fa 0x19d403c808716aa 0x1e62c48aeb0e72) (w 0x1d52043c0050181 0x21c3a982cd0bb2 0x1e411885bd0252 0x21c04840a3800a)) (q (w 0x242403f40af801a 0x3405180af00ff 0x2be02a803d00ba 0x24240e28b5715cd) (w 0x9340bc40b9821a 0x2ad444d8971078e 0x218c5aa806f0de6 0x28c08680af0172))))) (q (q (q (q (w 0x15f402e80550b12 0x28e00682f1007a 0x2232057c417120d 0x2bc40580911212) (w 0x340518445087a 0x17402a803d081e 0xb428340a385e2 0x2f6002840f0eea)) (q (w 0x2f2060c3510809 0x3449a40c98146 0x15406480a300ba 0x32646b8d888147) (w 0x1f8c065c3850f41 0xf405e870d009e 0x143af84451362 0x36b201ec0a300aa))) (q (q (w 0x355c3df8c1f032e 0x23342a586610712 0x14640c382a3030a 0x15f41a8806f0962) (w 0xd440378060809f 0x20a441d80619066 0x28c02e8055001a 0x9c1b5400d807a)) (q (w 0x1a24314806703ca 0x15bc23781b4804f 0x1b4c126800e807b 0xb34237896f110a) (w 0x104c066831280ab 0x15bc23784031276 0x19d439484b680bb 0x136402e86b1130e)))) (q (q (q (w 0x15bc166803508de 0x19d44c2800e806b 0x12bc01a86db0da6 0x3e2b782cd00aa) (w 0x134c26c84ab0175 0x276c285403597e6 0xf8422c405591be 0x2eb46698bc3002e)) (q (w 0x195c369873113de 0x2e0c25a80550cda 0xbc415f82cb16fe 0x142be8083156e) (w 0x1563ed828c802f 0x1cac39c80350b1d 0x2adc165815f0db6 0x1402a40358afa))) (q (q (w 0x24a446f88c480ab 0x2a7c2568657178a 0x2f4c187405d975a 0x237c54b80ff176a) (w 0x1b4c19386750c02 0x2b2c15740678db6 0x73a051c0050eca 0x2ee00680a30ade)) (q (w 0x2ec31a800d0fbd 0x23c0c040bb800a 0x19205ec0050106 0xe0453e8d25129a) (w 0x1ce432f80bd038a 0xabc071887b15d6 0x21cc41587651026 0x1960028363001a))))))) (q (q (q (q (q (q (w 0x1410f80bd055d 0x1dd401e875e817b 0x258a05ec1cf017a 0x3944e282b912e6) (w 0x3c3cb40cd800a 0xd8c066803d115a 0x32c41d400f88de 0x13d4071800f019b)) (q (w 0x19405e846f0f46 0x100c4d6400f8176 0x11bc007875f039e 0x1e1a007c0bb00ca) (w 0xd4425880850342 0x21cc42d887b018a 0x19600280e3001a 0x100c237803d0bc5))) (q (q (w 0x38c05d800f00ca 0x20cc0218828810b 0x2ec0718065010a 0x8e4477400f801e) (w 0x2ec006800f0b12 0x2007c00f0eea 0x3940bd80490a8a 0x74430a4043800a)) (q (w 0x34439887903b6 0x1962b781da8093 0x1f2441c40498092 0x126007800d0092) (w 0x21600282d70509 0x2f60068a3510f5 0x11bc5ae8883002d 0x100c30b8a94819f)))) (q (q (q (w 0x87c0678889021a 0x1405e846f0106 0x2d744418034819f 0xefc02e403588de) (w 0x2eb41de810505de 0x17623780670402 0x22b445381c50f72 0xd8c05e80cf006a)) (q (w 0xae402a406789ea 0x16240a280cc80ab 0x12403380bd801a 0x15ca033c00f0f46) (w 0xb2c28982f30562 0x2dfc69980b703f6 0x12c40ab87cb0282 0x33600284030afa))) (q (q (w 0x21d423b80a90f51 0xe143d440cf801a 0x21ec2be8187019e 0x33e006885b10e6) (w 0x11bc432801710d5 0x15f402a8ab6802f 0x22cc058801480ab 0x1408182ef1722)) (q (w 0x5c02a88ad0f72 0x33c2378083043e 0x1743d34015800a 0x544328863038a) (w 0x5401a8799019e 0x1243d184f5019e 0x12405e800f00ce 0x560028288801f))))) (q (q (q (q (w 0xa2a00bc0050d91 0x140794035800a 0x15600280e08093 0x3d202ec00504fd) (w 0x1416c4067800a 0x2f600282828163 0xa12067c00506a9 0x1440940d1800a)) (q (w 0x35600289b081a7 0xa0206cc005079d 0x141fa40e1800a 0x3be002842e81cf) (w 0x10e206bc00501ad 0x1402040f1800a 0x3ce00281ec8083 0x141a07ac0050921))) (q (q (w 0x1468a40f9800a 0x406002856c81ff 0x2842018c0050061 0x140b84103800a) (w 0x42e00287e2820f 0x18d2087c0050559 0x143cf4113800a 0x47e00285868233)) (q (w 0x392090c0050549 0x1407640e5800a 0x48e002859881db 0x87a06fc00501bd) (w 0x140414125800a 0x4ae00281ae8107 0x22094c0050251 0x146d54009800a)))) (q (q (q (w 0x3c12a8230800b 0x4945a78030825f 0x20c09787690b7a 0x8c2097c00f001a) (w 0x1fac5af4131801e 0x112c090870c8267 0x195c46f8bb4826b 0x28209cc0c31826)) (q (w 0x4d409840a1838a 0xbc409987548263 0x52209dc1c50eea 0xbc405081a5004e) (w 0x100c0e2857d0022 0x304088811706a2 0x4c409d8766804f 0x2232050c0bb025e))) (q (q (w 0x1db409a80a1001e 0x252453c40a18142 0xc2205dc2f10eae 0x1ce433a865f0186) (w 0xe243df80bb0446 0x7142a585490cc2 0x30623c846705e2 0x1322061c6d50f59)) (q (w 0xbc403b81f300ae 0x4940428895011a 0x1d2a03bc10d0106 0x290c02b831f17de) (w 0x179423c80c30826 0x24a42ff80c7016e 0x399c1a5835706b2 0xa740c186570cba)))))) (q (q (q (q (q (w 0x714484885f15fe 0x13d4056878b00ee 0x434446888f0f46 0x34007886f0806) (w 0x34437806510fa 0x21e202bc0a1001e 0x532039c00d00e6 0xbc408285c10392)) (q (w 0x63c12d8b0680ef 0x328c17482cb016e 0x216178892f1722 0x4240af86590469) (w 0x306453f824d0272 0x1524060806f05e2 0x91c605408d81d2 0x216c43d84f705e2))) (q (q (w 0xc03988731212 0x3426e8033021a 0x1ce0928b608007 0x399c494818d147d) (w 0x60c14e83590cae 0x49401840c3821a 0xc60398083001a 0x28a42b1408380ae)) (q (w 0x197c39c8b4d0a8e 0x16f40e2810d053a 0xfe4178887310da 0x30e0e280c28213) (w 0x1ce432f8a790f55 0x1d22088c2f115d2 0x11b40bf8aa11036 0x7141788111094e)))) (q (q (q (w 0x280c64e87888223 0x1ecc06141118222 0x4442018acf0022 0x4461b1857d05e2) (w 0x1e3c253809d08d9 0x2b456783bf1156 0x4240888881021a 0xc3d1800d09ea)) (q (w 0x20c17880a100ae 0x26604c886c813b 0x1e8c441808d10b9 0x2640e2857d001e) (w 0x30a046c00d0142 0x100c484801110ca 0x3427a8099011a 0x15f417880a10f46))) (q (q (w 0x22042728872811b 0x34041809d011a 0x20e05080570006 0x72412d8c5f1529) (w 0x31c05b8482811b 0x195c73383731252 0xa741a5835706b2 0x2b44201810d0306)) (q (w 0x21ec45388ad038a 0x13d41fc84471112 0xe0188003001a 0x24d442e80ab1101) (w 0x1e8c04180310006 0x2a3a001c0570142 0x20e409a875f0806 0x3441587c9105a))))) (q (q (q (q (w 0x20ec0078003105e 0x54466d40038006 0x99c15f82f70c16 0x1d8a006c95f0712) (w 0xd5c546400f821e 0x100c2b7825b011a 0x11dc0544031821a 0x97c4c64057870a)) (q (w 0x24b40118957017e 0x15403380008047 0x19c09580148003 0x17ec5c4802280ab) (w 0x19ac337867311ae 0x2f2c51582228047 0x254c39340679252 0x235c006408396fa))) (q (q (w 0x288c335866d0a6a 0x6441c487bf0616 0xae400b400d8106 0x76c2be8125183e) (w 0x118408c408385e2 0x28da046c049002e 0x12ac25a808d001a 0x49402480830972)) (q (w 0x15f4441884502b6 0x21fc44084f103b6 0x76c075800305e2 0xfa4394400d905a) (w 0x1e2450184771692 0x5d2006c00d03b6 0x2ba460f87310b1a 0x20da041c2f10afa)))) (q (q (q (w 0x163462f834f077a 0xc9427882bf0596 0x23dc03b8066811b 0x19b4337853511ae) (w 0x2341858a230cd6 0x15f40c882f10106 0x36006887c80cf 0x7c06e853308d5)) (q (w 0xb345118ab70176 0x7e0e282f10afa 0x1d9a03bc1c50055 0x34071887d0082) (w 0x4942a1400d8006 0x3c405e81f28107 0x8541fb8a6f0856 0x117c1eb873b0b46))) (q (q (w 0x1b4426984d718b6 0x241c02a876d072e 0x16dc041807505e2 0xc092800d0962) (w 0x28b203ac0650226 0x2443c788a10046 0x74409682f111da 0x1e8c25885b718b2)) (q (w 0xa408f800d021a 0x8e092800d00ea 0x29bc0fc80f10b45 0x854044845f07ae) (w 0x316c0ae84d309ae 0x241c3b283970da2 0x2b2c04181d105e2 0x12c401184dd10e6)))))))) (q (q (q (q (q (q (q (w 0x8e0068065024a 0x20ac08985b70125 0x1bd42b48b9a80eb 0x29bc2a38bd700f6) (w 0x1ac1eb8743042a 0x13c404883510a5e 0x20cc62c87a31062 0x49425888390b6e)) (q (w 0x8c03a8003001a 0x194011882b00ca 0xedc1f5811c8047 0x364615821d04ea) (w 0x15402480f30232 0x42c3a9406b8006 0xe546d4407588ee 0x3b406780f5013e))) (q (q (w 0x32cc3a9407b8006 0x41c26a807a8107 0x1cdc46f892d0106 0x342588ae90e62) (w 0x1624035807500aa 0x1db202ac003024a 0x154222876b003a 0xc00684b115d2)) (q (w 0x1104035401d8046 0x9ac00e4055824a 0x25aa00ec023001a 0x3d409580fb1aaa) (w 0xc04780e5002a 0x1ee01e876480eb 0x1d2041c03d0f0d 0x54203ac125089a)))) (q (q (q (w 0xafc17b81150c16 0x152458f84370712 0x14641a88bcf1b76 0x216c439887110ea) (w 0x1ec0418075007a 0x237c35b892d09a2 0x354c39887330e6e 0x1e8c2be84b115d2)) (q (w 0x3203ac00d0006 0x8c00e807504d6 0x162402a88e4803b 0x87411e851880eb) (w 0x3cc06c88290aea 0x1624092883300d6 0x15f403a80030092 0x15f425888e50962))) (q (q (w 0x1ae00e8023001a 0x20cc4188b3f1051 0x11bc06540758006 0x51406640899056) (w 0x162441a882b1066 0x740358088811b 0x15040db401d8046 0x134c2b589ec8047)) (q (w 0x1524164811b13ee 0x1dc33380dd0a96 0x2212035c2f1038a 0x12c412682c907be) (w 0x16ac15e8212811f 0x92459e40939426 0x119415e8b1f0c6e 0x24c258847507be))))) (q (q (q (q (w 0x1b42049c08f0962 0x2c7c34984d300a2 0xeec4a040518962 0x16dc0908c588133) (w 0x168a04fc753013b 0x25dc017c05d005e 0x28600180010b6e 0x1d7a054c07d0ec5)) (q (w 0x2743b7876d00d6 0x12c4220808b013e 0x1f404d406b8f46 0x34089806b0152) (w 0x16dc4b0406b803a 0x4b401481c708be 0x8c01a4029821a 0xfc1f580df0b42))) (q (q (w 0x8e00180ef084e 0x25dc011802f0001 0x110401488390b6e 0x2d404840238006) (w 0xa600684b1021a 0x147c0a58dad0125 0x19f4059808f0072 0x20d4419878100de)) (q (w 0x40425887a31052 0x8c01488390b6e 0x8e00e800d00d6 0x6da00bc121002d) (w 0x3e400b822901de 0x5e00180ed0882 0x5c05240298ebe 0x12c401482f11136)))) (q (q (q (w 0xa6011801d001a 0x3403c8445015d 0x1b43a1402f881e 0x239441488330086) (w 0x1d7c001844501ce 0x12c4014802f01aa 0x8c2be801d001a 0x2dfc04a8c1e8053)) (q (w 0x14448d402f8afa 0x36b431e86090096 0xee402b802f05d6 0x10d4471839f0016) (w 0x20cc0ad804912a2 0x1e8c4728831106a 0x12c404c826b0afa 0x2e00684410006))) (q (q (w 0x20a441a804f1065 0xa4005826b0f46 0x2e011801d001a 0x21cc05181d11055) (w 0x314022402380ca 0x1c2011c0650046 0x484226836501ca 0xd8c1c0807b0106)) (q (w 0x2242be84b11aa6 0x3400e800b0046 0x34135808c8053 0xd6062885a805f) (w 0xd4237803d00e9 0x12c4011802f0052 0x2e005801d001a 0x20bc00589ff0019)))))) (q (q (q (q (q (w 0xc43f400b8016 0x168c02e8ca6801b 0xd943d7401d8926 0x15ea006c003001a) (w 0x344184023824a 0x209c2c7400d8006 0xbe0728d0c8053 0x2c26680330fb1)) (q (w 0x163c29984be8067 0x197c06088df0e72 0x133453c80e90cae 0xbc43d1857d0016) (w 0x14d40a6866e806b 0x19c0c88029010a 0x15f4006800b099a 0x73c08282f10f46))) (q (q (w 0x1cc21e885d10da 0x220444180330046 0x49a014c00b0b7a 0x21b43a4843d092a) (w 0xe7c605803504a2 0x3400589710052 0x220c019857d039e 0x20b406d82fd1102)) (q (w 0x21b2014c7ab039e 0x8c21e8a03193a 0x1e24005882d0b7a 0x2c266801e806b) (w 0xcc0148789006a 0x22044418845001a 0x2d3200fc1cf105a 0x23dc159829d0a2e)))) (q (q (q (w 0x3dc129402991ae 0x1c4c33083090c86 0x1a9c3718dbb17d6 0x644014866b0e3e) (w 0xbc4086800d09e2 0x12ec26084030afa 0x3802014c01f1156 0x172c0cf81e50652)) (q (w 0xce31e863b0d02 0x24a47198c550629 0x714205829d0cae 0x100c08684f111fe) (w 0x3c023875e806b 0x7c006876d0eca 0x8c21e807304aa 0x20201cc00b0b7a))) (q (q (w 0x133402c8021000e 0x20a201ec003024a 0xfe419882b00a6 0x1ea43d980290f61) (w 0x2a9c01f801f06ca 0x8c21e8073001a 0xf401c85bd0f46 0x329a011c00b003e)) (q (w 0x3a2014c43d0142 0x84113857d0a8e 0x3543b6833f0052 0x16f45b083f9002e) (w 0xa600180230016 0x26cc57481dd1ca5 0x1cd42be8b7d02e6 0x19d432f88c911be))))) (q (q (q (q (w 0x1be437886f50042 0x236c0e282f10026 0x1db43b7875f09e2 0x10f4014800f0252) (w 0x2c2de801f001a 0x1402009c7a30046 0xe2c07480190a8e 0x25c2b781eb0afa)) (q (w 0x48406a80d30eda 0x7c5b0844707f2 0xc011800b0b7a 0xc00387c88053) (w 0x2df47298ae8800f 0x237c39a81731366 0x1bd433a865f1192 0x7140c886f90de2))) (q (q (w 0x21cc43a84f111b6 0xbc4006857d003e 0x9c29380768073 0x7c01c8acf0f62) (w 0x8c0058029001e 0x11f40178780804f 0x112c0298d9f01f6 0x1d7c415883301aa)) (q (w 0x3c0038021004e 0x3400580130052 0x4e3d18023003e 0x67c49480ff1021) (w 0x367c11686f108fa 0x3072013c8db00a6 0x334c402873916aa 0x2d4c467402985e2)))) (q (q (q (w 0x89c2be85470052 0x21c19f801d0042 0x7c0068b6107f2 0x2c21e80230b7a) (w 0xc0d340298006 0x71409987a6805f 0x2c017802110c6 0x20a2017c07f05e2)) (q (w 0x7c014802f00c2 0x2bba014c0130046 0xac08682f1185e 0x843da87c9038a) (w 0xa40098023003e 0x3212015c00b07f2 0x641da850100be 0xac2c481eb0716))) (q (q (w 0x2c2de844707f2 0x11200cc0030052 0xd2003c021000e 0x129c25d874502d2) (w 0x219405c88ab077e 0x2c2de885b10c6 0x342be85890046 0xae178801f021a)) (q (w 0x12ec03181c302d9 0x22ac4508b350c72 0xac484803903c6 0x4c3d18023001a) (w 0xa400c80070afa 0x38c2015c00b003e 0x367c10881c30022 0x20cc524840300a6))))))) (q (q (q (q (q (w 0xac41588351052 0xa400c80070afa 0x8c00f800d0016 0x1e00180130f46) (w 0x1e441c1866b02c5 0x2e17784b30496 0x17dc053801b01ad 0x12cc00587910706)) (q (w 0xb2c499400b821a 0xd5c0d0400d8a6a 0x145814011895e 0xa4c1f086d306de) (w 0x257c025861b0a66 0xbb416587bf009a 0x12bc1ed8468800b 0x2ad419489968027))) (q (q (w 0x314c12786770cda 0x64c4af86990a6a 0xec00982ed000a 0x14d44704005821a) (w 0x11dc1668161178a 0x140c10d863e8027 0x1c9433a86e70622 0x23842cb839d0e56)) (q (w 0x11dc16680130a66 0x25c40028b7905da 0x4342788011191a 0x3f42c18314800b) (w 0x28ac2ff89fd0036 0x2d8c0c186570cba 0x4344b8800d0062 0x1c0fb400d85de)))) (q (q (q (w 0x17dc01b8a248023 0x2e259800b0f22 0x1c207802d01f1 0x185412c891e8027) (w 0x22540e7801310f6 0x1c3ba883b04aa 0x2c410e80088027 0x54068800101c2)) (q (w 0x600388b1024a 0x15444a80050f2d 0x22b43d1886b16c2 0x1624009883b114e) (w 0x222444f802d0002 0xc003812510f6 0x1a0c0088024800b 0x2224086800506a2))) (q (q (w 0x227c45387a3024a 0xb400080131076 0x6001800710f6 0xc44f400580ca) (w 0x2d8444a4009800e 0x343dc4011800e 0x1e8c45688a71112 0x2400980050002)) (q (w 0x6003883b000e 0x1c3ba801710d5 0x16003887b0002 0x10442b800b0f71) (w 0xc0038001000a 0x412880688017 0x1c005883a801b 0x91c02d80328017))))) (q (q (q (q (w 0xa742b2826705da 0x14c42998d010536 0x380427e865f0332 0xc7c37c86290dc6) (w 0x151c6918b710192 0x7419f8021044e 0x16f445384f1038a 0x1441d810d0022)) (q (w 0x10ec44f8857115a 0x2c44a888907f2 0x1c001800110d6 0x48a002c00710f6) (w 0x1c01687750206 0x1c43b80008017 0x103c002c00b000a 0x29e41ab82688017))) (q (q (w 0x46000800511fe 0x1400389271111 0x4e00388951076 0x1d4200ac0071111) (w 0x2b40068797026e 0x4840f58775021a 0x1942c4844716c2 0x4c2de81c5002a)) (q (w 0xc0058005000e 0x1e8c01340038002 0x60008005038a 0x21943d388490021) (w 0x1e8c0098003001e 0x19400a80090002 0x600388a7000a 0x80071075)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h116 h120 h122 h123 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),Z2059,Z3439⟩,⟨⟨Z178,(R (R Z4126 u107 107) u115 115),Z178,Z178⟩,Z1328,Z2353,Z3641⟩,⟨Z516,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z2565 u52 52) u58 58),Z3817⟩,⟨Z821,(R u37 Z1875 37),(R u57 Z3112 57),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1083 21),Z2158,Z3500⟩,⟨⟨Z402,(R Z4148 u115 115),Z402,Z402⟩,Z1434,Z2374,Z3689⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1723,(R Z2620 u59 59),Z3874⟩,⟨Z901,(R u37 Z1908 37),(R (R Z3206 u122 122) u125 125),(R (R Z3965 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),(R u124 Z2263 124),Z3546⟩,⟨Z471,Z1507,Z2399,Z3735⟩,⟨Z614,Z1758,(R u120 Z2794 120),Z3900⟩,⟨Z943,(R u37 Z1962 37),Z3318,Z3984⟩⟩,⟨⟨⟨Z152,Z4106,Z152,Z152⟩,(R u57 Z1239 57),Z2330,Z3591⟩,⟨Z495,Z1545,Z2476,Z3774⟩,⟨Z681,(R (R Z1817 u107 107) u115 115),(R u120 Z2909 120),Z3927⟩,⟨(R Z1010 u28 28),Z2026,Z3352,(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4033 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u57 Z2076 57),Z3447⟩,⟨⟨Z184,(R (R Z4132 u107 107) u127 127),Z184,Z184⟩,(R (R Z1338 u89 89) u122 122),Z2359,Z3652⟩,⟨Z520,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z3158,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4053 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R (R Z2167 u105 105) u122 122),Z3508⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1441 u91 91) u96 96),Z2383,Z3708⟩,⟨(R (R Z587 u16 16) u44 44),Z1728,(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z906,(R u37 Z1912 37),Z3227,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4086,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1187 32),Z2267,Z3563⟩,⟨Z475,(R u32 Z1514 32),Z2406,Z3749⟩,⟨Z618,Z1763,Z2823,(R Z3908 u107 107)⟩,⟨Z954,(R u101 Z1985 101),Z3323,Z3992⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,(R u57 Z1251 57),Z2336,Z3613⟩,⟨Z499,(R u32 Z1556 32),Z2484,Z3780⟩,⟨(R Z697 u16 16),(R Z1840 u44 44),(R u57 Z2924 57),Z3931⟩,⟨(R (R Z1015 u28 28) u52 52),Z2042,Z3408,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2135,Z3458⟩,⟨⟨Z188,Z4136,Z188,Z188⟩,Z1353,Z2366,Z3658⟩,⟨Z528,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2593 u116 116) u122 122),Z3835⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4057 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3514⟩,⟨⟨Z459,(R Z4167 u127 127),Z459,Z459⟩,(R u21 Z1458 21),Z2388,Z3715⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1735,Z2753,Z3882⟩,⟨Z924,(R u101 Z1934 101),(R (R Z3234 u59 59) u64 64),(R (R Z3974 u79 79) u115 115)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3569⟩,⟨Z479,Z1518,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R Z640 u5 5),Z1773,(R u120 Z2842 120),(R Z3917 u127 127)⟩,⟨Z962,(R u101 Z1996 101),Z3328,Z3996⟩⟩,⟨⟨⟨Z162,Z4116,Z162,Z162⟩,Z1296,Z2342,Z3617⟩,⟨Z503,(R u32 Z1560 32),(R u57 Z2490 57),Z3786⟩,⟨Z713,Z1851,(R u57 Z2928 57),Z3935⟩,⟨Z1032,(R u120 Z2049 120),Z3424,(R Z4018 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R Z2142 u58 58),Z3467⟩,⟨⟨(R Z323 u5 5),Z4142,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1364 u28 28) u59 59),Z2370,Z3665⟩,⟨Z533,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3861⟩,⟨Z896,(R u101 Z1898 101),Z3198,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4063 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),(R Z2196 u59 59),Z3522⟩,⟨Z465,Z1500,Z2392,Z3721⟩,⟨Z608,Z1752,(R Z2776 u56 56),Z3886⟩,⟨Z933,Z1958,(R u124 Z3302 124),(R (R Z3980 u79 79) u127 127)⟩⟩,⟨⟨⟨Z146,(R Z4102 u127 127),Z146,Z146⟩,(R u120 Z1221 120),(R u101 Z2304 101),Z3575⟩,⟨Z488,Z1533,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨(R (R Z665 u69 69) u79 79),Z1785,(R u120 Z2905 120),Z3921⟩,⟨Z990,Z2016,Z3337,Z4000⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3632⟩,⟨Z507,Z1569,Z2551,Z3792⟩,⟨(R Z749 u16 16),(R Z1868 u116 116),(R u124 (R u123 Z3088 123) 124),Z3941⟩,⟨(R Z1040 u116 116),(R u120 Z2054 120),Z3433,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),(R u57 Z2067 57),Z3441⟩,⟨⟨Z180,(R Z4127 u107 107),Z180,Z180⟩,Z1331,Z2354,Z3644⟩,⟨Z517,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R Z2566 u58 58),Z3820⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1876 37),(R u57 Z3117 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4049 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2161,Z3501⟩,⟨⟨Z406,(R Z4149 u115 115),Z406,Z406⟩,(R u124 Z1435 124),Z2375,Z3690⟩,⟨Z565,Z1724,Z2700,Z3875⟩,⟨Z902,(R u37 Z1909 37),(R (R Z3207 u122 122) u125 125),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2264,Z3550⟩,⟨Z472,(R u32 Z1511 32),Z2400,Z3739⟩,⟨Z615,Z1760,Z2796,(R Z3902 u91 91)⟩,⟨Z944,(R u37 Z1969 37),Z3319,(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z155,(R Z4107 u115 115),Z155,Z155⟩,(R u57 Z1242 57),Z2332,Z3596⟩,⟨Z496,Z1546,Z2477,Z3775⟩,⟨Z690,Z1818,(R u120 (R Z2910 u116 116) 120),Z3928⟩,⟨(R (R Z1011 u28 28) u52 52),Z2029,Z3388,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u57 Z2080 57),Z3449⟩,⟨⟨Z185,Z4133,Z185,Z185⟩,(R (R Z1339 u89 89) u122 122),Z2361,Z3653⟩,⟨Z521,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z3166,Z3952⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4054 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R (R Z2168 u105 105) u122 122),Z3509⟩,⟨⟨Z429,Z4159,Z429,Z429⟩,(R u21 Z1449 21),Z2385,Z3710⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1729,(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z908,(R u37 Z1913 37),Z3231,(R (R Z3971 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1190 32),(R u124 Z2268 124),Z3564⟩,⟨Z476,(R u32 Z1515 32),(R (R (R Z2434 u79 79) u107 107) u127 127),Z3752⟩,⟨Z619,Z1765,Z2824,Z3909⟩,⟨Z956,(R u101 Z1986 101),Z3325,Z3993⟩⟩,⟨⟨⟨Z159,(R Z4113 u127 127),Z159,Z159⟩,Z1256,Z2339,Z3614⟩,⟨Z500,(R u32 Z1557 32),Z2485,Z3782⟩,⟨Z698,(R (R Z1842 u44 44) u52 52),(R u57 Z2925 57),Z3932⟩,⟨Z1026,(R u120 Z2043 120),Z3412,(R Z4015 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R (R Z2138 u44 44) u58 58),Z3460⟩,⟨⟨Z258,Z4139,Z258,Z258⟩,Z1355,Z2367,Z3660⟩,⟨Z530,(R u37 (R u1 Z1666 1) 37),Z2606,Z3840⟩,⟨Z883,(R u101 Z1894 101),(R (R Z3181 u58 58) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4058 u91 91) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3515⟩,⟨Z460,Z1470,Z2389,Z3716⟩,⟨Z603,Z1737,Z2770,Z3883⟩,⟨Z929,(R u101 Z1936 101),(R (R Z3236 u59 59) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),(R u37 Z2287 37),Z3570⟩,⟨Z480,Z1519,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R Z642 u5 5),Z1774,(R (R Z2858 u115 115) u127 127),Z3918⟩,⟨Z968,(R u101 Z1998 101),Z3331,(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z163,(R Z4117 u115 115),Z163,Z163⟩,Z1305,Z2343,Z3618⟩,⟨Z504,(R u32 Z1562 32),Z2511,Z3787⟩,⟨(R Z745 u16 16),(R Z1865 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3938⟩,⟨(R Z1037 u116 116),(R u120 Z2051 120),Z3427,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4043 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R (R Z2143 u44 44) u58 58),Z3488⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,(R (R Z1365 u28 28) u59 59),Z2371,Z3666⟩,⟨Z534,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z3200,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4064 u91 91) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),Z2260,Z3524⟩,⟨Z466,(R u32 Z1501 32),Z2394,Z3722⟩,⟨Z610,Z1753,(R Z2777 u56 56),Z3895⟩,⟨Z934,(R u37 Z1959 37),(R u120 Z3304 120),Z3981⟩⟩,⟨⟨⟨Z149,Z4103,Z149,Z149⟩,(R u120 Z1224 120),(R u101 Z2317 101),Z3577⟩,⟨Z489,Z1536,Z2465,Z3764⟩,⟨Z671,Z1788,(R u120 (R Z2906 u116 116) 120),Z3922⟩,⟨Z992,Z2020,Z3339,Z4001⟩⟩,⟨⟨⟨Z175,(R Z4123 u127 127),Z175,Z175⟩,(R (R Z1314 u28 28) u58 58),Z2347,Z3635⟩,⟨Z512,Z1571,Z2560,Z3810⟩,⟨Z814,(R Z1869 u116 116),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z3942⟩,⟨(R Z1041 u116 116),Z2055,Z3434,(R Z4024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1057 21),(R u57 Z2070 57),Z3445⟩,⟨⟨Z181,(R Z4128 u107 107),Z181,Z181⟩,(R (R Z1336 u89 89) u122 122),Z2356,Z3645⟩,⟨Z518,(R u32 Z1608 32),(R (R Z2567 u52 52) u58 58),Z3821⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1879 37),(R u57 Z3118 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4051 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R (R Z2164 u105 105) u122 122),Z3505⟩,⟨⟨(R u1 Z408 1),(R Z4152 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u124 Z1436 124),Z2379,Z3696⟩,⟨Z567,Z1726,(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z903,(R u37 Z1910 37),(R (R Z3209 u122 122) u125 125),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4083 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u124 Z2265 124),Z3557⟩,⟨Z473,(R u32 Z1512 32),Z2401,Z3742⟩,⟨Z616,Z1761,Z2804,Z3906⟩,⟨Z945,(R u37 Z1970 37),Z3321,(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,(R u57 Z1245 57),Z2333,Z3601⟩,⟨Z497,(R Z1550 u96 96),Z2481,Z3776⟩,⟨(R Z693 u16 16),Z1822,(R u120 (R Z2911 u116 116) 120),Z3929⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2034 u56 56),Z3401,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u57 Z2083 57),Z3452⟩,⟨⟨Z186,(R Z4134 u115 115),Z186,Z186⟩,(R Z1340 u122 122),Z2362,Z3654⟩,⟨Z522,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3830⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z3178,Z3953⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4055 u91 91) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R Z2169 u122 122),Z3510⟩,⟨⟨(R u65 Z437 65),(R Z4160 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1452 21),Z2386,Z3712⟩,⟨(R (R Z589 u28 28) u44 44),Z1732,(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z920,(R u101 Z1932 101),(R (R Z3232 u59 59) u64 64),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4089 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1193 32),(R u124 Z2269 124),Z3566⟩,⟨Z477,(R u32 Z1516 32),Z2435,Z3756⟩,⟨Z622,Z1770,(R Z2829 u56 56),(R Z3911 u115 115)⟩,⟨Z957,(R u101 Z1987 101),Z3326,Z3994⟩⟩,⟨⟨⟨Z160,(R Z4114 u107 107),Z160,Z160⟩,Z1288,Z2340,Z3615⟩,⟨Z501,(R u32 Z1558 32),Z2486,Z3783⟩,⟨Z700,(R (R Z1843 u44 44) u52 52),(R u57 Z2926 57),(R Z3933 u115 115)⟩,⟨Z1027,(R u120 Z2045 120),Z3415,(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4040 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R (R Z2140 u44 44) u58 58),Z3463⟩,⟨⟨Z262,(R Z4140 u127 127),Z262,Z262⟩,Z1358,Z2368,Z3661⟩,⟨Z531,(R u37 (R u1 Z1672 1) 37),Z2607,Z3841⟩,⟨Z894,(R u101 Z1895 101),(R Z3183 u58 58),Z3959⟩⟩,⟨⟨⟨Z88,(R Z4059 u91 91),Z88,Z88⟩,(R u21 Z1132 21),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨Z462,(R u85 Z1481 85),Z2390,Z3718⟩,⟨Z605,Z1749,Z2771,Z3884⟩,⟨Z930,(R u101 Z1937 101),(R Z3237 u59 59),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),(R u37 Z2290 37),Z3572⟩,⟨Z481,Z1525,(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R Z643 u5 5),Z1775,(R u120 Z2899 120),(R Z3919 u79 79)⟩,⟨(R (R Z988 u91 91) u115 115),Z2009,Z3333,(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z164,Z4118,Z164,Z164⟩,(R (R Z1310 u28 28) u58 58),Z2344,Z3619⟩,⟨Z505,(R u32 Z1563 32),Z2541,Z3789⟩,⟨(R Z747 u16 16),Z1866,(R u124 (R u123 Z3084 123) 124),(R Z3939 u127 127)⟩,⟨(R Z1038 u116 116),Z2052,Z3428,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),Z2154,Z3495⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,(R (R Z1366 u28 28) u59 59),Z2372,Z3668⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨Z898,(R u37 Z1906 37),Z3204,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R u124 Z2261 124),Z3525⟩,⟨Z469,(R u32 Z1503 32),Z2395,Z3724⟩,⟨Z612,Z1754,(R u120 Z2790 120),(R Z3897 u79 79)⟩,⟨Z936,(R u37 Z1960 37),(R u124 (R u120 Z3307 120) 124),Z3982⟩⟩,⟨⟨⟨Z150,(R Z4104 u107 107),Z150,Z150⟩,(R u120 Z1227 120),(R (R Z2325 u105 105) u125 125),Z3578⟩,⟨Z491,Z1543,Z2470,Z3769⟩,⟨Z677,Z1791,(R u120 (R Z2907 u116 116) 120),Z3923⟩,⟨Z995,Z2022,Z3341,Z4002⟩⟩,⟨⟨⟨Z176,(R Z4124 u107 107),Z176,Z176⟩,Z1325,Z2348,Z3637⟩,⟨Z513,Z1572,(R (R Z2562 u52 52) u58 58),Z3813⟩,⟨Z816,(R Z1870 u116 116),(R u57 Z3106 57),Z3943⟩,⟨(R u21 Z1044 21),(R u120 Z2056 120),Z3436,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),Z3446⟩,⟨⟨Z183,(R Z4131 u107 107),Z183,Z183⟩,(R (R Z1337 u89 89) u122 122),Z2358,Z3651⟩,⟨Z519,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2586,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1885 37),(R u57 Z3124 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4052 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R (R Z2166 u105 105) u122 122),Z3506⟩,⟨⟨(R u1 Z411 1),(R (R Z4153 u115 115) u127 127),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u124 Z1440 124),Z2382,Z3707⟩,⟨(R (R Z586 u16 16) u28 28),Z1727,(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨Z904,(R u37 Z1911 37),(R Z3210 u122 122),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u124 Z2266 124),Z3559⟩,⟨Z474,(R u32 Z1513 32),Z2404,Z3746⟩,⟨Z617,Z1762,Z2806,Z3907⟩,⟨Z946,(R u37 Z1972 37),Z3322,Z3991⟩⟩,⟨⟨⟨Z157,Z4109,Z157,Z157⟩,(R u57 Z1248 57),Z2335,Z3602⟩,⟨Z498,(R u32 Z1554 32),Z2482,Z3778⟩,⟨(R Z694 u16 16),(R (R Z1839 u44 44) u52 52),(R u57 Z2923 57),(R Z3930 u107 107)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2035 u56 56),Z3403,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),Z2117,Z3456⟩,⟨⟨Z187,Z4135,Z187,Z187⟩,Z1352,Z2365,Z3656⟩,⟨Z525,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3833⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4056 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2188,Z3512⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4161 u127 127),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1456 21),Z2387,Z3713⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1734,(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨Z923,(R u101 Z1933 101),(R (R Z3233 u59 59) u64 64),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4090 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),(R Z2271 u107 107),Z3568⟩,⟨Z478,Z1517,Z2437,Z3757⟩,⟨(R Z639 u5 5),Z1771,(R Z2830 u56 56),Z3916⟩,⟨Z959,(R u101 Z1995 101),Z3327,Z3995⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1294,Z2341,Z3616⟩,⟨Z502,(R u32 Z1559 32),Z2487,Z3784⟩,⟨Z709,(R (R Z1844 u44 44) u52 52),(R u57 Z2927 57),Z3934⟩,⟨Z1029,Z2048,Z3417,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4041,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R (R Z2141 u44 44) u58 58),Z3465⟩,⟨⟨Z300,(R Z4141 u115 115),Z300,Z300⟩,(R (R Z1363 u28 28) u59 59),Z2369,Z3663⟩,⟨Z532,(R u37 (R u1 Z1677 1) 37),Z2613,Z3854⟩,⟨Z895,(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4060 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨Z463,(R (R Z1496 u89 89) u125 125),Z2391,Z3719⟩,⟨Z606,Z1750,Z2773,Z3885⟩,⟨Z932,(R u101 Z1939 101),(R u124 (R u120 Z3301 120) 124),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4101 u127 127),Z141,Z141⟩,(R u120 Z1218 120),Z2299,Z3574⟩,⟨Z484,Z1532,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩,⟨(R Z644 u5 5),Z1782,(R u120 Z2900 120),Z3920⟩,⟨Z989,Z2011,Z3335,Z3999⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,(R (R Z1311 u28 28) u58 58),Z2345,Z3620⟩,⟨Z506,Z1566,Z2548,Z3791⟩,⟨(R Z748 u16 16),(R Z1867 u116 116),(R u124 (R u123 Z3085 123) 124),(R Z3940 u79 79)⟩,⟨(R Z1039 u116 116),(R u120 Z2053 120),Z3432,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4045,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2156,Z3496⟩,⟨⟨Z396,(R Z4147 u127 127),Z396,Z396⟩,(R Z1367 u59 59),Z2373,Z3670⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),Z1712,(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨Z899,(R u37 Z1907 37),(R (R Z3205 u122 122) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1145 21),Z2262,Z3545⟩,⟨Z470,(R u32 Z1504 32),Z2398,Z3733⟩,⟨Z613,Z1755,(R u120 Z2793 120),Z3898⟩,⟨Z941,(R u37 Z1961 37),Z3317,Z3983⟩⟩,⟨⟨⟨Z151,Z4105,Z151,Z151⟩,(R Z1229 u96 96),Z2329,Z3579⟩,⟨Z492,Z1544,Z2474,Z3773⟩,⟨Z678,Z1798,(R u120 (R Z2908 u116 116) 120),(R Z3924 u91 91)⟩,⟨Z1001,Z2024,Z3351,(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z177,(R Z4125 u107 107),Z177,Z177⟩,Z1326,Z2349,Z3639⟩,⟨Z515,Z1573,(R (R Z2563 u52 52) u58 58),Z3816⟩,⟨Z818,(R u37 Z1873 37),(R u57 Z3111 57),Z3944⟩,⟨(R u21 Z1046 21),(R u120 Z2057 120),Z3437,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

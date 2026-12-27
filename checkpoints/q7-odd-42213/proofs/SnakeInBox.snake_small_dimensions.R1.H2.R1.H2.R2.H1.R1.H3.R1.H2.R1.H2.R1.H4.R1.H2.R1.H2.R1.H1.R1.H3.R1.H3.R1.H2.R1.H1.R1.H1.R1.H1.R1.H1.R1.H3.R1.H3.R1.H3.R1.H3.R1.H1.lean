import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (lf 155653) (lf 14295834821) (lf 2056315) (lf 155653)) (node (lf 29139004465171) (lf 6510223439) (lf 3211559) (lf 29139004465171)) (node (lf 1318945) (lf 53332555767885) (lf 3359103) (lf 1318945)) (node (lf 12550840499) (lf 1108016365720846534) (lf 139653010145376) (lf 12550840499))) (node (node (lf 11074183301) (lf 113812943986823) (lf 14020088513050138345532) (lf 11074183301)) (node (lf 86321931657349) (lf 5839151123) (lf 3350935) (lf 86321931657349)) (node (lf 1368103) (lf 139103053717709) (lf 136349643374616) (lf 1368103)) (node (lf 170428463464486) (lf 8389501005) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 40133852209159) (lf 936859236700815496) (lf 9445881521099733975230) (lf 40133852209159)) (node (lf 5838659591) (lf 117112082825364) (lf 3539285) (lf 5838659591)) (node (lf 101716168335497) (lf 8523604059) (lf 116560312827956) (lf 101716168335497)) (node (lf 1548349) (lf 139654017433774) (lf 1548349) (lf 1548349))) (node (node (lf 7379454317793297612932) (lf 15906480325) (lf 3326211) (lf 7379454317793297612932)) (node (lf 101715631349909) (lf 1794139) (lf 3482023) (lf 101715631349909)) (node (lf 12684992677) (lf 1585320401323032608) (lf 126457259802696) (lf 12684992677)) (node (lf 1135011022027194524) (lf 1728691) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 1204359) (lf 13758931077) (lf 8523833435) (lf 1204359)) (node (lf 29138736029701) (lf 123709085573321) (lf 3309867) (lf 29138736029701)) (node (lf 53328528744465) (lf 68725987057693) (lf 3506559) (lf 53328528744465)) (node (lf 1482805) (lf 1108016365720617126) (lf 139654889193596) (lf 1482805))) (node (node (lf 2617319431) (lf 127008023109831) (lf 1153060609606910172) (lf 2617319431)) (node (lf 117108257235077) (lf 14698602707) (lf 3375433) (lf 117108257235077)) (node (lf 10847144907794660253702) (lf 9298167940976811344076) (lf 1277980) (lf 10847144907794660253702)) (node (lf 101716973658265) (lf 15906480301) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 40134926082057) (lf 114362699776136) (lf 141304359002361) (lf 40134926082057)) (node (lf 118207768879239) (lf 52232641372183) (lf 3539287) (lf 118207768879239)) (node (lf 828759099802173576) (lf 140202833862875) (lf 139650057355316) (lf 828759099802173576)) (node (lf 68723570810925) (lf 1007699) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 114910844690577) (lf 6376005711) (lf 3514795) (lf 114910844690577)) (node (lf 828750302635278472) (lf 14967087323) (lf 3408249) (lf 828750302635278472)) (node (lf 15906218125) (lf 23757373539) (lf 117661971955796) (lf 15906218125)) (node (lf 516143) (lf 16712130775) (lf 516143) (lf 516143)))) (node (node (node (lf 2483134469) (lf 47834058006599) (lf 16980598971) (lf 2483134469)) (node (lf 46732801122309) (lf 123709085524113) (lf 3424565) (lf 46732801122309)) (node (lf 1315075283132653572) (lf 139103322218715) (lf 126453501706256) (lf 1315075283132653572)) (node (lf 11363464594523139899412) (lf 8121016361) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 11208302727) (lf 1035945575865442438) (lf 2089087) (lf 11208302727)) (node (lf 117110136348821) (lf 1744981) (lf 3244363) (lf 117110136348821)) (node (lf 127005338427527) (lf 53332690034775) (lf 1376296) (lf 127005338427527)) (node (lf 101716906541208) (lf 8523735119) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 110512261111943) (lf 1794255) (lf 141304291885280) (lf 110512261111943)) (node (lf 13745439023113) (lf 1540282755446259734) (lf 3408225) (lf 13745439023113)) (node (lf 1532077) (lf 140202699612375) (lf 1835104) (lf 1532077)) (node (lf 139100906021021) (lf 2056439) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403094675) (lf 14027448519) (lf 3178773) (lf 10403094675)) (node (lf 1286173) (lf 14698569883) (lf 3539321) (lf 1286173)) (node (lf 11745419407) (lf 15839543460) (lf 139652204838996) (lf 11745419407)) (node (lf 12819316910) (lf 2039929) (lf 12819316910) (lf 12819316910)))) (node (node (node (lf 11074084997) (lf 56630687883271) (lf 2072701) (lf 11074084997)) (node (lf 117108257235091) (lf 5839167571) (lf 3408183) (lf 117108257235091)) (node (lf 11342749829) (lf 139103322218709) (lf 116558433779736) (lf 11342749829)) (node (lf 846777897163571348) (lf 598057) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 13355901063) (lf 12101424440460528091144) (lf 1720444884026638398) (lf 13355901063)) (node (lf 204823) (lf 1531274456545656852) (lf 3391829) (lf 204823)) (node (lf 22542605918217) (lf 69825498701903) (lf 136350717116456) (lf 22542605918217)) (node (lf 12685107379) (lf 140203773452463) (lf 12685107379) (lf 12685107379))) (node (node (lf 110512261111941) (lf 14027432133) (lf 3195139) (lf 110512261111941)) (node (lf 1261021641035644936) (lf 1108007568553951382) (lf 3539297) (lf 1261021641035644936)) (node (lf 3020201997) (lf 1585320401457348688) (lf 2080894) (lf 3020201997)) (node (lf 139100905906333) (lf 2056403) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 14161240211) (lf 16040714439) (lf 3490073) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 53332555817045) (lf 3416479) (lf 8117288054694580748428)) (node (lf 97318390276241) (lf 6912794663) (lf 138552827412566) (lf 97318390276241)) (node (lf 46734412161093) (lf 140754200477880) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 141838207991812) (lf 117111478853765) (lf 8523849851) (lf 141838207991812)) (node (lf 46732801122323) (lf 6510223437) (lf 3309863) (lf 46732801122323)) (node (lf 6509830173) (lf 68725987057749) (lf 3383707) (lf 6509830173)) (node (lf 12148170899) (lf 1108016365720846502) (lf 136354877866086) (lf 12148170899))) (node (node (lf 13221666949) (lf 127008023060679) (lf 1711436585126035516) (lf 13221666949)) (node (lf 99516339658901) (lf 14430150867) (lf 3547567) (lf 99516339658901)) (node (lf 2751782919) (lf 121510330736797) (lf 138548666662936) (lf 2751782919)) (node (lf 170428463464470) (lf 8389500973) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 22541666164741) (lf 936859236700815496) (lf 9445881521099197104318) (lf 22541666164741)) (node (lf 712727) (lf 990909030104334484) (lf 3359063) (lf 712727)) (node (lf 101716168319113) (lf 69825364418639) (lf 126455917625396) (lf 101716168319113)) (node (lf 33539064504349) (lf 7449976913) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 9887797121270329483268) (lf 13758931085) (lf 3350935) (lf 9887797121270329483268)) (node (lf 720660063086346376) (lf 6376104027) (lf 3359091) (lf 720660063086346376)) (node (lf 11611185293) (lf 1153045214564942032) (lf 136352864600136) (lf 11611185293)) (node (lf 1564735) (lf 1126035161941164210) (lf 1564735) (lf 1564735)))) (node (node (node (lf 9798992004) (lf 14295801989) (lf 8523833403) (lf 9798992004)) (node (lf 46730922074117) (lf 114912858284177) (lf 3326251) (lf 46730922074117)) (node (lf 123705863938201) (lf 68725718556749) (lf 3539327) (lf 123705863938201)) (node (lf 1387141674136125476) (lf 991335) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 4764803079) (lf 127008023044231) (lf 1153060609606779068) (lf 4764803079)) (node (lf 117110136316053) (lf 14430134419) (lf 3408201) (lf 117110136316053)) (node (lf 96218610196615) (lf 9298167940976811344028) (lf 109961632350236) (lf 96218610196615)) (node (lf 136901614280873) (lf 138554371571884) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 92918464454791) (lf 181425459019852) (lf 141304359002337) (lf 92918464454791)) (node (lf 83573018345606) (lf 1540282755446358086) (lf 3391835) (lf 83573018345606)) (node (lf 828759099802157192) (lf 123710025162959) (lf 1638472) (lf 828759099802157192)) (node (lf 68723570810909) (lf 1007667) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 6493974569610265067656) (lf 7449747535) (lf 3547567) (lf 6493974569610265067656)) (node (lf 828750302635262088) (lf 16846135515) (lf 3424633) (lf 828750302635262088)) (node (lf 1433647) (lf 1892579) (lf 123159530176596) (lf 1433647)) (node (lf 8523341871) (lf 17114783975) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 2483200005) (lf 56630687899719) (lf 17114816731) (lf 2483200005)) (node (lf 83418980732527781374738436) (lf 941365585509941392) (lf 3506485) (lf 83418980732527781374738436)) (node (lf 11611218085) (lf 139103053766869) (lf 85772107743256) (lf 11611218085)) (node (lf 103916265447573) (lf 6912811049) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 13355786375) (lf 1646665) (lf 1720444884832075870) (lf 13355786375)) (node (lf 117110136283269) (lf 1531274456545771588) (lf 3293515) (lf 117110136283269)) (node (lf 95668787273862) (lf 53332690001999) (lf 109962437656616) (lf 95668787273862)) (node (lf 1531963) (lf 8523735087) (lf 1531963) (lf 1531963))) (node (node (lf 92918464454789) (lf 14631420108) (lf 141304157634784) (lf 92918464454789)) (node (lf 18143619751945) (lf 12617996332616565440534) (lf 3440993) (lf 18143619751945)) (node (lf 1532079) (lf 140202699579599) (lf 1884262) (lf 1532079)) (node (lf 103915996946589) (lf 2023651) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 12013707411) (lf 14966989007) (lf 3375385) (lf 12013707411)) (node (lf 85837127663781805736230924) (lf 16846119067) (lf 3219847) (lf 85837127663781805736230924)) (node (lf 16040452263) (lf 15168209060) (lf 123159664394326) (lf 16040452263)) (node (lf 17047216314) (lf 3080313) (lf 17047216314) (lf 17047216314)))) (node (node (node (lf 13221568645) (lf 12027736546106405347334) (lf 1711436586065690716) (lf 13221568645)) (node (lf 99516339626131) (lf 6107603027) (lf 3424567) (lf 99516339626131)) (node (lf 12148121765) (lf 123709890928797) (lf 117657945423896) (lf 12148121765)) (node (lf 828761849185206420) (lf 8120770601) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 13356032135) (lf 114912455614661) (lf 141304358985967) (lf 13356032135)) (node (lf 5838675991) (lf 121510330785989) (lf 3424597) (lf 5838675991)) (node (lf 2751782949) (lf 6510338127) (lf 139649252048936) (lf 2751782949)) (node (lf 12685107355) (lf 131407143362735) (lf 12685107355) (lf 12685107355))) (node (node (lf 110511187435657) (lf 14832771277) (lf 3227907) (lf 110511187435657)) (node (lf 1261025489527685128) (lf 1108003719927611542) (lf 3195235) (lf 1261025489527685128)) (node (lf 7315234853) (lf 1585320401457348640) (lf 116561655005256) (lf 7315234853)) (node (lf 1135011022429913260) (lf 2056371) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 1220629) (lf 16040845519) (lf 3522841) (lf 1220629)) (node (lf 8117414157133615890572) (lf 68725987057755) (lf 3441021) (lf 8117414157133615890572)) (node (lf 1466419) (lf 61029808136231) (lf 126458870415456) (lf 1466419)) (node (lf 1459208065542299652) (lf 140754200477880) (lf 1459208065542299652) (lf 1459208065542299652))))) (node (node (node (node (lf 1106053) (lf 13490495621) (lf 8389615707) (lf 1106053)) (node (lf 29139004497941) (lf 6510223433) (lf 3195179) (lf 29139004497941)) (node (lf 6509830169) (lf 53332555767837) (lf 3408255) (lf 6509830169)) (node (lf 12550824083) (lf 1071983720075411622) (lf 138553901154406) (lf 12550824083))) (node (node (lf 13221798021) (lf 118210990497927) (lf 141304224653501) (lf 13221798021)) (node (lf 117108525703317) (lf 14698586323) (lf 3178821) (lf 117108525703317)) (node (lf 6912548903) (lf 139103053717661) (lf 139648178307096) (lf 6912548903)) (node (lf 170427658059798) (lf 16980484301) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 40133852209157) (lf 110514207752328) (lf 9445881518900173848766) (lf 40133852209157)) (node (lf 5838659591) (lf 120960574849172) (lf 3424599) (lf 5838659591)) (node (lf 792726454291169416) (lf 8523604055) (lf 136351522422836) (lf 792726454291169416)) (node (lf 68723570860085) (lf 909393) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 918828891648401540) (lf 15906611405) (lf 3416479) (lf 918828891648401540)) (node (lf 828750302635278484) (lf 6376087635) (lf 3252619) (lf 828750302635278484)) (node (lf 15906218149) (lf 1153045214564941984) (lf 138551887888456) (lf 15906218149)) (node (lf 8523341883) (lf 17114800375) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1409359877) (lf 954875284611965060) (lf 17114833147) (lf 1409359877)) (node (lf 46732801155093) (lf 123709085556937) (lf 3375413) (lf 46732801155093)) (node (lf 1351717) (lf 68725718556701) (lf 85771570872336) (lf 1351717)) (node (lf 1387141674136125460) (lf 843849) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 4765048839) (lf 963883583378350214) (lf 1139548160517701820) (lf 4765048839)) (node (lf 99516339626117) (lf 14698569875) (lf 3424585) (lf 99516339626117)) (node (lf 127005338443943) (lf 9298167940976811278492) (lf 123155772080156) (lf 127005338443943)) (node (lf 136901614280857) (lf 1957999) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 92919001325703) (lf 1695949) (lf 141304358969569) (lf 92919001325703)) (node (lf 1253401) (lf 1540282755446358038) (lf 3318163) (lf 1253401)) (node (lf 163831125229612) (lf 140202833862871) (lf 1736788) (lf 163831125229612)) (node (lf 103916399665309) (lf 679987) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638247921714299016) (lf 6375989319) (lf 3383707) (lf 7674638247921714299016)) (node (lf 120407060603027) (lf 14832853147) (lf 3449251) (lf 120407060603027)) (node (lf 4228243495) (lf 15906414757) (lf 126458065109076) (lf 4228243495)) (node (lf 1040447) (lf 17114783959) (lf 1040447) (lf 1040447)))) (node (node (node (lf 4630814725) (lf 47833655336967) (lf 17114816699) (lf 4630814725)) (node (lf 86321931657363) (lf 1008921229322190992) (lf 3522869) (lf 86321931657363)) (node (lf 99517145063557) (lf 121510733455517) (lf 1245208) (lf 99517145063557)) (node (lf 101716973625493) (lf 991305) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13355835527) (lf 40136939708425) (lf 1720444884832075838) (lf 13355835527)) (node (lf 6641530511650192507012) (lf 1531274456545771540) (lf 3342667) (lf 6641530511650192507012)) (node (lf 126455515504774) (lf 69825498701911) (lf 116559507521576) (lf 126455515504774)) (node (lf 4228358203) (lf 69826438291503) (lf 4228358203) (lf 4228358203))) (node (node (lf 92919001325701) (lf 7315529805) (lf 3162371) (lf 92919001325701)) (node (lf 10330320810210796666888) (lf 1108007568553951430) (lf 3490145) (lf 10330320810210796666888)) (node (lf 12483674284) (lf 1843297) (lf 2031736) (lf 12483674284)) (node (lf 139100905971885) (lf 2023635) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 12013723795) (lf 16040730831) (lf 3408153) (lf 12013723795)) (node (lf 103914654638229) (lf 9224371956933029675162) (lf 3375485) (lf 103914654638229)) (node (lf 16040583343) (lf 15839297700) (lf 126458199326806) (lf 16040583343)) (node (lf 17047216302) (lf 141303956299961) (lf 17047216302) (lf 17047216302)))) (node (node (node (lf 11074117765) (lf 118211393167559) (lf 1711436586065690684) (lf 11074117765)) (node (lf 117108525670547) (lf 5704933395) (lf 3506487) (lf 117108525670547)) (node (lf 12148056197) (lf 139103322218701) (lf 123155503644696) (lf 12148056197)) (node (lf 846776247694688404) (lf 1621361843396739112) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1122313) (lf 110514274869385) (lf 141304358887647) (lf 1122313)) (node (lf 5838675991) (lf 120960574963908) (lf 3473749) (lf 5838675991)) (node (lf 3288670245) (lf 8523620447) (lf 1474612) (lf 3288670245)) (node (lf 12550824091) (lf 139654017630414) (lf 12550824091) (lf 12550824091))) (node (node (lf 110512261177481) (lf 15906513101) (lf 3252619) (lf 110512261177481)) (node (lf 101715631349911) (lf 1108007568553853078) (lf 3211625) (lf 101715631349911)) (node (lf 7315365933) (lf 12986944728738600452128) (lf 117661166649416) (lf 7315365933)) (node (lf 1135011022429913244) (lf 1859795) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 29138736029715) (lf 1712209) (lf 3522845) (lf 29138736029715)) (node (lf 4228128795) (lf 53332555816989) (lf 3506557) (lf 4228128795)) (node (lf 434227) (lf 127008828350631) (lf 136354475212896) (lf 434227)) (node (lf 117111747322053) (lf 16712122552) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 1204357) (lf 14295867589) (lf 8389615675) (lf 1204357)) (node (lf 46731190542357) (lf 6510223377) (lf 3244331) (lf 46731190542357)) (node (lf 53328528777241) (lf 68725987057741) (lf 3441023) (lf 53328528777241)) (node (lf 102266662445202) (lf 1108012517094375590) (lf 139653412798566) (lf 102266662445202))) (node (node (lf 1105927) (lf 127007083520135) (lf 141304224522429) (lf 1105927)) (node (lf 99516071190661) (lf 14295916691) (lf 3342663) (lf 99516071190661)) (node (lf 6912598055) (lf 139103053652125) (lf 98966515908636) (lf 6912598055)) (node (lf 1396149972701069334) (lf 16980484269) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 22541666230281) (lf 114362699792520) (lf 9408965512754617893054) (lf 22541666230281)) (node (lf 118207768879251) (lf 1761367) (lf 3490135) (lf 118207768879251)) (node (lf 828755251310133384) (lf 123710025195735) (lf 138550545711156) (lf 828755251310133384)) (node (lf 33538661785629) (lf 1657385143260282928) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 918828892453707908) (lf 15906480269) (lf 3449251) (lf 918828892453707908)) (node (lf 828746454143238280) (lf 104576584825608357357961242) (lf 3375481) (lf 828746454143238280)) (node (lf 15906349229) (lf 1153045214430625952) (lf 139651399532616) (lf 15906349229)) (node (lf 8523341883) (lf 16712130791) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 4630585349) (lf 1630279) (lf 16980599003) (lf 4630585349)) (node (lf 46732801187861) (lf 114912724066449) (lf 3391797) (lf 46732801187861)) (node (lf 29139809902597) (lf 123709890978005) (lf 1179664) (lf 29139809902597)) (node (lf 1387137825643986964) (lf 843817) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10134560903) (lf 1035941177416278150) (lf 1153060608667254972) (lf 10134560903)) (node (lf 117108525670533) (lf 981902380739747986) (lf 3162443) (lf 117108525670533)) (node (lf 127004935774343) (lf 9298167940976408625308) (lf 126454307012636) (lf 127004935774343)) (node (lf 136901614182553) (lf 8523735143) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 110511187370119) (lf 1794253) (lf 141304224751841) (lf 110511187370119)) (node (lf 18143619768341) (lf 1540278906820018198) (lf 3375457) (lf 18143619768341)) (node (lf 1433773) (lf 140202833862863) (lf 1753174) (lf 1433773)) (node (lf 139100906021045) (lf 1666398938913718322) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10134659219) (lf 7449862223) (lf 3326221) (lf 10134659219)) (node (lf 119859250946194) (lf 16846151899) (lf 3506553) (lf 119859250946194)) (node (lf 11879702695) (lf 15839543492) (lf 136353669906516) (lf 11879702695)) (node (lf 8523341871) (lf 16577781975) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 10000343173) (lf 56630687948871) (lf 1144052860663316666) (lf 10000343173)) (node (lf 99516071190675) (lf 1728595) (lf 3359031) (lf 99516071190675)) (node (lf 12148088997) (lf 123709890928845) (lf 109961363914776) (lf 12148088997)) (node (lf 846777897163571364) (lf 991273) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 11208417415) (lf 44535120453641) (lf 1720444884831944766) (lf 11208417415)) (node (lf 1237015) (lf 1531270608053633044) (lf 3375445) (lf 1237015)) (node (lf 1384489) (lf 6510338135) (lf 126455112319016) (lf 1384489)) (node (lf 12819341499) (lf 140203773452495) (lf 12819341499) (lf 12819341499))) (node (node (lf 110511187370117) (lf 6241755205) (lf 3187075) (lf 110511187370117)) (node (lf 1261025489527685140) (lf 999917328870719638) (lf 3514795) (lf 1261025489527685140)) (node (lf 4094009381) (lf 53332690051105) (lf 2064508) (lf 4094009381)) (node (lf 139100905971869) (lf 2023603) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 12013756563) (lf 14966972615) (lf 3424537) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 1810525) (lf 3391869) (lf 6936696433977169445004)) (node (lf 97318524493969) (lf 1892455) (lf 136353804124246) (lf 97318524493969)) (node (lf 1613893) (lf 17181909238) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13221601413) (lf 127007486189767) (lf 1711436586065559612) (lf 13221601413)) (node (lf 117110136283283) (lf 6107619411) (lf 3522871) (lf 117110136283283)) (node (lf 810742502202318980) (lf 139103322218653) (lf 126454038577176) (lf 810742502202318980)) (node (lf 846777897163456660) (lf 1941613) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 22541666164743) (lf 114362699792580) (lf 9445881521099734106334) (lf 22541666164743)) (node (lf 5838659603) (lf 120960574963860) (lf 3490133) (lf 5838659603)) (node (lf 101716168335525) (lf 69825364451415) (lf 109963242962996) (lf 101716168335525)) (node (lf 9224227824150620029082) (lf 131407076245678) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 110512261243017) (lf 14832738501) (lf 3293443) (lf 110512261243017)) (node (lf 101715094462601) (lf 9076798001593970114710) (lf 3457393) (lf 101715094462601)) (node (lf 15906250925) (lf 1585320401457250336) (lf 123158724870216) (lf 15906250925)) (node (lf 1135011022429847708) (lf 1859763) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 46730922074131) (lf 53331750412361) (lf 3309861) (lf 46730922074131)) (node (lf 6375858209) (lf 68725718605909) (lf 3539325) (lf 6375858209)) (node (lf 417811) (lf 131407143297191) (lf 138553498501216) (lf 417811)) (node (lf 13758963909) (lf 17181909176) (lf 13758963909) (lf 13758963909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a109c2130595 0xd6c23bc47709da 0x162e046830301ae 0x4560568115033d) (w 0x7b42c6c403086d 0x164614c82cc8b1f 0x164e0b0816301ed 0x165620d83c90565)) (q (w 0x2a2cbc3c9086d 0x1922ccc04f00ae 0xcdc168406584c6 0x5f4046818c8b37) (w 0xfb41a982d48b3b 0x168628184c28b3f 0x11cc2d1c503092d 0x16960be80d70346))) (q (q (w 0xcf42c745a7811a 0x16ae27c84f68b53 0xfe01f80430005 0x10d2021c0bd01ad) (w 0xf6421f45ad875e 0x6ec07745af87aa 0x11ca077c0f901f6 0xf2c0d145b18b42)) (q (w 0x11a4283849d086e 0x16ce26284c708ce 0x2a2dac3cd0599 0xafc01185b7813a) (w 0x5f40d145b9857a 0xad22dec0c30b77 0xfb416c45bf8532 0x170e28185008b83)))) (q (q (q (w 0xa642e2c0c3059d 0xd142d982cc8b8f 0xb722e4c2990186 0x87416bc2d707aa) (w 0x80c16042dd8696 0x2140c645cb8166 0x166e05d859a8b9b 0x15542e7c1af0a61)) (q (w 0x174e0d583fc8ba3 0x155c2eac44f0aa1 0x17661e884288baf 0x12da2edc1a90a61) (w 0x155a2eec4c30a06 0x17862ac85df8892 0x1404281c503099d 0xf3a2f2c35f0bc7))) (q (q (w 0xfda1e7c46d09c6 0x13b424844e38892 0x17a62f085548bcf 0x13442f5c4f90971) (w 0x140e28184c28bdb 0x13522f7c223070d 0x123c0c744d589ae 0x88c16d45f188ca)) (q (w 0x17d62e885148be7 0x10ca2fbc4ed0975 0x13e426845f98792 0x17f62ed85148bf7) (w 0xb122ffc1fd0579 0x5f40c7460183fa 0x176e2ed853c8c07 0x12ca302c4cf06bd))))) (q (q (q (q (w 0x5341258489099a 0xfee1f483fa8c0f 0x2a304c1830331 0x894005460b813e) (w 0x534231848a8c1b 0x123c27c84e88917 0x184630183f30c1f 0xafa309c2a3057d)) (q (w 0xc8c1294615864a 0x91a30cc3150c2f 0x123a30dc24504b2 0x135c249461d89f2) (w 0x63c310c4bf0c3f 0x17b41b04623856e 0x189e26b84be8c4b 0x13a21fcc44907f1))) (q (q (w 0x18a61f982b70bd6 0x103c17a462b8532 0x1226244814c8c5b 0x3b615680ed05e9) (w 0x13ea2cbc5970599 0x107c0c685e78bce 0x18be04283090396 0x13ea318c6190b71)) (q (w 0x2cc305463389da 0x18d610382528c17 0x77c12480190339 0x7f4162832104b6) (w 0xa9415382530016 0xbac1f1401987c2 0x7f400582530306 0x6416082bf0406)))) (q (q (q (w 0x2bc16240198c16 0x94c005832303fa 0x77e31882a5054e 0xa9412983230c01) (w 0x18de10082c08c03 0x18e605480990015 0xff231dc25d06dd 0x18f61f883e70bea)) (q (w 0xdca31fc2610755 0x2c430046418402 0x53c0a980190c62 0x661fe81ab0266) (w 0xec11682a30c61 0x190e27684c48c03 0x191e16586458a0e 0x12b626984ed0959))) (q (q (w 0x126a269c40d087d 0x69224dc50709da 0x14042d444ed8186 0x139422d450188da) (w 0xdcc0b283aa89cb 0x7540aa464986de 0x139425841d5839e 0x1922272c24b0006)) (q (w 0xcd4165464b8416 0x19361cf836e8597 0x12ae25c84f90955 0xdba25cc15f06e1) (w 0xe941b8464f874a 0x61420883e28ca3 0x19560be81a08ca7 0x7460e881d902a9)))))) (q (q (q (q (q (w 0x18fa0ecc46308c1 0xdc40a5837302be 0xf8a230c1ab022e 0x54422881870826) (w 0xaa410680070756 0x118e23082530c92 0x9841b9813f07f9 0x13d2231c35508c6)) (q (w 0x195e1cf841b0a02 0xd6232cc03b0265 0xcf4284c50909aa 0xf0c21945a98b52) (w 0x13d428383590836 0x13142368467099e 0x135c263465b8986 0x7ea32fc49d0cbb))) (q (q (w 0x12bc0fdc457094a 0x26c30444a58496 0x45608a84af8016 0xad2304c4030835) (w 0x106a330c305011e 0xe94129464d8c9a 0xd842fd848e8cc7 0x4340c745fb831a)) (q (w 0x199e1f383f68ccb 0x12ec23384fb0835 0xa141b044bb856a 0x166c281835a8cd3) (w 0x197c0d2466b820a 0x5f4336c2d10cbf 0x19c629e866f817a 0x13ea23dc46b08f5)))) (q (q (q (w 0x106c15c85f78bee 0xdc41b9839f03ee 0x107c1e482b48ce7 0x11a427d84bf0ceb) (w 0x1246248849308ce 0x13ee22e845b0005 0x12ae15c84ab0471 0x63e0c783cd0569)) (q (w 0xd6a33bc10906c1 0x11c06d4679867a 0x19ee012811e808f 0x8e224fc46b093d) (w 0x552256c361095a 0x234301467d825a 0x100c32b836e8c07 0xa142d4467f8606))) (q (q (w 0x12522d4c3030a7e 0x1304301846b88d6 0x23433982b9021a 0x7dc18184030b52) (w 0x1454111837d0cfe 0x16a6130820c892b 0x11841b883730036 0x54c0994461822e)) (q (w 0x60c12783e3082e 0x94005820d0556 0x105e01d836f06e2 0x180e20183030cad) (w 0x180c1b88117082d 0xdf41f38431092a 0x125620c82230562 0x12414281090959))))) (q (q (q (q (w 0x1b42a585310a1e 0x10540aa817102de 0x96413183e3082e 0x83403082ab0306) (w 0x9408b811b0016 0x83c1b7837103ee 0xa1433b44178076 0x5bc036854b0a1e)) (q (w 0x554133825d02e2 0x14ea036c4150756 0x134403685670732 0x100420d84f708ca) (w 0x184155818307c6 0xec08d811d0016 0xeaa030c39f0832 0xdcc1308133029e))) (q (q (w 0xec20b846100c2 0x12440c640618832 0x5c61cc854a80db 0xf423144018a62) (w 0xdc41b981f70956 0xf8a20bc2b1041e 0x5541558415030a 0x105c08c81130016)) (q (w 0xec1aa8451050a 0xc0c20c808d0a96 0x100409684010a7a 0xdf41f3849500c2) (w 0x8a411182b10a2a 0x532030c6670606 0xf2420d4417890e 0x12c41254461856a)))) (q (q (q (w 0x74c0e6815488c7 0x74e27084de839b 0x11d2243c3a906e1 0xfda24ac48f09f2) (w 0x12b61f384ab8bc2 0xff226fc3990a61 0x7b42d344e187ce 0x169e29e853b8172)) (q (w 0x169a03bc077030d 0x41429d45a7820a 0x13840d585a68a77 0x18628a8061095a) (w 0x1002256c10506bd 0xdc2030c0610446 0x41c29445a7874e 0x195e1e584368c07))) (q (q (w 0xa339c5eb08e9 0x45222bc45708aa 0x7ec22a41158356 0x16c416741fb8006) (w 0x10e14c80bd0086 0x2f40be865f059d 0x19ae19b866a88ab 0x19de15a867301ad)) (q (w 0x153c181820f0cd5 0x692335c51500c2 0x19fe23684970172 0x155a340c3e70ba5) (w 0x7dc159466b8cd6 0x133c1e283588d07 0xf2c21984c308da 0x127409080bd034a))))))) (q (q (q (q (q (q (w 0x141c19a84c708d2 0xa6416584c508ce 0x41406d43c5841e 0x1174298845b007e) (w 0x92c0eb84b1022a 0xc1418082f90a52 0x5fc21983b1078a 0x19c405e81a50796)) (q (w 0xcd428a803b0242 0x141c261846d08e6 0x11a424e84c508ce 0x178414c82cb098e) (w 0x19ac030854f0832 0xa64165403f841e 0xf9c01f83f680c3 0x4560be81a4807f))) (q (q (w 0x1902165c03f0a99 0x19fc267430186fa 0x152c0be828506be 0xcf409086030a7a) (w 0x16e4151854e878b 0xc0401d83c5064a 0x19c41f383fd027e 0xf9c10783fd0362)) (q (w 0x1454165833d0242 0xc0633384190bc2 0xec1f3821f0031 0xc040b8801986fa) (w 0x174c29843c58596 0xc061f38301078a 0xf1616783cd0349 0x2c22dc20b06e5)))) (q (q (q (w 0x125c26183c488bb 0x10063408400878b 0x9400540198032 0x119427b841a804b) (w 0xfc00c854c88cf 0xfe31885288033 0x77e01d81df0459 0x11a60c683cb083d)) (q (w 0x1196232848f09ee 0x77e0ef82230c01 0x123e23c861f0319 0x224020830709c9) (w 0x125e06b80db06c2 0x8e4069866506e1 0x193420d81f7073e 0x152c142849706ae))) (q (q (w 0x133c27a81df043e 0x14a4239848d0952 0xccc1e2862f08da 0x2f419883c90542) (w 0x48410784550cde 0x5f4165851506fa 0x17ea069c3010aae 0x180c04283090396)) (q (w 0x152c0ef803f050a 0x153c11182290546 0x145401d855701a6 0xfe0be82cb0602) (w 0x34e168850306bd 0xaf20efc2010491 0xfc29e42398402 0x124c23440198032))))) (q (q (q (q (w 0x6b429e403f89fa 0xdba180c0190597 0xe9432883578cf6 0x47c106837286fb) (w 0x103c1f18187000e 0x94a1e2c37d04a6 0xdf41e284558552 0xf160f685c886fb)) (q (w 0x17441fe446d8a9a 0x1894330449782e2 0xff2182c299060a 0x23c03641af835e) (w 0x196c030406d8396 0x18619a83030806 0x12a61d181c90839 0xfa258c50306b1))) (q (q (w 0x76a25fc4bf09ae 0x17c07541bb8376 0xcdc061866c83b7 0x83c090854f02fa) (w 0x130c11184968987 0x6600c83e707e2 0xc0224bc1ad07f9 0x661f383fd0032)) (q (w 0x7760ee815103c1 0xeac324867b06e1 0xc06226855083c3 0x130e00c86670ab2) (w 0x1b2262c2a30581 0x17dc20f406d861a 0x13d618685be898f 0x10ca263c4c70569)))) (q (q (q (w 0xc3415a44f7875e 0xf9c1b5838689fb 0x17261a582d48b73 0x1746154834705a9) (w 0x174e2c885dd0569 0x163a2eec2790781 0x18cc27545e1868a 0x168427344eb883e)) (q (w 0x180632285908bf7 0xe461cd83910ac1 0x30c1a286010bc1 0x180601983868737) (w 0x65a30fc0ab0581 0xfac1c3462587be 0x18ce1ef819a8c63 0xa326c2a30c3d))) (q (q (w 0xd3416b41d983b2 0x198611382468cb7 0xafa322c6450599 0x23c27e46658632) (w 0x19b61b583808cd7 0x11122e9c2990ba5 0x192221c44307a2 0xfa41fb4065803e)) (q (w 0x1de0de8076888b 0xa0dec3e907f9 0x1164001445f88be 0x536242814c8007) (w 0x92a22cc4b30495 0x132c173424b896a 0xda626d836885cf 0x11e2173c4f905cd)))))) (q (q (q (q (q (w 0x128c23e447989ae 0xe279800288fb 0xda20a6c4f30299 0x133422f436989e6) (w 0x1166266845888bf 0x19aa237c4a108dd 0x1216047830d097e 0x142c250c49f0345)) (q (w 0x11040ba81f08947 0x2a259c40d09a6 0xa6c27244b5854e 0x19cc15c44bf853a) (w 0xa04141824a8997 0x135e1a88252899b 0x136e0f6833d0871 0x17fa272c21d0b3d))) (q (q (w 0x48c0d244f38642 0x79e0f384368247 0xd8227cc0b90345 0x88c1c045ff8606) (w 0x19c615185f28cdf 0x10d209cc1390349 0x170c21b46738816 0x19ee1118246886f)) (q (w 0x94a33fc47706bd 0xa8c2e54685843a 0xe040b981328b97 0x186c14a4687870e) (w 0x9cc1234689848e 0x6c11f46898d12 0x27c160468b848e 0xd6c2f682b48d1b)))) (q (q (q (w 0xefe0ba83be8bdb 0x2a347c02f0481 0x178c21946918556 0x100c21945e386b6) (w 0x1a5613a83c08d27 0xfca34bc35105a9 0xe0a34cc5eb09d2 0xf9421883810986)) (q (w 0xc5c18782528987 0x93c195469b857a 0x54c0fa432b865e 0x29c07541f383e6) (w 0xc430040a780ae 0xd6c28182cc81d7 0x18e237806283eb 0xdca197c0c30b21))) (q (q (w 0xdb4161446f87a6 0x6641ed83e1085a 0xe0400c8382885b 0x140e1b583708033) (w 0xe7c300c36b06dd 0x1a7e15182da8d3b 0x62350c2010589 0xaf200cc3e706d6)) (q (w 0xa7c0fa46a38546 0xad2352c2fb0662 0xb3a171c2e305ca 0x17ec1f942e5817a) (w 0x1a6634c82b28bf7 0x68c1f985a309cd 0x1aa61b583e28d4f 0xafa355c17d0319))))) (q (q (q (q (w 0x35a356c2bd0046 0x60c01244cb8996 0x35a012c19f0332 0x18840c646af810a) (w 0x139c2d085c68c43 0x80c16245c787e6 0x17ec16746b1815e 0xedc10f83808d67)) (q (w 0x1ade1b586b587d6 0x19be1b583ef0cdd 0xb6a35cc4ef07e5 0xfbc2f946bb87de) (w 0x1af611182448be7 0x1322043c0870c51 0xdac32044a18942 0x11241f283f68c53))) (q (q (w 0xb6413b82da8d7f 0x1b0e1f482d88d83 0xf3e1e7848d0319 0xb0227cc17d09f1) (w 0xfda362c2bf04be 0x13e2363c3e5089a 0x1b2624f84f983da 0x1b2e16a803905b1)) (q (w 0xf02366c3e90546 0xe1c1c0813104f6 0xb5c13984548d9f 0xfa4123861b05b6) (w 0xb5a22ac031006e 0xe1c01b865b0d9e 0x47a367c3e90456 0x1a5412343a98752)))) (q (q (q (w 0x19941ea83f68da3 0x10fc1df84408da7 0x13ca21fc3e5077f 0x140427346d58546) (w 0xf2c353450187e6 0x1b5e05286148d4f 0xf4c32046d98546 0x1b6e11382448c83)) (q (w 0x89c1b5812f0c61 0xf441ec86ca8c63 0x36c23c86b88dbb 0x1b7e15382be8d73) (w 0x18da370c1690755 0xdac1b946e3854e 0x1b9e100823e8dcb 0x125a374c05f048d))) (q (q (w 0x59c1d546eb87d2 0x1bbe00380ca8ddb 0xfda378c2a90d95 0xf9c35446f3889e) (w 0x16e422a86868deb 0x17ce15585f288ab 0x115611183e908a9 0x179421c46f786d6)) (q (w 0x179615186368873 0x51a37cc33706b5 0xa8c11c46fb825e 0x1bfe05586128dfb) (w 0x1b8a380c2a905b1 0x13c07440998132 0x45c04b819a8e07 0x58e0b1811e8e0b)))))))) (q (q (q (q (q (q (q (w 0x1a42383c5b50349 0xfbc16b82d90456 0x45c0c081968d23 0x1ace14c86b28303) (w 0x19c2384c3eb0701 0x75c294467187de 0x20c04881d88e17 0xa2414682528e1b)) (q (w 0x2f42da81a28513 0x552387c5a10b46 0x10ac2148167036e 0xfb41548696836f) (w 0x62c0ad84228d2f 0x56e2d5861d0392 0x16840d2802d059d 0x31427884e7093e))) (q (q (w 0x1c4e0fb83748e23 0xb3238ac10501ad 0x113c1ff45f98bf2 0x197e32f82cc8e2f) (w 0x10d21fdc1ad07f5 0xcd421947198936 0xc0c2df471b8806 0x1c7613c822c8b7f)) (q (w 0x804161471f8706 0x1be608286f88e43 0x1c8e0978227070d 0x38a392c25d0491) (w 0x9cc1b340e380be 0x1ca610782448e4f 0x19922f9c0c70be5 0x99c37046658546)))) (q (q (q (w 0x1b0e15186c284cf 0x1c121fcc3e507f1 0x72c24246e18352 0xe141e983888e0b) (w 0xe260c186e0870b 0x1c1a370c44b09a5 0x16422d1c5a30b42 0x13f22d8c0d70b62)) (q (w 0xf2c1e6841f0bee 0x13f605e80d8883f 0x7ec12582ff0565 0x5fc0d245f783b2) (w 0x25c072417f817e 0x1c9c1b24707818e 0x13ae27583f286cb 0x1c9e01b803b05ad))) (q (q (w 0xb5e017803305ad 0x17461f782230ba1 0x1026204833f0865 0x181a10dc4a70435) (w 0xb0a19fc33f0686 0x120c09442c387ba 0x18a42ba448388be 0xf5411c44a78aba)) (q (w 0x44422f847e8e57 0xcc417c85ec8223 0xf941f3858685f3 0x11fe05e85b088bf) (w 0x7ac2f6c7190ca9 0x3ea093c127076a 0x4421dac16902ce 0x4460c5818d0026))))) (q (q (q (q (w 0x4bc38cc22b070d 0xcc4231472d87de 0x23c234472f8666 0x11a62d5861d061a) (w 0x1cc610180a90589 0x1cce0be80bd0345 0x13a423585eb031d 0x4841c1418f89e2)) (q (w 0x16b620185ac8e6b 0x168a1d1c3a30c0d 0x2f41684737817a 0x1c4e08687128e73) (w 0xb9210dc1d90435 0xdc2172c1a5079a 0x2fc166435786ae 0x8c038800a817f))) (q (q (w 0x170c32b81a080e3 0x195e27884e7093e 0x1cee18c82a30d59 0x65a39ec05b048d) (w 0x16d4251419787ae 0x16d632384f68947 0x1ce22d6c49b0b59 0xbec2664647866a)) (q (w 0x13da17dc35b06be 0xa417247398806 0x1202014c0bd0056 0x7ea172c129029a) (w 0x12920fdc00f046a 0x364136800f046a 0x95c2c882e3059e 0x3e14c82b5056e)))) (q (q (q (w 0x102c0f342358176 0x7600e816283cf 0x30610a80c1059d 0x1c420b1c3a7023d) (w 0x42c0ed421582fa 0x2dc39482ce856f 0x102e0d481da85c7 0x14a2394c1170dc9)) (q (w 0x2b4005410b8216 0x1014173409b8136 0x4a60b68128815b 0x8d2173c06f0015) (w 0x139c23d85eb0b42 0x67211ac4f109d2 0xecc21a41cd839a 0x28e05182b68767))) (q (q (w 0xe0a15bc71f070d 0x134437c471f8bba 0x1cfe18182b50bd6 0x7d23a0c1130b4d) (w 0x197400741f5820a 0x126424e85eb08f2 0x1d0e1d38154801f 0x60431285a702a9)) (q (w 0x51c0a5816f03aa 0x75608b805f0303 0x12ca312c1670c7d 0x66c1eb819f039e) (w 0x60608b8180839f 0x16a2259c02d0435 0x16a61b983710046 0x18fe1e983d70336)))))) (q (q (q (q (q (w 0x1bb233bc3030ced 0xe8a3a2c37103fe 0x12bc28643a38742 0x12be08381090e16) (w 0x19220fac33703e9 0xfac370450d841a 0x88412946e1876e 0xc4418e82528e8f)) (q (w 0x92413882308623 0xeb41c24231848a 0x2f40078732863b 0x44c25c81448e93) (w 0x464102846e8973 0x69413684b28e97 0x12ce14c82cf0b22 0x4d224ac49501ad))) (q (q (w 0x4840d2413582de 0xc2c17f860682df 0xa1425882128e9b 0x1c6c1e184ba8427) (w 0xd6418182990806 0x12dc2f585c309a2 0xcd41818299056a 0x42414383608787)) (q (w 0x23414c873e8963 0x7060e0859c896f 0x84a15bc3e7056d 0x83c18e4213866e) (w 0x5e40bb8154863b 0x1286250859082f3 0x136a39fc47301ad 0xebc19a80c30c8a)))) (q (q (q (w 0x10ac23581c08c8b 0x174c16682f70992 0xf441a2808d0532 0x7b425041c187ee) (w 0x1c7638e86868943 0x16c2023c109008d 0x12822d8c0bb020a 0xcdc2d844a1868a)) (q (w 0xf1425545b1811a 0xe342a944ab8832 0xfc41c785f48e9f 0x152a3a8c3e70aa6) (w 0x19142ea4753871a 0x156414c875107fe 0x12ac1f3855307ca 0x6ac0e0853c8c8b))) (q (q (w 0x15641fa838f0a62 0x2f41f3855307ca 0x154a0e0c4ab0c8a 0x12ac1f383f5871e) (w 0x1ec25780d48ea3 0x66c01e805d00a2 0x16c429e81170302 0xcd42c884c908f6)) (q (w 0x1d4c38b874b0aa2 0x2f40e087510a62 0xf9c2ac85530c8a 0x17625583d707ca) (w 0x3560be80c30941 0x58e1b7816306e5 0x606102811d06e5 0xe0a0e0c3970a65))))) (q (q (q (q (w 0xe5c29b44a18772 0x81408c86e48957 0x132638f8386895f 0x14f2299c38b0a85) (w 0x19f425040d581aa 0x193a250c3eb02aa 0xab4129853783fe 0x1ad4250818507c6)) (q (w 0xdac257800b0e82 0xe2c2a9863107d6 0x152c06a8559081a 0x15541cb8531072a) (w 0xeec1c140d580ba 0x104412981550cfa 0x7522a1c3d1081e 0x75629885150bfa))) (q (q (w 0x7dc21582f70d31 0x19442d385430e52 0x1c2a2a1c36b022e 0x7dc0ea8543010e) (w 0x14c42a585530e52 0x3541cb83950716 0x21e02e85550532 0x150e02e83970aa9)) (q (w 0x674259c17b0965 0x1fc045849f0b42 0x18ac27884e700f6 0x7dc21280bd07e6) (w 0x7541b5872906e2 0xe2c2a58553022e 0x3542a18531072a 0x17602e8555010e)))) (q (q (q (w 0xc72043c005023d 0x5a407b40d58242 0x756208874282d3 0xc761d283270851) (w 0x74421581d5085d 0x14106816283a3 0x756224866682c7 0x199a193c31f03a1)) (q (w 0xbc41574429889e 0x6a4051407980f2 0xabe186841e8147 0xb8a14fc29f05f1) (w 0x12fc2fb42e381be 0x67c192842c85e3 0x7ea0ebc1d70162 0x72c23441fb8056))) (q (q (w 0x7d605d81f485f3 0x91a20fc6c70ab1 0x4c42dc442d809e 0xe3c2c34131844e) (w 0xdac1db84c2885f 0x12fe1c7857a88d3 0x7021fcc3f90acd 0x89c00541c1872a)) (q (w 0x169e1c585608a87 0x185211bc23706bd 0x35a2d8c09d054e 0x2ec1af847788ee) (w 0xa142fbc105066e 0x8416246458a96 0x94a327c20b08b6 0x116a33ec3130642))))))) (q (q (q (q (q (q (w 0x120a385c36b0232 0x6d4172471f8542 0x1aac0b6802902ae 0x168439981a509fa) (w 0x139c24f847b08d6 0x5f430883f309e2 0x3542fc4157817a 0x55a06ac6470b46)) (q (w 0x2f40be86110272 0x127c23d84fd0a7a 0x4e61bb83f309e2 0x1c7a0dac4290aa9) (w 0x1c3c2d182cd03d6 0x35227ec0bd0b42 0xcd405e85a10b86 0x354239871481ab))) (q (q (w 0x6d42a886670bd2 0x4e405e84190aaa 0x6d626683c68273 0x6941e3c02d05a1) (w 0x4e428a4611818a 0x1c4414b86148273 0x7ac2a685290906 0x13c424f8733034a)) (q (w 0x5f405e805d07e6 0x224042807b072e 0x1c3e1bb855500fa 0x14f238ac3190d41) (w 0x191a387c1390e1e 0x16842d184fd005a 0x13f238fc335017a 0x168405e85a3078e)))) (q (q (q (w 0x89c10184b4878f 0x13f61238249057e 0xf7415380eb0015 0x13f415f82c50036) (w 0x10a42a844fd87ce 0xa1425644298e1e 0xddc09b871f099e 0x1a52256c089066a)) (q (w 0x7f41c082530776 0xb1411d83dd054a 0x152c19284fd0c2a 0x12b411dc3e70a52) (w 0x137c042843100f6 0x10c403d84290476 0x153409c80850e1e 0x155211dc53d00ba))) (q (q (w 0x1c542954429872a 0xc9435044ad8a5a 0x3b60768252864b 0x10a425683250a95) (w 0x153409c807b010a 0xa0410d432580ba 0x166c06d835f0056 0x11ec1bb8105066e)) (q (w 0x135427385a109e2 0x22405d83f309de 0x4e4192842900fa 0x8ec2ac402b8aaa) (w 0xa1433f80da864b 0x2ec08283370092 0xac0ea83248093 0x94c15287208057))))) (q (q (q (q (w 0xb0c1b743258d6e 0xb0e19281fd074a 0x14fa192c3dd0a6d 0x4e403d83950586) (w 0x8ec2a4805d0a82 0x14fa09cc02b0a8a 0xc8412983950d6e 0x1742a081390626)) (q (w 0xac2a2823b0a92 0x8ec0ea85488273 0x24a015c02b0272 0x2fa049c45708e2) (w 0xac28a40bf8542 0x96413a82528273 0x316062812283ab 0x48e18982a50579))) (q (q (w 0x35a0f4c1e905c9 0x2f40838085091e 0xa941f1423b82fa 0xa862d1873e84b3) (w 0x145a0b7c16f070d 0xe542d342c3872a 0xc8603780b485cb 0xc6421583d10de5)) (q (w 0xe641c78560874b 0x10ae3a7854a8853 0x165a1a7c34f0dc1 0x7b406185b30946) (w 0x11c6081852888af 0x24a247c3970a61 0xd1422b40bf817e 0x128e3a3824088af)))) (q (q (q (w 0x12b6147828b04a5 0xd7c1ad82fd0999 0x10261d7840885fb 0x13f6100805f0491) (w 0x5be10782c902dd 0x147a164c0bd0d5d 0x150c122452d8272 0x1c2c02f80990402)) (q (w 0x15161ca85668a83 0x154c1ca85410a95 0x14b6247838b0a5a 0xac2a0c38b0aa5) (w 0x152a015c52d019a 0x45c314852d872a 0xae015848f0a82 0x13ca2a4c38b0a3d))) (q (q (w 0x9141388253064a 0x80402f84fd0246 0x13ce1c5852e864b 0x8fa2cbc3950a55) (w 0x12aa2d1c2490066 0xa2412444ab8716 0xf741ea87228b4f 0x10de21b84e68b67)) (q (w 0xb5230ac3950abd 0x113433346af869a 0x1b8604680d68d6f 0x18021aec33b06b9) (w 0x19641c0470f8402 0x179c21046598706 0x72c047830d031a 0x23c310866a8843)))))) (q (q (q (q (q (w 0x18861e986488bcf 0xb52335c05d0a9d 0x94a10ec34b043a 0xe5429f471584e2) (w 0x1abe1f686ae8a7f 0x1c2238fc1cb0475 0x35a384c3b70452 0x19b2006c0db001a)) (q (w 0xc5c15e466d87ce 0xd4c26b47238c6a 0x1d0e18786348e7f 0xad23a3c2070755) (w 0x19ca14ec083053a 0xe842ca467383ca 0x16ac23041f983f2 0x11861f984e90bd6))) (q (q (w 0x16e41c186c70bb9 0x1b24278459587ce 0x7e618581f88e97 0xe1c1c081730781) (w 0x1d4618d82bc8e9f 0x84a3a9c3e70d0d 0x13aa109c2990606 0xf2416747558796)) (q (w 0x9662098258859f 0xb0231dc63b0c91 0x1f400140a98152 0xf2c1e684c68007) (w 0x179a0c8c4910322 0x1cbc16643cb8396 0x24e04984fb017a 0x34a248c30706c1)))) (q (q (q (w 0x18d2069c33304fe 0x1a4416d82e904ee 0xb5213bc3ef0546 0x9ee1f7838104f6) (w 0x9fe1f782290b91 0xb42263c2a70d19 0x6ec07d40ff81fe 0x80c05441bb81f2)) (q (w 0xa9c04f82be8153 0x15e02b824885a3 0xb6a2e4c38f0b09 0x94419645e7818e) (w 0x9cc14a468d849a 0x1cbe03785e484e7 0xfda3abc2cb09c1 0x1d6618c872b8e56))) (q (q (w 0x7d205ac0050169 0x19fa0fac2990606 0x11e0848047050e 0xf8a084c72304a5) (w 0x1bc03982d905de 0x9dc03a83e280df 0x1bc15f82c105d6 0x1be1b583ef0546)) (q (w 0x1ba03ac47706c1 0x10427d4277800e 0x16bc2cf4045808a 0x10fa138c27504e2) (w 0x1a9c21b42d98cce 0xbbe0f680b907e6 0xf8a1b0c4af0015 0x5cc1c343e380ee))))) (q (q (q (q (w 0xf041f7822306d6 0xcf417743bd877a 0x10de1b5872c85df 0x1aea21cc1ed0871) (w 0x274390422b8456 0xb9c361443f854e 0x2405a42e78d9a 0xaf403882f4816b)) (q (w 0xefe20983be80e3 0x11040db817509a5 0xb9c3094175881a 0x1d020dbc2a30d5a) (w 0x98c10642e786d6 0x8f4372401f803e 0xdac0a08143070e 0x224001426387ce))) (q (q (w 0xdc40b3819c8007 0x474005411b8236 0x964129411d88ba 0x17428d4259876e) (w 0x23c157445d8a32 0x18d41b7406d80da 0x12be14c83ca855f 0x70429c83990ac5)) (q (w 0xabc1d486e48383 0x2b21d4c36b0c6a 0x47a056c29b05fe 0x4a40d2405780ae) (w 0x113c36941298346 0xe9622783a489a7 0x9c229cc2ab0bcd 0x8a413d427186a6)))) (q (q (q (w 0x1b60e5806c84f7 0x34a2cac36b0b29 0x2f415040d38422 0xa8631883608423) (w 0x1aca1b0c38b0b09 0x13c423d80d903f6 0x13a42f582b504ae 0x366315829907e6)) (q (w 0x7ee22c83b30911 0x1644000826d0949 0x139c2d086b301b2 0x3ea000c0bb07e6) (w 0x7600e81bb02c2 0x36613383b50375 0x140a032c0650375 0x36403285410226))) (q (q (w 0xacc37482f70522 0xb8c35981f7041e 0xa640ed80e3016e 0x139c2d084e90bd6) (w 0x123c051805d07e6 0x914113854080cb 0x284315800b03ee 0x17c032807b012a)) (q (w 0x1ec2054065891e 0xd8438284f50a66 0x13a42f5829909e6 0x194247805d07e6) (w 0x38c0fb82e28143 0xc3403d82b303b6 0x13a42f5829909ea 0x123c1f984e70b42))))))))) (q (q (q (q (q (q (q (q (w 0x60437d800a8147 0x3660d481170712 0x38e1b5805f0a4e 0x38c05180d90a8d) (w 0x194247805f00ba 0x14a2050c0a106d6 0x13a4050855705f2 0x196032805d07e6)) (q (w 0x7dc122820f0b89 0x17ac14c830d0566 0xfcc27385a109d2 0x42c2ab848f00be) (w 0x46a032c05d00ca 0x1742ab40a18966 0xbfc00085148147 0xa6431582b504ae))) (q (q (w 0x61f984e90bd6 0x8cc000808d0a29 0xeaa000c0650146 0x1ec045807f0142) (w 0x1ca411a837103fe 0xddc1b5853d022e 0x1684278849f0466 0x424783f309ce)) (q (w 0x605d854100ba 0x600080650a29 0xcba032c20f0b8d 0xe542b2407f8bf6) (w 0x17ac34187288117 0xfcc03684e90a7e 0xc3417283f10382 0x45c04d81cc8143)))) (q (q (q (w 0x7040bd817d0a7e 0x4bc09684ed07e2 0x127c03283870242 0xfcc05084f10b2e) (w 0xb941b583eb0116 0xa641f8805d0382 0xe6c04540658002 0x4032854500ba)) (q (w 0x26e19e843880cb 0x141c06786430599 0xcd41d784f70bc6 0x33e032854e8143) (w 0x173206cc5550a9a 0x8141b940e38396 0xfbc1b585ee81f7 0xb1413286488237))) (q (q (w 0xd34365416186d6 0x27436f41a987da 0x174015856c8377 0xb54146822e839b) (w 0xf4412683630dba 0x9a434941db87b2 0xe342b2423584d6 0x99e132860084af)) (q (w 0x199a134c1950c51 0xc3c11c426b8bae 0xdec2fc426d854a 0x1fe19b807e851b) (w 0x1a1c12680050a19 0x197a148c36b0e9e 0x5f409280c3066e 0x10c0b7847e824b))))) (q (q (q (q (w 0xf94228400f801e 0x1c0a021c3fd07fe 0x1334248416f8192 0xbec19983310496) (w 0x50c12e83748497 0x50e0ff861b047e 0x1dc17986f5045d 0x3e607780f904a2)) (q (w 0x3dc37a81b9030d 0x94417682eb045e 0xfa416a80f90652 0xaa419480ee81ef) (w 0x97402b40ef81ee 0x1b94300864902ca 0x1e603c83e280af 0x3de16f837f088d))) (q (q (w 0xc1c1ac82550835 0x59612883be81f3 0x6e61f584130881 0x163421a826f03f5) (w 0x8ae064822a83f7 0x15a2057c0af0b6d 0x1254071422f88ae 0x94605c817d010a)) (q (w 0x19dc23a83cd0be1 0xfca12ac08d0dc2 0x126c2c7426f8e96 0xd4438042b589f2) (w 0x5bc00542cd87da 0x1312053c0a70e0e 0xc243aa4025804a 0xfcc30780e30396)))) (q (q (q (w 0x1464000851a82df 0x63e046818e8003 0x2a16fc39f0e25 0x7342ba4017802e) (w 0x1b943a38370839b 0x5a2171c11f06d6 0x5a62c9837102ce 0x1a54099842d0521)) (q (w 0xf9c32c85950bba 0xa46333844d06d6 0x8040ca81610c01 0x99a0b0c4e10c52) (w 0xdac327864b0416 0x99e15686f4832b 0x113c2b942f38826 0x1742b941398272))) (q (q (w 0xbee0dd800a85f3 0x37c34442ff8d62 0x88c1ee82d505b6 0x118a06fc3e708aa) (w 0x1f4068804501a6 0x34630c86ac808b 0x34e02e81f50aad 0x1d4c0b980310da1)) (q (w 0x155a018c36b0b72 0x58a0b9c05d0b7e 0x17741e08687049a 0x1144333416386d6) (w 0xfe23c803e849b 0x1cc416280b30361 0x3340d884e08167 0xcc61a38634865f)))))) (q (q (q (q (q (w 0xcce013836b056d 0xa2c26a84b10a1d 0x5040d28247093a 0x87c1db83850242) (w 0xbdc18a832304a6 0xafc03d85f68283 0x14412385b304fa 0x2f40a082ff044e)) (q (w 0x72c01f82c88283 0x14a43018309010a 0xfc0a08644807f 0x155c25b854d09c2) (w 0x1afc340853d02fa 0x304049421f8ab2 0xbdc18382bf052e 0x197426a86f900f6))) (q (q (w 0xfc07884b70a9a 0x22403e86bf0aae 0xccc24140938a7a 0x1ccc0d2812102da) (w 0x1f40448093093a 0xfc0a0854b043e 0x5f425b854d09c2 0x1afc34085570a7a)) (q (w 0x2f4163813706ee 0x754123403f8ab2 0x4bc049c245070a 0x30617f822700a2) (w 0x50620881850de9 0x2a10fc1370c79 0xbe42b5427d8192 0x19642ee80308517)))) (q (q (q (w 0x156214bc36b07ce 0x1adc2a842f983da 0x9f434842f985f2 0x47c010801c84fb) (w 0x108437285290216 0x7841cf826104ca 0xac4148814f06ae 0xdac0be81890832)) (q (w 0x4841d685ec803b 0xb8c0a785950cb2 0x156400e854d032a 0xbe41f3836b0d8e) (w 0x154410f81890832 0x100c20f401d8a2a 0x14543ab8551003a 0x9429e401d84d6))) (q (q (w 0x54c1dd837c8043 0x1bdc36c8163029e 0x153a012c36b07ce 0x87c012811f88ae) (w 0x155c35f801d0032 0x199c2f483e7092e 0x40c04d402587e2 0x47c37b854b050a)) (q (w 0xeb42f480250a52 0x87c1f880190cce 0x10c41264025803a 0x74012841906aa) (w 0xf9c24b80568137 0x7640da405786d6 0x4ec1b8817f073e 0x314086810f027a))))) (q (q (q (q (w 0x404125410d82fa 0x188c03d870d02d2 0x74c26880c5021a 0x12f42f582e1093e) (w 0xacc0f082530982 0x1e402b81f703fe 0x199c23483ad0876 0x1b4294836b0032)) (q (w 0x14c42a683030532 0x26c2ac801d0832 0x14f410f817d0a9e 0x31601283e7092e) (w 0x87c062820100ad 0x137a02bc0250832 0x15e02b854b043e 0x138406f805b0d79))) (q (q (w 0x5c400e8355043e 0x16e10f853100ae 0xb3417680dd02d1 0x31612f832903c2) (w 0x1416680dd01dd 0x6b4106825301da 0x31c348401f803e 0x31400f40c784fa)) (q (w 0xd542a6806d0a52 0x6b416582330832 0x31c1048023032a 0x199c234843d0876) (w 0x87c270836b0032 0x156400e80250832 0x7e02d80570136 0x1a5c39e828f04a5)))) (q (q (q (w 0x88c06f83dd0b3e 0x7c2a584e108aa 0x87c04d855900ae 0xea200ec01d06aa) (w 0x145200fc259049e 0x3ac330401d803a 0x9635f85568047 0x99a02bc6810ded)) (q (w 0x94c005840f0306 0xa5c29b81310776 0x1a041b580190302 0x113c02b828b0d7e) (w 0x7d400e405b8cce 0x16c2ab854f0a9a 0xc4336406d8a7a 0x26e144868a8063))) (q (q (w 0x15642a7839b0a99 0xc0429e805b0aae 0x14f402b866700da 0xa9c1ee811c80af) (w 0x89c075824480b7 0xf9c1ee82bb00b6 0x80430582c080b7 0x58202dc05b044e)) (q (w 0x1a0401886670892 0xc629e805700b6 0xde01780370125 0xe0202dc2030165) (w 0xb141ee82a503aa 0xf9c1fe8269057e 0xb4402d85430dce 0xf9c1fe80570062))))))) (q (q (q (q (q (q (w 0x14f2018c53d0d02 0x1532018c0310802 0xee42ac40578cd6 0xeb40d9867302aa) (w 0x4fc043813280b7 0x62413c83bb0b72 0x103c354406d8062 0x198c1574087854a)) (q (w 0x21e0c380870127 0x142a059c2a70281 0x1bc31a40c58d92 0x1c2c063c6a30016) (w 0x9ec0d8867d086e 0x4e4151836b09c2 0x62400e80cd0cce 0x48c12940dd8062))) (q (q (w 0x18a4100853700da 0x1b617384e106d6 0x8b40a98009010d 0x21e1b5874f0782) (w 0x55409780b30015 0xf9c04383bb0992 0xb9c1b580310312 0x31a036c06d0e16)) (q (w 0xa8c13d84370cfa 0x640d8870b00da 0x199c224836b09c2 0x62400e80cd01ba) (w 0x156429d854d0062 0x1b600e80310d7e 0x740188189065d 0x199c03685d4810f)))) (q (q (q (w 0x2ce34b825280db 0x4b412382750d2a 0x19bc08d814304c6 0x31e27082230dee) (w 0x15a206ec08d0995 0x2e406e856b007e 0xbdc19581690202 0x1cc0c282f50942)) (q (w 0x80417982ad00f2 0xf9c324825303ee 0x1ad421880c700da 0xdac261843d0876) (w 0x62433381b10542 0x7406684e10062 0x7fc392860080e7 0x3340d8826300e6))) (q (q (w 0x13840188189003a 0x1ce333806d08a2 0xda40a681c9079d 0x7ac0f2839d09ba) (w 0xfc42ac84030e92 0x155c119817d06ee 0xa64018808d00da 0x21c09b801d0a9a)) (q (w 0x1e62a780730d8e 0x30618d826d0181 0x13fc20e839f0e1d 0x14a407181cb08d6) (w 0x13840d8817d0182 0x7406680310312 0x155c36385590806 0x31c03c806d00e6))))) (q (q (q (q (w 0x41c128803080e7 0x1e60368557003a 0xf240fb869d0841 0x21418683cb0572) (w 0x5f407184930c4e 0x155c2a6801d0062 0x1d0c34d40c180da 0x31e151827f036e)) (q (w 0x9fc06383470211 0x1544060854f0546 0x32c360407980f2 0xf9c003800501a2) (w 0x1e151801d019a 0x17fa060c06d0aad 0xa14046810508ee 0x1cc018801d0a96))) (q (q (w 0x306060801d0172 0x2c03786170375 0x138413d81b1086e 0x14a4151800706d6) (w 0x62400e80cd0a9a 0x1e03c80c10062 0x7ea037c70b05f5 0x16740fc84a9038a)) (q (w 0x18742f585ab0a16 0xad424c849f0682 0x742a684f903da 0x1b1c2ac84030062) (w 0x1ba060c0730a96 0x6c429480c10636 0xdac2a886cf09c2 0x7406680070aae)))) (q (q (q (w 0x1e403680310312 0x1cc2a540078a9e 0x132413c801e80df 0x5440c3814f0b72) (w 0x624036800505c6 0x1cc38e80090062 0xf9c1b58007058e 0x35419a8604800b)) (q (w 0x26003801d007e 0x35c33483070089 0x127423c84d501b6 0x640028121034a) (w 0x1a9425b80090a6a 0x2f4018817d050a 0x1600e800700de 0x2f40be808d001d))) (q (q (w 0x16c0e4814c8013 0x11cc30e85c30d56 0x120400180d708ea 0x9c07581290972) (w 0x4840b682b70706 0xf9c1bb8733034a 0xb1c039803102fa 0xdac00e8007017a)) (q (w 0x5ac2ca85508007 0x16c16784a9082e 0x16e41c184b9041e 0x12642d583e706d6) (w 0xf424f850b0cba 0x10406b807d09f6 0x127423c800d01b6 0xc400280870006)))))) (q (q (q (q (q (w 0x74003806f017a 0xafc18d8528801f 0x15442a6870b096a 0x35c03d800f025e) (w 0x127430e847901c6 0xf9c00480030932 0x7400380bd02fa 0xdac0188005010e)) (q (w 0x74082806f0732 0x154422b841e8007 0x1b42ab8003000e 0x160d5853c8007) (w 0x154c27c81ed0b59 0x262ab80078006 0x3e100826d0b4d 0xc0c14c80a10785))) (q (q (w 0x1c415f40198806 0x59200ec40f0626 0x7e00183e50692 0x136a013c5090e71) (w 0x442018c3af018a 0x1aac1e480810e22 0x5f40e5815b09d6 0xc2427484f108d6)) (q (w 0x29431b403d87e6 0x8d40568606807f 0x3e40ae81ef01fa 0x1634275835b06b2) (w 0x16ac18184030c12 0x79c27784d509d2 0xcf41f984e70b86 0x1162fe853c8083)))) (q (q (q (w 0x14f202dc0b10a79 0x13fc33a406d8306 0x11f4079406f8982 0x14f2037c30d00de) (w 0x66429e40718336 0x1e6055853c80e7 0x14f2040c19d0a79 0x25c29e4087833e)) (q (w 0x27e04f853c812f 0x14f2050c1930a79 0x6240d840ab822e 0x2c60c481dc815b) (w 0x14f203bc18900ed 0x193429e40c18c3e 0x31e319853c818b 0x14f2065c60b0a79))) (q (q (w 0x172c29e40d187f6 0x35e37f853c81ab 0x14f206ec1970a79 0x73c29e40df8c7e) (w 0x3b60eb853c81d7 0x14f2077c1890641 0x131c29e40f38dd6 0x3f608e853c81f3)) (q (w 0x14f205ac1890169 0xdac07d40a7814e 0x3f41ee863681f7 0x8fc12480330196) (w 0xf7435a40fd81f2 0x40611183ef05aa 0x5a084c2a309c9 0x3c35082a7016a))))) (q (q (q (q (w 0x1ac42db400f8472 0x436347869e816b 0xc3c129872f05b9 0x5a087c6fd062e) (w 0x80431b824105ae 0xa24342834b0546 0x1bf418b830f04a6 0xef43374017821e)) (q (w 0x4461eb8070821f 0x77a081c1030cf1 0xcb208bc0990b32 0xc24232411d84b6) (w 0x97438a411f8396 0xf74100836f048a 0x45c04c8599054a 0xc5c14484a2822f))) (q (q (w 0x13c11c820104da 0x45c05480990016 0x3a403481488253 0x1ac08980668263) (w 0x7cc0df8179028a 0x2c40b2813101c2 0xbb417583df08a6 0xa54310864905d2)) (q (w 0x47401c803b006a 0x13f4122868d04b6 0x3041f884ab064a 0x4a402786db0c6e) (w 0x8e405480990016 0xd61008117007e 0x96c31081af0aa9 0x45c11c832509fa)))) (q (q (q (w 0x14c201ac0350402 0x2c02786db07ea 0xd410080a90132 0x89c1214035822e) (w 0x191c14683c68073 0x168419a80bd0e6e 0x274371403f8b86 0x19e30c86a0809f)) (q (w 0x179406a809f0015 0x9b414480fc80d7 0x122c17e40998402 0x2a61a98634813b) (w 0xb541b181db0e29 0xe3c28f40b187b2 0x38618184608183 0x13a208bc3c50aed))) (q (q (w 0x1a641f983c908ce 0x4c611186ae8253 0x14c2055c0ab0a61 0xf8403941338296) (w 0x25c036807080e7 0xcc03982da812f 0x702019c0c901ce 0x1342984073826e)) (q (w 0x39e1c6857a809b 0x108a09cc38d0a55 0x14c209dc1cb0612 0x17cc005413d828e) (w 0x50630d8252827f 0xa8c36a801d0d09 0x1cec2af401d844a 0x1b2c16a800b003a)))))))) (q (q (q (q (q (q (q (w 0xc2a941438546 0x7e226801e828f 0x28a080c3530201 0xfac07b406180c2) (w 0x2c61e880b081ef 0x14c20a4c5cf07fd 0x17c298414b82ee 0x15602a853080bf)) (q (w 0x14c2029c0530a61 0x144298404b8096 0x4ae095853080a3 0x14c2096c12d0a61) (w 0x44c298412f825e 0x46608c85308227 0x14c202cc0590a61 0x5142984005800a))) (q (q (w 0x2b609b80ac828b 0xff209bc0ab06e5 0x54e1f4814d8b9e 0x15320adc05f0489) (w 0xd720aec54b006a 0x1a8c2a741618502 0x14620b1c317040e 0x2a0b2c5230056)) (q (w 0xef413a80230d16 0x88c1f7866f06d6 0x35407c800a8047 0x19e02d806682d3) (w 0x40608086970281 0xe2c02f857b0446 0x2b40de4141872e 0x164028800a82d7)))) (q (q (q (w 0x5361f2814c82e3 0x116a062c20b0189 0x9020bbc36b0232 0x1b540fe82bd023a) (w 0x424151869704a6 0x5e4112806a82f3 0x7f411e80b282f3 0xbc34f40b38212)) (q (w 0x2cc0b4802f844a 0x18ea059c3ed02f2 0x8041fe80fd07a6 0x1b4055807082d3) (w 0x4d409e40718bb6 0xe2c2bd41358266 0x554089848682f3 0x110c20a82530772))) (q (q (w 0x5fe1b584410372 0x44e1d3811306e1 0x13602680550015 0x63c07082df0571) (w 0xc0c27485eb011a 0x5d6188817481c3 0xee09e803b0269 0x88c0ad8205027d)) (q (w 0x3ea09fc11b025e 0xaa4329800b0232 0x14dc089825302aa 0x46c096812f06d6) (w 0x88c02f810081f7 0x1ad407d85568203 0x14541f5836b01c2 0x14b42a8810107e6))))) (q (q (q (q (w 0x1fc2a740e18a82 0x2a03fc0e10aa2 0x196c04d82ab006e 0x26e2e882230262) (w 0xfc4296807f01b2 0x1094043407f8a82 0xdac05583710b52 0xdac35a80fa81c3)) (q (w 0x7dc09440fb87d6 0x2ac1b88373073e 0x135c075411386d6 0x38438485a90ca2) (w 0x4042ab836b0156 0x38603f85410bb6 0xd4437886ef0e01 0x1c243288253041a))) (q (q (w 0xfac1b580ab06e6 0x22c2a0807f01c2 0x3862ab854101f6 0x6e2075c3030225) (w 0x53c0a8835103e2 0x1c2413083ab04a6 0xdac0558371026e 0x1064229807f0a82)) (q (w 0x153a070c3f101c2 0x3ac07080fb8146 0x3862a8807f0a82 0xfac225834f02e9) (w 0x2dc07b40eb869a 0x127c0d081a503c6 0xf8409083f309e2 0x2040a2817b07b6)))) (q (q (q (w 0x57c0b3820d0036 0xdcc2d482610756 0x15041b580ab06e2 0x15041a6809b01d6) (w 0xfc406c80e100fe 0x6e1cb854d01c2 0x1e421380330041 0xd4172402181ae)) (q (w 0x12c029800a8067 0x1cfc00e82d48097 0x7615183ed0daa 0x5bc37e861909e5) (w 0xd42a4405386c2 0x6c00e810900a6 0x6c00b817905ca 0xb94365806b05ca))) (q (q (w 0x7600d82a307da 0x1aa403b862d0125 0x1de1b5840d0cfa 0x127c2dd80b70b81) (w 0x78c00d82a309e2 0x1dc229817f07e6 0xfb41f8836b0e12 0x1de00d801d0546)) (q (w 0x5dc12982770015 0x1dc0d4827f02c6 0x6c00e82a3058e 0x2c097871880ef) (w 0x18d420986a900da 0x2ac1b5870906e6 0xfb400e807702ee 0x761cb801b0546)))))) (q (q (q (q (q (w 0x150429681010a29 0x474086406d872e 0xaf402d80cb0c1a 0x1b540fe86c501f2) (w 0x2d4077405b81aa 0xdc02c825b057e 0x88c3388245047e 0x14c01bc1fd0546)) (q (w 0x94c00d852d0daa 0x33400e835306a2 0x1b92029c39700da 0xd4417280ab0c6a) (w 0x6c00e805306a6 0xfb4029805b072e 0x94c1a6801b0546 0x14e00e835306a2))) (q (q (w 0x94c0bc8141006d 0x14c2af835306a2 0x6c00e834d072a 0x19c0594037872e) (w 0xe54029855f006e 0x6c00e834d06a6 0x195a01bc545003b 0x136c0f683ad0e6a)) (q (w 0xdac27385c3067a 0xdc1f982e507de 0x14e1c98562806f 0xb6202cc34b0661) (w 0xd341b182710162 0x7e001844d003e 0x1a8a02dc6f30aad 0xc0c2ab405980b2)))) (q (q (q (w 0x14ec28a40678aa2 0x1532036c5510a9a 0x1bf4215406780ce 0x1b6036800305ee) (w 0x1de20c85e90889 0x6dc35183510151 0x1dc17b855900ce 0x16a036c55500da)) (q (w 0x1c2ac405b87d2 0x155428a805b003e 0x54a003c2f700da 0x155400fc147071e) (w 0x17ac1784007800e 0x39404a804c80b7 0xe340a3404d81d2 0xc060406d8aaa))) (q (q (w 0x1b6036854a80ef 0x1fe00580c90d81 0x15642a980310aa1 0x22040c0030a2a) (w 0x14542ac83e90de6 0xe8a004c5550102 0x69409d816d02c2 0x126426884ff0346)) (q (w 0x47c2358405080e 0x186429480e30c5e 0x179437e810500f6 0x15442ab80b902fa) (w 0x1c08483fd0bea 0x2435f86c707d2 0x129203dc55500da 0xa6c19d80150506))))) (q (q (q (q (w 0x162c265825500ea 0x177c08280b90cee 0x23411983e907ee 0x1ec2a685150aa2) (w 0x1b400486c7000e 0x5ac2aa40078aaa 0xe3c0a34007800e 0x155400f80068013)) (q (w 0x85c1a185b4800f 0x7e09c852e802b 0x153a03ac1470aa9 0xcd42ac407b800e) (w 0x5b426c809c8103 0x71c10885a508f6 0x8ec05e82c90386 0x57428a4093810a))) (q (q (w 0x28c04dc233012b 0x1b403d80810126 0x942aa408188e2 0x56403140258102) (w 0xa1c14184cd0022 0xc1414f806f0322 0x26c18481cb011e 0x1ec012806d0e3e)) (q (w 0x26c14c84848023 0x1ec0368011020e 0x154429480250396 0x10741a183a28023) (w 0x13fc39c84090ce6 0x634246846b0b86 0x100c1d7817d024e 0x18e257854c804b)))) (q (q (q (w 0x153c02e87590a99 0x15542ab844f000e 0x92037c06d0022 0x156404a81cb010a) (w 0xc2a982b10d8e 0x1c2a7817d00c6 0x4403682330aaa 0x1b5a008c52900de)) (q (w 0x17d428a83fd07aa 0x155c35f85590062 0x155400881470aa2 0x1c2a780a30a9a) (w 0x512018c075071e 0x18ea031c1d10296 0x80412482bd07ba 0xdb4025806280df))) (q (q (w 0xd9c18e87510526 0xf441ea85d906ca 0xc9c1fb80f50256 0x113c18f872b074a) (w 0x12e26980af0b62 0x12c38b80cd0159 0x155400880310aae 0x1c2a780a30a9a)) (q (w 0x12c05280ac80c7 0x12e2ab871709a6 0x11741c7844f0291 0x155c2a980630096) (w 0x155400180070062 0x88430c40318022 0x5c403782450462 0x1b40018201009e))))))) (q (q (q (q (q (q (w 0xc420c80110aaa 0x12e2aa8009000e 0x152c2a68213028d 0x155400385510a9e) (w 0x1532027c04b0062 0x18e03d804b01a6 0x1d3419f82170b69 0x1be20182990616)) (q (w 0x174c25d83a1067d 0x49c0e281c900de 0x9614c8403004a 0x16a031c0630aa1) (w 0x16d428282830432 0x1c6c0418091004e 0xebc1e18335002a 0x5618182990806))) (q (q (w 0x542ac814d0a29 0x153c025854d028e 0x15540188233000e 0x51c14c8124802b) (w 0x15442a7854d002a 0x12c2aa800700c6 0x12c2a64015809e 0x2f4012841e804f)) (q (w 0x23400185530062 0x1c2aa80150a9e 0xde41694025804e 0x141c24f8643034e) (w 0xd142f081ed0a16 0x113405b855902fa 0x14541ff810b009a 0x154c14c80250bea)))) (q (q (q (w 0x155400180070a9e 0x54018801101e2 0x1e2aa8009004e 0x9bc0034011872a) (w 0xec419c8432802b 0x9e0e68584804b 0x15e2018c2330585 0x153a025c589003a)) (q (w 0x36a026c559003a 0x166c19b8105046e 0x10fc005404f8176 0x54026405b82ee) (w 0x3fc35c4015800e 0x5b42418029005a 0x1ccc044807d022a 0x13c424f8157017a))) (q (q (w 0x541f984e70b42 0xbbc2af4015800e 0xb61cb80068053 0xe2c0034015802a) (w 0x742b34015802a 0x6c2b840638aba 0xaac13f810e80df 0x1744144867b02e2)) (q (w 0x4428b8007003a 0x1c2a480150a36 0x126c32a4075802a 0x46c1d6812109b6) (w 0x4428b81ed0cde 0x7429280750a3a 0x152400a80070a36 0x3a00ec015000e))))) (q (q (q (q (w 0xa2418b85a300b6 0xdac100826d0c92 0x7416380010056 0x4400a8517000e) (w 0x42a480068003 0xe2000c0150a3a 0x4ec289805b00a2 0x192431d839f04ca)) (q (w 0x16ac1b5820106de 0x1c00083f309d2 0x4400a85170832 0x14640208524801f) (w 0x400a800f0036 0x1c00a8549000e 0x405181648003 0x60038015003a))) (q (q (w 0x43c01182ab0439 0xe5c000400f87de 0x4fc2a54001800e 0x400383950a9e) (w 0x1a00ac0070a82 0x401a801d8a5a 0x542a880650a9a 0x440314015800e)) (q (w 0x8e0008035000e 0x8c01580110ac9 0x184405f4011800e 0x168424f8001019a) (w 0x6340c5801309ce 0xfcc278846b02fa 0x1c01e8337000e 0x7a408a4013802a)))) (q (q (q (w 0x13c424f80c30b7a 0xcdc308800707e6 0x1684278849f02fa 0x1c00a83f309ce) (w 0x8c00981c50392 0xd400883770562 0x4e22b80118002 0x4400385010029)) (q (w 0x13bc26a81028047 0x18e415f83f305ee 0x1b6415185290456 0x1c00085570a9e) (w 0x8c0098011002a 0x1c00d85588023 0x854048821a8027 0xa640308173053a))) (q (q (w 0x942a680670a9e 0x17ac20c80130806 0xfcc27385c309d2 0x155a009c00706aa) (w 0x74119801300ae 0x460088377002a 0x4008813f006d 0x1c2a08007002a)) (q (w 0x44403f4001805a 0x1e405585db00e2 0x1e00080c50546 0x8ac11485390015) (w 0xd41c8401187de 0x35c33e8011000e 0x415180c50aae 0xb2c1f480208027)))))) (q (q (q (q (q (w 0x14a00ac00101a2 0x442c18007006a 0xa8c06b867d018a 0x155c0098001002a) (w 0x155c015854e800f 0x1e01a806d000e 0x12c00382ef0a45 0x9c314808a8023)) (q (w 0xb1c05580138716 0x461cb80010022 0x15fc2bc80170115 0xb1c00940118022) (w 0xe5c00080ab0022 0x89402882448023 0x4e000820100d6 0x44015851b0586))) (q (q (w 0xa40314015800e 0xb9200bc0130056 0x27c02c814307de 0x5c1aa86650632) (w 0x5400880010026 0xe2c2534015872a 0xac00a80ab002f 0xe5c1ca80010022)) (q (w 0x400283fc8023 0x8940178244802b 0x41f4820100d6 0x861f48014803b) (w 0x1552011c0110aaa 0x7421440118022 0x7601180110006 0x1614002816904ad)))) (q (q (q (w 0x8e00080110006 0x8c00880030b91 0xff432085168047 0x147c0558005071a) (w 0xe92012c0010006 0x426987170142 0x1c03b8024804f 0x11bc1fe40078022)) (q (w 0x400280ab0402 0x11ec006803e804b 0xa141af84d9099e 0xcd400f8107017a) (w 0x3b4012854b01ce 0x153c0038003000a 0x8c0088027003a 0x11c288400d8002))) (q (q (w 0x3f409184ad017a 0xcd41c785610402 0xc25f80010006 0x124073401f804e) (w 0x1c001800d003e 0x44013801d0a9e 0x941fc40078046 0x361c78001000a)) (q (w 0x762c3845f09c5 0x1c1c68003001a 0x1c00e80110046 0x1e00880030046) (w 0x1ca006c0010131 0x18941b94011806a 0x2ac00384190a06 0x31c04380330002))))) (w 0x42ed80790156 0x8c0110aaa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,2040039),(2,136901613223976),(3,1745020),(4,2039849),(6,15101239497),(7,1144041314046369993),(8,16644743321),(9,118211795820584),(10,16712122408),(11,7896165820436392362056),(12,38388006922706997457100825),(13,17114497145),(16,16711868456),(20,8265042134774462349337),(24,83571004481560),(29,8486398591398317195304),(33,138555177042104),(34,101708315557912),(38,8456708182),(39,106398090960095012524204057),(42,84121834528808),(43,16980295892),(46,16979255381),(47,110511187370024),(49,900789202827526216),(50,123703179010133),(55,116556689252436),(75,828752501658509364),(83,7933005276386017091636),(85,11073388584),(103,123709420413013),(108,136354543091924),(110,1112492474402897972),(111,9113646445497033195572),(121,136903627317300),(125,14362312789),(139,1117010363855863893),(153,828759099466383400),(154,8486331026406911295528),(158,828753601908244520),(159,1040449724912705576),(188,126458870571104),(222,16711868600),(279,117661972291668),(313,1008928926104912016),(357,136901614051380),(375,69827109330969),(535,139653412798505),(566,14228119639),(567,16577495204),(573,3547417),(595,7896165820435117293640),(618,3514721),(662,1638521),(672,1884281),(676,126454038732824),(720,3383639),(778,123158725075040),(781,112713432350856),(788,127007888842916),(867,17114800353),(886,138554371571901),(915,122060220457095),(930,9298176937179540332708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2ac28b86290a91 0x4429080310002 0x460088521072e 0xe2c25380130051) (w 0x5a00ec0010156 0x2ac00e80630026 0x4e00883950002 0x2ac2a586290a81)) (q (w 0x13c423d804f0002 0x13bc26a84e70b42 0x46008801307e6 0x4055862902f1) (w 0x14b2008c0110c2a 0xe5c2aa8011001a 0x81c376400d8aaa 0x3741e9846f06e2))) (q (q (w 0x10640558005002a 0xe3c000800d000e 0x1e00680030aa6 0x2e00580550269) (w 0x91c30d806904e5 0x4cc09e803b0e4e 0x4fc02f80a70016 0x14b400080ab012e)) (q (w 0xe5c0008355008a 0x2e2aa85150a9e 0x1c00d846d0ab1 0x1562005c5550016) (w 0x2c003801b05de 0x15c021400b8aaa 0x4165800701e6 0x3628a800b06aa)))) (q (q (q (w 0x153a008c0070a99 0x140de80fb0032 0xf942ac40138002 0x660058017802a) (w 0xc00c80130aa5 0x24005800d0022 0x406e40098016 0x3600080de8017)) (q (w 0x2aa002c0010009 0x1d1423740018002 0x45c2b740118016 0x154c00180d88027) (w 0x7600485508033 0x7e01085410aa9 0x7c007852d0aa9 0x7e00e84310042))) (q (q (w 0x3c2b14021872e 0xe3c00f400f8006 0x8c00785528047 0xe64010801d0862) (w 0x1c117400f803e 0x7e007801d019e 0x11bc005844f0e89 0x1400a83ff07a6)) (q (w 0x4003855b0ade 0x541e980108017 0x1742aa8001000a 0x2c007854f0a96) (w 0x4a005c01d003e 0x4600f8007001e 0x74005838f0031 0x52005c007001e))))) (q (q (w 0x40088005001a 0xe640058233000e 0x1bc2b740018016 0x1554000804c800b) (w 0x6c03285808017 0x15f416380d8801b 0x14004800b001a 0x5c002c0070002)) (q (w 0x421740078002 0x1b1c00380050006 0x5003a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u114 Z1752 114),Z3105,(R u1 Z5 1)⟩,⟨Z465,(R u56 Z2019 56),Z3500,Z465⟩,⟨Z777,Z2340,Z3880,Z777⟩,⟨(R u121 Z1268 121),(R Z2641 u116 116),Z4140,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z69 65),Z1798,(R Z3183 u58 58),(R u65 Z69 65)⟩,⟨Z496,(R u57 Z2080 57),Z3613,Z496⟩,⟨Z936,Z2372,Z3937,Z936⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u56 Z2767 56),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z150,(R Z1866 u108 108),Z3260,Z150⟩,⟨(R u15 Z530 15),(R (R Z2167 u108 108) u122 122),Z3715,(R u15 Z530 15)⟩,⟨Z1023,(R u15 Z2398 15),Z4039,Z1023⟩,⟨Z1500,(R (R Z2856 u117 117) u120 120),Z1500,Z1500⟩⟩,⟨⟨Z191,(R u101 Z1937 101),Z3327,Z191⟩,⟨Z603,Z2276,Z3830,Z603⟩,⟨(R u85 Z1107 85),(R (R Z2461 u44 44) u64 64),Z4107,(R u85 Z1107 85)⟩,⟨(R Z1552 u96 96),(R u121 Z2944 121),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u114 Z1757 114),(R u57 Z3117 57),(R u65 Z25 65)⟩,⟨Z473,Z2042,Z3524,Z473⟩,⟨Z795,Z2345,Z3885,Z795⟩,⟨Z1288,(R Z2645 u116 116),Z4167,Z1288⟩⟩,⟨⟨(R u1 Z91 1),Z1808,(R Z3205 u122 122),(R u1 Z91 1)⟩,⟨Z500,(R u121 Z2102 121),Z3652,Z500⟩,⟨(R Z959 u17 17),Z2376,(R (R Z3946 u32 32) u96 96),(R Z959 u17 17)⟩,⟨Z1434,(R u114 Z2798 114),Z1434,Z1434⟩⟩,⟨⟨Z161,(R (R Z1870 u108 108) u116 116),Z3291,Z161⟩,⟨Z547,Z2188,Z3724,Z547⟩,⟨(R Z1040 u116 116),Z2411,Z4049,(R Z1040 u116 116)⟩,⟨Z1518,(R u57 Z2924 57),Z1518,Z1518⟩⟩,⟨⟨Z399,(R u37 Z1960 37),Z3337,Z399⟩,⟨(R Z616 u108 108),(R u101 Z2304 101),Z3859,(R Z616 u108 108)⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4114,(R u85 Z1112 85)⟩,⟨(R u27 (R u15 Z1570 15) 27),(R u121 Z3028 121),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1770,(R u121 Z3138 121),(R u1 Z41 1)⟩,⟨Z479,Z2055,Z3566,Z479⟩,⟨(R (R Z906 u17 17) u50 50),Z2358,Z3911,(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1313 u58 58),(R u52 Z2656 52),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1817 u97 97),Z3211,(R u65 Z117 65)⟩,⟨Z504,Z2117,Z3665,Z504⟩,⟨Z981,Z2383,(R (R Z4019 u32 32) u96 96),Z981⟩,⟨(R (R Z1441 u91 91) u96 96),(R u56 Z2814 56),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z177,(R u101 Z1895 101),(R (R Z3314 u96 96) u120 120),Z177⟩,⟨Z567,(R (R Z2195 u44 44) u59 59),Z3759,Z567⟩,⟨(R u85 Z1062 85),Z2420,(R (R Z4070 u32 32) u96 96),(R u85 Z1062 85)⟩,⟨Z1536,(R u121 Z2935 121),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1985 101),Z3412,(R u65 Z437 65)⟩,⟨Z671,(R u101 Z2320 101),Z3864,Z671⟩,⟨(R u85 Z1167 85),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4123,(R u85 Z1167 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z3052,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1785,Z3158,(R u65 Z64 65)⟩,⟨Z489,(R u57 Z2067 57),Z3574,Z489⟩,⟨(R u114 Z925 114),Z2367,Z3929,(R u114 Z925 114)⟩,⟨(R Z1337 u122 122),(R u56 (R u52 Z2666 52) 56),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1840 u44 44),(R (R Z3236 u59 59) u64 64),(R u65 Z129 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R Z2143 u44 44) u58 58),Z3708,(R u27 (R u15 Z518 15) 27)⟩,⟨Z992,Z2390,Z4031,Z992⟩,⟨(R u85 Z1478 85),Z2850,(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨Z183,(R u101 Z1932 101),Z3319,Z183⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2219 u108 108),Z3764,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1082 21),(R (R Z2456 u44 44) u64 64),(R (R Z4078 u32 32) u96 96),(R u21 Z1082 21)⟩,⟨Z1546,(R u121 Z2940 121),Z1546,Z1546⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1996 101),Z3437,(R u65 Z450 65)⟩,⟨Z719,Z2330,Z3875,Z719⟩,⟨Z1220,(R u52 Z2604 52),Z4131,Z1220⟩,⟨Z1723,(R (R Z3100 u116 116) u122 122),Z1723,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1753,(R u57 Z3106 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z469,(R u56 Z2025 56),Z3505,Z469⟩,⟨(R u15 Z781 15),Z2341,Z3881,(R u15 Z781 15)⟩,⟨(R u121 Z1271 121),(R Z2642 u116 116),Z4151,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z70 65),Z1799,(R (R Z3184 u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z497,(R u121 Z2093 121),Z3620,Z497⟩,⟨(R u27 Z944 27),Z2373,Z3938,(R u27 Z944 27)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u56 Z2768 56),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z155,(R Z1867 u116 116),Z3261,Z155⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z2168 u122 122),Z3716,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1029,Z2399,Z4043,Z1029⟩,⟨Z1506,(R u56 Z2862 56),Z1506,Z1506⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1938 101),Z3328,(R Z270 u5 5)⟩,⟨(R Z613 u108 108),(R u37 Z2278 37),Z3833,(R Z613 u108 108)⟩,⟨(R u85 Z1108 85),(R Z2482 u108 108),Z4111,(R u85 Z1108 85)⟩,⟨Z1553,(R (R u121 Z2945 121) u122 122),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u114 Z1758 114),(R u57 Z3118 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,Z2044,Z3525,Z474⟩,⟨Z816,Z2346,Z3886,Z816⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 (R u52 Z2652 52) 56),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z92 1),Z1811,(R Z3207 u122 122),(R u1 Z92 1)⟩,⟨Z501,(R u121 Z2106 121),Z3653,Z501⟩,⟨Z968,Z2378,Z3949,Z968⟩,⟨Z1435,(R (R Z2803 u117 117) u120 120),Z1435,Z1435⟩⟩,⟨⟨Z173,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3293,Z173⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z2191 u44 44) u59 59),Z3735,(R (R Z559 u79 79) u91 91)⟩,⟨(R Z1041 u116 116),Z2413,(R (R Z4067 u32 32) u96 96),(R Z1041 u116 116)⟩,⟨Z1519,(R u57 Z2925 57),Z1519,Z1519⟩⟩,⟨⟨Z400,(R u37 Z1961 37),Z3339,Z400⟩,⟨(R Z617 u108 108),(R u101 Z2310 101),Z3860,(R Z617 u108 108)⟩,⟨Z1129,(R u121 (R u114 Z2516 114) 121),Z4115,Z1129⟩,⟨(R u27 Z1571 27),(R u121 Z3036 121),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1773,(R u121 Z3143 121),(R u1 Z43 1)⟩,⟨Z481,(R Z2060 u120 120),Z3569,Z481⟩,⟨(R u114 Z922 114),Z2361,Z3918,(R u114 Z922 114)⟩,⟨Z1326,(R u52 Z2657 52),Z1326,Z1326⟩⟩,⟨⟨(R u65 Z118 65),Z1818,(R (R Z3232 u59 59) u64 64),(R u65 Z118 65)⟩,⟨Z505,(R (R Z2138 u44 44) u58 58),Z3668,Z505⟩,⟨(R (R Z983 u81 81) u91 91),Z2387,Z4022,(R (R Z983 u81 81) u91 91)⟩,⟨Z1447,(R u56 Z2815 56),Z1447,Z1447⟩⟩,⟨⟨Z179,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3316 u96 96) u120 120),Z179⟩,⟨Z576,(R Z2196 u59 59),Z3760,Z576⟩,⟨(R u85 Z1066 85),Z2425,(R (R Z4072 u32 32) u96 96),(R u85 Z1066 85)⟩,⟨Z1543,(R u121 Z2936 121),Z1543,Z1543⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1986 101),Z3432,(R u65 Z440 65)⟩,⟨Z697,(R u101 Z2322 101),Z3868,Z697⟩,⟨(R u85 Z1168 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4124,(R u85 Z1168 85)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1788 u33 33),(R (R Z3179 u58 58) u64 64),(R u65 Z65 65)⟩,⟨Z491,(R u57 Z2070 57),Z3575,Z491⟩,⟨(R u114 Z927 114),Z2368,Z3930,(R u114 Z927 114)⟩,⟨(R Z1338 u122 122),(R u52 Z2667 52),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1845,Z3239,(R u65 Z130 65)⟩,⟨(R u15 Z519 15),Z2148,Z3710,(R u15 Z519 15)⟩,⟨(R u52 Z993 52),(R u15 Z2391 15),Z4033,(R u52 Z993 52)⟩,⟨(R u85 Z1481 85),Z2851,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z185,(R u101 Z1933 101),Z3321,Z185⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2220 u108 108),Z3767,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),(R (R Z2458 u44 44) u64 64),Z4103,(R u21 Z1083 21)⟩,⟨(R Z1548 u96 96),(R u121 Z2941 121),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨Z459,(R u101 Z1998 101),Z3439,Z459⟩,⟨Z723,Z2332,Z3876,Z723⟩,⟨Z1235,Z2613,Z4134,Z1235⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z3101 u108 108) u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u114 Z1754 114),(R u57 Z3111 57),(R u65 Z19 65)⟩,⟨Z471,(R u56 Z2028 56),Z3519,Z471⟩,⟨(R u15 Z784 15),Z2342,Z3882,(R u15 Z784 15)⟩,⟨(R u121 Z1280 121),(R Z2643 u116 116),Z4152,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z71 65),Z1800,Z3199,(R u65 Z71 65)⟩,⟨Z498,(R u121 Z2096 121),Z3632,Z498⟩,⟨(R u27 Z945 27),Z2374,Z3939,(R u27 Z945 27)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u114 Z2796 114),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z156,(R (R Z1868 u108 108) u116 116),Z3262,Z156⟩,⟨(R u27 Z532 27),(R (R Z2169 u108 108) u122 122),Z3719,(R u27 Z532 27)⟩,⟨(R Z1038 u116 116),(R u15 Z2401 15),Z4047,(R Z1038 u116 116)⟩,⟨Z1507,(R u56 (R u52 Z2865 52) 56),Z1507,Z1507⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1939 101),Z3331,(R Z296 u69 69)⟩,⟨(R Z614 u108 108),(R u37 Z2287 37),Z3854,(R Z614 u108 108)⟩,⟨(R u85 Z1109 85),(R Z2484 u108 108),Z4112,(R u85 Z1109 85)⟩,⟨(R u27 Z1566 27),(R u121 Z3026 121),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1760 u97 97),(R u121 Z3132 121),(R u1 Z37 1)⟩,⟨Z475,Z2048,Z3563,Z475⟩,⟨Z883,Z2348,Z3896,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),(R u56 (R u52 Z2653 52) 56),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1813 u97 97),(R Z3209 u122 122),(R u1 Z104 1)⟩,⟨Z502,(R u121 Z2109 121),Z3654,Z502⟩,⟨Z969,Z2379,Z3952,Z969⟩,⟨Z1436,Z2806,Z1436,Z1436⟩⟩,⟨⟨Z175,(R u101 Z1889 101),Z3296,Z175⟩,⟨Z565,(R (R Z2193 u44 44) u59 59),Z3756,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2414,(R (R Z4068 u32 32) u96 96),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1532,(R u57 Z2928 57),Z1532,Z1532⟩⟩,⟨⟨Z402,(R u37 Z1969 37),Z3341,Z402⟩,⟨Z651,(R u101 Z2311 101),Z3861,Z651⟩,⟨(R u21 Z1140 21),(R u114 Z2586 114),Z4117,(R u21 Z1140 21)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R u121 Z3037 121),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1774,(R u121 Z3144 121),(R u1 Z45 1)⟩,⟨Z486,(R Z2061 u120 120),Z3570,Z486⟩,⟨Z923,Z2362,(R (R Z3925 u32 32) u96 96),Z923⟩,⟨Z1328,(R u56 (R u52 Z2664 52) 56),Z1328,Z1328⟩⟩,⟨⟨(R u65 Z127 65),Z1822,(R (R Z3233 u59 59) u64 64),(R u65 Z127 65)⟩,⟨Z506,(R (R Z2140 u44 44) u58 58),Z3670,Z506⟩,⟨(R (R Z988 u81 81) u91 91),Z2388,Z4023,(R (R Z988 u81 81) u91 91)⟩,⟨(R u21 Z1449 21),Z2824,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z181,(R u37 Z1908 37),Z3317,Z181⟩,⟨(R Z587 u44 44),(R Z2217 u108 108),Z3762,(R Z587 u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2435,(R (R Z4076 u32 32) u96 96),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1544,(R u121 Z2937 121),Z1544,Z1544⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1987 101),Z3433,(R u65 Z446 65)⟩,⟨Z709,Z2325,Z3873,Z709⟩,⟨(R u85 Z1170 85),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4126,(R u85 Z1170 85)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z3085,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1796,(R (R Z3180 u58 58) u64 64),(R u65 Z67 65)⟩,⟨Z492,(R u57 Z2074 57),Z3578,Z492⟩,⟨(R u114 Z929 114),Z2369,Z3931,(R u114 Z929 114)⟩,⟨(R Z1339 u122 122),(R u52 (R Z2671 u50 50) 52),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z141,Z1848,Z3245,Z141⟩,⟨(R u27 Z522 27),(R (R Z2164 u108 108) u122 122),Z3712,(R u27 Z522 27)⟩,⟨(R u52 Z1002 52),(R u15 Z2392 15),(R (R Z4035 u32 32) u96 96),(R u52 Z1002 52)⟩,⟨(R u85 Z1490 85),(R (R Z2853 u117 117) u120 120),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z186,(R u101 Z1934 101),Z3322,Z186⟩,⟨Z597,(R Z2221 u108 108),Z3794,Z597⟩,⟨(R u21 Z1085 21),(R Z2459 u64 64),Z4104,(R u21 Z1085 21)⟩,⟨(R Z1549 u96 96),(R u121 Z2942 121),(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩,⟨⟨Z462,Z2011,Z3458,Z462⟩,⟨(R u15 Z727 15),Z2333,Z3878,(R u15 Z727 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2636,Z4138,(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1749,(R (R (R Z3102 u108 108) u116 116) u122 122),Z1749,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u114 Z1755 114),(R u57 Z3112 57),(R u65 Z21 65)⟩,⟨Z472,(R u56 Z2031 56),Z3521,Z472⟩,⟨Z790,Z2343,Z3883,Z790⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2644 u116 116),Z4153,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z88,Z1801,Z3200,Z88⟩,⟨Z499,(R u121 Z2100 121),Z3651,Z499⟩,⟨(R u27 Z954 27),Z2375,Z3944,(R u27 Z954 27)⟩,⟨(R (R u27 Z1367 27) u59 59),(R u114 Z2797 114),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨Z158,(R (R Z1869 u108 108) u116 116),Z3263,Z158⟩,⟨Z542,Z2170,Z3722,Z542⟩,⟨(R Z1039 u116 116),Z2409,Z4048,(R Z1039 u116 116)⟩,⟨Z1517,(R (R u56 Z2883 56) u64 64),Z1517,Z1517⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1941 101),Z3333,(R Z298 u69 69)⟩,⟨(R Z615 u108 108),Z2299,Z3858,(R Z615 u108 108)⟩,⟨(R u85 Z1111 85),(R Z2487 u108 108),Z4113,(R u85 Z1111 85)⟩,⟨(R u15 Z1569 15),(R u121 Z3027 121),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1765,(R u121 Z3137 121),(R u1 Z39 1)⟩,⟨Z478,Z2050,Z3564,Z478⟩,⟨Z897,Z2356,(R (R Z3903 u32 32) u96 96),Z897⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 (R u52 Z2654 52) 56),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1814 u97 97),(R Z3210 u122 122),(R u65 Z116 65)⟩,⟨Z503,(R Z2112 u97 97),Z3661,Z503⟩,⟨Z972,Z2381,Z3954,Z972⟩,⟨Z1440,(R u56 Z2811 56),Z1440,Z1440⟩⟩,⟨⟨Z176,(R u101 Z1891 101),Z3302,Z176⟩,⟨Z566,(R (R Z2194 u44 44) u59 59),Z3758,Z566⟩,⟨(R u85 Z1060 85),Z2416,(R (R Z4069 u32 32) u96 96),(R u85 Z1060 85)⟩,⟨Z1533,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1972 37),Z3380,(R u65 Z434 65)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z2316 101),Z3863,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1156 85),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4121,(R u85 Z1156 85)⟩,⟨(R u15 Z1573 15),(R u121 Z3039 121),(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1782,(R Z3155 u117 117),(R u65 Z63 65)⟩,⟨Z488,Z2064,Z3572,Z488⟩,⟨(R u114 Z924 114),Z2366,Z3928,(R u114 Z924 114)⟩,⟨(R Z1336 u122 122),(R u56 (R u52 Z2665 52) 56),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z1825,(R (R Z3234 u59 59) u64 64),(R u65 Z128 65)⟩,⟨Z512,(R (R Z2141 u44 44) u58 58),Z3707,Z512⟩,⟨Z989,(R u15 Z2389 15),Z4027,Z989⟩,⟨(R u85 Z1475 85),Z2849,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z182,(R u37 Z1910 37),Z3318,Z182⟩,⟨(R (R Z588 u28 28) u44 44),(R Z2218 u108 108),Z3763,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),Z2439,(R (R Z4077 u32 32) u96 96),(R u21 Z1081 21)⟩,⟨Z1545,(R u121 Z2938 121),Z1545,Z1545⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1995 101),Z3434,(R u65 Z449 65)⟩,⟨Z718,Z2329,Z3874,Z718⟩,⟨Z1214,Z2594,Z4130,Z1214⟩,⟨Z1712,(R (R (R Z3099 u108 108) u116 116) u122 122),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1797,(R (R Z3181 u58 58) u64 64),(R u65 Z68 65)⟩,⟨Z495,(R u57 Z2076 57),Z3579,Z495⟩,⟨(R Z930 u81 81),Z2371,Z3933,(R Z930 u81 81)⟩,⟨(R Z1340 u122 122),Z2753,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z149,(R (R Z1865 u108 108) u116 116),Z3258,Z149⟩,⟨(R u27 Z528 27),(R (R Z2166 u108 108) u122 122),Z3713,(R u27 Z528 27)⟩,⟨Z1017,Z2394,Z4038,Z1017⟩,⟨Z1496,(R (R Z2855 u117 117) u120 120),Z1496,Z1496⟩⟩,⟨⟨Z187,(R u101 Z1936 101),Z3325,Z187⟩,⟨Z599,Z2222,Z3829,Z599⟩,⟨(R u85 Z1106 85),(R (R Z2460 u44 44) u64 64),Z4105,(R u85 Z1106 85)⟩,⟨(R Z1550 u96 96),(R u121 Z2943 121),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z463,Z2016,Z3495,Z463⟩,⟨(R u15 Z734 15),Z2335,Z3879,(R u15 Z734 15)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2639,Z4139,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u114 Z1750 114),(R (R (R Z3104 u108 108) u116 116) u122 122),(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

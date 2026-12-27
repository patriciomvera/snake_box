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
private def s2596659 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8523341883) (lf 1666398938913718322) (lf 123159664394326)) (node (lf 46731190542357) (lf 1679555) (lf 3227907) (lf 46731190542357)) (node (lf 6509830161) (lf 117112082825364) (lf 3375485) (lf 6509830161)) (node (lf 15906349229) (lf 140202833862871) (lf 14362632278) (lf 15906349229))) (node (node (lf 10000343173) (lf 1153025970560958624) (lf 2097398) (lf 16913358972)) (node (lf 117110136316053) (lf 14832738501) (lf 3522847) (lf 117110136316053)) (node (lf 811043) (lf 16846135515) (lf 13087408144) (lf 811043)) (node (lf 434227) (lf 1153045214564941984) (lf 116559507521576) (lf 434227))) (node (node (lf 22541666164743) (lf 13490495621) (lf 1711436586065690684) (lf 22541666164743)) (node (lf 5838659603) (lf 5436465225) (lf 3547567) (lf 5838659603)) (node (lf 6912548903) (lf 139103322218715) (lf 117657945423896) (lf 6912548903)) (node (lf 170428463464470) (lf 1071983720075411622) (lf 138550545711156) (lf 170428463464470))) (node (node (lf 110512261177481) (lf 127008023044231) (lf 141304358985967) (lf 110512261177481)) (node (lf 828750302635278484) (lf 6107603027) (lf 3359063) (lf 828750302635278484)) (node (lf 828755251310133384) (lf 53332690034775) (lf 123155772080156) (lf 828755251310133384)) (node (lf 68723570860085) (lf 8389500973) (lf 17047249022) (lf 68723570860085)))) (node (node (node (lf 1597573) (lf 17114325179) (lf 2023603) (lf 138552827412566)) (node (lf 46732801122309) (lf 1794255) (lf 3350935) (lf 46732801122309)) (node (lf 53328528744465) (lf 1540282755446358086) (lf 3506557) (lf 53328528744465)) (node (lf 7449600047) (lf 1144036915530088654) (lf 15436374118) (lf 7449600047))) (node (node (lf 13221666949) (lf 680003) (lf 2097336) (lf 13221666949)) (node (lf 117110136283269) (lf 1695823) (lf 3309867) (lf 117110136283269)) (node (lf 1859747) (lf 68725987057755) (lf 123154966773776) (lf 1859747)) (node (lf 1482805) (lf 15906414757) (lf 11275165736) (lf 1482805))) (node (node (lf 40134926082057) (lf 1630279) (lf 1153060609606910172) (lf 40134926082057)) (node (lf 118207768879239) (lf 53331750363153) (lf 3375433) (lf 118207768879239)) (node (lf 96218610196615) (lf 123709890928845) (lf 15771828248) (lf 96218610196615)) (node (lf 12416622745) (lf 843817) (lf 14227767363) (lf 12416622745))) (node (node (lf 3154255887) (lf 1646665) (lf 9445881521099733975230) (lf 3154255887)) (node (lf 1269787) (lf 14430150867) (lf 3539287) (lf 1269787)) (node (lf 1433773) (lf 6510338135) (lf 138548935098396) (lf 1433773)) (node (lf 12685107381) (lf 1957999) (lf 126457259802696) (lf 12685107381)))) (node (node (node (lf 1335443) (lf 12685025441) (lf 1859763) (lf 15772418144)) (node (lf 99516339626131) (lf 1679437) (lf 3547567) (lf 99516339626131)) (node (lf 123705863938193) (lf 1108007568553951430) (lf 3408255) (lf 123705863938193)) (node (lf 16040452263) (lf 1585320401457348688) (lf 16912449571) (lf 16040452263))) (node (node (lf 10134560903) (lf 1728707) (lf 8523833403) (lf 10134560903)) (node (lf 1237015) (lf 100949364644900102929432590) (lf 3424565) (lf 1237015)) (node (lf 10773096719422698307588) (lf 68725987057749) (lf 85772107743256) (lf 10773096719422698307588)) (node (lf 11363464594523139899412) (lf 129757540286628) (lf 13087703092) (lf 11363464594523139899412))) (node (node (lf 110512261111943) (lf 56630687883271) (lf 1153060608667254972) (lf 110512261111943)) (node (lf 18143619768341) (lf 123709085573265) (lf 3293515) (lf 18143619768341)) (node (lf 1384489) (lf 123709890863261) (lf 10940022812) (lf 1384489)) (node (lf 12416622745) (lf 909419) (lf 15033172035) (lf 12416622745))) (node (node (lf 10134659219) (lf 110514274869385) (lf 17249067233) (lf 10134659219)) (node (lf 10551960982613844508694) (lf 14430134419) (lf 3440993) (lf 10551960982613844508694)) (node (lf 1532079) (lf 69825364451415) (lf 12080021539) (lf 1532079)) (node (lf 16980091061) (lf 69826438291503) (lf 139651399532616) (lf 16980091061)))) (node (node (node (lf 2483101701) (lf 17248428193) (lf 2023655) (lf 15772467302)) (node (lf 99516339658901) (lf 7315497029) (lf 3424537) (lf 99516339658901)) (node (lf 15100813457) (lf 1108007568553853078) (lf 85771570872336) (lf 15100813457)) (node (lf 11879686313) (lf 1585320401457250336) (lf 98967321215016) (lf 11879686313))) (node (node (lf 11208417415) (lf 117111747322053) (lf 17114816731) (lf 11208417415)) (node (lf 5838675991) (lf 14966972615) (lf 3408183) (lf 5838675991)) (node (lf 12148056197) (lf 68725987057693) (lf 98966247473176) (lf 12148056197)) (node (lf 828761849185206420) (lf 61029808136231) (lf 123157382692916) (lf 828761849185206420))) (node (node (lf 110511187370117) (lf 113812943986823) (lf 1720444884832075838) (lf 110511187370117)) (node (lf 1261021641035644936) (lf 123709085524113) (lf 3391829) (lf 1261021641035644936)) (node (lf 101716168335497) (lf 139103053717661) (lf 13087506460) (lf 101716168335497)) (node (lf 12416524441) (lf 1958123) (lf 1597547) (lf 12416524441))) (node (node (lf 1220629) (lf 114362699792520) (lf 17249050849) (lf 1220629)) (node (lf 2214830097) (lf 1531270608053633044) (lf 3359091) (lf 2214830097)) (node (lf 7315234853) (lf 8523604055) (lf 13423108168) (lf 7315234853)) (node (lf 139100905971869) (lf 7449976913) (lf 14227955796) (lf 139100905971869))))) (node (node (node (node (lf 1106053) (lf 516143) (lf 2056439) (lf 126458199326806)) (node (lf 29138736029701) (lf 1794253) (lf 3252619) (lf 29138736029701)) (node (lf 18143888220177) (lf 990909030104334484) (lf 3391869) (lf 18143888220177)) (node (lf 15906218125) (lf 140202833862863) (lf 15033172003) (lf 15906218125))) (node (node (lf 11074084997) (lf 1153024871049330848) (lf 17181884600) (lf 17046683755)) (node (lf 99516339626117) (lf 15906480325) (lf 3227941) (lf 99516339626117)) (node (lf 1351843) (lf 16846151899) (lf 109960827043856) (lf 1351843)) (node (lf 12550840499) (lf 1153045214564843680) (lf 117659019165736) (lf 12550840499))) (node (node (lf 40133852209159) (lf 14295867589) (lf 1711436586065559612) (lf 40133852209159)) (node (lf 712727) (lf 6510223439) (lf 3178821) (lf 712727)) (node (lf 6912598055) (lf 123709890977949) (lf 123155503644696) (lf 6912598055)) (node (lf 170427658059798) (lf 1108012517094375590) (lf 139650057355316) (lf 170427658059798))) (node (node (lf 110512261243017) (lf 7896134315035445444742) (lf 141304358953199) (lf 110512261243017)) (node (lf 828746454143238280) (lf 5704933395) (lf 3408215) (lf 828746454143238280)) (node (lf 828759099802173576) (lf 69825498701915) (lf 126454307012636) (lf 828759099802173576)) (node (lf 33538661785629) (lf 16980484301) (lf 116561655005256) (lf 33538661785629)))) (node (node (node (lf 1204359) (lf 17114325167) (lf 2056403) (lf 139652339056726)) (node (lf 86321931657363) (lf 1794243) (lf 3416479) (lf 86321931657363)) (node (lf 88521223381137) (lf 1540282755446358038) (lf 3539325) (lf 88521223381137)) (node (lf 11879702695) (lf 1843297) (lf 1925155) (lf 11879702695))) (node (node (lf 13221798021) (lf 811075) (lf 2056315) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 6375989319) (lf 3326251) (lf 6641530511650192507012)) (node (lf 1351717) (lf 53332555816989) (lf 126453501706256) (lf 1351717)) (node (lf 1387141674136125476) (lf 15839543492) (lf 138549740404776) (lf 1387141674136125476))) (node (node (lf 92918464454791) (lf 47834058006599) (lf 1153060609606910140) (lf 92918464454791)) (node (lf 83573018345606) (lf 6510223377) (lf 3408201) (lf 83573018345606)) (node (lf 127005338443943) (lf 139103322218709) (lf 138548666662936) (lf 127005338443943)) (node (lf 1515701) (lf 6912811049) (lf 14228676692) (lf 1515701))) (node (node (lf 5301739535) (lf 4899528773) (lf 17249067261) (lf 5301739535)) (node (lf 3959660571) (lf 14698586323) (lf 3318163) (lf 3959660571)) (node (lf 1417379) (lf 69825498701903) (lf 139648446742556) (lf 1417379)) (node (lf 12685107357) (lf 8523735143) (lf 13422649416) (lf 12685107357)))) (node (node (node (lf 1597587) (lf 17248526513) (lf 1728691) (lf 138553498501216)) (node (lf 117108525670547) (lf 6241787981) (lf 3383707) (lf 117108525670547)) (node (lf 15100813469) (lf 999917328870719638) (lf 3441023) (lf 15100813469)) (node (lf 16040583343) (lf 12986944728738600452128) (lf 16912769148) (lf 16040583343))) (node (node (lf 11208302727) (lf 1859779) (lf 17114833147) (lf 11208302727)) (node (lf 1677910035) (lf 14027448519) (lf 3506485) (lf 1677910035)) (node (lf 99517145063557) (lf 53332555767837) (lf 10200834072) (lf 99517145063557)) (node (lf 1387141674136010772) (lf 1892455) (lf 109963242962996) (lf 1387141674136010772))) (node (node (lf 84122371432581) (lf 98531217785703672605851654) (lf 2089087) (lf 84122371432581)) (node (lf 18143619751945) (lf 123709085556937) (lf 3342667) (lf 18143619751945)) (node (lf 22542605918217) (lf 139103322218653) (lf 92369446043676) (lf 22542605918217)) (node (lf 12416524441) (lf 876643) (lf 15033983072) (lf 12416524441))) (node (node (lf 12013707411) (lf 114362699792580) (lf 2105599) (lf 12013707411)) (node (lf 10551960982613844475918) (lf 1744981) (lf 3490145) (lf 10551960982613844475918)) (node (lf 1925295) (lf 6376087639) (lf 12080930868) (lf 1925295)) (node (lf 12684992669) (lf 140203773452495) (lf 117661971955796) (lf 12684992669)))) (node (node (node (lf 4630585349) (lf 855787295642878112) (lf 2023639) (lf 138553901154406)) (node (lf 117108525703317) (lf 14027432133) (lf 3490073) (lf 117108525703317)) (node (lf 303139) (lf 6376104027) (lf 10939924496) (lf 303139)) (node (lf 11879686289) (lf 1585320401323032608) (lf 11274838056) (lf 11879686289))) (node (node (lf 13355901063) (lf 13758963909) (lf 9372081034554964132026) (lf 13355901063)) (node (lf 1677910023) (lf 16040714439) (lf 3424567) (lf 1677910023)) (node (lf 6641602578041397330052) (lf 68725718556749) (lf 13087473688) (lf 6641602578041397330052)) (node (lf 846776247694688404) (lf 127008828350631) (lf 126455917625396) (lf 846776247694688404))) (node (node (lf 110512261111941) (lf 127008023060679) (lf 1720444884831944766) (lf 110512261111941)) (node (lf 1261025489527685128) (lf 1008921229322190992) (lf 3424597) (lf 1261025489527685128)) (node (lf 101716168319113) (lf 139103053652125) (lf 109961632350236) (lf 101716168319113)) (node (lf 9224227824150620029082) (lf 1925347) (lf 16912449603) (lf 9224227824150620029082))) (node (node (lf 29138736029715) (lf 114362699776136) (lf 2105569) (lf 29138736029715)) (node (lf 6509830173) (lf 1531274456545656852) (lf 3391859) (lf 6509830173)) (node (lf 12685025453) (lf 123710025195735) (lf 14227767331) (lf 12685025453)) (node (lf 1564735) (lf 1007699) (lf 15772319828) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 8523341871) (lf 2023651) (lf 14362173526)) (node (lf 46732801155093) (lf 1925325) (lf 3293443) (lf 46732801155093)) (node (lf 53328528777241) (lf 120960574849172) (lf 3416479) (lf 53328528777241)) (node (lf 4228243495) (lf 140202699612375) (lf 15033720928) (lf 4228243495))) (node (node (lf 13221568645) (lf 565315) (lf 17181884600) (lf 17047576702)) (node (lf 117108525670533) (lf 15906611405) (lf 3309863) (lf 117108525670533)) (node (lf 1368227) (lf 1810525) (lf 116557896908816) (lf 1368227)) (node (lf 12148170899) (lf 1153045214430625952) (lf 123156577386536) (lf 12148170899))) (node (node (lf 22541666230281) (lf 14295801989) (lf 1711436585126035516) (lf 22541666230281)) (node (lf 5838659591) (lf 6510223437) (lf 3342661) (lf 5838659591)) (node (lf 6912532487) (lf 139103053766869) (lf 126454038577176) (lf 6912532487)) (node (lf 170428463366166) (lf 1108016365720617126) (lf 13422362691) (lf 170428463366166))) (node (node (lf 6198790635083801870468) (lf 8486430125394151096454) (lf 9445881521099734106334) (lf 6198790635083801870468)) (node (lf 828750302635278472) (lf 6107619411) (lf 3424599) (lf 828750302635278472)) (node (lf 828759099802157192) (lf 53332690001999) (lf 10469859356) (lf 828759099802157192)) (node (lf 68723570810925) (lf 16980484269) (lf 117661166649416) (lf 68723570810925)))) (node (node (node (lf 1335431) (lf 17248542897) (lf 2056371) (lf 126458870415456)) (node (lf 99516071190675) (lf 1925339) (lf 3449251) (lf 99516071190675)) (node (lf 10805813401) (lf 1540278906820018198) (lf 3359103) (lf 10805813401)) (node (lf 12819243183) (lf 53332690051105) (lf 1335403) (lf 12819243183))) (node (node (lf 7231862348606289805445) (lf 1614019) (lf 8523849851) (lf 7231862348606289805445)) (node (lf 7822122132367603810436) (lf 5302181903) (lf 3375413) (lf 7822122132367603810436)) (node (lf 29140078370853) (lf 68725718605909) (lf 138548129792016) (lf 29140078370853)) (node (lf 1387141674136125460) (lf 15839543460) (lf 139649252048936) (lf 1387141674136125460))) (node (node (lf 92919001325703) (lf 56630687899719) (lf 1153060609606779068) (lf 92919001325703)) (node (lf 117657878806662) (lf 123709085573321) (lf 3162443) (lf 117657878806662)) (node (lf 783718705347707014) (lf 123709890928797) (lf 139648178307096) (lf 783718705347707014)) (node (lf 101716973658265) (lf 598057) (lf 14362001475) (lf 101716973658265))) (node (node (lf 7674566190327676371080) (lf 40136939708425) (lf 141304359002337) (lf 7674566190327676371080)) (node (lf 6107144219) (lf 14295916691) (lf 3375457) (lf 6107144219)) (node (lf 1925293) (lf 6510338127) (lf 11274616867) (lf 1925293)) (node (lf 12685058221) (lf 8523735119) (lf 15772221512) (lf 12685058221)))) (node (node (node (lf 873787397950718084) (lf 17248526497) (lf 1126035161941164210) (lf 139653010145376)) (node (lf 117110136283283) (lf 7315529805) (lf 3375385) (lf 117110136283283)) (node (lf 10805780625) (lf 1108007568553951382) (lf 3506559) (lf 10805780625)) (node (lf 11879702697) (lf 1585320401457348640) (lf 17046683683) (lf 11879702697))) (node (node (lf 13355786375) (lf 1613893) (lf 16980599003) (lf 13355786375)) (node (lf 47830433718291) (lf 14966989007) (lf 3522869) (lf 47830433718291)) (node (lf 12148088997) (lf 68725987057741) (lf 10939990040) (lf 12148088997)) (node (lf 846777897163571364) (lf 6913024039) (lf 116560312827956) (lf 846777897163571364))) (node (node (lf 92918464454789) (lf 118211393167559) (lf 69827243532351) (lf 92918464454789)) (node (lf 10330320810210796666888) (lf 114912724066449) (lf 3359055) (lf 10330320810210796666888)) (node (lf 101716168335525) (lf 139103053717709) (lf 98966515908636) (lf 101716168335525)) (node (lf 1515689) (lf 1007723) (lf 15435874371) (lf 1515689))) (node (node (lf 14161191059) (lf 936859236700815496) (lf 17249050849) (lf 14161191059)) (node (lf 1318945) (lf 1531274456545771588) (lf 3514795) (lf 1318945)) (node (lf 1053944579064430754) (lf 69825364418639) (lf 1597603) (lf 1053944579064430754)) (node (lf 16980091053) (lf 1076488969238724782) (lf 123159530176596) (lf 16980091053)))) (node (node (node (lf 4630683653) (lf 1153025970829459632) (lf 17114783959) (lf 139653412798566)) (node (lf 99516071190661) (lf 14832771277) (lf 3522841) (lf 99516071190661)) (node (lf 319523) (lf 6376087635) (lf 92368640737296) (lf 319523)) (node (lf 11879653521) (lf 123710025212065) (lf 13087604776) (lf 11879653521))) (node (node (lf 13356032135) (lf 14295834821) (lf 2072701) (lf 13356032135)) (node (lf 47830433718279) (lf 16040845519) (lf 3506487) (lf 47830433718279)) (node (lf 1368103) (lf 68725718556701) (lf 109961363914776) (lf 1368103)) (node (lf 846777897163456660) (lf 1108016365720846534) (lf 12080472116) (lf 846777897163456660))) (node (node (lf 92919001391241) (lf 118210990497927) (lf 1720444884026638398) (lf 92919001391241)) (node (lf 1261025489527668744) (lf 1728595) (lf 3490133) (lf 1261025489527668744)) (node (lf 6789194545579406164104) (lf 9298167940976811278492) (lf 116558702215196) (lf 6789194545579406164104)) (node (lf 1548349) (lf 1941613) (lf 16913031292) (lf 1548349))) (node (node (lf 46732801122323) (lf 12175328519692063703106) (lf 3162371) (lf 46732801122323)) (node (lf 2214797329) (lf 120960574963908) (lf 3252619) (lf 2214797329)) (node (lf 15906250925) (lf 140202833862875) (lf 14228414548) (lf 15906250925)) (node (lf 516155) (lf 1007667) (lf 138552693194836) (lf 516155))))) (node (node (node (node (lf 1335429) (lf 1040447) (lf 2023635) (lf 15772336214)) (node (lf 46732801187861) (lf 1695939) (lf 3326211) (lf 46732801187861)) (node (lf 53328528777233) (lf 1761367) (lf 3441021) (lf 53328528777233)) (node (lf 7449468967) (lf 1144037465621479630) (lf 15435874339) (lf 7449468967))) (node (node (lf 11074183301) (lf 581699) (lf 2015416) (lf 139654889193596)) (node (lf 117110136348821) (lf 15906480269) (lf 3244331) (lf 117110136348821)) (node (lf 1466531) (lf 53332555817045) (lf 117657408552976) (lf 1466531)) (node (lf 837768498751226002) (lf 1892579) (lf 126455112319016) (lf 837768498751226002))) (node (node (lf 40133852274697) (lf 7822338331541218279556) (lf 141304224653501) (lf 40133852274697)) (node (lf 118207768879251) (lf 6510223433) (lf 3227975) (lf 118207768879251)) (node (lf 88859811084653856798556166) (lf 121510733455517) (lf 10201423896) (lf 88859811084653856798556166)) (node (lf 12416622761) (lf 843849) (lf 13423370312) (lf 12416622761))) (node (node (lf 918828892453707908) (lf 8486466157489704943750) (lf 9445881521099734106302) (lf 918828892453707908)) (node (lf 828750302635262088) (lf 5839151123) (lf 3490135) (lf 828750302635262088)) (node (lf 10994736881380318609442) (lf 69825498701911) (lf 15771861020) (lf 10994736881380318609442)) (node (lf 68723570810909) (lf 1135037413930401964) (lf 123158724870216) (lf 68723570810909)))) (node (node (node (lf 1597575) (lf 12685090977) (lf 1859795) (lf 15033262176)) (node (lf 117108257235091) (lf 1053962173398220994) (lf 3514795) (lf 117108257235091)) (node (lf 10805813393) (lf 1540282755446259734) (lf 3383707) (lf 10805813393)) (node (lf 12819226791) (lf 53332689952801) (lf 1925283) (lf 12819226791))) (node (node (lf 4765048839) (lf 1630403) (lf 8523833435) (lf 4765048839)) (node (lf 7822230220957683957892) (lf 7449731087) (lf 3391797) (lf 7822230220957683957892)) (node (lf 29139809902597) (lf 53332555767885) (lf 139647641436176) (lf 29139809902597)) (node (lf 1387137825643986964) (lf 15168209060) (lf 12080144436) (lf 1387137825643986964))) (node (node (lf 110511187370119) (lf 56630687948871) (lf 1139548160517701820) (lf 110511187370119)) (node (lf 1253401) (lf 114912858284177) (lf 3244363) (lf 1253401)) (node (lf 1035923583015338118) (lf 139103322218701) (lf 10469269532) (lf 1035923583015338118)) (node (lf 12416622761) (lf 893035) (lf 14362894422) (lf 12416622761))) (node (node (lf 7674638256168252850312) (lf 12101424440460528091144) (lf 17249067261) (lf 7674638256168252850312)) (node (lf 119857237680274) (lf 14698602707) (lf 3408225) (lf 119857237680274)) (node (lf 1433763) (lf 8523620447) (lf 11275624488) (lf 1433763)) (node (lf 12685058205) (lf 8523735087) (lf 138551887888456) (lf 12685058205)))) (node (node (node (lf 1409359877) (lf 17248493729) (lf 2089207) (lf 15435915366)) (node (lf 86321931657349) (lf 6241755205) (lf 3408153) (lf 86321931657349)) (node (lf 15100813465) (lf 1108003719927611542) (lf 3539327) (lf 15100813465)) (node (lf 11879702673) (lf 12986944728738600452128) (lf 17046986878) (lf 11879702673))) (node (node (lf 10134610055) (lf 11953832472922519257092) (lf 16980598971) (lf 10134610055)) (node (lf 204823) (lf 16040730831) (lf 3359031) (lf 204823)) (node (lf 11342749829) (lf 53332555702301) (lf 92369177608216) (lf 11342749829)) (node (lf 846777897163571348) (lf 6912794663) (lf 117659824472116) (lf 846777897163571348))) (node (node (lf 92919001325701) (lf 127007486189767) (lf 1720444884832075870) (lf 92919001325701)) (node (lf 1261025489527685140) (lf 123709085556881) (lf 3375445) (lf 1261025489527685140)) (node (lf 92919941079177) (lf 121510330736797) (lf 10469531676) (lf 92919941079177)) (node (lf 1515673) (lf 1941739) (lf 15436636262) (lf 1515673))) (node (node (lf 12013723795) (lf 110514207752328) (lf 2105597) (lf 12013723795)) (node (lf 2214830105) (lf 1531274456545771540) (lf 3539297) (lf 2214830105)) (node (lf 4094009381) (lf 6376054863) (lf 13422362659) (lf 4094009381)) (node (lf 16980091037) (lf 1144045712696787118) (lf 126458065109076) (lf 16980091037)))) (node (node (node (lf 4630814725) (lf 1153025970829459616) (lf 16577781975) (lf 16912449643)) (node (lf 117108257235077) (lf 15906513101) (lf 3490079) (lf 117108257235077)) (node (lf 417827) (lf 14967087323) (lf 98965710602256) (lf 417827)) (node (lf 1466419) (lf 1153045214564942032) (lf 109962437656616) (lf 1466419))) (node (node (lf 1122313) (lf 117111478853765) (lf 1711436586065690716) (lf 1122313)) (node (lf 5838675991) (lf 1712209) (lf 3522871) (lf 5838675991)) (node (lf 2751782919) (lf 123709890978005) (lf 116558433779736) (lf 2751782919)) (node (lf 170428463464486) (lf 1108016365720846502) (lf 15772057652) (lf 170428463464486))) (node (node (lf 110511187435657) (lf 127008023109831) (lf 14093884496544365527102) (lf 110511187435657)) (node (lf 101715631349911) (lf 5839167571) (lf 3539285) (lf 101715631349911)) (node (lf 828759099802173604) (lf 1826911) (lf 117658213859356) (lf 828759099802173604)) (node (lf 33539064504349) (lf 8389501005) (lf 17046683715) (lf 33539064504349))) (node (node (lf 29139004497941) (lf 1695949) (lf 3187075) (lf 29139004497941)) (node (lf 6509830169) (lf 120960574963860) (lf 3449251) (lf 6509830169)) (node (lf 15906218149) (lf 123710025162959) (lf 14362001443) (lf 15906218149)) (node (lf 8523341883) (lf 679987) (lf 139652204838996) (lf 8523341883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13c2314c24d0611 0xe5424cc49909fe 0x13c6042833101ae 0x18ae05181330379) (w 0x81c316c42d08b5 0x18c616f830a8c5f 0x826104820b02e9 0xc3a319c3fb08b5)) (q (w 0x2140d6463586d2 0x7240db46378342 0x143c270463983de 0x18f628784b68c77) (w 0x68406b81c1092a 0x18ba320c0850c7f 0x1414281464386de 0x10fc323c4ef0c8b))) (q (q (w 0x2fc06b4649872a 0x19361f584588c97 0xc2c327c63b0929 0x702023c04701b6) (w 0x144c25e845b07fa 0x1394273848d091e 0x194e1ff830a8ca3 0xbfc01480930029)) (q (w 0x6840e0465585fa 0xb7c17b46578186 0xc5420f82648cb3 0x143c286465b8626) (w 0xc2a32fc5010cbb 0xb7c06183790ca2 0xc4c20383188cc3 0xc661bf82550627)))) (q (q (q (w 0x198e054823f0601 0x18d2332c07f0359 0x63c0a746358172 0x19a60e784268ccf) (w 0x19ae23b847b0c25 0x1132336c1d301c9 0x10a2337c43308de 0x764214467183a2)) (q (w 0x138428784d68ce7 0x11cc23b86268ceb 0x19e60eb84288cef 0x143433dc50f09d9) (w 0x100233fc3990cfb 0x108227cc49309f2 0x13fc258468188d6 0x1a1631e84ac8d07))) (q (q (w 0x13bc343c50509b1 0x1a2e33d84e08d13 0x96c1e1468d8726 0x13ce27a84f28d1f) (w 0x13bc1cb4691872e 0x122c25781ae8d27 0x75c0ea85368d2b 0x1a6627f84da8d2f)) (q (w 0xc2434dc3fb08ad 0x1a7e11c82fc8d3b 0x1572350c4330895 0x6da351c5550142) (w 0x6640ba46a58812 0x1aa611c83048d4f 0x182a355c1a1035d 0x16ca356c4170836))))) (q (q (q (q (w 0x1342357c5e30142 0x59c13e84a909d6 0x1ace20d84248d63 0x1a7235ac1a5036d) (w 0x1132156c2ad055e 0x122425542af83e2 0x43433644ab82ce 0xbfa336c55d0b42)) (q (w 0x10dc0ba469d85d2 0xe5c33e862e886f 0x26404d85b48d6f 0xd6417f46a38d46) (w 0xd1c1ab828e8d73 0x9dc14d82788d77 0x1af628284ae8537 0x137235fc4f50965))) (q (q (w 0x11ac21146c189ea 0x48c09281608d87 0x12a625481668d8b 0xa3a363c4170849) (w 0xc2a364c31f0542 0x138428686338c66 0x39a365c4ed0926 0x69a366c10d0132)) (q (w 0x7540e5814d02e2 0x91400a41a7824a 0xa3c190841500ee 0x49417f83010542) (w 0x9c1d746cf8bda 0x1b3c03880150052 0x1b3e17481250cb6 0x6b4341c6830a0d)))) (q (q (q (w 0x1fc19c81e70886 0x195635d86548da3 0xeaa341c6830885 0xc7c14782a50542) (w 0x90c14746bb8bda 0x5403984150646 0x1aec17f82fd0052 0x98c2f182e90d9e)) (q (w 0x49420c822f0bda 0x110a35dc3bb007a 0x29418246cf8672 0xa3c00a83570472) (w 0x1b4e32a82eb05da 0xc0236ac3570d51 0xf741d646d7847a 0x1b6e02f80e48db3))) (q (q (w 0x1b2618086c905fd 0x86a36ec29f0755 0x17fa36fc18f0316 0x1b2432d46e188e6) (w 0x106434b84268cb7 0x1b8e04b80e68d93 0xeba372c2a307cd 0x1ba609586e7847a)) (q (w 0x79c19c86830355 0x11cc216854c8dd7 0x14e40d086e90dd6 0x1ba423b854a8dd3) (w 0x1bb60e584268dd3 0x14c437686e90841 0x106411782570da6 0x15241dd803d024a)))))) (q (q (q (q (q (w 0x1bbe23b84208dd3 0xc5401480710029 0xc8419182fd05fe 0x1cc32d46f185d2) (w 0x69e17481a700ee 0x53423981710875 0xba432a465b824a 0xf4092822f04c6)) (q (w 0x1ba41e6853c8de7 0x1ba620c84270d2e 0x144c37ac4ff09c9 0x119237cc3090def) (w 0x13fc25d46fb8866 0x116c0df84bb8a26 0x1bf606181c289ff 0x1436249850d0c85))) (q (q (w 0xeaa37fc4fd0901 0x5fc1f34701846a 0x592381c3ab075e 0x1c161f3817d02fe) (w 0x9f400086ff099d 0x122c28184428dff 0x1c2632384428e0f 0x12dc0e1470b8736)) (q (w 0x914381470d8926 0x15602a81648e1f 0x6fa388c36f0731 0x19f422d41bf8342) (w 0x121e24484868e27 0x5941d7817d0dc9 0x12260e78135075a 0x109a372c1d50e09)))) (q (q (q (w 0x1c5e1d7871582aa 0xeb238cc6e50546 0x1c562a487190e2a 0xbd41fd86d9087d) (w 0x132c24584d90a06 0x1c5401f815704de 0x14fc2a583310492 0x55c11a871682af)) (q (w 0x10fc286850082af 0xb1c0ab44cb87ba 0x55e37483bb0832 0xf426cc1250299) (w 0x1b6628886428a1b 0x1c5628a84f30721 0x14da38bc64306de 0x11dc0ab8719879a))) (q (q (w 0x1c0638082f482af 0xe4421f83f908ad 0x123427685010a26 0xc2427084e50926) (w 0x152c1b3842d0662 0xb7c23984770a9a 0x1c6e27a84e689cb 0x130c11b471d897a)) (q (w 0x9f4266847f88fe 0x5404886b48987 0x13942a044cd8c56 0x14fc0ab853d04b6) (w 0xbda0abc2490dd2 0x13fa272c333010e 0x13fe216836f040e 0x55c315c4190841))))) (q (q (q (q (w 0x1ad6344839482af 0x10fa374c1d50851 0xbdc26d848d0a0e 0x1c8616f83088e3f) (w 0xe52384c7090729 0x1c8e07f86350d16 0x1c9624984e10c69 0xc3c38ec71d0385)) (q (w 0xd9c393c0bf0342 0x1276248849c8e53 0xe62395c1a109fd 0x2042aa472d8596) (w 0x1a6634c85068e5f 0xf7411a843f05f6 0xbda398c3ad075e 0x141c26e844307f6))) (q (q (w 0x12c4259848d091e 0x120c24080008963 0x123426d82f68903 0x110c0d6850707fe) (w 0x11406d44838962 0xa6614c843e891b 0x1aaa25fc491097d 0x132c1d544db810a)) (q (w 0x1c5a26ec331085a 0x141e19885b3058e 0x136c248c4910969 0x1cc417d812b09be) (w 0xcc42168507010a 0x96c1dd84dd046a 0xa8c12344b582ae 0x12241d683af004a)))) (q (q (q (w 0x5c40a64489826a 0x69414184150876 0xac00a824705e2 0x49411783ab075a) (w 0xcc42654171807a 0xa140b84283885a 0xeb40158135048e 0x114c25a82830756)) (q (w 0xbcc1dd8419045e 0x16b20b8c43d04b6 0xa162f88283879a 0x12c40d6443b88e6) (w 0x109a25ac3fd0963 0x5c421d84cb83aa 0x5c6315825b0832 0x9f20b3c4a702cd))) (q (q (w 0x7bc266443b899e 0x13360f48174894f 0xeb41d782a30dc9 0x556213815502b2) (w 0x133e2578505092d 0x106426ec6770841 0x1aae23b862a8a0f 0x6ba372c419084d)) (q (w 0x81c3204717810a 0x7542114641816e 0x1cba39ac4770e67 0x3fc320472f810a) (w 0xb1c16585228e6f 0x1cd620c87348e73 0x1662388c0ff0e21 0x72c39b873b879a))))))) (q (q (q (q (q (q (w 0x141c20c84770846 0x1cd639a815702e2 0x108c0e587370b65 0x2dc0e2473d88ee) (w 0x106439a873c838b 0x55c0b8850704b6 0x1cf634384968e6b 0x1884179822f0911)) (q (w 0x170432085068913 0x96c1dd848901fe 0x71610381c48913 0x1224320c3cd0b55) (w 0x5c439a825b0bde 0x1b7c0a6417182ae 0x4142b481ef094e 0x15a2244c12501ea))) (q (q (w 0x1e404081b703de 0x67c0e5848901ae 0x123c24a84bd0386 0xc3427084e70926) (w 0x4f4124822f017e 0x18240ab82df007a 0x18ec256419f82e2 0xb7c05f84db061a)) (q (w 0x423f847c8913 0x11fe124848888fb 0x8d417c872509ad 0xb7c1dd8249075e) (w 0x170423f812b010a 0x55c0b88609033e 0x11fe38e830c833f 0x1c8a244c0bf0342)))) (q (q (q (w 0x1cf406b448f86d2 0x92424744a785ee 0x1cac305448f8662 0x18ac247813d08e6) (w 0x1bb2273c15702e2 0x139c2db86df8832 0x55c0b8819f091e 0x67e05d80da82e3)) (q (w 0x1064210847702e1 0x123e26781ae82e3 0x182a273c1a10385 0xffc0e1472386d2) (w 0x9141d74725861a 0x12dc27087248e6b 0x96c1e685e2896f 0x1ca437044e18be6))) (q (q (w 0x16d40ab813d0492 0x13840b8862b0dbe 0x17ec0aa44e182e2 0xeec20c84e10b42) (w 0x154a0aac6ab02e2 0x5340b98655079a 0xf4092822f03aa 0x1b440ea8640829b)) (q (w 0x196a0a6c1a1029a 0x7540d384150de2 0x536174814c82e7 0x10b420a8621034d) (w 0x1aec213814d0856 0x8bc12d825f05d2 0x55c1dd803d0832 0x5360aa86ab02e2))))) (q (q (q (q (w 0x53439587290c11 0x92409e81570d56 0x8bc3698262829b 0x110a0b8c03d024a) (w 0x12bc28181ad07fa 0x96c37941a78916 0x1afc0d6417182e2 0xcd437f44e18936)) (q (w 0x36c1cd80830086 0xb1c2f8404381ae 0x182c277825b0736 0xfec25784890916) (w 0x1fc0f386d1035a 0xe6a245c1a10492 0x2fc16384b70cf6 0x97c12b860b0be2))) (q (q (w 0x924245856b02e2 0x18940aa8157027a 0x125427680428917 0xb1c17384b70926) (w 0x182c2f88489017e 0x5c4154825f04ae 0x122c19c83290ad6 0x5540ab813d0492)) (q (w 0x18942ef85950c46 0x9bc06981ae8087 0x1c0c1d682350256 0x1324280843f07ba) (w 0xe3425b8493095a 0x1c9c05f82c707f6 0x95c30585f10912 0x15ac0b8827f04be)))) (q (q (q (w 0x19dc3128043020a 0x9240a681a108e6 0x1aac0ab83bb027a 0x1a2c1cc404382aa) (w 0x5361b380d3861e 0x9ea11ac2450609 0x8f417e426f847a 0xb1c07f814c8553)) (q (w 0x16dc05f84730b86 0x55c12480430b66 0x18ac12b825f0dbe 0x10c2df8172829b) (w 0x49413182e9084e 0x1b7c35583bb045e 0xf40aa814d0842 0xafc13741738832))) (q (q (w 0x13b406d839b007e 0x143c0828339092a 0x2fc0b884b70aaa 0x10c2db85c10b7e) (w 0x1aac0ab8249027a 0x96c0a684210dbe 0x75c0aa841902e6 0x34a021c419084e)) (q (w 0x81c330414d858e 0x55e0eb842682ab 0x76421341718832 0x79c04384b082e7) (w 0x79c07d8708871b 0xf840f284408777 0x122e34583908913 0x124e0ec806301cd)))))) (q (q (q (q (q (w 0x1332257c1d1084d 0x1a140d644b183da 0x10c23d8614896f 0xa8c1d644c98c56) (w 0x17c2281c3af099b 0x11ec3154655879a 0x1986011827a8cb7 0x132631584730991)) (q (w 0x120a1c6c33d0719 0x110a33dc1e7067a 0xcf432c86bb8d32 0x12c235fc1e7010e) (w 0x1b4e110821f032e 0x1bc6040833d0cb1 0x87c111819b0411 0xcf435d82f68de7))) (q (q (w 0xfac22b46bb885a 0x1c9e19e82f68e4b 0x3ae07580ed0d61 0x3b620c83a70785) (w 0xbda394c47b0d65 0x12c233ac6310cea 0x5d2258c1f10c42 0x1aea0f5c1eb03e6)) (q (w 0x106421140818102 0x1cfe089822283e7 0x3923a0c2bb07ed 0xde431747438066) (w 0x1d1619e84428c5f 0xd3c3a3c2d30749 0x1a603480ea8e93 0x3ae072802101c1)))) (q (q (q (w 0x18c23a5c18b0441 0x8c0de474d8dee 0xfac2fb40238042 0x17dc16f86028e9f) (w 0xde43a6862e8ea3 0x284180474d8186 0x1d5620881b48ea7 0x1d4a208c4110371)) (q (w 0x121c000475385d2 0x1d5e1c08312890f 0x33600280030199 0x1aea37bc6f70615) (w 0xd2c17f46bb85be 0x19d616f86748eb3 0x99a250c4c10941 0xf641fa4267845e))) (q (q (w 0x996117826487eb 0x91a131c22f04c5 0x4940a74247845a 0xfde1ec83f6829f) (w 0x4ea1f3c3d707cd 0x494333413b8246 0x199e20d84208983 0x1d023adc41b084d)) (q (w 0x26431c474187b2 0x51e08e81468c73 0x94a11bc225046d 0x46c0984253844e) (w 0x1b360e486cc8263 0x19ea382c3d70e09 0xdd4156467b810e 0xeee19c83ba855b))))) (q (q (q (q (w 0x9f2000c4850001 0x134c13e448589a2 0xac626a82b084fb 0xac2200c4fb0801) (w 0x141420042b18a1e 0x126e27a849a8803 0x128a24fc4f5093d 0x13f426344a389fa)) (q (w 0x62758000898f 0x52242c4eb0909 0x8c400a4287850e 0x8b611680148463) (w 0x52268c5d90029 0x8cc00a422f845e 0xa0614080148467 0x52145c28b0029))) (q (q (w 0x171c00a44d38b3a 0x13ae2e5801489ab 0x5227ac5dd0029 0x173c00a44fb8bc2) (w 0x14162eb801489fb 0x52287c53b0029 0x16c400a453b8ba6 0x148629080148b3b)) (q (w 0xa3a00ac5590029 0x15d414740138026 0x26004828e8ab3 0x1562007c00f051d) (w 0x1634268428f8b1e 0x8ce094823289a3 0x1352269c56f09a5 0x15f427544d58af2)))) (q (q (q (w 0x13d62c984f489d7 0x13f227dc59709f5 0x162428244fd8b02 0x143e29a850e8a0b) (w 0x167229dc5850a75 0x146c29045598ae6 0x562a880148a37 0x145c290c4bf0381)) (q (w 0x684103862f0aeb 0x6940dc458d8186 0xfac2dd458f826a 0x3c403480f28b3b) (w 0x882034c0f300d6 0xb8437f406b8416 0x5f421b40f385c6 0x120a170c451089a))) (q (q (w 0x10cc23442e3896a 0x2ce0598480886f 0x120616182c504f9 0x10da241c40b062d) (w 0x66c03344b5883a 0x81c1b7845c80cf 0x16c6152844c8337 0x70a2e3c3550d3d)) (q (w 0x3c27d45cb827e 0xe6a2e7c6250012 0x80422d45d3858a 0x67e020819e8403) (w 0x702059c0bb0165 0xcc41cd445b816e 0x176606882f68baf 0x7c40dd840d0899)))))))) (q (q (q (q (q (q (q (w 0xf541e884568377 0x17760a981c287a3 0x12c60f885930961 0xd722f0c43108b1) (w 0x8ba150c3010542 0x3c27e462f8026 0x1bfe30380130012 0x190a3aec0950dad)) (q (w 0x7160e2875f8976 0x1d861b583630909 0x173e31280130b9d 0x35625e849b01a9) (w 0x6d2350c46b0d41 0xe623b1c1270246 0x7bc3b147658932 0x97431745518aa2))) (q (q (w 0x254117462f84aa 0x198e17486628ecf 0xf0c1de819109b1 0x9e414d82da89b3) (w 0x1dae04a83008ed3 0x1a261ca868905ed 0x1bec0c9c19307e9 0x16c435043f5896a)) (q (w 0x16c61788230896b 0x19f61ca867d08ad 0xfda350c42d08ad 0x5140e142b7856e) (w 0x12a40b380010166 0xef426483be8167 0x1db620b84530993 0x167a3b7c2c70721)))) (q (q (q (w 0xb341d1477180be 0x1dd623a84248ee7 0x39a3bbc4710d8d 0x134a3bcc059013a) (w 0x11cc363477b804a 0xe54345830a8d8f 0xdbc21683ba8d17 0x10b438385108777)) (q (w 0x1df619c81e70c5a 0x8c23bfc4770849 0x9340694781809e 0x11761f5845c8f07) (w 0x39a3c2c4770851 0x1a2a3c3c0e10062 0x1e2e384878987f6 0xc0a3c6c405075d))) (q (q (w 0x1034209844f0752 0x10c1df43a9836e 0xe9c1d54043877a 0x113e1748316881b) (w 0x19ba3c7c23d0609 0xe52337c1f706b2 0xe9c02147138e26 0xfb422b47918832)) (q (w 0x92c15682b08f27 0x92e32e863b07da 0x10da156c2e905f9 0x11cc23442b1882e) (w 0x1e5e172868a8f2b 0xbda194c32906c2 0xc3218dc31b063a 0x6840d6431d817e))))) (q (q (q (q (w 0xbf401482fe8f33 0x128410380f08f37 0x3c6321836f0a2e 0xe6a250c0570dc5) (w 0x1fc06b46e3820a 0x1e7e23d84208f3b 0x176a3d0c3e90f21 0x11dc15747a388ee)) (q (w 0xda407d868a855f 0x8fc18247a58186 0x43407047a7814a 0x1eae20f83168f53) (w 0x11423d6c17f0275 0x7dc22647af83ee 0x4d40e381bc8f63 0x10cc0fa844a8f67))) (q (q (w 0x148427441f587ca 0x1ed61d386e68a43 0x11ac3dbc4170841 0xb4616883a28f73) (w 0x1eee18a82b9062d 0x116a3dec1cb036d 0x75c359445b8342 0xac623582b08f7f)) (q (w 0x1ea2150c2a105fd 0x11ec21447a983ae 0x10823e1c1d70f83 0x10023e2c41708e2) (w 0x81c22d47c78342 0x17523e5c4bf0f93 0x7542cd83c90c56 0x1f3e23d87cd8852)))) (q (q (q (w 0x1f46188803b0629 0x1bba3e9c41b02ad 0x98407646ef8836 0xad4177800e8fab) (w 0x9e414d83170626 0xa6e01980390836 0x18aa177c039062d 0xadc13c47d788e6)) (q (w 0x11940c98468856f 0x11a60e584288327 0x1e8a3ecc23d0755 0x1f6e1b38725085a) (w 0x1f7602681d302c5 0x1cb23efc2e90b8d 0x1014373472d8212 0x100c20587d08fc3))) (q (q (w 0x1f8e11d82748fa3 0x5823f2c2ed05fd 0xf9a3f3c0e50072 0xbb436b41838306) (w 0x1fae1d383ae8fd3 0x11223f6c23d04e5 0x81c0e047ef8816 0x12be20d84ae8fe3)) (q (w 0x10820c0c18107cd 0x10b433d47f388ea 0x115c3d085d48cf7 0xc2438d85150fb6) (w 0x17441b38229044e 0x11cc2ef842d0f9e 0xc263e684770bb6 0xc26184875b0b99)))))) (q (q (q (q (q (w 0x10b40d084010db1 0x11cc0e585df0b5e 0x1f3c2e8822b0452 0x1362115c3090f9a) (w 0x96c20d80ed0536 0x8ac3d1429b874e 0x5040e2422b8f9a 0x16be0e584228613)) (q (w 0x1b5a2e6c35f0731 0xda41ca45df85d2 0x1e8e17482a88db3 0x103c1d787ad0755) (w 0x1f3604787e88f5b 0xbf23e7c04f01c9 0x2840dc47db8696 0x1fde03180e48feb))) (q (q (w 0x70a325c0850c95 0x4c27547f98ca6 0x1fee2fd800f0012 0xc4c18a82610b61) (w 0x68c0da45b1883e 0x65435347fd826a 0x139407d86b48d4f 0xac09d46b58666)) (q (w 0xcc4216867c8057 0x1f404484868fff 0x3c009850e9003 0x3a401c5490012) (w 0x702402c2cd05a6 0x18ec31e80bf0ca6 0x202607b879c900f 0x1b3e21681e70d9d)))) (q (q (q (w 0x202e16481010731 0x18c234fc3490d3d 0x195c06184bd0e36 0x77410f81fb06d2) (w 0x160c27f85908caf 0x11cc23d84770b2a 0x19f2406c11f023a 0x10b41f5880f86de)) (q (w 0x1a6e34d830a9023 0x10a206ec04501b9 0x4d4373481388ea 0x205e05f81c2902b) (w 0x1b9a38ec71d0615 0x2843d94819881e 0x206e23b84688f67 0x20562bd88150aed))) (q (q (w 0x15da40ec1d10d65 0x15b42c5829b079a 0xf242b6481f839e 0x207e40f8587039e) (w 0x91a410c4bb08b1 0x207c3ad48238546 0x1cc603c8730903f 0x1002271c4e30639)) (q (w 0x2096090811f05be 0x1bf2413c1cb0f81 0x1c9237ec11f023a 0x161c414c42d06ce) (w 0x20ae20b84190b2a 0x205e08f811d102d 0x115c39287a10b0d 0x10b41b38456905b))))) (q (q (q (q (w 0x20c623985ae905f 0xf1c41288150ad9 0x20ac2c385110792 0x10b437684050832) (w 0x207c2bf881b0b22 0x20c2376c8270b06 0x1bb42ca8815882e 0x1d76176875c8ddb)) (q (w 0x1ff60e381e90ff9 0x10a240dc6d70aed 0x20b240fc1d7101a 0x108c239859506ce) (w 0x160a412c1d51056 0x20960ea88250f82 0x206c41283cd0ad9 0x70c03c84bf0a2e))) (q (q (w 0x207c29980bf035e 0x47c08e840105ba 0x1bb42b881210236 0x1b6208ec6bd0af6) (w 0x105c265412181fe 0x1b6623984208997 0x10b42ca881b882e 0x12e437e411d823a)) (q (w 0x11cc211411d823a 0x207e0eb86c68b2b 0x1f0c08686570b05 0x21c406854f03ae) (w 0x46c08f81af0356 0x1af408e86ed0ae2 0x58a2c1c6fd0972 0x1a1440b4657833a)))) (q (q (q (w 0x1bb42b8811b09b6 0x160c299811d0d0b 0x160e19785d2823b 0x11dc34286790a65) (w 0x153a2e9c11d0b22 0x77403f844d06b2 0x47c20181ab035e 0x15ec37685710236)) (q (w 0x108408e85910ba6 0x14cc40b84b90d7a 0x4742c8847703ae 0x4742c884770852) (w 0x47615a83a48237 0xf242bb829b0b0d 0x15fc2c58151079a 0x7543ad411f8236))) (q (q (w 0x47c2b6811b0afe 0x47e19882e28237 0x60a15ac70d0959 0x11bc0fa4183854e) (w 0xa9e20b86c283eb 0x1e52021c4190085 0x10cc25a446f882e 0xfd620e83f4896b)) (q (w 0xf12125c3750495 0x12d21e0c3c1080a 0xb0412543c588d6 0xc9c197827c8497) (w 0xc9e08d847c8583 0x1fe2197c46d0df5 0x163a23ec63d0c76 0x193c31844b5812a))))))) (q (q (q (q (q (q (w 0x1a64393453381ae 0x153e1fe83ff0886 0xc2a2b6c0bf01b1 0x2a43b340b5816a) (w 0x9f419682f48153 0x15c608d8487064e 0x1a1c19d829905e9 0x60c01642998c8a)) (q (w 0x10440f882450762 0x28402b8133037a 0xd74181402d8392 0x4ce140828b045a) (w 0x10520c1c36f0e45 0x18ca1aec46308c2 0xec60618379040e 0x1a9c0ba814902b9))) (q (q (w 0xa84099828d009a 0x6e40938413034a 0x7c40f481ef026a 0x72405087b303da) (w 0x4741d0402d805a 0x4ce1fd8792823b 0xc4a0a4c67f0e49 0x115a0aec031006a)) (q (w 0xc2a0f4c42f06e2 0x1ac21b9c0b906e6 0xdc608d837106ea 0xa4e1cc82930729) (w 0x121a079c11b01e5 0x46c00044118236 0x104e08d84a88003 0x12aa034c11b00d1)))) (q (q (q (w 0x46c0b3442f8236 0x118608d86b082cf 0x2002059c11b0165 0x12940a3411b8236) (w 0x18c0b241478002 0x121e20382a888c7 0x129620b84190c39 0x9f2254c0bf0a65)) (q (w 0x7ac39f44ab8822 0x81441081be8aef 0x15721f8c14307e2 0xe322bdc08500fe) (w 0x9d21fec6bf07fa 0x15fe11f83050042 0x7060d080bf0381 0x17b41ed83d70fb1))) (q (q (w 0x10ec26382528b0f 0x39403880e684a7 0x131e0a081be8877 0x3622c5c42d0c99) (w 0xf84230458f810a 0x164605f847c87c3 0xeaa2e9c0bf061d 0x5b4015c3ad0056)) (q (w 0x1fc20b6c3db07ae 0x304185464d8162 0x12c421687448183 0xe43a144b183ba) (w 0xd2c174879a8c9f 0x17b61e385ec8cff 0xbba342c4090369 0x7540b6403d807a))))) (q (q (q (q (w 0x1a6621482ef8396 0x101c20486390541 0x1c02150c1570142 0xb7c41785110d0e) (w 0x10c30c83eb07ae 0x11cc31283db07b2 0x188423d86110662 0x17b21ebc69908ee)) (q (w 0x43404d816d0926 0xa842df86cf0ace 0xf5c28885fb0c8a 0xa343ad8607105e) (w 0x18641f584770c42 0xf6423d86110086 0x1a64239862507b6 0x9342c3416d8a92))) (q (q (w 0x144c37a80bf061e 0x11dc31083eb105e 0x5b4239862506ce 0xf6c1ec80430c32) (w 0xa3634c847b0c22 0xb7c3ff85d90c61 0x1bd414685fb0662 0x20bc28885130d0e)) (q (w 0xfac23b862106ce 0x11ec30880430c32 0x11cc31283db07b2 0x181a0b6c16d0d32) (w 0x5b6177816d0eb6 0x15d2146c09b01c1 0xbbe32882a18ca6 0x162a1ebc6f90e49)))) (q (q (q (w 0xd9c2e943d98976 0x1526216872487b7 0xd4e23c83530f5d 0xa32052c0a50469) (w 0xda435a4235821a 0x10405e80d8851b 0x6c13684c28083 0xc6c18680d90556)) (q (w 0xbdc17c82970c62 0x93c230401b85be 0xf541e984f884db 0x8062188200861b) (w 0x82218dc3e50275 0x5b40ba420982da 0xf960b6870e82eb 0x7aa218c16d0e05))) (q (q (w 0x5b436941eb82da 0x260b680088987 0xb8227cc16d0de5 0x5b400742e182da) (w 0x4e0b68012801f 0x1a9a2b3c16d0c5d 0x5b414d458782da 0x162e0b688048537)) (q (w 0x11820b6c16d0aed 0xb342e741fd83fa 0x7b4104457785a6 0x2400984d283db) (w 0x150c04285b88b7f 0x14c404385388ba7 0x4d43f545d98e5e 0x17ee05c88088bdb)))))) (q (q (q (q (q (w 0x99c15c82bb08c9 0x181e031827688cb 0x14f22dfc00f0b7d 0x161c0b246118172) (w 0x6aa30cc1350ffa 0x5dc098417982f2 0x1a1c27781208263 0x16ea090c33105ee)) (q (w 0x6ae39284570f42 0x6a22bc0ff0d15 0x12f4343849b0e36 0x43c10d401b8972) (w 0x15c02684f48437 0x189641183ac8c43 0xebc1d680291045 0x101420481b90c5f))) (q (q (w 0xb0c12780d28c73 0xcc425340d386ca 0xd96239861c8587 0x11dc15784030845) (w 0xeb411d8180855f 0x101434283af0ca7 0xf8234cc135084e 0x204c34c43e187be)) (q (w 0xd0c1a880128d33 0x115e1b484568d4f 0x10c20c3c18708b1 0x4d434246b1848e) (w 0x1afe12c800e8d6b 0x9dc13d82b304cd 0xf061f483c084cf 0x1b92361c03b09e9)))) (q (q (q (w 0x128427a46d383b2 0x4dc120878c8943 0x1bb626780d68483 0x5940b0818b029d) (w 0xcec1968460829f 0xb1c245862882c3 0x20bc1fc871e8317 0xe4419882df085a)) (q (w 0x135c343865d09de 0xd9c19882df05ee 0x122e165839a87f3 0xb7c09044d78212) (w 0x77431b4121810a 0x4340f582228c53 0x1be61b4818a8de7 0x12ae128824f0955))) (q (q (w 0x18c21e0c2490781 0x94423f45218a42 0x46c1604145828a 0x1d043c842c185ea) (w 0x1bee24a80d688ff 0x66a1c9c1010725 0x1bde1b380c30dee 0x13a422684910c51)) (q (w 0xb7c33a830b064a 0x3140a246fd810a 0x6360c682e0828b 0x822290c2070a41) (w 0xaf421b41f583ea 0x123221bc43308ce 0x3fc29944678212 0x42406e448d8172))))) (q (q (q (q (w 0x92409e80ec81bb 0x14861bc85208a67 0x123604283690919 0x1c060d0801b0385) (w 0x12e406c85dd09b5 0xc342008495095a 0xf540ea85a90342 0x1bda1e9c08507a6)) (q (w 0x13721eac79107d2 0x15121f4c43d02aa 0x100623b84190cf2 0x100421483c90d2d) (w 0x1292200c47707d2 0x17761e484dd82aa 0xedc1da87c709c5 0x6c0e081c308aa))) (q (q (w 0x2fc04281a10dfa 0x7542ee85ad0b32 0x105c20182df0396 0x1e1426e84770456) (w 0x19e21dac3e90802 0x2fc1e943e988ee 0x1e1416f81cb0b7a 0xed61da83e90a8e)) (q (w 0xf4e0d080c30a41 0x30c164868d0c61 0x115608386888803 0xc6e1d5831b075d) (w 0xda434382cb0d25 0x138e01c83c289bb 0x1486362858702c5 0x74c2bc80630d89)))) (q (q (q (w 0x3c26a41d38a6a 0x18da2c3c0130012 0xf02098c4db0262 0xd6c22443c1827a) (w 0x12ec22e435b87c6 0xf242dd445d898e 0x1a3620d87748bbb 0xaba231c1d908c5)) (q (w 0x7643fb42af8396 0x3ce11480f28d27 0xc9a114c2e506e5 0x71c30c4225844a) (w 0xcf619e854e864f 0xf82129c22704a5 0x89c2554373879e 0x1a607c8068844f))) (q (q (w 0xea207cc0f30ae1 0x7e405381bd06b2 0xea60e7869883f3 0x15b21e7c0b908ad) (w 0x60c0c543e18092 0x18741e485ac88af 0x153e38684948957 0x16921c1c3830ee5)) (q (w 0xf2430e456d879a 0xe9c1f9876c8ae3 0x1a661e4860c8c33 0x6ba362c2a70be1) (w 0xbb435c46f78dda 0x126406b46b98126 0xda405c83990dfb 0xc12381c2c701fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c361228735004e 0x63610f818d0445 0x88e0ef81e30825 0x1a6a0a3c2e7028d) (w 0xf061ed847d0782 0x11f41858205028d 0x2fc115863b100e 0x18ec32e83c0828f)) (q (w 0x7ca1e0c367017e 0xbc18741f383aa 0x3c009822c805f 0x1c3e1228243051e) (w 0x2fc23e802f028d 0x145c1d8402f8c76 0x1d9406d41478e36 0x3fc1b48049058e))) (q (q (w 0xb9418543b18172 0x30617380c08e47 0x15322e5c0c50b95 0xbac17e472f83ae) (w 0x7d421b473f868a 0x5042a780d683eb 0x1e623a1c0bf0342 0x35a267c0d7099e)) (q (w 0x2fc082807f09c2 0x4143a144e18342 0x71c35a474380fe 0x8c40558302838f) (w 0xa3c0098009001e 0x1ec2181c3e30e1e 0x11f437d46b586b2 0x1d1620582fc8df7)))) (q (q (q (w 0xe7a0e3c1f1038d 0x1c40554767859a 0x1dd6169839e8edb 0xf8225bc4b70381) (w 0x100c3f9448f891e 0xc0c3f787da8f27 0x8c2181c34b0e1e 0xd6c0078795851e)) (q (w 0x1f6c35c80a50816 0x2961a5870f0606 0xc0e1a587930899 0xd6e1e683c90bd1) (w 0xd6c2cf83c70b4d 0x158c08285448d73 0xcde19b839a8f27 0x30c32882a10c65))) (q (q (w 0x3ec2a942a1840e 0x18ce3a2844c8737 0x1d8c2b94651847a 0xa861bc82a08e8b) (w 0x188a19bc2c5066d 0x1afc13a43d187a2 0xe5419584808d7f 0xfac0f444818732)) (q (w 0x1d8e05f879c83d3 0x1046041807b0821 0x15123cec061064d 0x7ec36547a18d56) (w 0x11f41db830e8d97 0x24118447d8c76 0x2f4128830e8f5f 0x2d617380b4817b))))) (q (q (q (q (w 0xb9e07387870ef5 0x35a187c70f05f9 0x79c384477b810a 0x10342b847098672) (w 0xefc28683bc8f63 0x63e0c7874a8a1b 0xfd23a5c4050861 0xf1c30143f588da)) (q (w 0x113410784288f67 0xd061a083a1086a 0xc4221ac2b90afd 0x1dca3e3c37f04aa) (w 0xed43fd477386fe 0x107419746ff8dfe 0xb461bf82d0865f 0xd023ecc4790f7d))) (q (q (w 0x32c18b437b86f6 0x159c3ec841b0fb7 0x9e23f7c47906f6 0x162c007837f02ba) (w 0xdec2b387ef0fe3 0x32c18c47ef88f2 0x8c2147c00d051e 0xa3c2b387ef0fe2)) (q (w 0xa3e23c837b0fb2 0x97416980310fc5 0x112420184828fc7 0xd3c12e87e307c6) (w 0x5dc034444988f2 0x1af424f87170c6e 0x6843e484b9097a 0x2dc10381bb0ab2)))) (q (q (q (w 0x13ac28d80150246 0xa0428784d109f6 0x44c1af80ad0892 0x1d24169839f0232) (w 0xa3c148834f0fbe 0x563ec822b08f2 0x32a034c0130012 0x79c27040ad8006)) (q (w 0x6ee270869682ef 0x5e06d801701ad 0x36e28f805f0b65 0xa3e11782310621) (w 0x87a0a6c24d0299 0x1c1210fc11303d6 0x68425b4025804a 0x49409483c2849b))) (q (q (w 0x49423f80ec8523 0xe04197444982de 0x11fe12183e6865f 0x16120e9c26903a5) (w 0x1b1c23d859709fe 0x106c3bf85930f7e 0x1602241c53503ae 0x120c25e84bf028e)) (q (w 0x442698141098e 0x81c0d0800d000e 0x14d40eb86c70b2e 0x74c1e384d4828f) (w 0x440068007028e 0x74e1a48746828f 0x120e2b981f10e89 0x20742cb86bb0b01)))))) (q (q (q (q (q (w 0x15f42a8847b0eee 0x6e403c85930fea 0x1d140ee8123024e 0x51c2b981c90906) (w 0x1d6c27e41b98a6a 0x12c4280865d105e 0x1614363859707d6 0x164c2a887450372)) (q (w 0x7243fa857d0906 0x49c00881470ae6 0x5bc091800d000e 0x81c22e41478a6a) (w 0x4a409185028373 0x120e1d683e708bb 0x199a24fc3c70a09 0x4a4093804306ba))) (q (q (w 0x10c148874105d2 0x10e20c816f0252 0x1124076861904c5 0x4424f8125001a) (w 0xc1c134800d000e 0x48c0b58482824f 0x10c123416b8252 0xf1c22e83af0b12)) (q (w 0x9a40948123000e 0x44003812709fa 0x7fc2f04043801a 0x91e1028372824f) (w 0x13f2131c65d0335 0x1b9c2be83b50cce 0x48c00680070022 0x5ac23b81238252)))) (q (q (q (w 0x1ba2021c0430af2 0x1f143a0429188f6 0x49420c80ed077e 0x10c2c2816f0252) (w 0x340038011093e 0x1c0918578800f 0x10c2c2816b08ea 0x361ef843e800f)) (q (w 0x32a008c0490b1d 0x8bc23d83170f7e 0x10e20d80070462 0xa1c0218453070d) (w 0x106c14780070516 0x17b42694043800e 0x8bc20e87da8093 0x10c27d80070462))) (q (q (w 0x1efc4014123819e 0xa2c14384730246 0x10c27d80070502 0x8cc21e84308087) (w 0x48e003822d0502 0x8cc091831b09e9 0x1c0a881a9045a 0x8c411682fc8247)) (q (w 0x18416d4125800e 0x8b4094c27304ee 0xa1c1458587045e 0x48c26980070502) (w 0xd3430380aa82d7 0x8bc116830102d6 0x134c0d485870462 0xa0414381250246))))) (q (q (q (q (w 0x10c2091c0070516 0x1bfc092c22d0466 0xa0414580430246 0x4a2021c007050e) (w 0x161c117822d0752 0x1c14082870516 0x1362021c0430ab2 0xf2428281238832)) (q (w 0x8bc119804309a6 0x1242824043800e 0x1c11683c7079a 0xcc437c40498086) (w 0xa04092412985be 0x2fc0a64125800e 0x127a0b7c0ff02d7 0x49602181250d56))) (q (q (w 0x10c2117c46d0681 0xfb435042318dba 0xa0604f83008467 0x276046809d09f9) (w 0x15e026805709f9 0x4c145c0090249 0xdf4147c2d30b16 0x11c41d0811d074a)) (q (w 0x173c12b84aa8637 0x109a12bc33f0692 0x4d42e143418d4a 0xe1e0e585c286bb) (w 0x16b41e486e50c39 0xd761ae83870753 0x9c11e87ad0551 0x95c3f643878f1e)))) (q (q (q (w 0x17c41c3833f0aee 0x182a12bc1a90506 0x8f43d842838cce 0x1244285844507ba) (w 0x16b403f81e70366 0x10c41d385708367 0xd5c21e85ad047a 0x153409581b30ad6)) (q (w 0x1d0c14141b3864a 0xd64315856b0c3a 0x16b40d986270cee 0x6ce12b86150a9a) (w 0x2fc12bc14109cd 0x16b40d986548507 0xefe0d0848e8367 0x6a40d983870509))) (q (q (w 0x6cc0eb83a88367 0xa16061814c8367 0x15aa0a6c3690299 0x1e404d81b103ce) (w 0x17c414487688363 0x13ec0a680ef0076 0x39c21d81010136 0x83410c81db0a5e)) (q (w 0x58c290819d0426 0x17c2077c0b10c2a 0x10ec07a814d0f9a 0x334077803909f6) (w 0x1d6c20184090d5a 0x1874058867302ae 0x3be30a81d90dca 0x6c419c86910965))))))) (q (q (q (q (q (q (w 0x19cc3ad86770306 0x45429782cb03b2 0x394071856b01ea 0x4ac0d080ef046a) (w 0x6cc3e1861503b2 0xb24061878281c7 0x17c435681830202 0x18c213875b0a5e)) (q (w 0x1b9430e80e300ba 0x6cc3e1861503b2 0xbfc03c86f681c7 0x5361e385f081df) (w 0x6c61ca847d09d9 0x6840d8832501dd 0x1ab425281830172 0x153407f84070836))) (q (q (w 0x1ba423d8615084e 0x38c0d9812b03aa 0x1c3a071c5ff06ba 0x16c418b831f0572) (w 0xc42077c41f05d2 0x6c620f83bd057a 0x6ce15d82bd0625 0x2215ec4e309b1)) (q (w 0x1daa164c357068e 0xaac129431385da 0xdec08e80a4862f 0x1db41a584790226) (w 0xd7617487590cfe 0x132211fc23f0501 0x186a140c3a7094a 0x1e2433e43a98792)))) (q (q (q (w 0x159c12a8008877b 0x111603885de87bb 0x11262dd83c90b31 0x101434f823d0861) (w 0x1ee42e0445d880e 0x120e37785c088fb 0x170c24182a10b6d 0x121c210447d88fa)) (q (w 0x121e00180aa8907 0xba4052835d0f75 0xa44224435d86f6 0x1560ce80548893) (w 0xeb41d782a30049 0x19740d54025826e 0x11f4216813789da 0xb2c09b83968547))) (q (q (w 0x4542aa851f0672 0x11f421680f5021a 0xcc416f8454826f 0x23c04585b50aaa) (w 0x36c02780790086 0x16cc07280eb01c2 0x11561658392811f 0x19d2247c0fb0d45)) (q (w 0x8e4033449f86ce 0xdc13a806f00da 0xe5c02182bf0076 0x16d4247809b013e) (w 0x10ec0738079093e 0xa8c22a851f01b6 0xd9c09b808f0162 0x11f42d9875b0b6e))))) (q (q (q (q (w 0x16d4351878e806f 0xdc19283310672 0x1fb201bc47d0b66 0x10e1518391057e) (w 0x19e16f8331079d 0x42423382cb0ec9 0x43403586f280db 0x2ec09f854e80d7)) (q (w 0x1fe2037c3ff033e 0xf242dd83db0a66 0x6aa047c0bf06ce 0x11f4216871b0a2a) (w 0x1e4020409f86ce 0xcd409982ff04a6 0x12fc0218517064a 0x16d416e82e50492))) (q (q (w 0x18c418583db011e 0x16ec1e08495013e 0x11f42de82690792 0x170c1b381d50b32) (w 0x75c29c80bf1036 0x16cc0ea873a8083 0xa6c2ee40418082 0xa8c1c882c70b66)) (q (w 0x206c2e181d50b32 0x16ea021c0410b6e 0x156401e83090faa 0xba434e879b0126) (w 0xcc419c85b50aaa 0xf620d847d064a 0x16dc01e836f0085 0x16640eb85390082)))) (q (q (q (w 0xf640d85c303aa 0x1bd41ed83b70ff1 0x145c28980bf097e 0xdc1b3882f0a72) (w 0x167420d83c70b6e 0x11f437284270b76 0xde01e881b0b86 0xd9c05f82ef0c59)) (q (w 0x16e432d8448807b 0x1cf432c4037806e 0xc8c20a404187c2 0x10e0388073062a) (w 0xc8407780770829 0xba402182ff0602 0x1ada021c3a7083e 0x103c218407186de))) (q (q (w 0x7d2039c6d7047a 0xe041fa4077883a 0x16602c8780811f 0x121a04fc2610f55) (w 0x10e40c940bb8016 0x3be216870881b7 0x16cc2ad80990a79 0x16ac0ec854a8267)) (q (w 0xf0c13887ea826f 0x10641d3815902b6 0x1d5c17880ca827f 0x56620e83810622) (w 0x56e2a0807f0abd 0x64e1d787350459 0x64e0c981390249 0x24604880a30249)))))) (q (q (q (q (q (w 0x28e2d083b50b45 0x21e1c680870679 0x67e19f83490b7d 0x49208cc11905a1) (w 0x6f409c81b7034a 0x6ae00382088273 0x62631681890d41 0xa020dbc4770f7d)) (q (w 0x72c39442098766 0x8be1be822e845b 0xc0a124c3490ee9 0x97c0d8425388ea) (w 0x21e0f380868363 0xc9a138c0bf0df5 0x4d4312428180c6 0x189a151c3a70bda))) (q (q (w 0x1bd418542d182aa 0x1c9433e851301a2 0x1992068c36707d6 0xe9c34742e583ce) (w 0x24c3f242ef883e 0xaac0c281fc8603 0xc740e081c30616 0x2fc0d0863d0c76)) (q (w 0xcb40a0831683fb 0x70c18e830b0676 0x18f431d82f70b96 0xb7c24b84950d0e) (w 0xaae04281a1017e 0x1f4418882d304c9 0x102c201827f073e 0x3614b800c84cb)))) (q (q (q (w 0x186a14bc1d10849 0xa442d543038c56 0xc2e1e385ee8613 0xc5637283c70c35) (w 0xc0a152c2a50819 0xe2c33583090792 0xc262d7847c8607 0xaa218bc66b0841)) (q (w 0x1a6a18ec2eb067e 0xa342b443218772 0xc8e2298506851b 0xc9e05f81410e01) (w 0xb442d583230751 0x3640a984da85a3 0x1c74274849d0922 0xb7c05f80850c62))) (q (q (w 0xda438e41538342 0xc8e0d081410186 0x14b419984dd09c9 0x3d408681150ad2) (w 0xcf6181861305be 0x186a1c6c0850951 0x19cc2a543978616 0x9ac16082f88767)) (q (w 0x31434985ef0496 0x18ec39086310162 0xe6427784ed0d0e 0x187c19e867706ce) (w 0xc0c30982df0bb6 0x152c16883b305a2 0x92e21d84a0818b 0x184c16f810b0519))))) (q (q (q (q (w 0xa4361410b8606 0x42c24986930876 0x17bc02e827904f6 0xafc16582c70a5a) (w 0x152c1818613018a 0xa61688151026e 0x58c080819d0a59 0x18c07a824b0072)) (q (w 0x9c02a852c8073 0xe42b480af020e 0x18c24986930876 0x3ec014402781ea) (w 0x186a01cc3030c26 0xb7c33b83c707aa 0x1bca02ac3030c26 0x6740b18055031e))) (q (q (w 0x14b402e82d10b26 0x9c2f780f50202 0xbcc181861305a2 0xb442a58151026e) (w 0xe42b480290352 0xa60ea86e4804f 0xe616883c70c36 0x42429680610cad)) (q (w 0x132c31383670952 0x2fc00d81c3027a 0x176c30f81d50342 0x21416883030c26) (w 0x6e01c85ef004e 0x186c1d380250545 0xa02013c5ef078e 0x1e7429640398b26)))) (q (q (q (w 0x18c431d84ed0e5a 0x9c01c854b017e 0x164c40a862706ce 0x73c181861305e6) (w 0x6e168801b08fa 0x384013c2150681 0x9c33840398ce2 0x1de43c384f4804f)) (q (w 0xc542f740558eba 0x6c2fe802700aa 0x32406384f4804f 0x316372861a815f) (w 0x1882085c3030c25 0x2840e680e7096a 0x17bc1e580c4826f 0x4dc2d580a100aa))) (q (q (w 0x28401c405583a2 0x914057403983a2 0x28401386090ea6 0x9e02a803901be) (w 0x182201cc0c90f9d 0x9c2fe801b095e 0x15612c8278804f 0x2062057c1150db5)) (q (w 0xbd2062c2fd070e 0x1c1a064c33105be 0x1b8a06fc4ef07f6 0x5c11341378672) (w 0xe4414a843e831f 0x2d40c741cd866a 0xda407f86350172 0x7600e8224831f)))))))) (q (q (q (q (q (q (q (w 0x1ef206dc28901b5 0xda046c1a5011a 0xccc2fe41a583e2 0x182400d85fc83a3) (w 0x8961c280da83e3 0x92e256863d0f91 0x1ca135c33105ed 0x21408f42898daa)) (q (w 0xa361af845e823f 0xb9214ac75f0f91 0xa8e0d0807f0dda 0x4842d042c1816e) (w 0xaaa168c5a50b46 0x68416f864b061a 0x1a5217ac64b092a 0x1dec161849707fe))) (q (q (w 0x85c21042c3810a 0xe8210bc41b0eb6 0x1aa217bc113069a 0xce42ae42f98692) (w 0x8414343038662 0xa1e23983f68043 0xe9c3f5847f0759 0xaf404f430d8276)) (q (w 0x11dc2d7409f84c2 0xf9412282a484c3 0xaa122c3a70e1a 0x11d41bd42a587ce) (w 0xcf623981f2862b 0xc1216bc2d70749 0xb243cd42e785ce 0xed4033801a8593)))) (q (q (q (w 0xc16246854c80cf 0x11ec0f943418da6 0x7cc1a0861483e7 0x1064334860b006e) (w 0x64401982b683e7 0xce1d380ed0246 0x4b419d832d03f9 0x441df8041092a)) (q (w 0xed400d82df0456 0xe8a008c085017e 0x11429782d908f6 0xaac17a80d901ea) (w 0x18541af80110be2 0x2fc042830502a6 0xed400d86230a9a 0x16b436f80370c16))) (q (q (w 0x1cbc213401183e6 0x4600880cf0832 0x16b2020c7c30c29 0x3b632a80458052) (w 0xbbc09f814b056d 0x96c10484270536 0x4620c801101da 0x442ff80e30f69)) (q (w 0xd8439140118caa 0x46008804481db 0x42022c4470301 0x1f0c30041238e9a) (w 0x544364412d8a82 0x48e2398122827f 0x106428687410065 0x3ec3894033874e))))) (q (q (q (q (w 0x130a0a5c36f040e 0x420c8c4f903da 0x5a418641ed8fae 0x5c409f871883e7) (w 0x152c091862a83fb 0x1502091c1710d56 0x14f409f81230536 0xc32091c17103fa)) (q (w 0x1ed4122840d02fe 0x14fc37281cb047a 0x7f429e86ab0246 0x1faa091c13f02e2) (w 0x1d342d0413f899a 0xb342c587ae82e3 0x243ca41fd85a6 0x826007828a8013))) (q (q (w 0x96e1a886a70686 0xb5a104c0130411 0xaf40d941118222 0x1b7c01b41b384be) (w 0x4fe1d3813e84bf 0x1e5a004c00f0011 0xdca007c3610656 0x91c22c428b87da)) (q (w 0x8ac2848515087e 0xc7c1044247885a 0x10cc23583c5089a 0xd141aa82088537) (w 0xade3e585168557 0x4fc14f86610275 0x5a4152802b0476 0x6a43eb80290066)))) (q (q (q (w 0xae1d386ab04be 0x48c08282c104bd 0x1f5c3e480108067 0x42c17284ad0c7a) (w 0x48c12f81a10d56 0x17bc014864082d3 0x5a435580330056 0xb2406587ba8067)) (q (w 0x33c20c80050006 0x7ca001c2e90246 0x6c43eb83f70052 0xba400183a70f22) (w 0x32e355825f0352 0x1cdc008833d0c81 0x1aac2fe802b0bde 0x15a4065825f0246))) (q (q (w 0x1bf42eb40cb8d56 0x4a152c0ff02d3 0x10e021830106ae 0x9140d981f3050d) (w 0x10641d387910c56 0xa4355825f0352 0x37424c84d68367 0xb1c05b82a481bb)) (q (w 0x97c09180850196 0x1ccc14a86e083e7 0x48c20c81f30b42 0xf340d980cb04be) (w 0x48c14a801083e7 0x4bc079424584be 0xb0c037836d058a 0x3fc25384f102d2)))))) (q (q (q (q (q (w 0x91419e859f016e 0x178c2f580850662 0x97c06581b303e6 0x1be019802b0246) (w 0x32e015865b0bcd 0x4fc095824b035d 0xcf401280110d62 0x1aac01581a103aa)) (q (w 0x48c12f808505e6 0x15b40654025874e 0x14ea012c65b004a 0xa404f81b10086) (w 0x17d42b082e90006 0x10641d3865b0b0a 0xe019806f004a 0x4419e83cd0b45))) (q (q (w 0x1aac304825f052a 0x1794091865b0c02 0x7b415080030056 0x4741be82088007) (w 0x1102008c1110742 0x96a012c1e502f2 0xa6238831b0706 0xf62015c1cf006d)) (q (w 0x1082019c7c9040e 0x162c02a404388ba 0x8ec02240558412 0x4d43c683ad0d0a) (w 0x11621384050852 0x67415f83930a4d 0x14543ee827909e6 0x60c321864f0076)))) (q (q (q (w 0x114c349843b024a 0x1934336406f80c6 0x9b204fc15100c6 0xf6c0e680ed03fe) (w 0x27c29f80bf0382 0x1bd427986cf0912 0x144c28a84bf0c8a 0xfc41b385170a22)) (q (w 0x17cc2fa882f0342 0x8ac2fb85f90e9e 0x4342af409f885a 0x32e0ea854100de) (w 0x864375812b08c5 0x1d342a0806f0196 0x1ba43ad81a1052a 0x10b40ea84270482))) (q (q (w 0x1d34300406f8662 0x11dc0f8809f00de 0xc0ea86e90eb6 0x112037c0370522) (w 0xfe2022c06f039e 0x10b419882df01a2 0x16943e285ac80df 0x169c0198036813f)) (q (w 0x32e00181cb0d2e 0xda068c1ef006d 0xa5401b40f38396 0x48e0cf830e8223) (w 0x15fa097c6970851 0x72c05580bb08ca 0xe2408b8113084a 0x101c20582e900ea))))) (q (q (q (q (w 0x1a7c12481d305f2 0xc0cf85bf05a6 0xae43f6407588f6 0x32c21440bb859a) (w 0xd2c2d5809f08f6 0x11ec1c580bb073e 0xdf406d409f859a 0x1d205dc003082e)) (q (w 0x16aa03ac09f063a 0xdc34b835d0066 0x106c11686b30f7e 0x169c2d682a10b46) (w 0x29204fc47b0006 0x3dc15140cb83ea 0x11a07bc0b701b7 0x48c2d180fd05ba))) (q (q (w 0x4741af83810a3a 0x44c1a682f70022 0x32c2d580f70aa6 0x1a5c0e580b7006e) (w 0x105c3bb80bb03ae 0x15bc03a859f013e 0x3f406b401188f6 0x992023c1190a3a)) (q (w 0xd3c226842b051a 0x18dc0ee80470b7e 0x12fc35e849b0a2e 0x116c04284b9097a) (w 0x14dc1038309016e 0x28c3ec841b062a 0x442d0847b0b56 0x169c3e285ad07d6)))) (q (q (q (w 0x1a5c21140478006 0x169c019841b08f6 0x11c3e285ad0006 0x5c203ac22d006e) (w 0x11c3e285ad0022 0x167a008c0750b46 0x1c542a44047878e 0x4407f85a480eb)) (q (w 0x8c3c384d2813f 0x2341cd86cd0132 0x8e07a80110b4a 0x169401181ef0735) (w 0x65c03540238022 0x4042d6851d08e6 0x134c06385a30e9a 0x154c3d4856f03d6))) (q (q (w 0xb8c03c8787010e 0xcc4011803703ba 0x3d429b80110b4a 0x1472035c09f0d2e) (w 0x1ac029c0530202 0x774171807901ce 0x8c01b80f50662 0x169404f85370d2e)) (q (w 0x14c073406b8022 0x3d400885a5012e 0xe433a85a280a7 0x39c058812500f2) (w 0x167c02f80af0876 0x442d282c7071e 0x11cc27c403981ea 0x16b41b78074811b))))))) (q (q (q (q (q (q (w 0x40428e8039011a 0x21c2a9806b00a6 0x14dc34b8023006e 0x169c2b780f5013e) (w 0x442d283310006 0x1b1c40885ac8047 0x169419880030b4e 0x160a01cc0230022)) (q (w 0xd8c230824709e6 0x10b433e83f106d6 0x16b2029c33107d6 0x7940f080530db2) (w 0xdc168811f0836 0x8c01c86970396 0x169c2d4859b05e6 0x8e00885a50006))) (q (q (w 0x39a01cc671006d 0x1d404d82c70ee2 0x14dc34b85530a3a 0x3fc07d810106de) (w 0x169400185a7064a 0x16b401185a10022 0xb9a029c0f51036 0x1ae29b86970136)) (q (w 0x10f41e382890b3d 0x1aa043c0030b4e 0x14c18080f501fe 0x8c2d080110b4a) (w 0x14e00885a50736 0x16942a98339101d 0x10b400185a707d6 0x44429b406b8b5a)))) (q (q (q (w 0x1ac043809b014e 0x168440d85ad00a6 0x8e00885a50046 0x10dc35e86290535) (w 0x1dec0fd84970562 0x106c07f80b70c7e 0xdc04280110b4a 0x6dc29b847708d2)) (q (w 0x66a029c0230b56 0x1c3c156406b856e 0x14c03b85a10556 0x11dc001856f044a) (w 0x14e20d80230b56 0x16b403bc3eb00d5 0x169c0db853700a6 0xdc00885a50006))) (q (q (w 0x8c2d5847708d2 0x1cfc11e804680a7 0x154a023c0030b4e 0x7740fb84250376) (w 0x8e42e38633080e 0x11c2df83c70b3e 0x169400185a70556 0x11dc23480370022)) (q (w 0x16ac02980a30b46 0x120c2cf40478046 0x21e00185a7078e 0xef204bc3fb0cf9) (w 0x27e1b380bf020a 0xc941ac8553025e 0x442d283eb010e 0x28c00185a708ee))))) (q (q (q (q (w 0x8c2d580530b46 0x1fc082863e810f 0x1a5c2a981fb017e 0x105c363866f086e) (w 0x28c02380870b5a 0x11a401b80530b46 0x169401185ab08ee 0x26401b40118022)) (q (w 0x152432f86ce8047 0x14e0e48036808f 0xda043c1b5006d 0x6f401b40998142) (w 0x28e0d480aa8143 0xda04ac095006d 0x4d401b40a78346 0x2ee0d4813a8157))) (q (q (w 0xda063c755006d 0x198c01b40cb8eba 0xb6016803681ef 0xda054c0a9006d) (w 0x1a1401b4111902a 0x4760d485d2822f 0xda091c1a90bb1 0xabc01b412f8d4a)) (q (w 0x4ee31c8036826b 0xda09fc1f9006d 0x11a401b4169838e 0x2960d480a482e3) (w 0xda0bcc4af006d 0xc4c01b40498092 0x64e0c98036832f 0xda048c091006d)))) (q (q (q (w 0x9c01b41398272 0x3160d480c4804f 0xda04ec09d006d 0xa5c01b419b8502) (w 0x6460c88036833f 0x17da01bc261006d 0xd5c10441a38006 0xf242d141a9868e)) (q (w 0xc30181d50363 0xc1e486028367 0x1d2a0dbc5a3036b 0xaa421e8357047a) (w 0x10b436841bb880e 0x6d437485a2837b 0x71e00187b28383 0x7260d183b50c05))) (q (q (w 0xe040ac815d00a9 0x23c15d827f06f6 0xa3a02ac32f08da 0x103c36b408f859a) (w 0x9ec01a80a90326 0x1f2201ac19704e6 0x111418c40a981aa 0x1e8c1a4833f0026)) (q (w 0x9d40ae80208027 0xdfc174823d0dae 0x1c104808f07ba 0x4c3d18349067e) (w 0x8635585f68027 0x64200dc3b50035 0x6cc21340d580a6 0x33606680ea82b3)))))) (q (q (q (q (q (w 0x3ae067838b0259 0x157a096c4770ce5 0x15c04e808b0efa 0x13607280e1009a) (w 0x1742f2880b0a4d 0x190c28a84f300c6 0x4b430484170306 0x3ac30081730d5a)) (q (w 0x3a408080f080af 0x84c0ce81db0a4e 0x193c0b18521041a 0x2c402b843b09fa) (w 0x60c10380cd009a 0x180409686090dd2 0x102420181d901d6 0x1360b984170d5a))) (q (q (w 0x15e19c82cb00e1 0x149c02b812d0c11 0x3d408681150abe 0x18040b986ad009a) (w 0xc30181b101d6 0x15e083848a809b 0x1f34003805904dd 0x79c19c81a680e3)) (q (w 0xa7c15980088117 0x103c11e83ab04ee 0x1f34003805905d6 0x162c35f400980e2) (w 0xaa411e831d0692 0x8fc3e68125009e 0x75c05740598012 0x164159803b05b6)))) (q (q (q (w 0xa7411f87cd024a 0x13c13b80090552 0x2411f87cd024a 0x13bc02b403b847a) (w 0x13c01d827a80af 0x8fc11e87cd024a 0x2fc26740098012 0xf6c190802e8077)) (q (w 0x18ec1b380bf0b22 0x24c3f4402f8cba 0x18ec32e869a809f 0x3dc04a812480b3) (w 0xda43c540718bbe 0x8a40c740938172 0x10fc1fd83ce812b 0xa4c323833507be))) (q (q (w 0x10bc240409d86d2 0xd9c1f58058815f 0x3861b7820080b3 0x11b4117808f073d) (w 0xfcc10440e58702 0x3941978055069e 0x1dcc3a485ce80ab 0xdec02a821706f6)) (q (w 0x31202ac0cf08f2 0xd2c1488171047a 0x11e430583b50bfe 0x17fa02ac7c500aa) (w 0x1f6430583b50012 0x15602a87c50a9a 0x1512062c4790cf1 0xa4400880e58792))))) (q (q (q (q (w 0x42062c0c50006 0xe7418840e98792 0x112c22884030816 0x11e41bd806881d7) (w 0x1600280ac80d3 0x15ec13c803f0151 0x19413c403f82d2 0x2c17887c7007e)) (q (w 0x3d40898005002a 0xc643b981190162 0xf8c0348255059a 0x33c02a845308f2) (w 0x1a32002c013018a 0x9543b980eb041e 0x1e62005c00508f2 0x7740d2857b0496))) (q (q (w 0x2c034834f08a2 0x11e4009800506a6 0x16062805508a6 0x441da83c90041) (w 0x1423c81c10522 0x11e40d28650800b 0x292005c0050696 0x10d40514013863a)) (q (w 0xbb40fe87670d6a 0xc743c780130816 0xd2c00580070552 0x11e406280cf000a) (w 0xc14886b8800b 0x48c29f4005800a 0x694129400b8af6 0x19740c381be8027)))) (q (q (q (w 0x15a200ac2050c7a 0x182a010c30303a2 0x4201fc5ff076a 0x25c34440558156) (w 0x6dc015842880cb 0x2ac08b842680d3 0x109a04bc1b70056 0x2ac01583ad080a)) (q (w 0x6dc0348097088e 0x134035854080d3 0x180c3dc860b07d6 0x1430080690006) (w 0x1ae0b2801080d3 0x25e2f183330ab5 0x132051c42d0295 0x32400d40a582f2))) (q (q (w 0x2ae1b485f48153 0x2b6029812f02ad 0x1c4a062c2a10149 0x3ae21681830042) (w 0x3c605282a10c29 0x1e9207bc0530f81 0xbcc2f3855b012e 0x14c363410785be)) (q (w 0x48e3d2856a8233 0x3ae183820701d5 0x3ac2ff84010a5d 0x3ae18381830606) (w 0x3c63e1845301e1 0x3c4096c4730c29 0xd6a078c0390f86 0x1e1c06680490196)))))))))) (q (q (w 0x854029802d0022 0x1f0c00180a5060e 0x1572016c0ad0072 0xe618185ff0146) (w 0xe416f874d0245 0x9c068802d0606 0x3c408c80ad034a 0x66c0744027814a)) (q (w 0x1aba016c0cf028e 0xe6013802d078e 0x35434380570a45 0x17c42f380970e4e) (w 0x8c03c83c70266 0x33c0a380270132 0xb401c82df0036 0x24c0f7014a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(1,231),(2,2072801),(3,163),(4,14295834777),(5,954848893110493205),(6,1711436586065436741),(7,3579078225696647258134),(8,1376296),(9,139103322153012),(10,1860056473280094255),(11,1261025489527685125),(13,8322211925),(14,2804229396311583113222),(16,1135023664799686749),(17,86321931657268),(18,114859316620756203868667949),(19,10268868660),(20,1148541613527793821),(21,12416524340),(22,110511187091508),(23,124826276785102179809828868),(25,572025879065436185),(26,7859249834636835307572),(27,16980557876),(28,84119552426036),(29,3210003713942310035476),(30,4686035998007800348697),(31,1144053407936053374),(32,139648245416032),(33,1153060058173186249),(34,116561722810495),(35,38388006922706997926600733),(36,9445453625800765792308),(38,14362550358),(39,117111478526099),(41,12416393268),(42,11073388584),(43,1873550777474326545),(44,15237582618668124790806),(50,314470019017617731374547206164),(51,53332153114649),(52,16980295766),(53,828759099466383400),(54,3579091711206292111377),(55,38388006922706997457100825),(56,968391031362994228),(57,1135024217777578132),(58,38388006922706997926920272),(59,572013784034877465),(64,38388006841633956014825497),(67,846777896962129972),(69,15385147560757058314260),(70,9408686255487759679633),(71,123709689569481),(72,86321663098932),(73,37782510945686459863269401),(74,846835615589746799793427546137),(76,117108257234996),(78,4612122915425166295065),(79,38387453493360439626801177),(80,846777896022474804),(82,10268360756),(83,12550823988),(84,1531277205459083332),(85,1008922871139590228),(87,58488181990143065298188617976775966749),(89,421967749342159459622477478531062644752388),(90,1540282755445891091),(93,774711505958502453),(94,12618036868861837647879),(96,188022797295635),(98,10268696628),(99,1022420481855488052),(100,12544348973408069525572),(104,12684861492),(105,3800466176182080241686),(109,562979092425809942),(110,3579082704007037354001),(111,1589839394113216572),(112,210015244525627),(113,139649050722388),(114,126454038077464),(116,1376359),(117,42208100558324929262834212480192421920),(118,1540284404982276118),(119,38388006895683748143300637),(121,1515572),(123,15100747828),(124,462804790350056340991316879557594156417028),(131,8265042150715099357256),(133,16912449632),(136,2089012),(139,1112492474402897972),(141,15089819494550180372486),(142,8264825944947502260245),(143,4612122914324513988633),(144,4612122915425703338009),(145,76772545497186835511304274),(146,9798992004),(147,210015244632123),(148,4612149942521160179785),(150,141302277587040),(152,93098061391700600899706884),(154,16980344884),(155,12987070831176628543513),(156,846777894948618292),(157,9113646445497033195572),(159,1139527816062410804),(162,463918595878305799),(164,38387896242242555669512224),(166,139651399532647),(167,8486331029157569429638),(169,3468379745757778223129),(170,8523538517),(172,16510533718),(173,7895909108658213396501),(176,2535563671855448907461402672087084),(179,1783483730447679532),(181,31133418946813199529541657),(182,77379554318928536617107613),(183,3800466180030908145689),(186,102266259734690),(187,4612122915423555657753),(192,138554371571901),(193,139652338819167),(196,1720444885033271343),(197,31133418946815949248544841),(198,77380587498732848678191264),(207,140753998389300),(209,14227914836),(210,16980090932),(212,121510330744989),(213,17114325164),(217,14362812502),(218,14362001449),(220,572013783833550889),(221,1112506219439038589),(222,38388006895661207953580057),(224,17181622358),(226,572025878662660121),(227,14362001481),(228,1139537163924963430),(230,114860939934234693262360653),(244,1720444883556851799),(245,103915527094429),(248,138552828133500),(260,14631420108),(269,7010609525906457469073),(271,77379554345954532427841693),(273,14905446626656480772125),(275,262474421489161483201370275844),(276,188022595969049),(277,67),(280,138553633415364),(281,1720444885033271375),(282,959367886237016214),(283,1459208065542299652),(294,3210012724991264759828),(299,1396172512890789910),(305,227057674862689),(307,8486466154740724072582),(309,12544348973407935283220),(312,3468379719917845553172),(318,15053020595190753755202),(321,11437445244293854076953),(322,3800466180030908145696),(325,314474553006017673191443873838),(329,1585320401457225760),(330,572025878662783001),(332,15385147574503101579341),(336,1040471),(339,17114833080),(346,169877902245910),(368,77380587498732848208527522),(370,11363757328498918924313),(389,138551887888487),(395,16509796448),(401,3800466176182281740329),(403,2150190459932442673652468245798932),(404,4612122917624860639254),(411,1585320400316006429),(429,15436677161),(434,141302680240230),(440,2576128491667288936085707345477676),(441,37782953658532082238308398),(454,3468379745757778149401),(457,12986944728738600452113),(459,138553901777020),(468,138553901154345),(472,436896997510029337),(474,16979255381),(477,572025878662783005),(488,210023767433310),(489,69824827531317),(491,38387896242240905932324934),(493,12618144956902162350105),(500,2072729),(504,572024229797994543),(508,4686035998007800537108),(510,562997787881807901),(520,15089733919008555704326),(521,1819512527466643500),(551,1108003720128938134),(555,628938221288788741240998477897),(560,262470492037476332793191841836),(561,905320293467455641),(567,140204511576254),(577,140752254050505),(578,14942340130748496445506),(580,1711436586065240109),(582,436896998315434009),(584,3547445),(589,3514649),(590,3547417),(593,3252517),(594,16576921702),(595,27808430166941764950343700),(605,3137847),(607,3547447),(608,126456656355462),(613,2089129),(615,2213847997219260776468),(619,1585320401322582033),(621,1387155418031357977),(624,3579060196456140087321),(633,3514721),(676,1720444885033345118),(698,210560637878294),(710,69827377684533),(714,17114775736),(742,1585389670891126816),(765,1261055727976554521),(776,900803494196871191),(791,1017930077441392789),(795,1387155418501259289),(797,3383639),(798,3383607),(799,2287634973514098982932),(801,210015244755041),(802,3416445),(803,3121505),(804,37783433354953239219109920),(809,9298176937179540332708),(814,3383679),(821,17247993952),(823,140204712829085),(826,3468402264857574031380),(827,17248010364),(828,2097305),(829,572025877857476637),(830,38387896273767753061204000),(832,17114833142),(833,1391681012522254396),(835,3416405),(837,29319919527919614859411478),(843,12415467544),(844,126458870366249),(848,1720444885033402462),(854,16576921686),(862,3416373),(864,3514709),(866,1139520669236576328),(867,2089144),(869,13024261573393068515350),(871,14020097521897922011165),(880,141301472280660),(884,2097321),(887,2072791),(888,12544348967910376710169),(890,3449175),(897,436896997509898260),(901,37783433305410893599178784),(904,1585336894332993561),(907,11363577184513824161817),(909,3514711),(911,37783433354950489835978772),(914,1720444884832018526),(916,15101255864),(917,572025878662783014),(920,68310360011387797246804053),(924,109960827248721),(927,139102919499972),(934,69827377684565),(935,1035944471051493460),(936,1035945576267300947),(941,1761464),(944,122408425186410819356295234),(945,10330568523584135995417),(951,1585320401457348681),(955,17114603704),(962,2072760),(966,16577495204),(969,8486204919017993150497),(972,169328817643540),(975,2015457),(976,139098422296600),(979,990909029500035205),(987,2097407),(992,1843384),(994,2089185),(1001,1761433),(1008,135803981865124),(1011,55616823440448165952684167),(1037,255),(1039,2089113),(1044,14093884498193163231319),(1047,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596659,get4 s2596659 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596659 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xfe404bc3c70bcd 0x9c03c80490147 0x29401680390036 0x28c00d404981ee) (w 0x2b6239814d0147 0x41c07580a30c29 0x12407a81150d8e 0x8c03c8053015a)) (q (w 0xb407b80270132 0x29401c83b50036 0xd94252819e8047 0x8e0118003018a) (w 0x42013c3cb0021 0x8dc064402d8996 0xb1408d8687098a 0x1c9403a82510a22))) (q (q (w 0xcc416f83c707ae 0xfe40448367085a 0x1261e3860c8073 0x14e16f830708ad) (w 0x404073805f0a5d 0x30c33a868b00f2 0xc1c0c18123021a 0xe402985f105be)) (q (w 0x207c0eb80230456 0x1d3430e40398662 0xe640f80030072 0xe601c881f0081) (w 0xe601c83d30045 0xe4020c7d30099 0x14e1e3861c8073 0x10202fc47b0259)))) (q (q (q (w 0x17ba01cc0390036 0xc30d83c70012 0x1061f487d303e2 0x1872013c0270be1) (w 0x1142f140998542 0x68c33c86e1078e 0x1cac2fa40458072 0x8c020847b0dc2)) (q (w 0x68c02280110282 0x1160eb84290072 0x1ce41c940a38012 0x39c192805d0a46) (w 0x156c086809b05fe 0x191427984070d9e 0x20bc2888515084e 0x75c01183c706ce))) (q (q (w 0x10405183eb008a 0x1743ad804c80bb 0x11ec04b405d83ae 0x176051805d0dd2) (w 0x3a204dc3c70ab5 0xeec011405d80ba 0x15d432140a38082 0x158c11a80b1040e)) (q (w 0x11402081d70146 0x17400180230342 0x1ca42c6804c8147 0x8c02e80a30c1a) (w 0x8e02081d70006 0x18c10c87e7029d 0x1062f884630852 0x8c30e8009004d))))) (q (q (q (q (w 0x75c02286c70006 0x1b1c0018052804f 0x104022c02303ae 0x1b1c01180e30006) (w 0x8e013803903ae 0x1c2a013c08b09dd 0xd9201cc339020a 0x1bc400d40418006)) (q (w 0x1761f7828a80a7 0x42031c0ff0139 0x664008408b83b2 0x28e0ca8010813b) (w 0x42052c19d0021 0xac00840ad83aa 0x18603080108057 0x42025c04b0021))) (q (q (w 0x16c008405180a2 0x2c60af801080b7 0x2ea008c1630021 0xeac1d7817f02a2) (w 0x22e04584268177 0x20c06c8019035d 0xc01185448033 0x31631d82288187)) (q (w 0x16e02d80510249 0xc064c0490bcd 0x22e20b808a8197 0xc612e8031089d) (w 0x8c2066c0ad0eb5 0x8f42138035080a 0x366056842681ab 0x8f417e840f0175)))) (q (q (q (w 0x39e05282208177 0x3a60be817f00d5 0x1aa075c0a50435 0x180a078c0a500c2) (w 0x28c10f40f780ce 0x252080c1130442 0x17e405580ff0526 0x8c2a140958bea)) (q (w 0x41e26b85268157 0x4e2086c0c70c5d 0x1182048c0d10122 0x3861b780e10466) (w 0x151408ac3c70a79 0x46e00186988233 0x1302091c0ad0851 0x3ac058806b0096))) (q (q (w 0x18dc26d81dd0256 0x80c230404b814a 0x1044267863f03c2 0x133a058c0b704fa) (w 0x9f4058841103ca 0xcc0d140b1816e 0xdbc0dc40338bfe 0x4963418798816f)) (q (w 0x4ae0f081e502cd 0x49207cc68701f1 0x1c0ba4125885a 0x4be00381ea825b) (w 0x5b2099c00705c1 0x1c0c64139800e 0x236003808c828f 0x40201ac0070069)))))) (q (q (q (q (q (w 0x1c06a4101800e 0xdbc07f8064800f 0x2b42ca406587d6 0x52e001835a81ab) (w 0x4c2072c00301c9 0x2b43e0401f803e 0xc05b861a8263 0xc5c06686ef0c4e)) (q (w 0xa5430e414f8836 0x1d820a8c0030792 0x1a8420982fb001a 0x197400a86c10a16) (w 0x8ac25684b30922 0x544066400d885a 0x2dc2a64015829e 0x33400180150a8a))) (q (q (w 0xc3cf860c802b 0x33400a841b0792 0x10841e48040802b 0x33400a84530836) (w 0x2de1e480c2802b 0xf5a00ac7d30029 0x2f20a7c24f06ea 0x2cc00084bd0e36)) (q (w 0x140425680250826 0x684041807b005e 0x7fc1028367085a 0x8440994001807a) (w 0x1dba012c2190146 0x1ee19c86cf0c8e 0xb1c1c880df0315 0x79c19c870a8107)))) (q (q (q (w 0x2f605f80c28167 0x158a06fc7630185 0x184402c409b8136 0x1ec2f24133878e) (w 0x1c0a03dc60b0abe 0x20c2f8415180fe 0x79c19c80ef0c3a 0xc00a807b0136)) (q (w 0x179416380b28107 0x1ec1b3842d0abe 0xe5a03dc60b0c12 0x1ec00183670106) (w 0x5dc3134083802a 0x1ec04d80830a9a 0x1e8203dc003002a 0x5403483c702a2))) (q (q (w 0x1d8a041c0030136 0x14f40828133092a 0x26c04180030bd2 0x20e001801500d2) (w 0x414059c18302d5 0x20c2a6861d0be2 0x5403480030136 0x1ee03d80030192)) (q (w 0x1ec08281150f25 0x8c06580030136 0x13dc2e6846e80f7 0x1fc31f849d03f6) (w 0x10cc3d080bd01be 0x20c1b482848107 0x1ec00a8069058e 0xf1c2b1408381f6))))) (q (q (q (q (w 0x20e04180bd8006 0x50c242822309c1 0x18f427b81c3066e 0x125424e800f01a6) (w 0x4140d08763017e 0x17ac2f4853d0ab6 0x1a400180830b8a 0xc0648023002a)) (q (w 0xb1c0138136801f 0x1340ad85410c12 0x5dc30d4027802a 0x11400183c70a8a) (w 0x9e05e800f004e 0x179429e81050125 0x11619c81e7002a 0xc2f483c90115))) (q (q (w 0x9c2f7855b008a 0x39a013c00f00f6 0x7ec2948473015a 0xec12680f50206) (w 0x1fc001860d0796 0x1584007810b03ce 0x5405585e70c02 0x562007c02700f6)) (q (w 0x15040d081bd0d5a 0x540348609009a 0x95c33b8122804f 0x2fc3b184950c7a) (w 0x153201dc0030c3a 0xd9c2ff803b0012 0xf44057403b8036 0x12740c2865d09ee)))) (q (q (q (w 0x78c138863f092a 0x138405f876303be 0x16424a404580fe 0x8ac022405981ae) (w 0x72400487a0808b 0x1e12004c003002a 0x8c2a3407b8d2e 0x22e011854c8107)) (q (w 0x2403dc3c900f5 0x24e011854a8013 0x9c01d80450012 0x1ec0494009801e) (w 0x206c00481050186 0x22c1b380468013 0x14fa01dc1770186 0x206c01d40458046))) (q (q (w 0x158a004c0270012 0x162013c0030792 0x11dc2b585690002 0x2fc01381231036) (w 0x15942ab80030ac6 0xec01185308077 0xee00480150abe 0x15a40e184bb0a91)) (q (w 0x38c23b813d06ce 0x3c440d84290022 0x9c0568061014a 0x158c0d0848d017e) (w 0x146401185310006 0xec01185310212 0x3c00a80090abe 0x95c33581228013))))))) (q (q (q (q (q (q (w 0x125435e863d05ca 0x684001860d092e 0x18042b085fb017e 0x2600a80090156) (w 0x3e30586ad01a9 0x4623d80150381 0x9e1c580050215 0x2fc06d403b8012)) (q (w 0x11e00480110076 0x462026c04d0a81 0x1ee01180618006 0xdd41b94047808e) (w 0x15240f481270882 0x12b4248865d0a16 0xfac0d083f1035a 0xf240e440af885a))) (q (q (w 0x10f423d8042817b 0x1e6405f82b48193 0x17da065c1a10282 0x79c03f80cb07fa) (w 0x22a03fc0c90006 0x1fc022867b0f8a 0x11c09880110192 0x156a01dc03b0012)) (q (w 0x158c09883cb0086 0x4c2021c47b0006 0x10c2ae800b064e 0x157c0118531000a) (w 0x155c0018563002a 0x1601d80090aca 0x872004c0690c11 0x9405c87110d96)))) (q (q (q (w 0x2b430e814706ce 0x7dc1ac866f08ee 0x17a430d80c3058e 0x2e00480030c1a) (w 0x43c21587390291 0x11dc0a3844d01ea 0x17bc1b381f706b2 0x9600483c70bce)) (q (w 0xd640a380f50165 0x22c33b85f103ee 0x2b401286150c4e 0x14016800b0012) (w 0x11dc241400b802a 0x96001861b06b2 0x11dc33b80770125 0x2c01281230cd6))) (q (q (w 0xa8401f400b800a 0x2c2fe80ad054e 0x2e00a80090036 0x18342f483b10185) (w 0x2c00a80090006 0xec1e4800a8077 0xf2401280048077 0x2f2012c00b0076)) (q (w 0x2c01285fd0006 0x2e00a80090036 0x8c2012c2cf0411 0x8f413d82fd081e) (w 0x10e3d380ba8077 0x1792005c0270015 0x109a013c015038e 0x540d980270376))))) (q (q (q (q (w 0x382023c00b000a 0x191432e84890312 0x1c4419484ef09da 0x10b405c80ff00c6) (w 0x18342f482c706ce 0x11c00185d50c2e 0x3b411340638016 0x68405f83db0032)) (q (w 0x13cc0e68367016a 0x127424886450dea 0x145c28885130a2a 0xd9c1e3882f0bd6) (w 0x18c04b83eb085a 0x36200cc00b008e 0x2c00280190376 0x129406a861c8033))) (q (q (w 0x82c09740638006 0x5bc1b4804680d3 0x11e023801900c6 0x64023802d0be1) (w 0x18e0348220808f 0x9dc13382590351 0x8f4027805b0076 0x54023803b8006)) (q (w 0x11e002800b087a 0x11c027c02d0c29 0x540da40198032 0x16e1d885e8808f) (w 0x1082034c14b0031 0xd9c03bc4a50082 0x187403c812480ff 0xc941ab881b00e6)))) (q (q (q (w 0x1ce21e80030086 0x19f427680c500b9 0x10c1928649072a 0x1cc0f0807f0baa) (w 0x187202ec42d0006 0x3fc001805d1036 0x6402380690792 0x1eda023c0050016)) (q (w 0xde402ec61500be 0x145c25f828280d3 0x1a4001860d0a92 0x54023860100ba) (w 0x14f200cc0190016 0x6403d40478046 0x2c21e80050076 0x6600c80b7002a))) (q (q (w 0xee23d80ad0201 0xd6c02ec1310031 0x10c02e40698006 0x1400c834d00d2) (w 0x10e24685f68033 0xf1c02ec0030c1a 0x179c03785e280d3 0x1852034c05d00d2)) (q (w 0x1ce01685ff091a 0x9c00c800b00d2 0x11409480c2804f 0x11e055804d008e) (w 0x640058015004e 0x1a600a81b5004f 0xf2c2f3848d0bc5 0x9c00c806900ba)))))) (q (q (q (q (q (w 0x640058015008e 0x13bc0258106804f 0xc26f86870922 0x7a023c0150366) (w 0x3409587170946 0x181400783eb07e2 0x21400a80030c06 0x7940f081a10662)) (q (w 0x9ac17d83fb023e 0xcc40428005008e 0x5400580190be6 0x234032860a801b) (w 0x47c29381dd021e 0xcc40d9800d01ba 0x180430185f3010a 0x2c0028003002a))) (q (q (w 0xc021400d8032 0x4240758524801f 0xf402c81dd03f6 0x1cc05f85c9015e) (w 0x1ca00fc0ad001e 0x17e4007801f0002 0x6400280670b92 0x252000c00d0016)) (q (w 0x12f424d871b09e6 0x48400185f70506 0x3400c800b0002 0xdc412783d68003) (w 0x10b416f833b02c2 0x1c7c1ef8370801f 0x7840f2800f0cea 0xb7c21680af07e2)))) (q (q (q (w 0xe341bb80b0801f 0x23200fc32d0676 0x3f429480a500c6 0x2b402f861501ea) (w 0xf400f84a6807b 0x68405f8145001e 0x33c08e860f0ba2 0xc9c16f80030c1a)) (q (w 0x174430785f5023a 0x33c00680010c1a 0x6400580050006 0xb1412880f88003) (w 0x22403a83d70a22 0xd9c0a7882f00fa 0xb7c21683eb07f2 0xb4045400d8662))) (q (q (w 0x11404180c3001a 0x8ac00a804d0032 0xc8a006c00b04d2 0x11400680c305be) (w 0x5400080ab009a 0x4e2000c0270032 0xcc0d5820b013a 0x2c00280ad0076)) (q (w 0x36000847b0032 0x3e00183cb0bed 0x3c2f180290065 0x140228113001a) (w 0x2e00080190016 0x52c006c1310001 0x460088000801f 0xe841d18343011d))))) (q (q (q (q (w 0x44c23d815306be 0x3c006800b000a 0x3405b80110002 0x1616a80248003) (w 0x9da005c0a30259 0x8f4038825d0062 0xc1ad80010836 0x1c185400d819a)) (q (w 0x4001861b0056 0x3c00183a8801f 0x109c3f0853c801f 0x151402a802b078e) (w 0x4a008c0010006 0x39400840138002 0x1e3421340118046 0x40158055047a))) (q (q (w 0x27c1928134802b 0x17a42f3855b07d6 0xba00cc0010006 0x13dc276849d002e) (w 0x41405f82c70732 0x6402483670136 0xc015813f002a 0x4c00680090022)) (q (w 0x14aa00bc001001e 0x1cfc00280bf00da 0xf242f4823d006a 0x1a64000800306ce) (w 0x122002c0130006 0xc00b80050762 0x4c00680090022 0x543624005801e)))) (q (q (q (w 0x4e1e480010056 0x5630e84a50d01 0x141e380030026 0x3c0028015001e) (w 0x45c01b40058006 0xeb2007c001034a 0x90c0c04013818e 0x45c202878d075a)) (q (w 0x10f402a802b01b2 0xf2400ac001000a 0xc0068603002f 0x1421e8006801b) (w 0x5c079805b0002 0x340018011002a 0x1ddc04c40058002 0x1400b860d01e6))) (q (q (w 0x16000800d0006 0x1ac0bd80e90025 0x1ac005800100aa 0x2440438051014e) (w 0x4015805501a2 0x2840638730800f 0x434050400b8002 0x402a800a801b)) (q (w 0x4600280448017 0xac00080050019 0x72006c00100aa 0x1bd412880a90182) (w 0x144c1eb86870532 0x20a41b383f90a22 0x153400d82df085a 0x9a43ad8111009a)))))))) (q (q (q (q (w 0x30c030800101e6 0x22008c0110046 0x8404f40098036 0x1d6c00385f30aba) (w 0x1d3c0798055001e 0xc002802d0bfe 0xe42ae40138002 0x3416381dd01a2)) (q (w 0x17f421680130bc6 0x154016800f0bfe 0xf2400080f3000a 0xe2009c0050346) (w 0x7742af85270596 0x10b4005800701e2 0x24198805500de 0x56000802b0eb6))) (q (q (w 0x14c297868700ad 0xb4305856b01e2 0x241988055000e 0x44009802b0eb6) (w 0x2042b140078002 0x2c3a881dd01a2 0xcc4003842d002a 0xc002875b0012)) (q (w 0x401580110026 0x2e00080d0800f 0x10b422182630a01 0x2c00780210616) (w 0x15400681dd07d6 0x2e000802b000a 0x2e005802d0299 0x186c2b1842d0071)))) (q (q (q (w 0x17a400780d1058e 0x774210800b0082 0xac003800d0276 0x44001800500aa) (w 0x3cc3ad40078002 0x71400080130012 0x1d6c07b40098282 0x4c001800901e6)) (q (w 0xf2403b40098002 0x1e00880070012 0x45a004c00101e5 0x409d400b8002) (w 0x60008054801b 0x2e00586530f19 0x332007c1550c01 0x17d400780070236))) (q (q (w 0x2a007c007000a 0x405680d9080a 0x2c006879e8017 0x11ec00484288017) (w 0x13a006c00f0013 0x2a007c00d000e 0x3c0668777007e 0x340028001015a)) (q (w 0xc00386988003 0x90002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2596659 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u15 Z1569 15),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4124⟩,⟨Z472,(R u101 Z1890 101),Z3321,Z472⟩,⟨(R u15 Z786 15),(R (R Z2167 u108 108) u122 122),Z3873,(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),Z2414,Z3998,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1657 96),(R u124 (R (R (R Z3099 u108 108) u116 116) u122 122) 124),Z4159⟩,⟨Z501,(R u101 Z1936 101),Z3467,Z501⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2310 101),Z3905,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2484 u108 108),Z4023,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z149,(R u114 Z1754 114),(R (R Z3180 u58 58) u64 64),Z149⟩,⟨(R u27 Z528 27),(R u56 Z2017 56),Z3620,(R u27 Z528 27)⟩,⟨(R u27 Z945 27),Z2358,Z3930,(R u27 Z945 27)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2643 u116 116),Z4048,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z186,Z1811,Z3239,Z186⟩,⟨(R Z614 u108 108),(R u57 Z2070 57),Z3716,(R Z614 u108 108)⟩,⟨(R Z1039 u116 116),Z2383,Z3952,(R Z1039 u116 116)⟩,⟨Z1507,(R u56 Z2768 56),Z4102,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1583 96),(R u121 Z2938 121),Z4131⟩,⟨Z479,(R u101 Z1895 101),Z3328,Z479⟩,⟨Z795,(R (R Z2191 u44 44) u59 59),Z3878,Z795⟩,⟨(R u21 Z1144 21),(R Z2434 u79 79),Z4004,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1677 1) 37),(R u124 (R (R (R Z3104 u108 108) u116 116) u122 122) 124),(R u65 Z70 65)⟩,⟨Z505,Z1958,Z3524,Z505⟩,⟨(R u85 (R u65 Z875 65) 85),Z2332,Z3909,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1288,(R u114 Z2586 114),Z4028,Z1288⟩⟩,⟨⟨Z161,Z1765,(R Z3205 u122 122),Z161⟩,⟨Z547,Z2029,Z3652,Z547⟩,⟨Z968,Z2366,Z3935,Z968⟩,⟨(R u96 Z1432 96),(R u56 (R u52 Z2654 52) 56),Z4081,(R u96 Z1432 96)⟩⟩,⟨⟨(R u15 Z308 15),Z1818,Z3260,(R u15 Z308 15)⟩,⟨Z618,(R u121 Z2093 121),Z3724,Z618⟩,⟨(R u85 Z1060 85),(R u15 Z2389 15),Z3959,(R u85 Z1060 85)⟩,⟨(R u96 Z1527 96),Z2806,Z4107,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1646 96),(R u121 Z2943 121),Z4136⟩,⟨Z491,Z1905,Z3339,Z491⟩,⟨Z818,(R Z2217 u108 108),Z3882,Z818⟩,⟨(R u85 Z1168 85),(R (R Z2456 u44 44) u64 64),Z4013,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z3118 57),(R u65 Z116 65)⟩,⟨Z512,Z1983,Z3566,Z512⟩,⟨(R Z906 u50 50),Z2341,Z3918,(R Z906 u50 50)⟩,⟨(R Z1313 u58 58),(R (R u114 Z2592 114) u122 122),Z4037,(R Z1313 u58 58)⟩⟩,⟨⟨Z177,Z1785,(R Z3210 u122 122),Z177⟩,⟨Z566,Z2046,Z3668,Z566⟩,⟨Z989,Z2370,Z3942,Z989⟩,⟨(R u124 Z1436 124),(R u37 (R u21 Z2716 21) 37),Z4085,(R u124 Z1436 124)⟩⟩,⟨⟨(R u65 Z434 65),Z1848,(R u124 Z3296 124),(R u65 Z434 65)⟩,⟨(R u15 Z747 15),(R u121 Z2106 121),Z3760,(R u15 Z747 15)⟩,⟨(R u85 Z1066 85),Z2394,Z3983,(R u85 Z1066 85)⟩,⟨(R u96 Z1539 96),Z2824,Z4113,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1652 96),(R u124 (R u121 Z3027 121) 124),Z4149⟩,⟨Z497,(R u37 Z1911 37),Z3434,Z497⟩,⟨(R u96 Z823 96),(R Z2221 u108 108),Z3896,(R u96 Z823 96)⟩,⟨(R u96 Z1219 96),(R (R Z2460 u44 44) u64 64),Z4017,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1749,(R u121 Z3143 121),(R u65 Z128 65)⟩,⟨(R u15 Z519 15),(R u101 Z1995 101),Z3574,(R u15 Z519 15)⟩,⟨(R u114 Z929 114),Z2345,Z3923,(R u114 Z929 114)⟩,⟨(R Z1338 u122 122),Z2613,Z4041,(R Z1338 u122 122)⟩⟩,⟨⟨Z182,Z1798,(R (R Z3233 u59 59) u64 64),Z182⟩,⟨(R (R Z589 u28 28) u44 44),Z2055,Z3708,(R (R Z589 u28 28) u44 44)⟩,⟨Z1023,Z2374,Z3948,Z1023⟩,⟨(R u124 Z1440 124),(R u101 (R u85 Z2742 85) 101),Z4093,(R u124 Z1440 124)⟩⟩,⟨⟨Z459,(R (R Z1869 u108 108) u116 116),(R u96 Z3306 96),Z459⟩,⟨(R u15 Z779 15),(R (R Z2141 u44 44) u58 58),Z3833,(R u15 Z779 15)⟩,⟨(R u21 Z1083 21),(R u15 Z2401 15),Z3994,(R u21 Z1083 21)⟩,⟨Z1545,(R u56 Z2862 56),Z4118,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 (R u15 Z1570 15) 27),(R u121 Z2935 121),Z4126⟩,⟨Z473,(R u101 Z1891 101),Z3322,Z473⟩,⟨Z788,(R Z2168 u122 122),Z3874,Z788⟩,⟨(R u85 Z1112 85),Z2416,Z3999,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1658 96),(R u124 (R (R Z3100 u116 116) u122 122) 124),Z4160⟩,⟨Z502,(R u101 Z1937 101),Z3491,Z502⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2316 101),Z3906,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1268 121),(R Z2486 u108 108),Z4024,(R u121 Z1268 121)⟩⟩,⟨⟨Z150,(R u114 Z1755 114),(R (R Z3181 u58 58) u64 64),Z150⟩,⟨(R u27 (R u15 Z531 15) 27),(R u56 Z2019 56),Z3632,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u27 Z954 27),Z2359,Z3931,(R u27 Z954 27)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2644 u116 116),Z4049,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z187,Z1813,Z3242,Z187⟩,⟨(R Z615 u108 108),(R u57 Z2074 57),Z3718,(R Z615 u108 108)⟩,⟨(R Z1040 u116 116),Z2385,Z3954,(R Z1040 u116 116)⟩,⟨Z1517,(R u114 Z2796 114),Z4103,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1588 96),(R u121 Z2940 121),Z4132⟩,⟨Z486,(R u101 Z1898 101),Z3331,Z486⟩,⟨Z814,(R (R Z2193 u44 44) u59 59),Z3879,Z814⟩,⟨(R u85 Z1156 85),Z2435,Z4006,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1678 1) 37),Z3105,(R u65 Z71 65)⟩,⟨Z506,(R u37 Z1969 37),Z3525,Z506⟩,⟨Z883,Z2333,Z3911,Z883⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R u114 Z2588 114) u116 116) u122 122),Z4032,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z173,Z1770,(R Z3206 u122 122),Z173⟩,⟨(R (R Z559 u79 79) u91 91),(R u56 Z2031 56),Z3653,(R (R Z559 u79 79) u91 91)⟩,⟨Z969,Z2367,Z3938,Z969⟩,⟨(R u124 (R u96 Z1433 96) 124),(R u52 Z2657 52),Z4082,(R u124 (R u96 Z1433 96) 124)⟩⟩,⟨⟨(R u15 Z309 15),(R u52 Z1821 52),(R u124 Z3291 124),(R u15 Z309 15)⟩,⟨(R u15 Z621 15),(R u121 Z2096 121),Z3756,(R u15 Z621 15)⟩,⟨(R u85 Z1061 85),Z2390,Z3960,(R u85 Z1061 85)⟩,⟨(R u96 Z1529 96),(R u56 Z2811 56),Z4108,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1647 96),(R u121 Z2944 121),Z4139⟩,⟨Z492,(R u37 Z1907 37),Z3341,Z492⟩,⟨(R u96 Z819 96),(R Z2218 u108 108),Z3883,(R u96 Z819 96)⟩,⟨(R u85 Z1170 85),(R Z2457 u44 44),Z4014,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z3132 121),(R u65 Z117 65)⟩,⟨(R u27 Z515 27),(R u101 Z1985 101),Z3569,(R u27 Z515 27)⟩,⟨Z923,Z2342,Z3920,Z923⟩,⟨(R (R Z1314 u28 28) u58 58),Z2594,Z4038,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z178,Z1788,Z3211,Z178⟩,⟨Z576,Z2048,Z3670,Z576⟩,⟨Z992,Z2371,Z3943,Z992⟩,⟨(R u96 Z1437 96),(R u37 (R u21 Z2719 21) 37),Z4086,(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1865 u108 108) u116 116),(R u124 (R u96 Z3297 96) 124),(R u65 Z440 65)⟩,⟨(R u15 Z749 15),Z2117,Z3762,(R u15 Z749 15)⟩,⟨(R u85 Z1068 85),(R u15 Z2395 15),Z3984,(R u85 Z1068 85)⟩,⟨(R u96 Z1540 96),Z2849,Z4114,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1653 96),(R u124 (R u121 Z3028 121) 124),Z4152⟩,⟨Z498,(R u101 Z1932 101),Z3437,Z498⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z2278 37),Z3899,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 Z1222 96),(R (R Z2461 u44 44) u64 64),Z4020,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u114 Z1750 114),Z3155,(R u65 Z129 65)⟩,⟨(R u27 Z520 27),(R u101 Z1996 101),Z3575,(R u27 Z520 27)⟩,⟨Z930,Z2346,Z3927,Z930⟩,⟨(R Z1339 u122 122),Z2636,Z4043,(R Z1339 u122 122)⟩⟩,⟨⟨Z183,Z1799,(R (R Z3234 u59 59) u64 64),Z183⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2061 u120 120),Z3710,(R (R Z590 u28 28) u44 44)⟩,⟨Z1029,Z2375,Z3949,Z1029⟩,⟨Z1496,(R u101 (R u85 Z2745 85) 101),Z4099,Z1496⟩⟩,⟨⟨Z462,(R (R Z1870 u108 108) u116 116),(R u124 (R u96 Z3309 96) 124),Z462⟩,⟨(R u15 Z781 15),(R (R Z2143 u44 44) u58 58),Z3835,(R u15 Z781 15)⟩,⟨(R u85 Z1104 85),Z2409,Z3995,(R u85 Z1104 85)⟩,⟨Z1553,(R u57 Z2924 57),Z4119,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z1571 27),(R u121 Z2936 121),Z4127⟩,⟨Z475,(R u101 Z1892 101),Z3325,Z475⟩,⟨Z790,(R (R Z2169 u108 108) u122 122),Z3875,Z790⟩,⟨(R u21 Z1140 21),Z2420,Z4000,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1666 1) 37),(R u124 (R (R Z3101 u108 108) u122 122) 124),Z4161⟩,⟨Z503,(R u101 Z1939 101),Z3505,Z503⟩,⟨(R u85 (R u65 Z868 65) 85),Z2329,Z3907,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1271 121),(R Z2487 u108 108),Z4025,(R u121 Z1271 121)⟩⟩,⟨⟨Z158,(R u114 Z1758 114),(R (R Z3184 u58 58) u64 64),Z158⟩,⟨(R u27 Z532 27),(R u56 Z2025 56),Z3641,(R u27 Z532 27)⟩,⟨(R u27 Z956 27),Z2361,Z3933,(R u27 Z956 27)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2645 u116 116),Z4079,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z188,Z1814,Z3258,Z188⟩,⟨(R Z616 u108 108),(R u57 Z2076 57),Z3719,(R Z616 u108 108)⟩,⟨(R Z1041 u116 116),Z2387,Z3955,(R Z1041 u116 116)⟩,⟨Z1518,(R u114 Z2797 114),Z4104,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1641 96),(R u121 Z2941 121),Z4134⟩,⟨Z488,(R u101 Z1901 101),Z3333,Z488⟩,⟨(R u96 Z815 96),(R (R Z2194 u44 44) u59 59),Z3880,(R u96 Z815 96)⟩,⟨(R u85 Z1157 85),Z2439,Z4007,(R u85 Z1157 85)⟩⟩,⟨⟨Z87,(R u101 (R u65 Z1692 65) 101),(R u57 Z3106 57),Z87⟩,⟨Z507,(R u37 Z1971 37),Z3563,Z507⟩,⟨Z894,Z2335,Z3916,Z894⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R u114 Z2589 114) u116 116) u122 122),Z4033,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z175,Z1773,(R Z3207 u122 122),Z175⟩,⟨(R (R Z564 u79 79) u91 91),Z2042,Z3661,(R (R Z564 u79 79) u91 91)⟩,⟨(R Z983 u91 91),Z2368,Z3939,(R Z983 u91 91)⟩,⟨Z1434,(R u56 (R u52 Z2666 52) 56),Z4083,Z1434⟩⟩,⟨⟨Z401,Z1822,Z3293,Z401⟩,⟨(R u15 Z622 15),(R u121 Z2100 121),Z3758,(R u15 Z622 15)⟩,⟨(R u85 Z1064 85),(R u15 Z2391 15),Z3981,(R u85 Z1064 85)⟩,⟨(R u96 Z1537 96),(R u56 Z2814 56),Z4109,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1648 96),(R (R u121 Z2945 121) u122 122),Z4140⟩,⟨Z495,(R u37 Z1908 37),Z3432,Z495⟩,⟨(R u96 Z820 96),(R Z2219 u108 108),Z3885,(R u96 Z820 96)⟩,⟨(R u96 Z1213 96),(R (R Z2458 u44 44) u64 64),Z4015,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1712,(R u121 Z3137 121),(R u65 Z118 65)⟩,⟨Z516,(R u101 Z1986 101),Z3570,Z516⟩,⟨(R u114 Z924 114),Z2343,Z3921,(R u114 Z924 114)⟩,⟨(R Z1336 u122 122),(R u52 Z2598 52),Z4039,(R Z1336 u122 122)⟩⟩,⟨⟨Z179,Z1796,Z3227,Z179⟩,⟨(R Z586 u28 28),Z2050,Z3680,(R Z586 u28 28)⟩,⟨Z1017,Z2372,Z3944,Z1017⟩,⟨(R u124 (R u96 Z1438 96) 124),(R u37 (R u21 Z2720 21) 37),Z4089,(R u124 (R u96 Z1438 96) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1866 u108 108),(R u124 Z3302 124),(R u65 Z441 65)⟩,⟨Z777,(R (R Z2138 u44 44) u58 58),Z3763,Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2399,Z3992,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1541 96),(R Z2855 u120 120),Z4115,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1654 96),(R u121 Z3037 121),Z4153⟩,⟨Z499,(R u101 Z1933 101),Z3439,Z499⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2287 37),Z3900,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u96 Z1225 96),Z2465,Z4021,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u114 Z1752 114),Z3158,(R u65 Z130 65)⟩,⟨Z521,(R u101 Z1998 101),Z3578,Z521⟩,⟨Z936,Z2348,Z3928,Z936⟩,⟨(R Z1340 u122 122),(R Z2641 u116 116),Z4044,(R Z1340 u122 122)⟩⟩,⟨⟨Z184,Z1800,(R (R Z3236 u59 59) u64 64),Z184⟩,⟨(R (R Z591 u28 28) u44 44),Z2064,Z3713,(R (R Z591 u28 28) u44 44)⟩,⟨Z1036,Z2379,Z3950,Z1036⟩,⟨Z1500,Z2753,Z4100,Z1500⟩⟩,⟨⟨Z469,(R u37 (R Z1888 u5 5) 37),Z3317,Z469⟩,⟨(R u15 Z782 15),(R (R Z2164 u108 108) u122 122),Z3854,(R u15 Z782 15)⟩,⟨(R u85 Z1106 85),Z2411,Z3996,(R u85 Z1106 85)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R u57 Z2925 57),Z4122,(R u27 (R u15 Z1565 15) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u27 (R u15 Z1572 15) 27),(R u121 Z2937 121),Z4128⟩,⟨Z478,(R u101 Z1894 101),Z3327,Z478⟩,⟨Z792,Z2170,Z3876,Z792⟩,⟨(R u21 Z1142 21),(R Z2432 u79 79),Z4003,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u37 (R u1 Z1672 1) 37),(R u124 (R (R (R Z3102 u108 108) u116 116) u122 122) 124),Z4167⟩,⟨Z504,(R u101 Z1941 101),Z3521,Z504⟩,⟨(R u85 (R u65 Z873 65) 85),Z2330,Z3908,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1282 u91 91),(R u121 (R u114 Z2516 114) 121),Z4027,(R Z1282 u91 91)⟩⟩,⟨⟨Z159,Z1760,Z3199,Z159⟩,⟨Z542,(R u56 Z2028 56),Z3645,Z542⟩,⟨Z959,Z2362,Z3934,Z959⟩,⟨(R u96 Z1431 96),(R u56 (R u52 Z2653 52) 56),Z4080,(R u96 Z1431 96)⟩⟩,⟨⟨(R Z298 u69 69),Z1817,Z3259,(R Z298 u69 69)⟩,⟨(R Z617 u108 108),(R u57 Z2080 57),Z3722,(R Z617 u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2388,Z3956,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1519,(R Z2803 u120 120),Z4105,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1644 96),(R u121 Z2942 121),Z4135⟩,⟨Z489,(R u101 (R Z1904 u69 69) 101),Z3337,Z489⟩,⟨(R u96 Z817 96),(R (R Z2195 u44 44) u59 59),Z3881,(R u96 Z817 96)⟩,⟨(R u85 Z1166 85),Z2444,Z4008,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z3117 57),(R u1 Z104 1)⟩,⟨Z510,(R u37 Z1974 37),Z3564,Z510⟩,⟨Z897,Z2340,Z3917,Z897⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4036,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z176,Z1782,(R Z3209 u122 122),Z176⟩,⟨Z565,Z2044,Z3665,Z565⟩,⟨(R Z988 u91 91),Z2369,Z3941,(R Z988 u91 91)⟩,⟨(R u124 Z1435 124),(R u37 (R u21 Z2710 21) 37),Z4084,(R u124 Z1435 124)⟩⟩,⟨⟨Z404,(R Z1840 u44 44),(R u96 Z3294 96),Z404⟩,⟨(R (R Z666 u69 69) u79 79),(R u121 Z2102 121),Z3759,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1065 85),(R u15 Z2392 15),Z3982,(R u85 Z1065 85)⟩,⟨(R u96 Z1538 96),(R u56 Z2815 56),Z4112,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1651 96),(R u124 (R u121 Z3026 121) 124),Z4148⟩,⟨Z496,(R u37 Z1910 37),Z3433,Z496⟩,⟨(R u96 Z822 96),(R Z2220 u108 108),Z3886,(R u96 Z822 96)⟩,⟨(R u96 Z1216 96),(R Z2459 u64 64),Z4016,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1735 u50 50),(R u121 Z3138 121),(R u65 Z125 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u101 Z1987 101),Z3572,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u114 Z925 114),Z2344,Z3922,(R u114 Z925 114)⟩,⟨(R Z1337 u122 122),(R u52 Z2604 52),Z4040,(R Z1337 u122 122)⟩⟩,⟨⟨Z181,Z1797,(R (R Z3232 u59 59) u64 64),Z181⟩,⟨(R (R Z588 u28 28) u44 44),Z2052,Z3707,(R (R Z588 u28 28) u44 44)⟩,⟨Z1018,Z2373,Z3947,Z1018⟩,⟨(R u124 (R u96 Z1439 96) 124),(R u101 (R u85 Z2736 85) 101),Z4090,(R u124 (R u96 Z1439 96) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1868 u108 108) u116 116),(R u124 (R u96 Z3303 96) 124),(R u65 Z446 65)⟩,⟨(R u15 Z778 15),(R (R Z2140 u44 44) u58 58),Z3764,(R u15 Z778 15)⟩,⟨(R u21 Z1081 21),(R u15 Z2400 15),Z3993,(R u21 Z1081 21)⟩,⟨(R u96 Z1542 96),(R Z2856 u120 120),Z4117,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1655 96),(R u121 Z3039 121),Z4158⟩,⟨Z500,(R u101 Z1934 101),Z3465,Z500⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2304 101),Z3901,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1235,(R Z2482 u108 108),Z4022,Z1235⟩⟩,⟨⟨Z141,Z1753,(R (R Z3179 u58 58) u64 64),Z141⟩,⟨(R u27 Z522 27),Z2011,Z3579,(R u27 Z522 27)⟩,⟨(R u27 Z944 27),Z2356,Z3929,(R u27 Z944 27)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2642 u116 116),Z4045,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z185,Z1808,(R Z3237 u59 59),Z185⟩,⟨Z597,(R u57 Z2067 57),Z3715,Z597⟩,⟨(R Z1037 u116 116),Z2382,Z3951,(R Z1037 u116 116)⟩,⟨Z1506,(R u56 Z2767 56),Z4101,Z1506⟩⟩,⟨⟨Z471,(R u101 Z1889 101),Z3318,Z471⟩,⟨(R u15 Z784 15),(R (R Z2166 u108 108) u122 122),Z3861,(R u15 Z784 15)⟩,⟨(R u85 Z1109 85),Z2413,Z3997,(R u85 Z1109 85)⟩,⟨(R u27 Z1566 27),(R u57 Z2928 57),Z4123,(R u27 Z1566 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

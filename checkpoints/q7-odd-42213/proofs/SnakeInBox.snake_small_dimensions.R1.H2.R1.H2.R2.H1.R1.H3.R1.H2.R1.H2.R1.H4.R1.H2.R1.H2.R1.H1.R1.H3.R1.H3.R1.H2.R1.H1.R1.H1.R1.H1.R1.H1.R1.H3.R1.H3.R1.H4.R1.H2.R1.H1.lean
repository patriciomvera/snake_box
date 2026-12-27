import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 85771570872336) (lf 286725) (lf 286725)) (lf 4094009381) (lf 7315628109) (lf 2023669)) (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125460) (lf 14295916741) (lf 9445872510601273245884)) (node (node (lf 1237141) (lf 123159530176596) (lf 1237141) (lf 1237141)) (lf 106115557138589) (lf 121510330736797) (lf 3326247)) (node (lf 1351843) (lf 1614019) (lf 9076870067985174806694) (lf 3408215))) (node (node (node (lf 2483101701) (lf 10469269532) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 5436465167) (lf 16980582645)) (node (node (lf 82209907429036952849055752) (lf 117659824472116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170428463366166) (lf 1843415) (lf 141304359002361)) (node (node (lf 120409073885339) (lf 15772418144) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956091) (lf 6510338127) (lf 3424565)) (node (lf 6641602578041397330052) (lf 1630279) (lf 1925227) (lf 3539297))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 1712209) (lf 17249018089)) (node (node (lf 29139004465171) (lf 15772155968) (lf 29139004465171) (lf 29139004465171)) (lf 94905178124558541550665754) (lf 8255152219) (lf 3227907)) (node (node (lf 6375612439) (lf 17047683198) (lf 6375612439) (lf 6375612439)) (lf 139650796044462) (lf 12986944728738600452128) (lf 3440961)) (node (lf 1384489) (lf 7896134315035445444742) (lf 15906480301) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 864788446912544936) (lf 5839167571) (lf 2072701)) (node (node (lf 14295670933) (lf 2031683) (lf 14295670933) (lf 14295670933)) (lf 68723839311925) (lf 68725987057693) (lf 3178773)) (node (lf 6510092321) (lf 106115557171377) (lf 1099005867595432100) (lf 3539273)) (node (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 3244411)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 15906513101) (lf 2007219)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996881045) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 1220745) (lf 16644735060) (lf 1220745) (lf 1220745)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3457321)) (node (lf 1351717) (lf 1613893) (lf 57731273269289) (lf 3539287))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 7449468943) (lf 7449862223) (lf 16980549845)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136902151184565) (lf 16711950549) (lf 141304358969537)) (node (node (lf 33537051025429) (lf 15435915366) (lf 33537051025429) (lf 33537051025429)) (lf 4362592303) (lf 69825364418639) (lf 3359031)) (node (lf 2751782919) (lf 47833655336967) (lf 1007723) (lf 3359079))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 4362477613) (lf 53331750395977) (lf 2056315)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 12819325107) (lf 14832853147) (lf 3350935)) (node (lf 6375858199) (lf 35738356162593) (lf 1585320401323032608) (lf 3547567)) (node (lf 89464347790445215167578120) (lf 40136939708425) (lf 7449927759) (lf 3482023))) (node (node (node (lf 13490004103) (lf 876579) (lf 13490004103) (lf 13490004103)) (lf 434227) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3522845)) (node (lf 10805813393) (lf 141300197695665) (lf 13208364209916567371846) (lf 3260747)) (node (lf 1417379) (lf 1925325) (lf 1657385143260479536) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 13758931085) (lf 2023603)) (node (node (lf 5301739535) (lf 15771959336) (lf 5301739535) (lf 5301739535)) (lf 9002839869819446395028) (lf 14967038151) (lf 141304358985967)) (node (node (lf 828750302433935496) (lf 126458199326806) (lf 828750302433935496) (lf 828750302433935496)) (lf 139100905906333) (lf 1826911) (lf 3195179)) (node (lf 10773132750418740527108) (lf 11953868503918561476612) (lf 15638257833) (lf 3293533))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 14966989007) (lf 16443416757)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 12953526441) (lf 2040021) (lf 141304224555201)) (node (node (lf 33537050976269) (lf 139653412798566) (lf 33537050976269) (lf 33537050976269)) (lf 8523341883) (lf 140202833862863) (lf 3506487)) (node (lf 6912532487) (lf 98530627489893313900199942) (lf 2056427) (lf 3506535))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 4362477585) (lf 53331750363153) (lf 8523833435)) (node (node (lf 10182981046450943836164) (lf 14362001475) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1548349) (lf 53332555817045) (lf 3514795)) (node (lf 10551960982613844475918) (lf 11806208975238779502624) (lf 13060772241828601151522) (lf 3342661)) (node (lf 92919941079177) (lf 12101532526851584983048) (lf 7449731119) (lf 3391859))) (node (node (node (lf 11342585993) (lf 2031651) (lf 11342585993) (lf 11342585993)) (lf 417811) (lf 14430134419) (lf 141304224768237)) (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (lf 95509714830349899919622172) (lf 139103053766869) (lf 3178789)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 128108608413863) (lf 3490127)) (node (lf 1532079) (lf 1794243) (lf 1657384043480219696) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1695823) (lf 1859795)) (node (node (lf 113261375774854) (lf 105565196386356) (lf 113261375774854) (lf 113261375774854)) (lf 4228177943) (lf 14430150857) (lf 9445881521099733975230)) (node (node (lf 6107144219) (lf 138552827412566) (lf 6107144219) (lf 6107144219)) (lf 9298010295745849426076) (lf 53332690001999) (lf 3326251)) (node (lf 12148088997) (lf 14295867589) (lf 16712016041) (lf 3440993))) (node (node (node (lf 4764803079) (lf 15771861020) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 13893165199) (lf 17114783975)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 1116998273120764072) (lf 2040009) (lf 1157564758855778496)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1040447) (lf 1144037465621479630) (lf 3326269)) (node (lf 127004935774343) (lf 127007083520135) (lf 7315497005) (lf 3211631))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 123709085556881) (lf 16980599003)) (node (node (lf 10537312389) (lf 15435874371) (lf 10537312389) (lf 10537312389)) (lf 68723570860085) (lf 53332555767885) (lf 3227913)) (node (lf 4362346525) (lf 106115691421873) (lf 15906414757) (lf 3408201)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 140203773452463) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 17046683683) (lf 24740957921293) (lf 24740957921293)) (lf 837768498751226002) (lf 1531274456545771588) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 16644636744) (lf 14429642899) (lf 14429642899)) (lf 103916399665309) (lf 139103322218701) (lf 3326245)) (node (lf 303139) (lf 565315) (lf 9076870068535266394278) (lf 3473749)) (node (lf 1053944579064430754) (lf 5436448837) (lf 811091) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 3020201997) (lf 7315496973) (lf 2056437)) (node (node (lf 95118293049477) (lf 13087604776) (lf 95118293049477) (lf 95118293049477)) (lf 1387137825643986964) (lf 9003002017000365523092) (lf 2089087)) (node (node (lf 1237129) (lf 126458065109076) (lf 1237129) (lf 1237129)) (lf 139101174472885) (lf 139103053717661) (lf 3375401)) (node (lf 1368227) (lf 1630403) (lf 1908841) (lf 3424599))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 6375989319) (lf 2040053)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396149972701069334) (lf 16711868617) (lf 141304359002337)) (node (node (lf 119859250954395) (lf 16644833376) (lf 119859250954395) (lf 119859250954395)) (lf 4362592303) (lf 8523620447) (lf 3473717)) (node (lf 1368103) (lf 47834058006599) (lf 893035) (lf 3195235))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 53331750412361) (lf 17249018041)) (node (node (lf 46731190509587) (lf 16644571200) (lf 46731190509587) (lf 46731190509587)) (lf 12819341499) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 6375858209) (lf 139654889193596) (lf 6375858209) (lf 6375858209)) (lf 1581121) (lf 1585320401457348640) (lf 3473729)) (node (lf 26940786647049) (lf 1646665) (lf 1135037413930401964) (lf 3408241))) (node (node (node (lf 9740061023700435124228) (lf 15033720928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 797232803100295312) (lf 6107603027) (lf 68727732019261)) (node (node (lf 99516339626117) (lf 2031811) (lf 99516339626117) (lf 99516339626117)) (lf 35738221912093) (lf 68725718556749) (lf 3227925)) (node (lf 53328528777233) (lf 141300197728441) (lf 1099008066618687652) (lf 3162443)) (node (lf 385069) (lf 1695949) (lf 7449976913) (lf 3342715)))) (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 14027432077) (lf 2056439)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 6936804533563976614036) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 1515669) (lf 138552693194836) (lf 1515669) (lf 1515669)) (lf 103915996946589) (lf 9298167940976811344028) (lf 3506473)) (node (lf 29140078370853) (lf 46734412161093) (lf 7047028777) (lf 3391835))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 7449731087) (lf 16980549813)) (node (node (lf 7674638256168252850312) (lf 16644472884) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622761) (lf 1843413) (lf 141304358772929)) (node (node (lf 51129237069845) (lf 15772467302) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956079) (lf 6376054863) (lf 3408183)) (node (lf 6912548903) (lf 56629748359175) (lf 1941739) (lf 3408231))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 5436448841) (lf 8523849851)) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (lf 12819325083) (lf 14967070875) (lf 3416479)) (node (lf 10551960966120767406094) (lf 11806208975238779502624) (lf 15101305041) (lf 3178821)) (node (lf 10920940888539839889416) (lf 44535120453641) (lf 7449927727) (lf 3506545))) (node (node (node (lf 110512261111943) (lf 1925155) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 188435) (lf 17047249022) (lf 188435) (lf 188435)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 3359007)) (node (lf 12953329821) (lf 7121298999747529801888) (lf 13208364209916567371814) (lf 3293515)) (node (lf 1532077) (lf 1695939) (lf 13577299093589848621104) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 15906611405) (lf 2056419)) (node (node (lf 113809185431687) (lf 16644374568) (lf 113809185431687) (lf 113809185431687)) (lf 9002857884217955877012) (lf 14967038103) (lf 141304358953199)) (node (node (lf 1269787) (lf 14362173526) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 53332690034775) (lf 3244331)) (node (lf 99517413531813) (lf 13758963909) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 14027448463) (lf 17114800375)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 136902151184553) (lf 16711950537) (lf 141303956119745)) (node (node (lf 85837127663781805736280084) (lf 2031723) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341883) (lf 140202699612375) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 1941613) (lf 3539303))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 5436416017) (lf 8523833403)) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (lf 35738222026805) (lf 68725987057755) (lf 3547567)) (node (lf 10551960982613441822734) (lf 1441187619047604256) (lf 1892579) (lf 3293511)) (node (lf 101716705222823) (lf 12101532530700077023240) (lf 69826438291535) (lf 3424627))) (node (node (node (lf 13490069641) (lf 2031779) (lf 13490069641) (lf 13490069641)) (lf 12550840499) (lf 8043744303020015894674) (lf 141304224653533)) (node (node (lf 5838659591) (lf 126457259802696) (lf 5838659591) (lf 5838659591)) (lf 106115557187765) (lf 121510733455517) (lf 3195173)) (node (lf 12953329809) (lf 9445602264933327044768) (lf 127008828350631) (lf 3375445)) (node (lf 1925295) (lf 1925339) (lf 1007715) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 16644177936) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 5436465223) (lf 1859763)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 170428463464486) (lf 16711868629) (lf 9445881521099197104318)) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1564735) (lf 69825498701911) (lf 3178801)) (node (lf 11342749829) (lf 13758931077) (lf 15638012073) (lf 3473761))) (node (node (node (lf 1543626759) (lf 16644276252) (lf 1543626759) (lf 1543626759)) (lf 16040583343) (lf 16040845519) (lf 17114783959)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 1117015867253227720) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200686117051) (lf 1843297) (lf 3350935)) (node (lf 127005338427527) (lf 127008023109831) (lf 13429788191944845393964) (lf 3285391))) (node (node (node (lf 40133315338247) (lf 14228414548) (lf 40133315338247) (lf 40133315338247)) (lf 106114751766697) (lf 1008921229322191048) (lf 16980598971)) (node (node (lf 12147990677) (lf 15436636262) (lf 12147990677) (lf 12147990677)) (lf 68723570860061) (lf 68725987057749) (lf 3522833)) (node (lf 6509830173) (lf 141300197744829) (lf 1099008067021586628) (lf 3424585)) (node (lf 8560081976655523119240) (lf 647245) (lf 131407143362735) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 17046986878) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 1531274456545771540) (lf 9445872513900345000124)) (node (node (lf 14429642887) (lf 138551887888456) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 123709890863261) (lf 3211559)) (node (lf 319523) (lf 581699) (lf 8781695141208057757862) (lf 3490133)) (node (lf 1417261) (lf 6241787981) (lf 811059) (lf 3473791))))) (node (node (node (node (node (lf 286739) (lf 10939924496) (lf 286739) (lf 286739)) (lf 7315234853) (lf 14027432133) (lf 2007267)) (node (node (lf 112710479093893) (lf 109962437656616) (lf 112710479093893) (lf 112710479093893)) (lf 11363464594523139899412) (lf 1761367) (lf 69826438225983)) (node (node (lf 1515671) (lf 14227955796) (lf 1515671) (lf 1515671)) (lf 106115557073053) (lf 139103053652125) (lf 3408169)) (node (lf 1466531) (lf 1728707) (lf 7047274569) (lf 3473751))) (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 7449731143) (lf 16712114357)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106115288703145) (lf 1761481) (lf 141304359002305)) (node (node (lf 119859250946194) (lf 138553498501216) (lf 119859250946194) (lf 119859250946194)) (lf 532543) (lf 69825364451415) (lf 3506485)) (node (lf 3154452519) (lf 56630151028807) (lf 909419) (lf 3228003))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (lf 4362477615) (lf 5436465225) (lf 16712016057)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 12685107379) (lf 14967087323) (lf 3293443)) (node (lf 4228079639) (lf 35738356260913) (lf 12986944728738600452128) (lf 3506497)) (node (lf 10920688686960707141640) (lf 44535120453701) (lf 1957999) (lf 3441009))) (node (node (node (lf 9731907719) (lf 15435874339) (lf 9731907719) (lf 9731907719)) (lf 864788446912544912) (lf 5704933395) (lf 68727731888189)) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311917) (lf 51132995575837) (lf 3293467)) (node (lf 53330676293661) (lf 106115557105825) (lf 1099008067021340836) (lf 3195211)) (node (lf 10994736881380318609442) (lf 1679555) (lf 7449976881) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 14832738501) (lf 2023651)) (node (node (lf 1171471) (lf 126455112319016) (lf 1171471) (lf 1171471)) (lf 9002857885867424759972) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 1515681) (lf 139652204838996) (lf 1515681) (lf 1515681)) (lf 139100905971885) (lf 9298167940976811278492) (lf 3522857)) (node (lf 29139809902597) (lf 46734143692805) (lf 16712016103) (lf 3178845))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 100949364644900102929432590) (lf 2007253)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614280873) (lf 16711852233) (lf 141304224751841)) (node (node (lf 51131384569883) (lf 16644882534) (lf 51131384569883) (lf 51131384569883)) (lf 8523358271) (lf 8523604055) (lf 3424567)) (node (lf 56627600613383) (lf 56630687948871) (lf 1958123) (lf 3424615))) (node (node (node (lf 10134610055) (lf 548899) (lf 10134610055) (lf 10134610055)) (lf 4362477609) (lf 6510223437) (lf 8389615707)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 12550824091) (lf 9224371956933029675162) (lf 3449251)) (node (lf 10551960982613844508694) (lf 1441187619047702576) (lf 9445746397716005126304) (lf 3227973)) (node (lf 10920940892388331929608) (lf 44535120437257) (lf 8523735119) (lf 3539313))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 3557187603) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 5838659603) (lf 116561655005256) (lf 5838659603) (lf 5838659603)) (lf 68723570810909) (lf 139103322218715) (lf 3490079)) (node (lf 15100813469) (lf 9445602264933595545776) (lf 13208337187768711561254) (lf 3342667)) (node (lf 1925293) (lf 1794255) (lf 1657385143260282928) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 14832738445) (lf 2056403)) (node (node (lf 113811198713999) (lf 138549740404776) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424645268) (lf 14430036119) (lf 9445881521099734106334)) (node (node (lf 1946378259) (lf 15772336214) (lf 1946378259) (lf 1946378259)) (lf 9298023808194401697964) (lf 69825498701915) (lf 3260715)) (node (lf 11611218085) (lf 14295834821) (lf 128108608430249) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 14966972615) (lf 16712130791)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711688377) (lf 1843401) (lf 1157564759124410592)) (node (node (lf 85837127663781805736230924) (lf 2031851) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 516143) (lf 140202699579599) (lf 3440955)) (node (lf 96218610196615) (lf 127007486189767) (lf 8389501005) (lf 3178861))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 6510223377) (lf 114248139091603012690067514)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (lf 68723839311931) (lf 68725718605909) (lf 3383707)) (node (lf 1318945) (lf 1441187618913386528) (lf 15906709731) (lf 3342663)) (node (lf 128104447385737) (lf 12101532530700077006856) (lf 110621361574202983892762670) (lf 3506547))) (node (node (node (lf 13490266249) (lf 16912449571) (lf 13490266249) (lf 13490266249)) (lf 12148170899) (lf 1744981) (lf 141304224653501)) (node (node (lf 712727) (lf 13422649416) (lf 712727) (lf 712727)) (lf 106115557187741) (lf 139103053766813) (lf 3227941)) (node (lf 15101075617) (lf 9445602263833815416992) (lf 131407143297191) (lf 3391829)) (node (lf 1532067) (lf 1053962173398220994) (lf 1007699) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 6376005711) (lf 1728691)) (node (node (lf 26939175854089) (lf 109963242962996) (lf 26939175854089) (lf 26939175854089)) (lf 170428463464470) (lf 1761493) (lf 9445881518900173848766)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 4362592315) (lf 6510338135) (lf 3375413)) (node (lf 12148121765) (lf 14295801989) (lf 136904835670185) (lf 3490145))) (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 16040452239) (lf 14966972559) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 1794139) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 17047576702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117039) (lf 53332690051153) (lf 3375425)) (node (lf 783718705347707014) (lf 127007486173319) (lf 16980484301) (lf 3309935))) (node (node (node (lf 40134925950983) (lf 14362001443) (lf 40134925950983) (lf 40134925950983)) (lf 106114751766673) (lf 941365585509941392) (lf 17114816731)) (node (node (lf 14295474325) (lf 1925187) (lf 14295474325) (lf 14295474325)) (lf 35738221977645) (lf 53332555767837) (lf 3358995)) (node (lf 4362346513) (lf 106115691389105) (lf 1099008067021586596) (lf 3457353)) (node (lf 8560118005452542083208) (lf 745549) (lf 140203773255855) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 1531270608053633044) (lf 9445872513899808129212)) (node (node (lf 117657878806662) (lf 139651399532616) (lf 117657878806662) (lf 117657878806662)) (lf 139100906021021) (lf 139103322218653) (lf 3227943)) (node (lf 417827) (lf 680003) (lf 9076843046387410583718) (lf 3539285)) (node (lf 3288703013) (lf 7315529805) (lf 679987) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14832771277) (lf 2007251)) (node (node (lf 112711552966797) (lf 116559507521576) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 1319061) (lf 15772319828) (lf 1319061) (lf 1319061)) (lf 139101174472877) (lf 9298167940976811344076) (lf 3424553)) (node (lf 1859747) (lf 1859779) (lf 7047274537) (lf 3490135))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 5302181903) (lf 2072821)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953526453) (lf 2040023) (lf 141304358969569)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 8523358271) (lf 6376087639) (lf 3522869)) (node (lf 56628003282983) (lf 56630687899719) (lf 876643) (lf 3342691))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 3288703017) (lf 6510223439) (lf 9445854497302812360888)) (node (node (lf 29139004465157) (lf 139650862661696) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 14832853203) (lf 3326211)) (node (lf 4228046863) (lf 35738356260897) (lf 1585320401457250336) (lf 3522881)) (node (lf 10920940892388331929636) (lf 57729259987013) (lf 8523735143) (lf 3457393))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 6107619411) (lf 68726792364093)) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311901) (lf 68725718556701) (lf 3326235)) (node (lf 53330676293649) (lf 141300197728433) (lf 1892455) (lf 3244363)) (node (lf 1433773) (lf 1794253) (lf 1657385143260479568) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 15906480325) (lf 2023635)) (node (node (lf 3154255887) (lf 11275165736) (lf 3154255887) (lf 3154255887)) (lf 9002857885867424759956) (lf 14430134471) (lf 14093884496544365527102)) (node (node (lf 1515657) (lf 123159664394326) (lf 1515657) (lf 1515657)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3162411)) (node (lf 10773096719422698307588) (lf 11953832472922519257092) (lf 15638257865) (lf 3277149))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 14027448519) (lf 2007221)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 1745097) (lf 141304224751809)) (node (node (lf 51131384602653) (lf 138553901154406) (lf 51131384602653) (lf 51131384602653)) (lf 516155) (lf 140202833862875) (lf 3473719)) (node (lf 6912598055) (lf 56630687883271) (lf 1925347) (lf 3457383))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 6510223433) (lf 8389615675)) (node (node (lf 10182836931262867980292) (lf 14228676692) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16845856923) (lf 1810525) (lf 3482023)) (node (lf 10551960982613844508686) (lf 1441187619047702560) (lf 1859683) (lf 3260741)) (node (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 8523735087) (lf 3359091))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 483379) (lf 14698602707) (lf 1711436585126035516)) (node (node (lf 5838659603) (lf 117661166649416) (lf 5838659603) (lf 5838659603)) (lf 68723570745373) (lf 123709890977949) (lf 3522847)) (node (lf 106113677893777) (lf 9445602264933595545760) (lf 13208364209916567142438) (lf 3359055)) (node (lf 1433763) (lf 1925327) (lf 1657385142991847472) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 15906480269) (lf 2056371)) (node (node (lf 113261375783055) (lf 139649252048936) (lf 113261375783055) (lf 113261375783055)) (lf 4228276247) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (node (lf 3959660571) (lf 16644751446) (lf 3959660571) (lf 3959660571)) (lf 9298023808194401632412) (lf 6510338139) (lf 3309867)) (node (lf 99517145063557) (lf 13490495621) (lf 16712016073) (lf 3408225))) (node (node (node (lf 1105927) (lf 10469859356) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 16040714439) (lf 16712130775)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 2040033) (lf 1157564759124213952)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8523341871) (lf 1008928926708973774) (lf 3277117)) (node (lf 127005338443943) (lf 127008023060679) (lf 8389500973) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 123709085573265) (lf 17114833147)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 33539064504349) (lf 51133398294557) (lf 3211529)) (node (lf 2214830097) (lf 106115691421881) (lf 15906709669) (lf 3375433)) (node (lf 6789194545579406164104) (lf 13490495625) (lf 140203773452495) (lf 3539315))) (node (node (node (lf 7379454313395251101828) (lf 16912769148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824083) (lf 51132995510293) (lf 9445872513900345131228)) (node (node (lf 5838659591) (lf 15772221512) (lf 5838659591) (lf 5838659591)) (lf 139101174472891) (lf 139103322218709) (lf 3309861)) (node (lf 1335331) (lf 1597507) (lf 9076870068535266394310) (lf 3424597)) (node (lf 1925307) (lf 1679437) (lf 1007667) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 7449747535) (lf 9224480056518695862450)) (node (node (lf 26940249612297) (lf 116560312827956) (lf 26940249612297) (lf 26940249612297)) (lf 170427658059798) (lf 16711950551) (lf 9408965512754617893054)) (node (node (lf 120407060603027) (lf 15033262176) (lf 120407060603027) (lf 120407060603027)) (lf 4362592315) (lf 69825498701903) (lf 3391797)) (node (lf 12148056197) (lf 7822338331541218279556) (lf 1117020816129196200) (lf 3514795))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 16040714383) (lf 17249018101)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 8254890043) (lf 6376104027) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 16913465468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105565935583406) (lf 1585320401457348688) (lf 3408193)) (node (lf 1035923583015338118) (lf 127008023044231) (lf 16980484269) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 14362632278) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 1728595) (lf 17114816699)) (node (node (lf 12147925125) (lf 1597547) (lf 12147925125) (lf 12147925125)) (lf 35738221977629) (lf 68725987057741) (lf 3522835)) (node (lf 6509830161) (lf 141300197744817) (lf 1062977070576468132) (lf 3490121)) (node (lf 8560118009301034123400) (lf 745551) (lf 1076488969238724782) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 105564391079976) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 1531274456545656852) (lf 9335178535360133824700)) (node (node (lf 12416376981) (lf 117661971955796) (lf 12416376981) (lf 12416376981)) (lf 106115557138605) (lf 139103053717709) (lf 3309863)) (node (lf 811043) (lf 811075) (lf 9076870068535266164902) (lf 3359063)) (node (lf 7315267629) (lf 6241755205) (lf 1666398938913718322) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a32ac5a90ca9 0x121a4a2c159064a 0x14642434947874e 0x1f6c3cc4949875a) (w 0xa2c30482949297 0x38e07181970517 0xce44a6c64b0d15 0x25462308488929f)) (q (w 0x254e33485f508f1 0x255619d833d03f1 0x2224abc5f50d15 0x180c33e49598822) (w 0xa9c147467d8d02 0x1fd43bf46818602 0x12344aec75712b7 0x15b42fd829e92bf))) (q (q (w 0x1b3c36887af0e62 0x6ac24687850f0e 0x1ca2367c3a70b12 0x148c4a749618fea) (w 0x25963f487e692c7 0x18142b249678f2e 0x69414d455f8abe 0x1c4c0c781e5066e)) (q (w 0x1b0435e86c30de2 0x15e22b2c0070d76 0x1a224b4c6110c36 0xb1c092496b8b8e) (w 0xa724b6c139027e 0x1cc44b7c68b0bee 0x1e1c36686d10ff2 0x17f424449718f06)))) (q (q (q (w 0x3d4134829c92e7 0x25de32b867692eb 0x118423d49798c52 0x35406f801a92f7) (w 0x25fe3fa87f292fb 0x14b4336868b0fca 0x3d424549818c96 0x25c4244498388c2)) (q (w 0x261623080f50a5a 0x19a44c3c9650f85 0x8cc0df49898bce 0x230c15b887e9317) (w 0x18843508976931b 0x22ac45688af12ef 0x1abc35688ba931f 0x249435988c49323))) (q (q (w 0x12e447649919322 0x12bc48449938962 0x265e4c9899591f2 0x266625c84b711e1) (w 0x248c4cdc4b511f1 0x1a9433d499d9332 0x1fd43b9499f8cae 0x1fa439f49a18efe)) (q (w 0x269615a898c9347 0x269e35486a11189 0x269c4a186af118d 0x26941588892934f) (w 0x195c33d498d931a 0xc0c315899e9353 0x26b63fa87949357 0x26c62a389af8fe6))))) (q (q (q (q (w 0x1f3e36a87cf0bfd 0x26ce15582af1125 0x230a4dac7db0e41 0x269c49f89410d4a) (w 0x1ebc3e48784936f 0x26ee4b0871c9373 0x1e5c4dec7e90ee9 0x21fc2cc88c2937f)) (q (w 0x270e4d6877e9383 0x270c24349c58a82 0x27261db857c938f 0x1d144e5c79f0f39) (w 0x1c7a4e7c547139b 0x1f6c3bb49d19346 0x27562fa868693a7 0xadc45549d7890e))) (q (q (w 0x19e24ecc9b310fa 0xc9c34549db8cae 0x277e3fa873c93bb 0x1cf24f0c6a31351) (w 0xd4c14d89e392c2 0x209c070882e93cb 0x27a6308828e93cf 0x22aa4f5c25b03f1)) (q (w 0x27be44e89ed8972 0x89611282210535 0x27c626785b30cfd 0x27ce31986371235) (w 0x27d647680e11139 0x1ea44fbc7f50f81 0x189431088ac93f3 0x22ac070890893f7)))) (q (q (q (w 0x1884314890893fb 0x1c5c3c9876a93ff 0x22aa500c1e507c2 0xa3a501c62b0c42) (w 0x10ac4eb4a0584ea 0x1b2438c4427884e 0x255c243471983ca 0xc3c315867a93af)) (q (w 0x282632d81f8940f 0x282e2a289af129d 0x279c06d80dd113d 0x151c4e6835293cf) (w 0x283e10481f8941b 0x6a508c7e90e3d 0x1c92471c87311c6 0xa0c509c77b0f3e))) (q (q (w 0x9a450bc47d142b 0x129425c89169433 0x23e425388ee9437 0x26fc2a44a1d9436) (w 0x28864ef87f2943f 0x1dea50fca1f08fd 0x1a843234a238f3e 0xab43234a258c66)) (q (w 0x6040c181dc944f 0x28ae3fa87a89453 0x1332516c6510d15 0x17f423e4a2f8cb2) (w 0x1c5e38b81e49463 0x281a4fbc9f70fe5 0x182433b4a3389fa 0x28de4ab8488946b)))))) (q (q (q (q (q (w 0x28e60b5830906e9 0x28ee1dd83b511dd 0x19b251ec9e3069d 0x1abc45c4a3f89c2) (w 0x290617682df1232 0x2792521c24d06a9 0x1a8448d8327049a 0x29160b1854493cb)) (q (w 0x116c20284090ab5 0x291e157889e8813 0xdaa524c3270535 0x6a525c2330456) (w 0x2432526c0d901a6 0xa6a527c8b70d52 0x29461938a3d947a 0x1c124d1c9a30fcd))) (q (q (w 0x1d0238fc71f0fd2 0x170a529c7070fb6 0x17f41404a55881e 0x29660b0854294af) (w 0x1b443fc878713ad 0xa6c39687310d9a 0x1e0a4ebc3270a36 0x29763fc8a5b8fb6)) (q (w 0x29864ee8a5f890e 0x146c4eb85f70bfa 0x584196835293af 0x29963ed875a94c7) (w 0x29a61e98a678f32 0x1cb2535c6570d29 0xa6c536c7f90fb6 0x3d414f4a6f8d16)))) (q (q (q (w 0x29ce36a872914e3 0x1fce36a87f312c5 0x1c4c53ac7d90d81 0x7040de4a77800e) (w 0x84c2e14a798306 0x78253dc55b0ac2 0x29f62e1820d0426 0x275a53fc30d03f1)) (q (w 0x1c1a540c1a30742 0x2a163e28a838fb6 0x16cc0c485f1038e 0x29fa543c55b0ac2) (w 0xcb44a64a7f85f6 0x1c53a87669513 0xa40e54a7587c2 0x2a364e585469517))) (q (q (w 0x2a3e36587e70cd9 0x1524548c9670cd9 0x26b64d687289527 0xc9428e82a30a8e) (w 0x9a413f4a9582c2 0x2a663ec8766952f 0x1d6254dc51b090d 0x156a54ec7750fd2)) (q (w 0x16f42ae4a9f8b7a 0x9dc32d861e9543 0x2a96134829a9547 0xbf617e831103f1) (w 0x262188c1990ab9 0x26bc3454aa7846a 0x58429185471553 0x1b243634aab865a))))) (q (q (q (q (w 0x15841068a548d8f 0xab40cc855d03c2 0x9e432e861e8d93 0x170c15981eb0d6e) (w 0x11bc1cf800b14fa 0x295636483f514f6 0x15223f9c7f30fc9 0x60c0de4aad82c2)) (q (w 0xd4a558c055155f 0x272c29f4ab382c2 0x148c55bc7fd156b 0x178c343496392c6) (w 0x1f943fc853f0cd2 0x1e0c36a86cd0f2a 0x1e0e24386d58efe 0x1cc455cc79f0f0d))) (q (q (w 0x1af43a5838e9577 0x2afe1f08763157b 0x2a9206bc0d71409 0x196430f4a05864e) (w 0x1374065847a8cb3 0x2b0e325866c9583 0x192c291833914dd 0x259e4b3854894df)) (q (w 0x2b1630184910d29 0x2b1e2a189cd069d 0x19a24e3c9c70a85 0x11ec3bb86cd0fd6) (w 0x2b2e055880a9593 0xd3a566c461090d 0x2b3e14089d193a2 0x191a568ca910a85)))) (q (q (q (w 0x2b143234ad38c46 0x1246248869c958b 0x74e11581d30379 0xa7a56ac65f03f1) (w 0x2b662468ad79576 0x1d7a56dc5b70cd5 0x2b76385875f8f3e 0x162c22781cd07a6)) (q (w 0x9a45374adf849a 0x2b8e22a854695c3 0x2b963cb84410a91 0x1faa513c625144d) (w 0x19a423f89d393a6 0x15742b085b30712 0x19b42fa847a95cf 0x1b443f5877b15d3))) (q (q (w 0x1b4639087250d9a 0x1b0c360c6c1000d 0x1b343bb847a8d87 0x19b414087eb0bfa) (w 0x188c2ad46cd8da2 0x1dde0d18ae08e43 0xdc6119822b06e1 0x19b23bdc5230a85)) (q (w 0x2fc23f47eb85a2 0x1c1e4a5870695d7 0x1c324a5c1cd0a92 0x2bb60e6870d8da6) (w 0xa6c577c6d30e65 0x2bce13a801a95e3 0xf4a57ac1b703f1 0x258a57bc44f0b16))))))) (q (q (q (q (q (q (w 0x1b4c3934af9889e 0x1c9e53b81e48da7 0xa2c147819f15e5 0x1fce3f9866c94ef) (w 0x1584015840f073d 0x18940cc86c90aba 0x1b46368828095f7 0x9dc30f4afd8bee)) (q (w 0x6c0fc84710cbe 0xf3a57fc19b032a 0x1c4c0f24b01889e 0x2c0e2fa86688e27) (w 0x7e2582c76707c1 0xbe40fc4b0785e6 0x65c5794b098616 0x19ba579c295051e))) (q (q (w 0x17d43364b0b9346 0x1dd43f38479161b 0x1f243e346cb8d96 0x17c43f3c79b0f8f) (w 0x17042ae4b0f8a92 0xe7c0158a549623 0x188c2ae8561081e 0x2c4e019839e94ab)) (q (w 0x9e258ac7c90eb9 0x115440740bb8176 0x1f409f4279889e 0x2c662df855c962f) (w 0x158458dc38908f9 0x2c7e2fb868a963b 0x6f2590c4d908f1 0x1aec0034b2395f6)))) (q (q (q (w 0x1f2438446bd8d7a 0x1c55e86ba8e13 0x2af656b848a8d77 0x271a56ac5b115a9) (w 0x246a4e3c46109b6 0x275c4574b2595c2 0x2ca619282a0964f 0x74a595c6570d2d)) (q (w 0x118454d41d38306 0x277e4ef877e965b 0x246a597c269053d 0x29fc5794b318a3a) (w 0x18840c181b7055a 0x2cd60cf801a9667 0x122a4c0c3391301 0x189453b4b378bfa))) (q (q (w 0x2ce628e854694ef 0x151a51dc44f1475 0x146c59dc48d1386 0x2cfe1c48a7a967b) (w 0x28c055808108b5 0x27342a44b4182d2 0x59426e8353139b 0x1844048b41104e)) (q (w 0x22742278adf00b2 0xc9c45083b70776 0x8d4457824d13ae 0x22b40de88990d42) (w 0xad44ec8a4703a6 0x60c0d182af056e 0x12c429d80550742 0x1a845938898948f))))) (q (q (q (q (w 0x68c45688a10d5e 0x2a525a1c4a70742 0xb414880f504ce 0x2ac05381690116) (w 0x2b7c02c8061103e 0x275c47e8897089e 0x27941338290968b 0x5540b4808b005a)) (q (w 0x18440980ab014e 0x28744448adf00b2 0x1a8425c84a7168a 0x1840aa8aca93cb) (w 0x1e5457b854700b2 0x113c3bf87f50eae 0x22e445a8b2d0a36 0x279445b89a710fe))) (q (q (w 0x2ccc55781e70456 0xfbc1d081a30d5e 0xf0421c842f07c6 0x60c4be84b9094e) (w 0x292a4f2c38300aa 0x2bec41e81bd0602 0x14fc2a384dd02aa 0x2cb43bf87f50f2a)) (q (w 0x60c4d388c50a36 0x2b2e47d844f1216 0xc5c40e81690155 0x2b7c53b805900c2) (w 0x22540f381f10456 0x60c4be81a3037a 0xe845658afb0686 0x15cc2b880550706)))) (q (q (q (w 0x2d0c4f2891911f6 0xf041f7842f0872 0xe0c52384a70972 0x279625889fb00aa) (w 0x226421a8a6b164d 0xad41e088ad1142 0x191c25384b9055e 0xe8431a81a313ca)) (q (w 0x15d42b880550706 0x113c59d49e593f6 0x29de4ae8af6948f 0x21fc45c88b5165a) (w 0x2b2e35788b7134e 0x1b02593c7591601 0x1d9c56f87d900ba 0x33459683e1134e))) (q (q (w 0x1e1426884d9018a 0x1dd43e4847908fa 0x2c9c1e787e90eba 0x11cc30f46c188c2) (w 0x1dd60308ade8ebb 0x222450e88b91026 0x2cce0748110964f 0x2ac051840b08b5)) (q (w 0x2d163fa87029687 0x2aa5a3c9d71111 0x904128881300e2 0x204a5a4c16106a6) (w 0xb7c128883102d2 0x2d240aa8a5106a6 0x281439487f50e7a 0x10bc5408269064e)))))) (q (q (q (q (q (w 0x1541c183c10872 0x1ca625389e50346 0x29c543802f073d 0x12c402c80611026) (w 0x23bc51d8adf0b16 0xe0c1d0824d13ae 0x8ac21c842f07c6 0x68c39481bd168e)) (q (w 0x15cc2b883a10306 0x1541c184a70782 0x158401681a08e53 0x1b044058389014e) (w 0x2b2c45b805900c2 0x70413d81830346 0x22c442488b51172 0x2cf2360c6af117e))) (q (q (w 0x1b02528c15501ea 0x22d4227858b0962 0x10bc20c83a10d5e 0x79c1c183c10872) (w 0x60c0e081bd0456 0xce44c246c180aa 0x12c445c88b71503 0x1b063608647056a)) (q (w 0x7e4166811d0eb9 0x17fc324867f0b7e 0x1d9c3ec87a50aa2 0xbf4526813b07c2) (w 0x133c26884d902aa 0x2b0429f85471052 0x1e7c3b987950faa 0x2cb43bf87870fea)))) (q (q (q (w 0x6dc227826908c2 0x22c445f88b70a36 0x22e443f88b51092 0x269425886470d5e) (w 0x159c0c187290d82 0x15cc2b883a10c6a 0x10641f683ef13ca 0x1541c184a70782)) (q (w 0x1ca61928aa48d83 0x9a422780f51529 0x1a844d3891b11fa 0x207a3aec9e50346) (w 0x43c44b80ab0eea 0x74c47e88c7021a 0x191c53582b7056a 0x10bc21c86c10eba))) (q (q (w 0x68c25383c1086a 0x1541c183a10c6a 0x74e25c85750ae2 0x1184360c0f51579) (w 0xe840d184b11216 0x129c48c89e504d2 0x1b420e9c62303a6 0x9fa368c2ed0196)) (q (w 0x1b54596475d93a2 0xf0236ac4db0c96 0xb3430f47678972 0x146c36a4775859e) (w 0x1dde3bb81d28dab 0x1f562db82eb0cd5 0x9a419281611479 0x68c36049a585c2))))) (q (q (q (q (w 0x243448d84610742 0x270c29f49d184d2 0x147451ec98313cb 0x2a1e02c8110949b) (w 0x1ddc25884a713a1 0x29362278a4c8eef 0xd42163c2c70629 0x1d141aa431584a2)) (q (w 0x1e762a4879d0f3e 0x2a561518abb0915 0x2aee3fa877f1599 0x9a428e80f515b1) (w 0x1aa41d081a31172 0x68c4d247778eee 0x1dde253877703a6 0xe840b0851d138d))) (q (q (w 0x2284258889f03a6 0x1e0a4d2c777094e 0x1aa4457864b0a36 0x136c23089a51132) (w 0x74c1d088a1113e 0x1dde25884a70eee 0x19843b98b3f08f1 0x14742308abb09b6)) (q (w 0xf8c1f786250742 0x1541c184b90782 0x269617f8b068f07 0x1e0c48d8a3b12c5) (w 0x1ddc25c83c10ae6 0x15425383830ae2 0xa423c1c1d309b6 0x293445a49c7833e)))) (q (q (q (w 0x136c3c186a91172 0x129c25c81d30742 0x6f45288a4a8f07 0x60c4be83a115e6) (w 0x258a51dc38300aa 0x28ec180882f09c2 0x293c45b88ed089e 0x12c40e9878311fe)) (q (w 0x1ddc25c86250c86 0x1a7c35b4783894e 0x28ee1a186610c2e 0x18944be8b350521) (w 0x2c1cf8a7a92fb 0x15cc1198a3b12fa 0x10d43c186250962 0x12e41e083ef07c6))) (q (q (w 0x190c3bb8183094e 0x15c42ba853b0cc2 0x74c31a838300aa 0x12e41e083ef1646) (w 0x60c25384b10eee 0x15cc2b880550706 0x2b4a3bbc1d30cc2 0x18d40c181bd056e)) (q (w 0x1e0e3bb857100aa 0x29ec4becb130ab9 0xf041f185c30c46 0x12e424286610706) (w 0x23fa51dc4b100aa 0x12c451d8a4b894e 0x1a7421a87669477 0x2c9a248c3830922)))))))) (q (q (q (q (q (q (q (w 0x43408780ab0daa 0x10bc56984a7056a 0x18d425384b90782 0x8d40d183830742) (w 0x8ac0db80551476 0x1ddc3c181e703e6 0x74e0e985710ae6 0x191c15789d1115d)) (q (w 0x12440e984a70c46 0x1ddc3c182330962 0x15d42b880550c6a 0x8d625b892683a7) (w 0x12e434a84350781 0xe0c3238ac50c06 0x1b5415b81bc8dab 0x60c11a84910466))) (q (q (w 0x26ec140449180aa 0xd4c4f182a08dab 0x15d40e984908ecf 0x8d2248c6350ae2) (w 0x2b741e8457583a6 0x170c4be4777839a 0x12e41e083e314f6 0x188c1c184a70962)) (q (w 0x1540c181bd03ce 0x1a8449085730ae2 0x15d435381d30382 0xf0c4ce41bd8922) (w 0x139c368478383a6 0x68c13486c08da3 0x2bec451497d88c2 0xe84258890112fa)))) (q (q (q (w 0x1a8449085730ae2 0x243c3c181bd1116 0x74c24885750d4e 0x2bfc52a47838706) (w 0x126c35386a11242 0x18d402a83830306 0x222c0db85730ae2 0x1e0c1db83bb037a)) (q (w 0x74c24885750d4e 0x139c36641bd8c46 0x274c33643b785da 0x32c273897b0923) (w 0x3d454a457185da 0x17cc34745738672 0x9644d245758ad2 0x25ea3c1c37306de))) (q (q (w 0x155c146497d89ce 0x16fc4aa49d18cf2 0x195c181867906de 0xdd412e89549477) (w 0x8241464a4d86de 0x294610686790c2e 0x11ea52ac45307a5 0x124632584e70922)) (q (w 0x11ea55dc5c70d0d 0x4645004ac589ce 0x27dc2f74117822e 0x1fe2565c6870233) (w 0x154c2be4ad98fb6 0x4fa579c6350b1a 0x17640fc4afb80fe 0x8c4105826295ff))))) (q (q (q (q (w 0xf52583c37306de 0x8241454b13953a 0x14b44a04b2386ea 0x1dfe5a2877e964f) (w 0x268423d41c98392 0x16343234b3592a2 0xbd418281f8967b 0x2d164dc848a967f)) (q (w 0x18d459e4b478ade 0x2d2621b85e0967b 0x15b2108c211027d 0x1f6c3e24b4b8bf2) (w 0xcdc2928a00969b 0x10741fe85b70662 0x17bc2f486890d0e 0x1fd43ed87c10ff2))) (q (q (w 0x6ac2b787a90f5a 0x17ba3d4c5c70c96 0x26842454b4f8f82 0x268623083a712f6) (w 0xa8a5a8c52d129d 0x1fe4397868f0bee 0x1eb43d787db0f92 0x1e7c3d8856c96a7)) (q (w 0x122c54a87870bf6 0x17ec39982a28f0f 0x2d4c3ff856b0e92 0xce407a852d16a2) (w 0x2a565a9856a8e67 0xb0439687db0e69 0x1cb656c87ac8583 0x1eba39ac64b1595)))) (q (q (q (w 0x23c08b47af8f92 0x2b2e1d085808f93 0x1d6a56cc0db0515 0x8ac1b9475b969a) (w 0x2d4e5a5848a969b 0x158a5aaca5d12a1 0x171c4814b578b66 0x283e1168a0e96b3)) (q (w 0x3d42968b5516a1 0x36c562883a96ab 0x12c2be4b5b817e 0xa541398a0e96bb) (w 0x17c214ac375051e 0x16025afc669130e 0x186c1464b618aa6 0x2d962ae8b638c0a))) (q (q (w 0xa425b3c45307a9 0x1a5a5b4c6050c36 0x1b1c0034b6b8462 0x4d403c81168d8f) (w 0x158a03cc1570266 0x1841ea4b6d841a 0x271e31789c696df 0x1e1a399c5c70e65)) (q (w 0x23f42308b71874e 0x1a325b9c90d1236 0x2407e4a219442 0x1d6c2f74b758016) (w 0x1d1e3a487468eb7 0x2d1a5bbca5d0911 0x1a325a3c5c7074e 0x1f6c3d6472d8e5a)))))) (q (q (q (q (q (w 0xc1c17b81f88f5b 0x2dee313867896f3 0xc625bec0cb1589 0x2cd218cc1e703e2) (w 0x18452a4b3588c2 0x1bbe3a486ee96ff 0x1d361f08a990e99 0x158a54cc5b5157d)) (q (w 0x16ac33c4b818c26 0xdbc14782950c2e 0x182c34e42958606 0x9d407e469b8d36) (w 0x1a76017895881fb 0x177a4acc04f154d 0xe0c1e045df8b5a 0x11ce1c284728783))) (q (q (w 0x6fa1cfc381073d 0x16b42f041bf8306 0x170e2d585c28bc3 0x262a0d0c1810341) (w 0xb3405d498b8306 0xb360c08a0e8177 0x1a02507c5ad1691 0x168c2dd468181b6)) (q (w 0x6ce0bd81b28b77 0xe3a1c8c3790721 0xdec1d8438f86f2 0xece1bd83b28763) (w 0x15422eac5a50ba9 0x5e40c745518b4e 0x6460bc8190831f 0x2c62550c6271541)))) (q (q (q (w 0x3d45944aa78c4e 0xc361868a509633 0xeda528c5ab14f9 0x14a421343b78196) (w 0x29f62d18a98884f 0x1b2254cc585168d 0x189c51d46c98c4a 0x1ea62c387a89477)) (q (w 0x1a2b2c1790ac9 0x1afc00346c58d8a 0x1afe36e80b4800f 0x79205ac6df0169) (w 0x1c440f246dd8e1e 0x79638a81e48dbf 0xf82387c76307c1 0x1da41f047118eca))) (q (q (w 0x1d8e3b583e08e2b 0x10b21f0c76d07c1 0x1dc421647658ede 0x130e3c584c2885b) (w 0x15423b4c7a50aa1 0x1e8c2a8476b8f4e 0x1db63e885fe8aa3 0x17fa3b7c7d30bfd)) (q (w 0x1f8c32a45ff8fae 0x19563f086548ee3 0x1afa375c7f50dd5 0x1fd43b246bf8fea) (w 0x130e3f484c28ecb 0x1dba3b6c7e90ed9 0x1e7c376476f8fb6 0x10b63cf842c8ddb))))) (q (q (q (q (w 0x1b6a374c7490dd1 0x1d2405a46db8e92 0x1b763ee86dc816b 0x1bca387c7dd0e1d) (w 0x1f7c00346f38fbe 0x1b7e3ef86de800f 0x1542388c7df0e21 0x1f6436c45518fbe)) (q (w 0x1b8e3ec86e28db3 0x1bf237ac7d90de9 0x1f643b446fd8fb2 0x1d3e3dd874e8e93) (w 0x1c520f2c7bb03c9 0x1e4c37247158f76 0x1d4e3c987528dcb 0x1b123b4c7930f21))) (q (q (w 0x1e4c3b146c58f26 0x1be639d86f88ec7 0x1c02373c73b0dcd 0x1cec39c47018e76) (w 0xfae1f5801a8e73 0x6a1c2c3850035 0x213c00d43818702 0x1e2e46f801a8e77)) (q (w 0x6a1bbc3770035 0xe1c00d43838706 0xf961f2801a870f 0x6a1f8c3f10035) (w 0x232c00d47919106 0x1e7e467801a8f27 0x6a3d1c8b30035 0x23ac00d47a591ce)))) (q (q (q (w 0x1eee469801a8f4f 0x6a3e8c8db0035 0x226c00d47d391ae 0x1f66406801a8faf) (w 0xfd200dc82b0035 0x214c1fa40198032 0x3e00783f48fb7 0x1f6a00ac01507e9)) (q (w 0x61405d43f590de 0x5de0bb873a8177 0xdda39dc86d0f15 0x61c1c3437790a2) (w 0x1dae0bf876a870f 0x1d222a8c17f0aa1 0x210c3c8474982fe 0x1e4642b87928f17))) (q (q (w 0x1e8a3c9c85b0f3d 0x21dc3d2479f9096 0x1e9643d87a68f47 0x1f423d3c85f0f75) (w 0x218c3e947bb90ce 0x1f4e42387d68fa3 0x6a3ebc8050fb1 0x18ac186401b9046)) (q (w 0x1f661bc8a7c861b 0x28ea364c5990d91 0x278c1a547db8d4a 0x1c9a3eec32512ea) (w 0xa040c6826d04d6 0x6447147df850e 0x1f8649a800f002a 0x1f8e19280f50539))))))) (q (q (q (q (q (q (w 0x1ffc3f4caef0539 0x9a419c8b510feb 0x14c400a480581ea 0x9d4148480d8a5e) (w 0xe9c452482b8332 0x8ec19f484f913a 0x214e32b8a6b0d32 0x220e29585270ec5)) (q (w 0x1f8a44dc5c71149 0xb9c41348b384d2 0x1f240a848cb85c2 0x1f260a88091029a) (w 0x25d23eec2df0fb9 0xc9436ac2690daa 0x234e4b88950919f 0x151246bc33d06e5))) (q (q (w 0x8e405148db899e 0x118c53a48df845a 0x113c1ea48e788ca 0x28ee38681ce91d7) (w 0x28444de8a310501 0x19ec1068a0894eb 0x2bf43664a098cfa 0x69c0d687268d9b)) (q (w 0x29f632b8698834f 0x2bf612e825903f1 0xf82516c5151459 0x17c2594c447089a) (w 0x17a24f8c54913e2 0x71a5a3c5a30b4a 0x206a5a4c17b02f2 0x2d46439893515fa)))) (q (q (q (w 0x1ede3b187b70b75 0x145451689af0a85 0x9c414e4b8389a2 0x2e1e2688478970b) (w 0x11ea5c4c63b14f9 0x1e544de897f12ae 0x1f825c5c5430f2e 0x2e2421d8b8d8a66)) (q (w 0x22a5c4c63b1656 0x6ac2b64b8f8822 0xce4291868c9723 0x2e56209867a9727) (w 0x2e2632b89db1712 0x19ec20984f10fc1 0x1e7a5cbc65713b6 0x2e6600780150032))) (q (q (w 0x179a5cdc1a9053d 0x171c2b44b9d8b66 0xcce199868a973f 0x25ba5d0c1250279) (w 0x1e843ca8aef12fe 0x2e8e327866c92df 0x18ec34f4ba585b6 0xdf41bc8478974f)) (q (w 0x86c10e868c9753 0x2eae35289da843b 0xa6a5d6c3a107a5 0xb545d1421b8436) (w 0x106020856c975f 0x2ec621184290ad1 0xa6a01fc03f0081 0x169434340418636))))) (q (q (q (q (w 0x194c3454bb38b52 0x107c3434bb58642 0xf4a5dbc51f0a8e 0x940e54bb98886) (w 0x2ede2f98bb69777 0x1a225ccc8c11731 0xff44a94bbd8ca6 0x543d343f987f2)) (q (w 0x2efe48a8019001e 0x732533ca6707a9 0xd3a529c35314a6 0x29a42a44bc18e8e) (w 0x2ed65da8a0094d3 0xd4a5e1c46308f1 0x196c33f4a219442 0xec63aa83b0978b))) (q (q (w 0x2c125e3caef0f65 0x2e1a5e4c51f0a2a 0x1a844ed4b8788c6 0x16c434a893c9797) (w 0x6140c0828c979b 0x2f362d68bcc979f 0x125a5e8c6170521 0x299c29f4bd38742)) (q (w 0x208c1808bce94cf 0x1cf44b0829c97ab 0x16dc585835497af 0x9cc1494b0b85ca) (w 0x15dc11b8aae97b3 0x26fc23f4aaf8afa 0x2f760d5876697b7 0x2f7e2a189bf08f5)))) (q (q (q (w 0x2f2a5f0c23b0bbd 0x26bc3434b95972a 0x192c3434be38a86 0x2f9e040813e97cb) (w 0x2fa6291832d1441 0x151a5f5c9af1299 0x6bc14d4bb19762 0x6c414f4bed8646)) (q (w 0x107c20d856897df 0x9040ef441b9762 0xf3c4644bb18346 0x151a5f8c37b06f2) (w 0x6f42bc4bf38a42 0x18cc34181bd8aee 0x2fde05b812497eb 0x142a5fcc44f0a7d))) (q (q (w 0x2622285c50f07ce 0x2c8a287c5c70c96 0x2626355895505fe 0x1ac414ac62b0529) (w 0x2fee239861e9647 0x256c5fec511090d 0x30063fe868c97ff 0x1222024c04916b9)) (q (w 0x270c2444b5d8bea 0x2a3c3fb4c038a86 0x2b42547c94d0c96 0x1a945954c058bea) (w 0x30261d18b04980f 0x2d5a605c62f0d01 0xe942b44c0d8712 0x171c3464c0f8b92)))))) (q (q (q (q (q (w 0x304e19685231823 0x30562f787e70a91 0x300a60bc0f512a1 0x158260ccad10bea) (w 0x259c3374c1b96d2 0x173c3298a0092cf 0x121c346868b084a 0xa3a212c95b12fe)) (q (w 0x2d2c4a34c1d8c62 0x307e31a86469697 0x2cd2610c0f51669 0x15642414c238196) (w 0xa3c30b861d0cfe 0x155e2ab86788ab3 0x74e2bb81d30af1 0x30062e38ab91801))) (q (q (w 0x58459c4c25928e 0x309e4ad84889673 0x30a62c685530e41 0x19bc615c3890b66) (w 0x309a616c9650d96 0x151c55587950bea 0x309e1d3848c9557 0x30be1848503133d)) (q (w 0x74a554caa90a85 0x30c631a858d0aa6 0x1d92619c5cd0d0d 0x256c2e683a3084e) (w 0x26e42b4442792fe 0x5bc57e8374986b 0x30e63198a7c986f 0xf4a61dc2310d35)))) (q (q (q (w 0x4b40a64c3d8eae 0x5ec0be829a825b 0x31062a9861e987f 0x9a41404c438c46) (w 0x311e58a8af6988b 0x2ea2624c9bd08f1 0xc9c4b84ba989b6 0x17146184c4b8a36)) (q (w 0x2364627c68d189b 0x314655c8c250ffa 0x2b8a629ca130501 0x56c6014ae382be) (w 0x315e07a8c558a3a 0x18e42eb83b50aed 0xaac0cc828a876b 0x216042896c98b3))) (q (q (w 0xa0262dc5310d35 0x18bc4154c5d8196 0x318610981a098bf 0x318e1bf837b1721) (w 0x31960cc82a50515 0x189c32b83070cf1 0x1bd40c74c678b7e 0x1fa63f4878898d3)) (q (w 0x4fa635caef0fc5 0xabc1474c6d82aa 0x31c6154828e98df 0x30e2639c5991101) (w 0x16246314c398d42 0x2f5e5eb834e98c7 0x1a62637c62518dd 0x1db2167c2cf0596))))) (q (q (q (q (w 0x5c42a64c7584d2 0x2ace1928ab298ef 0xe7c2b04c79849a 0x17040d04c7b9542) (w 0x313e1938c4e98fb 0x162c126875b079d 0x220461885c5089e 0x191c15a82b71162)) (q (w 0x232446a858d0c46 0xde41bd84b9096e 0x12c4466475b8c6a 0x121c3c089bd1752) (w 0xa425d4c37d06f6 0x2f8434c4c7f8332 0x32063198be18d2a 0x22c2638c62518e1))) (q (q (w 0x192c19388e50d5e 0x146c2e38abb0d1a 0x19c15881de9907 0x9d423880bc990b) (w 0x170a643c0f901aa 0x154c2b04c89842e 0x3236629847c9917 0x2b6a617c629185d)) (q (w 0x114c2f74adb85ca 0x8542e14c8f84a2 0x324e126834c9923 0x2fc2621c6351885) (w 0xeda3afc7b10ebe 0x16145cf43b78c96 0x18cc31a88e911b2 0x23825cfc37f06f6)))) (q (q (q (w 0x1d7c6314c95896e 0x113c2c1858d11b2 0x325446a85971192 0xadc323475f98e6) (w 0x1d7c5158b9f18e7 0x236431a8c72973f 0x2e7c3ab8bf10b0a 0x325446a88c9089e)) (q (w 0x23623afc4b90ebe 0x1d5c5158c630eb6 0x2324227858b17e2 0x23543af88810972) (w 0x9342f7475b992a 0x2e7e25388d08ebf 0x23623adc6230eb5 0x1ff46418687189a))) (q (q (w 0xdf41bd84871572 0x192c64a88d50a36 0x1abc47286a911d2 0x1f1c2f64bf18eb6) (w 0x121c62888c898c7 0x146c1be837b0972 0x22c464a88d5064e 0xb8413f48b197e2)) (q (w 0x32545d488d49193 0x22c447486a111ca 0x325446a851d0eb6 0xc4145475b973e) (w 0x1574550839f0cea 0xab40cc849b0ac2 0x26c434648b18c42 0x18941548646973f))))))))) (q (q (q (q (q (q (q (q (w 0xc0406d8c649753 0x5ac06d813a97e3 0x31ce0b0834e98a3 0x7323adc75b11c1) (w 0x31842ad4c838346 0x181e30386190ac2 0xa4230cc52d090d 0x14e2630c0e10c62)) (q (w 0x354148453987ce 0xd3a64ac62f0332 0x25cc14f4c9785c2 0x3c00c87929933) (w 0x1e4a64dc907002a 0x1c9a64ec0d501be 0x2fb414f831d0162 0x8c42f040b18536))) (q (q (w 0x664139828c8e4f 0x27ae12a89ea993f 0xf82650c6390aed 0x280225fc401097e) (w 0x682651c331066e 0x192c5f14ca58066 0x303a653c4db17c7 0xbf45e24c0f8b0a)) (q (w 0x3343634bc583f2 0x136c3654ca9818a 0x85416181f89957 0xa52656c67b0cee) (w 0xbb451f4caf8d5e 0x57c2a34a3f8c96 0x1cc25d4cb188a2 0x2e6c0c74cb38222)))) (q (q (q (w 0x1c4c36286f501ee 0x81433746f58e2e 0x259450882eb04fe 0x21941d389d69737) (w 0x5ec319863510f2 0x32d625b886093af 0x313c42449d793ae 0x17fc32588750d5e)) (q (w 0x2bbc3ff817f02fa 0x118428d894710ca 0x33a65bc7311572 0x59438786e11192) (w 0x1524326838b0a32 0x17fc23d84790a7e 0x21d442484db089e 0x32dc43c86a10d52))) (q (q (w 0x2bbc50889bd1396 0x40be872b0e62 0x21340bf8179000a 0x2322000c46110d2) (w 0x2542002c17902fa 0x3d4426c7311572 0xc6c28e886992ea 0x21d2464c2d106de)) (q (w 0x1abc43c886114de 0x5f40bd86a90d66 0x251c627886494df 0x146c3ca895b12fe) (w 0x113c59c884908c2 0x12c442a885d10b2 0x29bc42484b9094e 0x200c0388840989f))))) (q (q (q (q (w 0x1265bc251049a 0x211442081c50e3e 0x5e40bd82af056e 0x59c03888028e3f) (w 0x272c0e285491082 0x5ec39187250e12 0x5da65cc05902f2 0x5de033806f1056)) (q (w 0x1f344328c4d0bdd 0x2b7c2c5870d074e 0x21140bb8841038a 0x113c26d8cb9000a) (w 0x12c442a885d10b2 0x1c7c31f84b9094e 0x5e40bd8059196e 0x21d405f8a6f1092))) (q (q (w 0x71662788790d42 0x3164420858b1691 0xd5400282d1108a 0x1e843a3870d0da6) (w 0x55422784db0a92 0x12c4088885510b2 0x29bc42486430972 0x32c0cc88448c87)) (q (w 0x5a40f088591042 0xadc08886410962 0x94412688031082 0x21d40e286430482) (w 0x212462788790d42 0x71665a80bf14de 0x12c442a800110b1 0x113c55540018972)))) (q (q (q (w 0x12e4253885510ba 0x21e443081610a46 0x29bc42486a10d5a 0x136c601464381d2) (w 0x1c7e28e816108c2 0x12c442e886110b2 0x190c43a84a7096e 0x29bc42481c501d2)) (q (w 0x190e4bf8c12838b 0x15b2415c59710a9 0x16344324a6f968a 0x304e2278a68968b) (w 0x5ec627c3a70ad9 0x2d165a28cb782fe 0x122265cc5c70ad5 0x9345a449d593aa))) (q (q (w 0x32f625b88709977 0x12224ebc9d710a9 0x161465b4ad795ae 0xe9c56687850f5e) (w 0x219442c88550a36 0x18d425884b910f2 0x21742cc8a270c66 0x32fe65e8861094e)) (q (w 0x2cb4660c4b110b1 0xe9c65b87b11572 0x12e442a47b18b12 0x217443287b11987) (w 0x18cc31b863510f2 0x14744a847b18c8e 0x331e251885c998b 0x1ec2664c19d154d)))))) (q (q (q (q (q (w 0x32f4430862b055e 0x1522665ccbf1082 0x2740a84ccd82aa 0x5cc40180f50a3a) (w 0xdb41ba831b02aa 0x90465e88610606 0x2741268848813b 0x1c2437681cb1692)) (q (w 0x5e40bd872f0e62 0x332c2c18cbf1082 0x5f40bd8a71055e 0x1bb6253885c813b) (w 0x2d9204ec871013a 0x21c25b2c1990b36 0x332e04e8cbf8d42 0x32e2667c6af10e1))) (q (q (w 0x5ec524872f0f5e 0x333c424817f02fa 0x1a3428d86ec9973 0x5ec5248aef0ffe) (w 0xc9c65e886102fa 0x313404e86af1092 0x21944388cbd10c2 0x27466588791972)) (q (w 0x1a3428d8cc69973 0x21842c285c710aa 0x154c4584cc7997a 0x22c604e85830946) (w 0x2184458800110b9 0x331c432809d197a 0x5f45248aef0ffe 0x665c832702f6)))) (q (q (q (w 0x4420858b1985 0x643c8cb910e2 0x2458cccf0139 0x2744588849197e) (w 0x276396856a8003 0x9345a48a850bdd 0xe7a396c58b089e 0x136c4b148b1881e)) (q (w 0x18cc3538646950b 0x5f4230876c9973 0x1ebc5a24cbd82fe 0x29c25a2c5830e5e) (w 0x2174538c17d02f6 0x129c42e8b45094e 0x2aea5a2c59710aa 0x21e4432864b0a36))) (q (q (w 0x306a65fc6330c6a 0x11ec23c80bf0712 0x200c03886c8998f 0x152443281670aa6) (w 0x12e442a844f196e 0x191c43c86a91092 0x1f3c3cb8cbf0c96 0x1dcc4de8a2b12fe)) (q (w 0x5f426d8461198e 0x2174312817f10d6 0x443a8b45094e 0x66415684b710c2) (w 0x32f466048039982 0x1ec435488790c96 0x1c3465d88490552 0x443a87ff0fee))))) (q (q (q (q (w 0x2184253885d0c4a 0x200c4208b45096e 0x192c28d86868f63 0x2ea63548ba8997b) (w 0x1f342f7844f1985 0x21241268cbb0e1a 0x2d1465e88791752 0x1ec465f88031082)) (q (w 0x129c42e84b710c2 0x330a663c00110ea 0x32ec3818a2b196e 0x171c43c8ba91092) (w 0x32fc4018841168a 0x217425b88610f62 0x331c0008875094e 0x1ec461888648f63))) (q (q (w 0x12dc4308cc70b8a 0x1b2408481768f63 0x210443282ad0aa6 0x4435858b0b0a) (w 0x666187b10c4a 0x25ea0bbc7f713b9 0x136c5fc47b189b6 0x217622885489007)) (q (w 0xa9431782f3193d 0x6000887090d7 0x21c24eec4370781 0x120a42cc8590962) (w 0x1aa45694b458c5a 0x23244304cbf8b32 0x208415a84b702d6 0x1406581c51092)))) (q (q (q (w 0x5e40be828304fe 0x284442c8001108a 0x164388a710e56 0x208608880750975) (w 0x163443283a70d81 0x21c4230817d02f6 0x15ca415c8711056 0x219425c8855074e)) (q (w 0x191c319863510f2 0x11840be817b1056 0x1443a88710c42 0x9fa415c871056a) (w 0x1b4c61f8b49068a 0x32dc3d98aef0e1a 0x21140bc817d0b12 0x171439643458002))) (q (q (w 0x281418d88790d2e 0x4422817b187e 0x1c242c58cba8e5b 0x2812396c72d0e5e) (w 0x195c3b688790e56 0x5fc0be817b0c92 0x32d20bfc001108a 0xd1443286350e5a)) (q (w 0x20ac424817f10e2 0x330c002887508c2 0xadc420817f90e2 0x12e44eb434590e2) (w 0x5fc42085990c8e 0x21d44388621068a 0x5fe4158849000a 0x5e40be81c50505))))))) (q (q (q (q (q (q (w 0x28120bcc001108a 0x5ec0bc871d12c2 0x212443c8001108a 0x21c40bf86af0d42) (w 0x19ea000c00510ea 0x4660400589fa 0x5e630a84828003 0x1db2000c00110e1)) (q (w 0xfec275417b8ca2 0x600086ec82fb 0x21c2019c033073d 0xdfc3a440018002) (w 0x7161bf876a82ff 0x32221a2c37f0aa1 0x18845e5437f882e 0x18563528c668aa3))) (q (q (w 0x2ea2376c0e11939 0x18d40e9472d8c66 0x1d261808c5083a7 0x327a25fc5a3097d) (w 0xaac64a476b8c5e 0x1f760ac87dc9057 0x32ba420c6571729 0x18bc5b248458552)) (q (w 0x18a63148b969093 0x2fa23dbc5a30f6d 0x924585485582c2 0x109e294842690b3) (w 0x15fa430c51b1555 0x20aa2bdc57b0c1a 0x1a84420457f84ea 0xfe627183f89057)))) (q (q (q (w 0x109a420c51b1849 0x13641f04427888a 0x2c4c23c486589a2 0x1aee00086ba90e3) (w 0x20a243ac6a314d5 0x256c64c487989fa 0x274c56248c992c2 0x274e2fb85fd0cda)) (q (w 0x122a2b4c3a70ad1 0x11bc24b49d7874e 0x9c414f4a718c76 0x7f40c84aab81de) (w 0x2c4e37881909617 0x158c5a4c37f0069 0xa2c5b48303073a 0x384318806f032e))) (q (q (w 0x14342414b65854e 0x14361f283f10702 0x27aa598c5231661 0x143402981d7126a) (w 0x66414881850c3a 0x38431881030afe 0xc0c2588b65054e 0x2692029c30105e6)) (q (w 0xd940eb81b5126a 0x187428680670222 0x15fc0cc8291030a 0x2d9415380e10c62) (w 0x14c18083030962 0x1a4c348861e80a7 0x1a4607a8c028a1b 0x14e070805318c9))))) (q (q (q (q (w 0x1a4e0ad815f1001 0x18e42c085ad15fd 0x23dc57e880e95ff 0x1f5a5b2c44f08aa) (w 0x206400a800f0032 0x2e563508a6a9033 0x136c29f89c312a1 0x11fc1c688e69387)) (q (w 0x433385b508f6 0x2e5e2fa8c3291cf 0x179c2f781ff0f6d 0x26c64d88aba9753) (w 0x1a1a08cc1190d19 0x28025e5c6510a4a 0x2fa600085250a52 0x150a612c5bf0ced))) (q (q (w 0x45a619c54707f6 0x403c41178002 0x1ea600087a880f3 0x69a3efc0010fbd) (w 0x435e41a78002 0x1e00080068d7b 0x1b0a363c0010d8d 0x436246c38002)) (q (w 0x1c5e00087168d8b 0x1c623e4c0010f91 0x438947198002 0x1b7600086dc8e27) (w 0x79236fc0010dbd 0x45da41e58002 0x28060008a00976b 0x2c2212c0010849)))) (q (q (q (w 0x465140b18002 0x31460008ca8987f 0x245a000c0010de9 0x205a37ac4b1093a) (w 0x3644714c6780e2 0x5845674c8981a6 0x32561968523163e 0x1bfe36286ff0365)) (q (w 0x1b1a64cc7150f1d 0x3040a6814f0076 0x53a060c0c70256 0x314408d814d0076) (w 0x1e34060817d018a 0x107c1f0870f0dce 0x16942a185471866 0x1d144e5873d0dd6))) (q (q (w 0x30607984888077 0xea063c6f51495 0x194c64a834f0eb6 0x5844a68a2d0d16) (w 0xee291832d0d1a 0x1ffa095cc5107c1 0x584196803b1782 0x63c36286f68077)) (q (w 0x1bae3198b9482fb 0x17ba525c44f0231 0x13445ef4bc1889e 0x18d44984c338a26) (w 0x543e84c958c66 0x32764908019001e 0xf3a64fc6c707c1 0x25d2651c4430746)))))) (q (q (q (q (q (w 0x185c51a4ca98636 0x85c10a813e946b 0x2bd60c18af4842f 0x9fc140802502f9) (w 0x79c0f8831282fb 0x14642898b04995f 0xa744f18944996b 0xb7c62e4cb7864a)) (q (w 0x32ee1c58c9e98bb 0x2b2a660c4db14b1 0x16b46184acb8346 0x331e25b89209987) (w 0x22409b4cc39986 0x16ac2d88b7a8113 0x156c019855c96f7 0xce2d785ab07d2))) (q (q (w 0x24d2665c04b0781 0x1542bb4cc39986 0x16bc2d680558af2 0x33460bf8b04999f) (w 0x1e1a669c4b90065 0x14dc5e64cd581ea 0x19e266bc3f307de 0x6ac5524cd98c42)) (q (w 0x24f43198cd699b7 0x327448a84611082 0x12dc253890711ee 0xfbc1f484b10972) (w 0xd7c66ec31b07e6 0xd7e49a8cc31256 0x25aa66fcaef19b5 0x18b42ad4ce18c96)))) (q (q (q (w 0xe562d785ab072a 0x33662d585b119b1 0xec2671c6231269 0x15ac2b686c70b92) (w 0x157432089348763 0x16bc2d581c70312 0x1cd2672c8910b0e 0x6ac6724ce78a46)) (q (w 0x338e448824119c6 0x32f45df84a316c9 0x327449e85c70bde 0x1abc35986a91272) (w 0x1c344bf87cd126a 0x21bc1208ce30e06 0xfcc1f783e903ee 0xca671c8910b0e))) (q (q (w 0xe52672c6230936 0x1fac1b74ce98b2e 0x329c3fb815512ca 0x136c325851b197a) (w 0x1faa653c9150fd7 0x157465289070552 0x2d942cb8721072a 0x7b4120851b0e6a)) (q (w 0x16bc2d581f710de 0x339a1cac62306be 0x21bc12084a316ca 0x16dc500473583ee) (w 0xe5439a8bbe8fd7 0x161c1f983ef07d2 0x171c49a8ce31122 0x23dc1d387a8872b))))) (q (q (q (q (w 0x248424f89150966 0x23742d08241072a 0x15a21cac9351122 0x28ac14085a18bf6) (w 0x11ec3be87730da6 0x241c47b84610196 0x2dec16884f70966 0x16c42d58677099e)) (q (w 0x2ad43e544f78c46 0x23da39acbc1089e 0x142428d873519d2 0xfcc1f783e9193a) (w 0x171c2c384f7099e 0x188c2d885ab0cee 0x126c28444f79072 0x22a427b8bbf093e))) (q (q (w 0x2dec18483030cee 0x16c412083951272 0x16ac1f983ef07d2 0x24d43118ce31122) (w 0x13de3198696872b 0x338c49a8395127a 0xe561af85ad0b62 0x336227bc6a909ed)) (q (w 0x26e44a347358d5e 0x20e615883948f53 0x16b41af84f71269 0x12dc28444f78b62) (w 0x19dc1f983e910df 0x1cd418485b10b56 0x24e449a86210d5e 0x23da39ac9350962)))) (q (q (q (w 0xe9c1e748dd8972 0x33941c48915156b 0x16bc2d585990e42 0x17bc3e28a650786) (w 0x1c862e3858508a6 0x128c64e8ca7120d 0x1c8447b84b3095a 0x171c1f983ef07d2)) (q (w 0x20641af8241126a 0xfa41f983ef04be 0x24f41ca87351072 0x1154673435f89ee) (w 0xfbc40c86b3193a 0x24d42e383e907e6 0x237449a4721927a 0x97c12087210b0a))) (q (q (w 0xd7c39a84f7072a 0xd7c661892a86bf 0x1574652855a86bf 0x13de0778488872b) (w 0x1232390c639180d 0x298a39ac51b1896 0x7b413048198e8e 0x164441cc35f03e6)) (q (w 0x16bc2d5831096cb 0x2d940e989348623 0x2d962d785ad1242 0x15dc24f84b30781) (w 0x24d431a8593199e 0x20e42d783ef0b5a 0x62454b43ef96ca 0x22a431783108b5f)))))))) (q (q (q (q (q (q (q (w 0x1a8419f8b2a8623 0xd7c0fb81f30b5a 0xb8418848a98c66 0x237622788dc8623) (w 0x1e843a3831106a9 0xd7c46082410a92 0x241c46e816109b6 0x24e41af88c10962)) (q (w 0x1a5a188c9351152 0xc4449086a7067e 0x7dc0f985ad0b62 0x7de49a863306be) (w 0x12cc49a86230065 0x2f02019c9350952 0x118442043118b8e 0x129c25c891511ee))) (q (q (w 0xc9c49083ef1256 0xcfe483835f1182 0xfbe16982dd0e31 0x7dc49e8033067d) (w 0xce49a84b1126a 0xa3414880db062d 0x9ac13681a683ef 0x1d563638754867f)) (q (w 0x2aca454c3a71695 0x3dc5a948dd8e8e 0xcc1304907875e 0xce1af81f303da) (w 0x19a20f6c1611181 0x1b3a0f9c64d09aa 0x166441c435f81ea 0x184414640338066)))) (q (q (q (w 0xcc49a48398c02 0x256c51588a88067 0x2d2e38c87be9243 0xd525a9c5cb1401) (w 0x28ac2b44b6584fa 0x151c4d887950be6 0x146c2e3844f0b0a 0x188c2588cd296f7)) (q (w 0x312e0d18a04980f 0xfcc1f484b110dd 0x18842d885ab0cee 0xfa63578cd90612) (w 0x2dec0aa8cdd06e5 0x24ac019848519ae 0x14ec2cb88f70b1a 0x129c48a4033980e))) (q (q (w 0x1cca019ccc70066 0x24f448a83f38356 0x160c01986330c6e 0x166444883e91272) (w 0x1904603858d1256 0x146c29f4033980e 0x166444843e9889e 0x148c49e45ab980e)) (q (w 0x1cce2cb8c068c6f 0x1a5a437c189039d 0x16c4506831b0c82 0x16ac1268c070b5a) (w 0x1ccc47b844f0c66 0x2f322d6c0331182 0x1a0c2d685110c82 0x7b22d6cc070c66))))) (q (q (q (q (w 0x2a320f6c5ad0066 0x171c5e087cb0c6e 0x93460385831256 0x113c01988c10b56) (w 0x7b449e873311ee 0x23040b08c070b1a 0x25cc3fa40338066 0x2aea2d5c97103db)) (q (w 0xcc66345ad94be 0x17e43d685688067 0x171c55d85ad0ff2 0x191401945b1874e) (w 0x174c3434033980e 0x13545e146378a3e 0x1cce36e87b48c8b 0x1b0a0d3c1a70ad9))) (q (q (w 0x1c4a3d6c7130352 0x192c55d47f58b9e 0x2306124834c9123 0x2ca42a348f785ca) (w 0x24ae1228a00922b 0xf3a36fc6df0df5 0x6ca20ec41d0846 0xc8438b44238dbe)) (q (w 0xcc49a46df8656 0x24d637d81b28067 0x73249cc1a3189d 0x2bbc459493d849a) (w 0x297e26783e8941b 0x2482546c5f30ad5 0x1cc05549218356 0x3d44b987e280e7)))) (q (q (q (w 0x1b0a5bdc95b0a3a 0x3d44644bc381ee 0x241e0d88906979b 0xe7a603c74718e5) (w 0xe3423f4c4f8056 0x3296313855c98e7 0x13a2653c0cd0d85 0x72a38ac7150f1e)) (q (w 0x68c2be40438086 0x72c58581cc9987 0x8c1e486ba9617 0xbc40f28736998f) (w 0x6ac54586ba83cb 0x327a35dccc7074e 0xdd239bc38d0746 0x1f3a545c3030d62))) (q (q (w 0x7c5dd4cc7857e 0x7c01281ce9777 0xa9c0ba8a8a999f 0x62c16e82869517) (w 0xcce329833299a7 0x159266bc5cf0d19 0x158a2b2c2690316 0x1b1c0e24cd98b7e)) (q (w 0x1d3c1d1838e99bb 0x13a43c6878f0e1e 0xe9c66844e987fe 0x90c389474f8746) (w 0x10042dd478d848e 0x138c26a8b048f1f 0x26a631389a899a3 0x1c4a43cc8791175)))))) (q (q (q (q (q (w 0x1dc2671c31f0652 0xd2a260c4c1057e 0xa9c14541298252 0xe2c1d487368ee3) (w 0x122c0798c508e6f 0x11841c5873707c2 0x14744924ce5818a 0x122c01c804299cf)) (q (w 0x21c09f404381e6 0x33a6079848a810f 0xf42675c0590399 0x15ba676c3a900ba) (w 0xea46744cef8356 0x33c62e28cee99d3 0x33ce31c85d910e9 0xdba5c2c0ef1709))) (q (q (w 0xcc15381751312 0x122c01c8b0a9313 0x1bcc00380f70352 0x2c2e2df81a08de7) (w 0x1a6a67ac24d0be1 0x15b42e285fb0082 0x2552020c1ab19de 0xcc0fc49558066)) (q (w 0x1b2601986c883f3 0x2c2217ec03305f9 0xcc53d4b098066 0x269601989a494f7) (w 0x1f6a59fc033167d 0xcc16647db8066 0x2de60198b78859b 0x1e0a53fc03314fd)))) (q (q (q (w 0xcc00747838066 0x29360198a4c801f 0x2bf2504c0331411 0xcc00a4afd8066) (w 0x660198018802b 0x30da406c0331019 0xcc6564c378066 0x27ae01989ea995b)) (q (w 0x2bd25e2c0331789 0x58c2a440338066 0x331e1378cc695eb 0x17c267bc2050321) (w 0x33e62f385d50486 0x26241b982311349 0x33ee35582a702ea 0x1e8a67ec3230e2d))) (q (q (w 0x45405a4cff8032 0x45617f8954816b 0xdba680c37306ea 0x96c4d28d0392aa) (w 0x306a680cd0104aa 0x96c4aa4c1b8c5e 0xf4a682c36f06ea 0x1214598405b80b6)) (q (w 0x25544f583729a0f 0x341418382f71a13 0x9cc42942f78d4a 0x31fe3158c7f0c22) (w 0xd24f4c60113d1 0xb843374d0b80fa 0x6642cd8c1a9a1b 0x343e038880e9837))))) (q (q (q (q (w 0x33fa645c5911915 0xd3267fc00f002a 0x5f613f817d03fa 0x7f616982dd0e2d) (w 0xa421a4c3490be1 0x26a2688c1850302 0x66464549a985fa 0x1aac6804d138c5e)) (q (w 0xbd41828d089a2b 0x345e3558d099a0a 0x2ea24d4c6a31351 0x13d45cc4d198b8a) (w 0x6400a801a9a37 0x1934261401b801e 0x1bc2bf87d68987 0x2d23ebc06700e2))) (q (q (w 0x16f451a40b584da 0x13f467989a8946b 0x34762e585ee9353 0x78268fc1a30545) (w 0x664435859b13d6 0x348e11181b29a43 0x6ca65dc38d1975 0x173c34447018e02)) (q (w 0x29fc11681d69a4b 0x6e42c881dc9a4f 0x5ee0e2817a9a53 0x31406686c319a1) (w 0x1e42695c47d08f2 0x348c3464d2d80ce 0x1b1c0bd4d23954a 0x275a0bdc38d1976)))) (q (q (q (w 0x166465c49b99372 0x2d242af4cb98c46 0x34be3f385ee9693 0x349a698c3ff0e29) (w 0x32ec23e42898512 0x1635680049a4f 0x2b9a699c9bd1a4d 0x307a573c5f30a9e)) (q (w 0x31344524c1f8b26 0x1f8269acabb0d0e 0x217222bc45708b2 0x3d4662445982ce) (w 0x14740b08c0290bb 0x45a69bc0f5198b 0x53434682490856 0x1bbc3fe835102a2))) (q (q (w 0x25443c48ab90e8e 0x2192215c1590a5a 0x17342e782a30e02 0x1c063468b1f1822) (w 0x6cc3b6872b0545 0x33a424589d70e9e 0x1ff4670817e8367 0x6cc3c08ab90eda)) (q (w 0x2a220bfc64b0dfa 0x3344294895114ba 0x138c230832702fe 0x6dc57f417f89aa) (w 0x260c4eb83a1125a 0x75a0d9c87308c2 0x66440d87d704ae 0x95c0ae831484af))))))) (q (q (q (q (q (q (w 0x2bbc19282a30346 0x6cc0aec7890e8e 0x8640bf81b39282 0x2c2417c830b04ce) (w 0xa2c1488b6905a2 0x70425a80db11f2 0x20ec0cc862f10e6 0x2d544a0417f89ce)) (q (w 0x248c3ad817e84af 0x275c1a2893482ff 0x256c3e782a319d2 0x2b0c3f887e515de) (w 0x99c0d9864b064e 0x23e41488b690432 0x36c58482f90616 0x21cc0e08461096a))) (q (q (w 0x6ce16881990c5e 0x24b4365878113ad 0x166c2c8838911f2 0xc5c10a855d0ac6) (w 0x11841488b6904e6 0xb4433081990c5e 0x9142018116862b 0x4d4099866f0492)) (q (w 0x1d1c37487ef06a2 0x2cd43be8a230a56 0x56418a80bf16b6 0xb440d9883b064a) (w 0x45e1a1875b08c2 0x16cc4d0884911f1 0x1fbc694866f125a 0x238c51182e700ce)))) (q (q (q (w 0x36c06f8b5b1076 0x15fc08b8c59017e 0x248c0bf819908c2 0x3d438f411781ea) (w 0x95a08bc1170267 0x5fe43981751a2a 0x136c5f88c551075 0x5fe230817f1246)) (q (w 0x6ce21383a31879 0x3d408b817f1185 0x5fe1878ad8822f 0xb4453f82190855) (w 0x139419388730516 0xc560cc817f1076 0x24b42968c0112a1 0x37c47180671a52))) (q (q (w 0x15fc49f8199062a 0x5744a84315864e 0xb4453f82670a5a 0x18bc439828b0522) (w 0x14b459a415d8332 0x24fc18a815d017e 0x1f8427c8a3482bb 0xa4463f85310a5e)) (q (w 0xc5635181990c5e 0x20340eb82891875 0x19dc53f85bd036a 0x195c0cc862f13c2) (w 0x26844ce42898d46 0x34a44968289099e 0x2fc06f88e300ce 0xd0c0ae8941062a))))) (q (q (q (q (w 0x24fc0cc88730eb6 0x2a2a0aec57f0a76 0x574461886b13d6 0x7e20aec93f10e6) (w 0x137462a42898b7e 0x664230817f1076 0x57649f815d1246 0x57218acaa703f1)) (q (w 0xc5208bc11701ea 0x8ac53f876b16c6 0x166c0aec1dd03c2 0x32ea18ac19900ea) (w 0x5bc1b5434581de 0xf8448386c68807 0x19c3d1442b9292 0x103c2e144e580de))) (q (q (w 0x1c7e2b0855d0dfb 0xa2c5b4830b0b32 0x45c0cc862501b6 0x157410a86fc8e9f) (w 0x189462c8b690ac2 0x157210ac1990b32 0x153c2b646fd9162 0x24740d186c9074e)) (q (w 0x1dcc69481dd1456 0x20cc3e88ac500ce 0x1dae2cc846111e2 0x34a40ee89391261) (w 0x2923b6c7a500ce 0x157c1cf8b8f080a 0x82c33782650b66 0xe1c0da804f05a2)))) (q (q (q (w 0x1b240f081dd16c6 0x3543968109020e 0x23f2202c59901be 0x1fbc57384050eda) (w 0x11ec3b98a231456 0x16645aa876b09b6 0x2fc06a80df096e 0x18942308475042a)) (q (w 0x10160cc81170e9e 0x1d3e06d8b090515 0x28ac2b6854f0d91 0x249426e847b0ee6) (w 0x34a449783a7096e 0x85405f80df0f46 0x68c115874f107a 0x15fc27281e103ba))) (q (q (w 0x21dc47d85990332 0x12e408b8461080a 0x144c1a24215822e 0x251c4a489d7079e) (w 0xd162308ce9074e 0xfa2202c7470f99 0x19d42ae44e5937e 0x5723b5c28b16d2)) (q (w 0x31ea0aec1991452 0x5740378067070e 0x11d42cc81990afe 0x1db610a81170c4a) (w 0x16743e8c07502b9 0x45e08b82150eda 0x22c210ac06f1a59 0xc62b0855d0062)))))) (q (q (q (q (q (w 0x183630686110522 0x1db61d781b10f0d 0xa2c139819303f1 0x10aa0c9cb09051e) (w 0x24c2215c95b1456 0x1b223ebc8bd0d52 0x6bc2b543d787ae 0x16d43f5480d8b96)) (q (w 0x13bc27d80188fd7 0x179c12287ea9093 0x144c61885c51782 0xd1429f8baf114a) (w 0x1f1c3cb87ef1946 0x26f4511895b162a 0x118423c87730ef2 0x21ae22784db1156))) (q (q (w 0x59c067800300c5 0x1b8c1e9854902ca 0x32d458a87950db2 0x270c4d0878512b6) (w 0x33e26d846113ae 0x3dc3618cb51479 0x229442780cf01de 0x232a067c4db113a)) (q (w 0x152405f82d118da 0x25944e5897b0cde 0x179c3e187cb137a 0x29ec2d9837f0826) (w 0x30c42a98c290b8a 0xe241c5838d019e 0x1aa4227889910d6 0x2d5445786330c8e)))) (q (q (q (w 0x70425b88a309b6 0x166444e88ad0eb6 0x33e08b88ab0c46 0x33e067811713d9) (w 0x22ba36cc40506a5 0x45c4558cb91502 0x109c3ab8ca28dc7 0x134468c8c3090d7)) (q (w 0xf3c1f4884f09b2 0x256c58a87c70f2a 0x21ac22788ab0f0a 0x146c60b486b913a) (w 0x226c2b448b1915e 0x17145ce489b914a 0x17cc44d8c311852 0x1f1c3fe83891a6a))) (q (q (w 0x1e1455c886b0f5e 0x1d6c457851b1162 0x2274455844f0cc2 0x226e3108a2490d7) (w 0x166444d84b910d5 0x1b8c45180cf1156 0x88c34440cf822e 0x17c420f85e8822f)) (q (w 0x7044ec80ce8447 0x107e1cf8a7a819f 0x2ae43d787fd0ae9 0x14a42e984870f0a) (w 0x183451345d3875a 0x21d2306c5990332 0x1f82371c5d70c72 0x7e2435c52f0a62))))) (q (q (q (q (w 0x2d8c018487584e6 0xab430648b198ca 0x168414e460d8c4a 0x1e243c28aef0f5e) (w 0x33a469545a193ae 0x241e29d899c9197 0x5f249ac5d70781 0x284455c873d19d2)) (q (w 0x314395873112c2 0x118446787e3064a 0x1b4c0be493984d2 0x26d43e2417d8e8e) (w 0x70449c88f8936b 0x12d406782e111c2 0x26124f6c4b7127e 0x136c69b4985864e))) (q (q (w 0x118449f8923144b 0x2fc3664a3593da 0x296628e8a58947b 0x32d4651895d12a1) (w 0x33462886c310ca 0x317252ec4d9018a 0x25741e74a139426 0x12e449c88f09513)) (q (w 0x27b406782e10382 0x6fa49cc75b146a 0x7840ee81bf8456 0x2b0e2308d36946b) (w 0x24e62308a251271 0x21a256ccc6b0f11 0x2c2628e8ae7864a 0x1c6465d886508f1)))) (q (q (q (w 0xb741698bed145a 0x5f457789bd0ffa 0x3dc3c487811572 0x1cd459685d301de) (w 0x9a40e08461064e 0xd120bec3a7019e 0x1dcc3bc895b162a 0x1cd65848924868b)) (q (w 0x27b6067893913da 0x248c46186ab04ad 0x2e765aa88c6965b 0x249a5f8c6b30d4e) (w 0x2fc445d86a916aa 0x2802596c9ed165a 0x13545004bf18b9a 0x264449f4c0189c6))) (q (q (w 0x270a596c9ed165a 0x30f6074844f0a3a 0x12f41ec84390fc1 0xe2455f859b0102) (w 0x97c0558479015a 0x1e04066881b137a 0x57c220844d088e 0x254459a883b02aa)) (q (w 0x147462b8c031386 0x118461e88f900ea 0x3a449f84db11c2 0x33c59689ed1186) (w 0x55405f882087b3 0x11d428e8c03166a 0x136c29d8461090a 0x26341ec8b2d127e)))))))))) (q (q (q (q (w 0xf6607a89ed0382 0x270c22784b91169 0x27944a344398a3a 0x3d421c459b889e) (w 0x27b41ec88c5165a 0x32f42f186688873 0x12e468748218c96 0x178c56449e58222)) (q (w 0x136c230864b197a 0x1ff441088fc8bc7 0x2ae422784b912ca 0x341c4a889c30f02) (w 0x10e435480e909b6 0x341a410cb2d07b2 0x11544f24abf8d52 0x270c05f8155089e))) (q (q (w 0x136c2308b351806 0x25fc2e28cbc93cb 0x178c29f4c3d9862 0x1dcc4de897f0f2e) (w 0x178e26d846108f6 0x179a4f2c0f513c9 0x2afc4f24c2b9856 0x2cb41ec84390566)) (q (w 0xce460844399042 0x279625c88fa9043 0xe9c4a385f31869 0x171c28d8abf8b62) (w 0x16ec3298732986b 0x179c34381ff043a 0xfa42e284d91782 0x1f1c3ca87fd1862)))) (q (w 0x146c3c2895b1572 0x118461a892f089e 0x279410ec51b182e 0x2cb44f68439136e) (w 0x3d987b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964050751747907429482500),(2,76473782584192612810850461),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(24,73753035303672658330419349),(25,1040433780048076967),(29,572010483352567861),(31,13208337187768711176199),(32,7261870238312316242213711263612969),(33,846840451219166216171825692679),(36,9076843046387410083975),(41,1008923427472842921),(42,9076870068535266394247),(45,99135754491495030974455815),(57,7674750854956036792462),(60,386578382959305069783817540949021120692241),(66,544759511306622050728527675525),(67,66498484090646673965162644),(68,4138077076589425978151056727736452),(78,314470019275912684102266372134),(88,421967749342159461738097653846165642330116),(90,130869245478018421174206483),(93,12081062043),(96,1540282755446358023),(99,16710811732),(103,6235476935654773530676),(107,9002857885867424587923),(113,6936804533563372576901),(126,963869838073323654),(138,9408708777335999340706),(139,14093884496541143916583),(140,38387453524886736060530736),(148,792301272474824569175759085589),(149,2150158272886700134584118252052486),(150,708130115659372115452030590998),(153,563003285574426689),(174,9335097437577800917128),(187,1873567272162541633),(188,9261364524271848161428),(189,38091802664553436955885051710210602767118512570374),(190,230051983683180427489390921883447542169665),(191,1139511872942538909),(199,1315075283132653572),(200,1315079681447600132),(201,604170356437472921030434726036),(208,810742502202318980),(211,3991977687542609296293890848450006720660520964),(217,38387232087388961232199688),(222,75264709141079201391853694),(223,126455716831366),(226,27381252195),(228,103669226170917107970375688),(233,9187550532977523703905),(242,307041168638452088749129302044),(246,14131746243216962732054),(249,1711436585126027349),(251,5111771392894694571468327621066916),(252,102266259734690),(254,14905446628856040955950),(264,66497856833789775383339156),(266,900812844005662792),(267,8744747577974843482260),(269,1396143375564267558),(270,41875732501690409852478299913019105353),(273,1657384043480211504),(274,170427658133519),(282,139654687866976),(299,1144050653183270997),(316,109960827248721),(324,1139541010336301218),(325,846777897163456660),(330,633901771793477300343650123924),(352,93998483759847569669636122),(355,9298023808193998979227),(358,105015844151461),(359,9445881518899099820187),(379,77078355922229801415622816),(382,1139514621251829917),(390,9445872477612233072813),(392,111225861345971598904598576),(394,9334957825989352431778),(396,1135011022027219100),(409,210015244501051),(415,2150190453584401461496005454520324),(418,56660493513272687749864098435200262210),(420,111225160369684151410352161),(431,463922444504735785),(440,9445602263833211363488),(443,80273342496835),(447,16913375373),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459208065542299652),(456,1459212463857246212),(458,73753182904654541010337960),(463,954875284611965060),(472,487301631484059935004283925654131601096708),(473,12027736550504854511622),(474,9408884439714182586569),(475,572025877857476637),(480,963883583378350214),(491,76171514132194375289446569),(492,77682781830419692210806869),(496,15053020595190753755202),(498,923326993851793540),(500,12987079838376689066057),(501,932334193106534532),(503,15089914069593136472110),(504,986377388634980484),(505,4686036001857164992553),(506,119860593524899),(508,14021056788617746849869),(513,58337681405931764137042065),(514,3023169),(516,73753035303679256004509896),(525,886471457437845056170932953120),(526,12101532538946816909380),(527,623995532835135331207757758596),(529,262474118076930293647676858374),(530,562167573797991605099480959979389916266540),(531,1860056470931497033),(533,4605248180502201430216288426346504338872090628),(534,129661352860747545828704270),(555,1117016417277452433),(556,12986944727637813633041),(569,981902380739747986),(584,38388006841633956014825492),(607,15053034108739421585474),(608,15053110685878018875453),(609,126035128804232467466305562),(626,12581251468755078930505),(628,168797668211071234015058216751266124759044),(635,1540282755446358035),(645,1135030266232471708),(646,77682892848727232232439986),(647,38388006945228844958449744),(668,1144037465621381325),(680,1148557009912430780),(683,77380587633871627113431205),(684,5132053810961823121390707389276308),(687,129757942939812),(690,421971238626495623837709520239032994414596),(692,108202919607636519910301769),(696,4612235505416387600413),(697,4685864852974482112550),(698,7748766872050519959116362566647870),(701,1071984270166769830),(703,12148088979),(717,31133418946815949248544841),(720,272378244514514778272974749718),(725,14130777969297078075414),(726,38387896242240905932324934),(727,169335864131637),(728,38387896246749453831823433),(733,1639378441399271468),(737,138554371571884),(745,38387232159450403762200638),(746,13503584176538181550126),(751,131407076245678),(752,139654017433774),(753,38388006895683750425436180),(767,1945622115810689074),(771,8560239617486827618436),(774,9445854478608161480873),(778,140204712665261),(780,1540300897388216390),(788,77380661434360918514974908),(795,14093884496543895789647),(801,1860056472005386305),(802,1531292598890307652),(810,14610388828108989612090),(812,76473634987712128990462130),(830,1153060608667254972),(832,1098984424098644125),(840,3579091739247999860768),(841,85771571437601),(845,1153061708313116862),(846,108313439240333),(861,402911604487639958362151315646478536556550),(862,1751936540138848260),(863,124824616366432827151122451),(864,391858252256002086),(865,1787965337157812228),(866,1823994134176776196),(867,1842008532686258180),(868,9298280533713791295624),(869,15385147558010427047996),(870,4612100396326377136148),(871,3800452665382795550742),(872,562996686222671901),(873,3547445),(874,391847256468660244),(876,1661864000788758560),(877,3547409),(878,1751958533056086060),(879,14905541226988472623148),(881,9408979015306290381007),(882,3318043),(883,3350811),(884,3547421),(885,1148557009912447198),(886,99515802632276),(887,3547423),(889,534980711300385830224219465132570388348932),(890,1744982),(892,3350821),(894,604184865207686417045010022532),(895,252559716987521837668862312452),(896,34896808379662136053107295384403026028092079652870),(899,2892073),(900,3481897),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,2515281263158786803703400460992540),(907,1819512527466643500),(908,1842030525603495980),(911,9298258019017209249956),(912,9408979019154983493822),(915,139654017433777),(916,170428664815654),(918,1148554809747972277),(922,76170591335560848140148789),(923,2150158273491421285300415744196626),(924,3350845),(925,80273342496875),(931,3547457),(932,990898033041580186),(934,11990861078954968186946),(935,6789217066326187851933),(937,3318087),(938,1472713363241877508),(941,67),(942,19647332235247982129479712),(943,13577299091389214629929),(945,14942340130748496445506),(946,124825649582289029129879566),(947,2398355979149968146454),(948,3318109),(949,636377653753832130844478963860),(950,31435871731117794428895239),(951,1896082519909613618),(952,869298094323564692),(954,9076897086833086128283),(955,257513593650417505646485487624),(957,1585336894333091872),(959,2810153),(961,633883637795502616463772221585),(963,257522661221316976362240917526),(965,756685010740740136),(966,1783483730447704105),(967,1639378441399410732),(968,900800198816596040),(969,954843394345042004),(974,29319845686888028388589600),(975,864771401797632064),(977,1134987379439861884),(978,1143994578694602878),(979,963850593599782998),(980,13245226167367962869833),(982,2150098843603384418182525842767876),(983,3481959),(984,12544348973408069525524),(987,37480722203628425615786028),(989,1035908187637710950),(995,3481969),(996,389300641935232441916208542080816939974673),(999,1860053722890649650),(1000,9335097446923851178153),(1001,810728206269186100),(1002,1711436586065240109),(1003,9482747976646218530880),(1004,37782953658532082641051652),(1005,77078355922229802220929184),(1006,391848905266298909),(1007,51177427936563469212387987541813526534),(1008,136354073264332),(1009,170430141308978),(1011,3023201),(1012,188570405322774),(1013,309517956961044677848063229998),(1017,4686036011752367030332),(1018,14610393324560650289196),(1025,12987070831177568526409),(1026,69827377684533),(1030,1612345848116297775),(1036,1950128464149880880),(1040,210015244574814),(1045,9408979025203169960124),(1052,1112492474403037348),(1056,38387195238940658578825278),(1058,76473745438468247414636692),(1060,1013431426018943123),(1062,1400671166997897238),(1063,8486403092793753395252),(1065,77380661434359819607212218),(1066,572017632325673008),(1068,563000535318634528),(1070,188022998622293),(1072,38386973832971928358617110),(1074,123314344747336099095494722),(1076,423386199433396277),(1077,1148554259522642124),(1079,10921215642752396894216),(1080,257519336601526065335468851208),(1082,815249950523097250),(1084,9335047902374241239068),(1089,14942340133497879494722),(1096,1720444885033345118),(1101,1148557009912398008),(1108,886468435123296017398301794342),(1112,40546159915415011380376429465863266468),(1113,170430141308981),(1120,1441187619047702573),(1124,1860038328989302806),(1125,3813890233739086618497475140216228446256775221),(1127,391848905736101908),(1129,4685896380921659506710),(1131,77380661164109754017374368),(1133,12987503176741796053024),(1134,238050777505840),(1135,7047444454062500708488),(1137,136349240836228),(1139,462804790410955565399615852606480080601094),(1141,12101532540045925842952),(1147,1441220604597878829),(1155,1843272),(1162,1010265461440143036158426234912),(1168,124825428261900238379884585),(1173,2150158270771006118245676664365100),(1178,77077839584549018143350918),(1180,623972861527873833800122933313),(1182,10920940901734180765704),(1186,175926223011869),(1187,12618036868861838114889),(1188,12618036870511105556559),(1189,2109610786955640634247433762897928),(1190,1720444885033271358),(1191,210015244755038),(1192,1540282755446382614),(1193,114860497212369227316109380),(1194,1148524020670759074),(1195,1720444882952806462),(1196,13825794191),(1197,3383639),(1198,2810185),(1199,1481735960290443286),(1200,3383607),(1201,572025878663102544),(1202,3416445),(1203,37782916796576829731733536),(1204,1071984270166614182),(1205,1720444884832018494),(1206,66498963579883003948712076),(1207,1589840493758890006),(1208,1544804497485185046),(1209,1540282755446104086),(1210,170430141284405),(1211,1148557009912430812),(1212,9445881522748330311893),(1213,1531274456680013844),(1214,12544348967910376710164),(1215,3383679),(1216,572025878327517244),(1217,188022327517254),(1218,69824827531329),(1219,3121521),(1220,633902377437019264621860896916),(1221,126456656355462),(1222,12415664168),(1223,8707854093673433104436),(1224,1157562001754161216),(1225,16710795336),(1226,16643686472),(1227,688200),(1228,16710893640),(1229,16644841544),(1230,786504),(1231,9408979022452780179644),(1232,31133234447846165530722324),(1233,3121473),(1234,869298644079460514),(1235,1157562001888608320),(1236,77078356093389130800840861),(1237,1148557007965921461),(1238,2892087),(1239,3137889),(1240,38387896242242555669512224),(1241,12416622632),(1242,3023157),(1243,141295700901952),(1244,13245226163519336554518),(1245,2548021),(1246,3416405),(1247,2892117),(1248,128105990062120),(1249,37782510954693660796125206),(1250,12654903335411828523040),(1251,828761849185075333),(1252,74357498236005668642955430),(1253,3514721),(1254,1445708812874547232),(1255,1445708813008764960),(1256,5192923331761572817413968586252466),(1257,37782326446705681365180436),(1258,115465033918161135642271766),(1259,12618036865013211799574),(1260,12415565864),(1261,9445881522748867313852),(1262,1076477972109123718),(1263,2810177),(1264,9408979022453115945148),(1265,2629943),(1266,138555176222792),(1267,81919253839900),(1268,1112492474403037332),(1269,869296994543542434),(1271,12080185396),(1272,500954135271504628011421937738106657964064),(1273,136905774579798),(1274,900801844728102964),(1275,3137905),(1276,3023207),(1277,136905640345652),(1278,136349441753140),(1279,16980549716),(1280,262470492037476332793191841836),(1281,16980549684),(1282,1396185707835727910),(1283,9445872513898734067869),(1284,633901773675207329297907171490),(1285,38388006895683750760939552),(1286,238050106417205),(1287,139654017376430),(1288,3416373),(1289,12581062299975925776413),(1290,1535756613347213332),(1291,25692699239112873404039188),(1292,3136315825087020564500),(1293,1646678),(1294,704584),(1295,29319845709414273399390228),(1296,38387453479834795660148768),(1297,3514709),(1298,4612122915425703575617),(1299,9445854497302006636713),(1300,1044936279962443912),(1301,3383655),(1302,1720444883154198590),(1303,9335052421375286984858),(1304,1531270607113969684),(1305,9445872513899069612189),(1306,70126183868677649702387846),(1307,115465033918152339079282710),(1308,9445872482560236716189),(1309,15975348768584749056008),(1310,5497692734502107316277),(1311,14020097521897922011165),(1312,77682671352606235182931997),(1313,1441187618913329184),(1314,106389051217826614903808017),(1315,29319919505393919335858198),(1316,1396185707835703334),(1317,314470019275885660304069607472),(1318,633902376256405123706014400657),(1319,9482747966750613733440),(1320,76171071437359852419358856),(1321,257511175503540295367743766536),(1322,12101532526851584565256),(1323,1387154318989631508),(1324,1585320401323089985),(1325,3449175),(1326,9683608118112567831058002734686511118485280694278),(1327,12987503193234671853641),(1328,38387896201704660659650625),(1329,1441221706257014832),(1330,3449161),(1331,257520848090887012944982867976),(1332,257520848017045989606123896840),(1333,9445881522749001547998),(1334,3137847),(1335,257522661627167870579594543126),(1336,9408839397120100843670),(1337,227054990016550),(1338,15384967400829514850324),(1339,12654903323865479716872),(1340,95668719894569),(1341,9298258019017209512132),(1342,9445881522749001416894),(1343,1139514621721690274),(1344,8523538517),(1345,3449129),(1346,572025878663045200),(1347,828750302433935369),(1348,12654934852911363571780),(1349,1139534413736353968),(1350,13208422760010325221414),(1351,4686035996358868451388),(1352,1589839396126556220),(1353,37783433305410893599178784),(1354,2576138397908276708165766120521750),(1355,169328817643556),(1356,38387195193901912921784342),(1357,12618144956902162448454),(1358,2793801),(1359,9335151507164628623556),(1360,1139538264241840292),(1361,76473634987712128386293907),(1362,170428463489062),(1363,1139538264241578148),(1364,38387896215219308503482400),(1365,170430141087763),(1366,1585320401323032641),(1367,74357498236005667501834374),(1368,109413085282471),(1369,175928370536496),(1370,99135754595085519656919108),(1371,1724931989905834064),(1372,3514711),(1373,1720444884832018526),(1374,3210102802481169088534),(1375,314470019275912681902773518409),(1376,12544222866021097578525),(1377,436899747228983361),(1378,12544348966810663755796),(1379,29319919527907518889558048),(1380,37783433354950489835978772),(1381,9076870067985173766183),(1382,1540282755446382662),(1383,19647332235247982129446932),(1384,37783433305411993916112928),(1385,1153058410315186360),(1386,1148555905367113890),(1387,3468379744108309430294),(1388,188572083167282),(1389,1711436586065338413),(1390,2695465),(1391,29319144665577229876772872),(1392,572025878662783014),(1393,193520556818449),(1394,1873612350461542432),(1395,423386199433420853),(1396,114860497212360430753120276),(1397,1531305793096949828),(1398,15975348768584749072392),(1399,3547447),(1400,238048428572710),(1401,136904701427878),(1402,12986944727638283100177),(1403,12101501001654193168392),(1404,572025878663102537),(1405,66497856833787026402869393),(1406,869296994543485073),(1407,631419243840446821342454792354),(1408,12101532540045925859396),(1409,1711436585126035539),(1410,14610298737421724516418),(1411,633897540553135672388972970128),(1412,436896998315532341),(1413,9335119953376042066052),(1414,1711436584052219964),(1415,32644834489262066062721056),(1416,9003056067342383816868),(1417,1747425245675167748),(1418,3481929),(1419,66497856775238581375606917),(1420,170430141308966),(1421,1531332180906229780),(1422,841872979749362233193737633812),(1423,1720444882952634419),(1424,12544222866021097775172),(1425,626465669077027716290032435348),(1426,76774685314995785788989478),(1427,139654620504151),(1428,15053020599039849799746),(1429,9445881522749001547966),(1431,170427859386390),(1432,139652338819167),(1433,828750302299619351),(1434,3468402264857574031380),(1435,1540278906014556182),(1436,1585320400987488321),(1437,29319919505397767626555414),(1438,1153058410180960440),(1439,869298643609600157),(1440,554659404659050865896937603208),(1441,554659404659050867546205044872),(1442,990909030104334484),(1443,202317321011248),(1444,76170886807767536089759877),(1445,1652879341253935148),(1446,77378373754333815083688096),(1447,1855543526596149296),(1448,1116998822943662096),(1449,2251609940426824538008949281472556),(1450,69827377684565),(1451,1099002567047020653),(1452,1035944471051493460),(1453,102767845067537494347259986),(1454,1540298698834763798),(1455,37783433354957087375491120),(1456,1108016365720617126),(1457,1022420481855627428),(1458,96716463884617087231197205),(1459,12101532526851450347528),(1460,1022418282630906004),(1461,77380661420849018577494191),(1462,9003029029250066129060),(1463,99135754491495030840434705),(1464,257522661221316978011508359190),(1465,42207329826773288019196504456703557654),(1466,14362534021),(1467,1724930340168548374),(1468,1139516821281816738),(1469,1860157076916592705),(1470,12544348966810663952413),(1471,12101532526851584761873),(1472,1130537662727880868),(1473,4685909893919564873760),(1474,170430141284371),(1475,1531277205727518788),(1476,633902378470284661517708673212),(1477,314466089898014508338383159316),(1478,9408956492909435797708),(1479,887303695062114436),(1480,13208337187768711561257),(1481,210015244632161),(1482,9408979025203304448222),(1483,1720444882952806479),(1484,981897982156210240),(1485,15385147558008279416877),(1486,9371810749298223259712),(1487,38387453493361538668937248),(1488,544759510679549847462585974924),(1489,1711436584052031547),(1490,1711436584052023325),(1491,9408965508355497582782),(1492,7464233776522854857858349510787138),(1493,9408979022453853921468),(1494,12101960385859286540296),(1495,1711436584052072507),(1496,8560118005450527875111),(1497,210015244607582),(1498,519972560299795235629690440237428496515116),(1499,115465402853036562720612384),(1500,99135754568059523376398344),(1501,10920940888539839766533),(1502,1720444884026376251),(1503,981902380337037398),(1504,13577299091390355546160),(1505,14647106643978392584196),(1506,626471413061253001856599474333),(1507,2941239),(1508,119688342092277903713206338),(1509,1720444884026613847),(1510,227055460081702),(1511,1098981675520925859),(1512,9261364504478491115668),(1513,9076798001593969721415),(1514,9002880403865561489436),(1515,2398355985747843219478),(1516,9002857887516692086932),(1517,1589821251701473300),(1518,31132238211055851418157078),(1519,29319919527918515347783700),(1520,77380661420849021262217422),(1521,38388006954232195318513696),(1522,1720444885033402462),(1523,66498484090639526938181777),(1524,2576128491667288936085707345477676),(1525,1589840495839526974),(1526,1396172513696170031),(1527,1396172512689307655),(1528,2576140874392338474293128824471596),(1529,1585320400517718048),(1530,9408961004756541432034),(1531,119859250946199),(1532,1585320401457348681),(1533,5071211541165059919798140304507026),(1534,1540353673946349638),(1535,1860109247489654854),(1536,2535563671855448907461402672087084),(1537,29319919527919614859411478),(1538,37782510954696409440813088),(1539,1950111969327956028),(1540,980480550969046753614878007362),(1541,106115020243101),(1542,1099002564899086405),(1543,1612345298024783945),(1544,1720444883556876350),(1545,31435650392701960785756168),(1546,33249297399069380650074144),(1547,188022797295701),(1548,309514329740872988338164072470),(1549,7416473924325422211220),(1550,7859159753297432559764),(1551,9445854496202427924649),(1552,423388948346871828),(1553,28413151353713248545513494),(1554,9445872513900345000109),(1555,12618036868861838041110),(1556,136905037242564),(1557,111230362923486585471762501),(1558,126039704213774038393856060),(1559,1148557007496159389),(1560,136905171460193),(1561,29319808824936074953621524),(1562,38387232159455901655908425),(1563,633883637721724649017456173201),(1564,1148557009912316094),(1565,9445881505702812721327),(1566,124830778394160510945468503),(1567,314468809833471633322033012780),(1568,9224480056519031406770),(1569,1126036811544150194),(1570,169328817643540),(1571,15680169351953846181896),(1572,1878051627853299780),(1573,1396207702229131317),(1574,136904700715105),(1575,954875284611965065),(1576,15089819494550180372486),(1577,1535760461839351828),(1578,3579082729299630071830),(1579,436899747228958749),(1581,9445881514501254799550),(1582,11363577191111095369757),(1583,828761848581095571),(1584,959367887847833764),(1585,1914090322020401200),(1586,869298094323605652),(1587,1035920832222511120),(1588,1787953244006555652),(1591,1121499673456427156),(1592,9187347846801680384148),(1593,12544200348022356475909),(1594,1878068121400131637),(1595,77379554490089513994952861),(1596,175928370536489),(1598,8744680027829260558468),(1600,77380661420850670529659086),(1601,10921224649951651635208),(1602,8560158541697680457863),(1603,118209647952019),(1604,136349979156614),(1605,1099005315826131108),(1606,25692699239116721896177684),(1607,13577299091388744867857),(1608,138554371571901),(1609,1441187619047702569),(1610,136905774579814),(1611,11806479192865823432736),(1612,12876304794493026664514),(1613,981901280825409620),(1614,1008926177124515936),(1615,262470492037476332790507159556),(1616,9408911461862038323398),(1617,99135754568063921825587268),(1618,1139540463667921060),(1619,119989023840511190087385094),(1620,170437120811061),(1621,15385147560759206117436),(1622,633901773896676362166604251298),(1623,864795044384989340),(1624,1585320401457192977),(1625,5030592243528567713122289257185425),(1626,119687567288493311217205314),(1627,292766964483596310),(1629,2150158272886700121074969509773318),(1630,14093884498193632993367),(1631,9408961009151970312361),(1632,12987070831177568526401),(1633,9076843046387410583591),(1634,3579082729299630366742),(1635,1860040527677202491),(1636,1139538264241643693),(1637,963883583378350217),(1638,1585355586030764112),(1639,10920940892388331790341),(1640,119688268305299409180672066),(1641,11363487112520941248532),(1642,31435871731117794966093862),(1643,1720444882952634415),(1644,9335151503864080212132),(1645,1396172513494868009),(1646,3763581683684949934084),(1647,1950115267661439017),(1649,1783483730917580844),(1650,465523892044420259741250120420371722575893),(1651,1135030259721953367),(1652,1540278906820042759),(1653,10921089541962830520358),(1654,99135754523020228232028167),(1655,13208364209916567142441),(1656,13208945174268497936425),(1657,9408979015306290380975),(1658,13577290084189959888937),(1659,1315111018065862660),(1660,7464832944337719897384996607475753),(1661,631421661655170046654875451540),(1662,14905446628856175214636),(1663,1135026966690889852),(1664,633902376256387107658707255456),(1665,633902376256405123706685505696),(1666,633902376256405123706484179104),(1667,139644487065687),(1668,633902376256387101061167710365),(1669,59243416400319521383055493),(1670,14020088505352482988085),(1672,1098979476296196244),(1673,127006747828393),(1674,631417429234169237390098710688),(1675,631417429234169230792559165597),(1677,76472712479359561232523328),(1678,13577272069241694453807),(1679,1396207697866932246),(1680,60755643707609416497119368),(1681,63476925073653995207123740383405998086),(1682,1720444884831682607),(1683,462801633109047799366691617327193744621574),(1687,1589831148581290032),(1688,2515281263158786803703399991230492),(1689,567608602120696846113410996416178353750022),(1690,945861452287701431453890625588),(1691,436899747228958785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152221cc51b0bc5 0x31a467145e388aa 0x2ae467288ca8ca7 0x1cc42958527137a) (w 0xc944ba88690e56 0x23841708461119e 0x33c49f86879186 0x24fa399c9231336)) (q (w 0x1cce46187330266 0x1a62465cc231075 0xd6612d835915aa 0x1640388b671035) (w 0xc6c15181a303ae 0x18e439b835906e6 0x2cd449685110a4e 0x3d44c189a1016a))) (q (q (w 0x256c58a82850312 0x1dcc3bc8aef0da6 0x32c5be84e70efa 0x341441d831905a2) (w 0x9a45aa89411a2e 0x238413d846102ea 0xd0c0e0898d10e6 0x33c1ec893f0e66)) (q (w 0x11ec4df853e8633 0x147407a89c286b3 0x24fc18c8923089e 0x2cfc11c83728633) (w 0x206c682825f0156 0x20ec220845502aa 0x3d462b89c31806 0x267426d82570a3a)))) (q (q (q (w 0x263418c88f900ea 0x21cc1ec81c108c2 0x95e3998343127e 0x95a18cc623183d) (w 0x2b644c14733896e 0x26fe2cc8ad29337 0x27b615b89c38c66 0x2e7218cc2b70631)) (q (w 0x270431186470c66 0x95c1ec81c1131a 0x5f44a149399272 0x307c323892f0c66) (w 0x12e447d85990c46 0x249412b83d9056e 0x24e446288e50e66 0x5ac59f837482fb))) (q (q (w 0x24e625c88fc8e67 0x188c32386330469 0xacc1ec8b550b32 0x166a4e0c25702fa) (w 0x191c64a8ad38a3a 0xf6423085990c46 0x136c12b817d0566 0x24e24e0cb551382)) (q (w 0x188c3238ad98c66 0xf645aa89c10b32 0x270612b817d0566 0x23ec25b821d1249) (w 0x8764e082570972 0x250a596c16b1a11 0x270410e8b9d9386 0x95c1ec817d0566))))) (q (q (q (q (w 0xebc1d68c9e82fb 0x25fc37d8d22843b 0xe3438e800712c2 0xc9c1348a190506) (w 0xeb6584892284af 0x2a044a089b70d46 0xf660be8661019e 0x1a3421082291769)) (q (w 0x2ae437787fd02a2 0x33144a883fb0f12 0x2e0c28d846110c2 0x1f8a114c32d02c2) (w 0xd4a1fdc51d109a 0xfea210c16704a2 0x2a044a046fb81ea 0xa0c16e818e909b))) (q (q (w 0x134439b49c18502 0x122c01484e8976b 0x3174141847d08f6 0x1cc450889bd1572) (w 0x9a4230829d0e56 0x13a63f489508917 0x11540b389cf0841 0x1c6461989148fd3)) (q (w 0x245623082dd068e 0x26dc358851b1245 0x11ea611c6611186 0x1f8262cc47d1a62) (w 0x2c9a635c4ed09f2 0x230c4c6817505ee 0x2af2593c8730382 0x8a2636c1b1075e)))) (q (q (q (w 0xf3a114c03b05ba 0x297652e83d50072 0x206a63dcc5110c9 0x20ec51c825f15c6) (w 0x256c4de87951582 0x31fe23089510f02 0x266a64fc31d19f9 0x26a44968cb9874e)) (q (w 0x2674134852d1282 0x5f406780cb1076 0x3316288892310e6 0x122e29383250915) (w 0x338627e82fd13c1 0x19840678cc50915 0x331607a817d11c2 0x2b9a672c2d1027d))) (q (q (w 0x2822662c0cf198a 0x33f651c830904aa 0x15d2096c12f0259 0x322c49685c7043a) (w 0x4b414281890052 0x11f41ff84d70712 0x20ec06580b5166a 0x189c470846119fa)) (q (w 0x250419c80cf04d2 0x26f43c486d30dde 0x1ff43c287af0f02 0xf6407a89511572) (w 0x2634439817505ee 0x331459388c30382 0x232a014c17d1246 0x3d401484cf09fa)))))) (q (q (q (q (q (w 0x33c4918cc5164e 0x2c24067402982fa 0x3d463f412f8052 0x21cc59689410a36) (w 0x137428e8c20843b 0x87441d80cb07ff 0xa409788c3131a 0xf640be80cf0382)) (q (w 0xaf410081e48053 0x26444c28926825f 0xa435086ad0cc2 0x1a8468341e582fa) (w 0x8060be802903ca 0x33c3ad822903c9 0xfa423b8a5c843b 0x87425c88b5089e))) (q (q (w 0x1e144ad8b150f2a 0x5f401486af12a2 0x33c3ad820103ca 0x173c1228854843b) (w 0xb7416986c50e2e 0x11e2114c03b01e6 0x1e5459c42bd98f6 0x1b9c08d815287b3)) (q (w 0x1c044328003007a 0xce419985cd0546 0x87459a84d11726 0x1bbc4de87fd1582) (w 0x1e243c08ab915de 0x7940e0846112a2 0x33c134875b0402 0xf65078c308007)))) (q (q (q (w 0x6245778c4b03b9 0x54e23e8a190efa 0x269a001c0f50005 0x33c13480030df6) (w 0x794014817d0cc2 0x7963ad8d268007 0x1e5c3ca89bd084e 0x1184619844f0a8e)) (q (w 0x87625b891c8403 0x1c522bac2b7183e 0x1d5c1e784790896 0x171c55f46e78ee6) (w 0x1c5615b8c1e8e03 0x233a465c4b911e5 0x15d24c2c67b05a2 0x9a465c49918c42))) (q (q (w 0x264465c899c94bb 0x1c54498499184d2 0x2c9e2cc889a957f 0x1f9e2f387e70a8d) (w 0xa40be86fb1321 0x5f606782690006 0x30d24c8c5051a35 0x57c2a04c2188c2)) (q (w 0x97c267844f103e 0x2b0441f8a3919fa 0x1e044ad89bd0f2a 0x231c43d8b311306) (w 0x118424289bf0c66 0x147459a4c4b8c42 0xe9c6108c4a98f7 0x7044c680cf0006))))) (q (q (q (q (w 0x97c57188169897 0x1e5456088351472 0x12243c0895b137a 0x312c45e80f50a3a) (w 0x263460f80cf08c2 0x312e31080030382 0x20b4596882111f9 0x2ae44de87fd1582)) (q (w 0x3d428e84890f02 0x118425c88b510ae 0x3d45bb8b929043 0x31fe2e38b778a36) (w 0x20844654cb988c2 0x263460f80cf1896 0x312e31080030382 0x1e0426b80b51a65))) (q (q (w 0x26843b685d30f12 0x2d607a83391306 0x141ba865b13d5 0x16310830902e2) (w 0x12dc41980cb0169 0xe9c3ad80cf08c2 0x135e25b88ba816b 0x2d662580b51331)) (q (w 0x1e142d987c70bd5 0x260c22985c70cf2 0x144f588150cb6 0x90418483a70c42) (w 0x218a002ca3904be 0x135c00285d3896e 0x26640e0898d016a 0xc2ba80031896)))) (q (q (q (w 0x8d2002cc4b0c42 0xc625800513da 0x2d60c48b1c800b 0x11ea2bac4b91109) (w 0x1c9435d8a2309b2 0x9a42308281191a 0x15960c685648cf3 0x15d40d580f515ad)) (q (w 0x1aee13484610a36 0x26723b6c0f718d9 0x222a35dc0050d76 0x8b450449eb896e) (w 0x27ac0d5857293db 0x118435d83a71842 0x24722b9c269000a 0x188425b86bb967a))) (q (q (w 0x11ec5da847c963b 0x1c944ad8a231536 0x15925dac4610e3a 0x1df43b98aef198e) (w 0x312e55c84869843 0x13a2636cb3d1069 0x331e07a8cc58672 0x15cc1348b1d0a36)) (q (w 0x285650a847a8ae7 0x2c763928a231581 0xa0c0c68cdd1841 0x9a43be86d30502) (w 0x146c1348cc69843 0x1c1e38381ce998f 0x33760d483a91579 0x10be21a842f0a99))))))) (q (q (q (q (q (q (w 0xf0221ac2b50ae5 0x331c26b454d80a2 0x1845b34435886a 0x15ce2288b6e89af) (w 0x139623084e508f5 0x21a25b3c58d1179 0x1a5c535831b0a22 0x2552663c65716df)) (q (w 0x342634c8d078c2a 0x340a687c309133d 0x18541848d0382d6 0x12e442b88fd105a) (w 0x32d46254d17856a 0x11e436187310716 0x6ac1a2876d154a 0x312e1d3846104d2))) (q (q (w 0x312a623c061188d 0x133c2c68931089e 0xdbc18d822d1412 0x249c1848a3902d6) (w 0x33444b887b107e 0x191c0658d17018a 0x346615a84b70c42 0x2de44aa85d90d2d)) (q (w 0xc1c18488351046 0x219c6814d1b8cae 0x276c2df858d18da 0xad431086471a36) (w 0x5c0c28bfa98db 0x5ac27a836f12aa 0x29f25fdc99f0cae 0x208c2848955098a)))) (q (q (q (w 0x267c30a855517f6 0x188432389db1056 0x2bda2aac2b5096e 0x200458a882500c2) (w 0xdcc24381730f0a 0x1a5c53e82310a22 0x20cc4118b7912aa 0xe9c2aa83070612)) (q (w 0x12dc68c865718da 0xad4230848508ea 0x2fee00280cb1a2e 0x9a4360c1ab0d81) (w 0x325444b83a71a07 0x345c5fd8d198c66 0x2fee00284610196 0x1884323858d11e5))) (q (q (w 0x320268dc4b9056a 0x348e28483ed098a 0x195c310882b133e 0xebc07686789a4f) (w 0x29f42888487166a 0x349c168830712aa 0x1c344ad8d1b0ace 0x2b0426e877d0ee6)) (q (w 0x2674442885711fa 0x118423a84b70972 0x19e656c8d17024e 0x1dcc4ad851d128d) (w 0x2824267847b15b3 0x28e40b5836f045a 0x2cc44a34d1b88c2 0x20fc560877312b6))))) (q (q (q (q (w 0x11842428d1b1a53 0xc24694487b90f6 0x249c2c6893110f6 0x191c33c8461090a) (w 0x21ee15a84b70c42 0x11d468dc58d1a4d 0xdcc0aa85409a53 0x1a5c53e82310a22)) (q (w 0x219c5bc8955089e 0x13744de87970b1a 0x188432386bb1582 0x49c69483070cae) (w 0x1884323846118da 0x1552636c2b5096e 0x155625b8d27024e 0x5cc3c28c471001))) (q (q (w 0x8c42888373128e 0x2de44aa869714fa 0xad425b88231066 0xc2418383a70cae) (w 0x1e143d78cee9003 0x17142888823890e 0x11844aa869714fa 0xd12623c3070cae)) (q (w 0x311c4318ac1089e 0xe9c25b84611002 0x11d424285670aaa 0x29f45ff8772868b) (w 0x222c41289551582 0xc1c18483451086 0x31b42b383a70aaa 0x121423a84b710f6)))) (q (q (q (w 0x145fd867908c2 0x11845fd86791a32 0xd1621a875b000a 0x1a64227831b1895) (w 0x331c2eb843b117a 0x12e445a86330cae 0x1443f80cd018a 0x20a44c88879099e)) (q (w 0x10ec53e46798196 0x19ea400c6570d2e 0x19e632b86210cf2 0x21e632b85d916dd) (w 0x21e445e83a70d81 0x12e445a863304d2 0xbf4230800510fe 0x212c06588290cf2))) (q (q (w 0x1a64164861e8cf3 0x2e640fc84c5098e 0x276c415867b0b7e 0x18cc32b884b0c42) (w 0xa0458e88288593 0x22ec16482d105fa 0x154c5fa84b70bae 0x118413488790b1a)) (q (w 0x1a52164c6331096 0x28ac243851119e2 0x133c23d877312b6 0x131e32b84610cf6) (w 0x256c5158bfd0081 0x9a4140871d12c2 0x22f41d384c705a2 0x19e425c88b50592)))))) (q (q (q (q (q (w 0xd1443f88c70c66 0x143108461086a 0x185c2ab40418eb6 0x163463f88f28593) (w 0x191c25c899d11fa 0xd1615a862108c2 0x232c2e38b771339 0xd1449c863508c2)) (q (w 0xa2c1648c6e868b 0x30d445142c98c42 0x16341648435914a 0x12dc310864708c2) (w 0xb2445744c7856a 0xad43108647098e 0x163461a88a4898f 0x155e18188af1146))) (q (q (w 0x118432384b7098e 0x228a263c2b50c42 0x229461a8679896e 0x11844f48695915e) (w 0x1b062638635056a 0x18d436083030d29 0x208a263c461098e 0x1a562e383a70a5a)) (q (w 0x1b060d580f51531 0x2742411c4cf1411 0xc340fc865b04e6 0x10d4457484b979e) (w 0xdd4116858d1096 0x1884323846106de 0x191c25b81070aae 0x155e15a862108c2)))) (q (q (q (w 0x21f445786c11149 0x21e662b88349097 0x6ac3c3487b8d76 0x1b04445478781ea) (w 0x2dca360c87b186a 0x32540d5887b81ea 0xdbc18d86c1112e 0x212c06d84b7020e)) (q (w 0x121423a867b099e 0xad41e1862108c2 0x1b062ab86350c16 0x18d436083031095) (w 0x11841a284c70aae 0x346a1a2c041000a 0x345c4f781270606 0xad444d84b70d06))) (q (q (w 0x12142c68554898f 0x11d415a889b0c66 0x251c0aa89c48aab 0x8c44528373089e) (w 0x147426e86970bb2 0x228c4138b7912aa 0xc1c1848303108e 0xad425b84c70aaa)) (q (w 0x11d41a286570c66 0x2d9a183c04108c2 0x191c45a8461186a 0xabc25b88bb0c42) (w 0xb2406d8d22868b 0xabc310882b0cf6 0x33ba263c58d0cae 0x29f42e285110f52))))) (q (q (q (q (w 0x155e1d386570d2e 0x6ac2ab831b19a9 0x231c2c688bd074e 0x18842308647068a) (w 0xd1645a82af10fe 0x18d446386951179 0x12e445a83450c66 0x104183887f1132)) (q (w 0x2aba002c00508c2 0x2a044d3404193ba 0x1392002c661000a 0x2bca183c0cb09ba) (w 0x72c1a2c3a10346 0x1c8c4ad8709090e 0x17142f541cb8e3a 0xde61bc8cba8aaf))) (q (q (w 0x255234ac52d1989 0x28e44ed836f041a 0x15523d4c30902d6 0x24a22aac8a70606) (w 0x12e447a858d186a 0x188423082b50c8e 0x212e00288bf0d5e 0x1dcc515856918d9)) (q (w 0x1ea447a88371582 0x188423082b50972 0x1abc2d385a510da 0x24ec2aa8005117e) (w 0x1445f86af1096 0x15a625b891e8aab 0x1a3a2aac0050aaa 0x1fdc244856b0532)))) (q (q (q (w 0x23d214cc7810f56 0x20e425c81990d82 0x18cc30882b518de 0x169c63a88a70606) (w 0xa6435784610b52 0x16942d484610a36 0x24a4319893b0b4e 0x22fc2aa85690c6a)) (q (w 0xad43234005800a 0x142c186210d5e 0x30c42e28b768533 0x12e42c588b48aab) (w 0x2a044d38647131a 0x142c186210cc2 0x1e5452f42998532 0x254441a895b19fa))) (q (q (w 0x183445280f5060e 0x12e4479858b111a 0x3254433851b056a 0x1abc31a862108ea) (w 0x15a62c3898c860f 0x27ba347c5850ae9 0x12e430685851042 0xc1c2b485870d1e)) (q (w 0x1abc14c800508ea 0x8742c2899c860f 0xa6431a8005060e 0x12e42c288b4860f) (w 0xc1c31a88bd000a 0x13143f040058532 0x2de44ed899f0826 0x29f439088010bb2)))))))) (q (q (q (q (q (q (q (w 0x189c439861512aa 0x14496884d0533 0xb4339813e860f 0x26da2b4c5610ab6) (w 0xc1e33083071502 0x2504339c0f50d29 0x3dc0d48ad68d1f 0xc1c31c868e8d2b)) (q (w 0x24b415388ab04d2 0x18e414c4307800a 0x1a3e13486728533 0x1449682991282) (w 0x5ac06d82948d83 0x208662b883a852b 0x20ec26e8873052a 0x118436088ab052a))) (q (q (w 0x1b06002830710e6 0x2cd241bc46118ad 0xdbc05f822d1046 0x22ac1818a8b1646) (w 0x21cc29680f50d1e 0x5d414c89410c4e 0x1449686c11246 0x1a3c4db4299860e)) (q (w 0x2802360c6610532 0x3642b448238b9e 0x300a2b4c627072e 0x9cc5a880f502be) (w 0x1ac449188211816 0x99c68f89689073 0x20ec3c48c0b15de 0x2ddc62b89510b8a)))) (q (q (q (w 0x212e230831b01ea 0x20e6181883906d5 0x212c41c81550d21 0x163c358892308c2) (w 0xee40dd857c8d23 0x184413988e303f2 0x302c0b580d70ad2 0x332434884dd1076)) (q (w 0x22ac18185530b1e 0x21cc47c86c11406 0x19844db8307125a 0xa6435889231846) (w 0xf0c25d4307800a 0x11d414c86b1060e 0x158214cc005090a 0xc1e313855b1616))) (q (q (w 0x341c5bc85d90e41 0x215c03a8a288773 0x1a462ec85788ad3 0x26722b4c2b10ad1) (w 0x6ac07a8ad70a3a 0xa9c45586c184d2 0x24cc014889308c2 0x224c23086c08e43)) (q (w 0x20e649986c18052 0x14b419c85fb1529 0x224c0d5867301ea 0x19ce2e389330052) (w 0x142413184c51875 0x341c0ba817306da 0x267c20987db0c2a 0x19cc30ac94113b6))))) (q (q (q (q (w 0x20e450188ab052a 0x24cc23a80290e42 0x1a3c455467390e6 0x248c0658c7a8e43) (w 0x267c0ba883b099e 0x1c844a08d05165a 0xc54455887301ea 0x161c449898d0c4e)) (q (w 0x23e443982990ce6 0x32e44914673800a 0x198433989b70d62 0x1c72339c299000a) (w 0x6ac134828114e6 0x1b0414c47218196 0x19cc18188ab1266 0x1c844c646c1800a))) (q (q (w 0xc2441d82d10532 0x1433983031156 0x5d41ff89228e43 0x25042c3889305ee) (w 0xa6436087210d1e 0xc2441d80cb10e6 0x1433983031156 0x4d403d807885ef)) (q (w 0xe9c2308d0280f3 0x224c2c2802880f7 0xbdc14c807b07ff 0x1682339c0051266) (w 0x5d41b7831b01ea 0x11842e38c351246 0x70430a82a70b12 0xa9c439829508ea)))) (q (q (q (w 0x224c2c280ce852b 0x19cc50188ab052a 0x1449982f70532 0xffc03d88aa852b) (w 0xbdc14c82950606 0x30d203dc0051266 0x1ac44db89230b0a 0x14330846100f6)) (q (w 0x276a03dc2f70532 0x543c842958b7a 0x22c214cc019001e 0x1a4217bc2a50332) (w 0xce31c81f90066 0x230a1c9c393153d 0x19ea002c00500f6 0x2c7c141407b89ea))) (q (q (w 0x2aac18e800087ff 0x6345778cdb17da 0x11ec50a877d0316 0x16860d5826908c2) (w 0x18561ca82090ab9 0x69a339c2df119d 0x69e2fd826d04d6 0x29242e281a30af5)) (q (w 0x2a6c58f868d0742 0x1dcc577895b12fe 0x9b6193851b0efa 0x122bdc4fd13c1) (w 0x1b0645586919612 0x256c02147219246 0x2caa021cc510e1a 0x8bc13045df8bbe)))))) (q (q (q (q (q (w 0x1cf2130c0ad014a 0x298c19682dd084a 0x2fc2212c51b0076 0x196c14448398b9e) (w 0x196e348899c8513 0x212e3508b09124d 0x22c62de85050ced 0x25a666d8a6d1821)) (q (w 0x2ca43cd878f18c5 0x24546198bdf0f6a 0xcac1a386dd0e32 0x1d6c28d866108c2) (w 0x1e3e00282d305ba 0x245661885c510a9 0x1c642e6886517bd 0x118416e878f068e))) (q (q (w 0xcac190875b0a36 0xff43db4347800a 0x27ba1fec75f0bd2 0x12e444e478f8cb6) (w 0x1f2c4e58b389323 0x1edc3698cd2934f 0x172426c84d10f12 0x1184330859b128e)) (q (w 0x336a4e2c0050eb6 0x11dc54449d18636 0x11842cd83a7128e 0x1a4411a49db889e) (w 0x310c1cf860693bb 0x181e2c68185001a 0x338417e807b1939 0x195c31088b10c0e)))) (q (q (q (w 0x154c5fa85d90bae 0xf142f5407b8b1a 0x1f1c61484870b66 0x1c74391838912b6) (w 0xb7c1348c5d191a 0x1ec25b84611066 0x16342a98bf50b8a 0x9342c583c308ea)) (q (w 0x12dc41943c5800a 0xf14065807b0c0f 0x277434883c308ea 0x9a4509897a878b) (w 0x20cc4f7ccad099e 0x1425b862110c6 0x2e542ec8c390cae 0x11d41e1807b0c6a))) (q (q (w 0x282406586069413 0x27741e2851100f6 0x1ee34883c308ea 0xbf433d82890cf9) (w 0x1740d681cc8513 0x19ec10c82d10fbe 0x334c4bd84cf0512 0x1e0438686d3137a)) (q (w 0x133c2d042fd8f12 0x2e5461c823b195a 0xe9c17e84870a22 0x2354431891f123a) (w 0x18cc32b8621000a 0x162c12684b708c2 0xe340d342fd800a 0x1ebc6698c5d034f))))) (q (q (q (q (w 0x1e043c286d314ea 0x32b21e2c2df0f12 0x8ec1f183ed0a12 0x14445ca8c391902) (w 0x162c1d383c5090e 0x218c48f8833123a 0x14230847511aa 0xf1631986570c42)) (q (w 0x27ba2d0c8010bbd 0x177e310883510ce 0xe9c2438cdf0f11 0x11842d0831b0bbe) (w 0x181e3198657000a 0x256c4a386731069 0x2784267897b0ee6 0xd0c2308607195e))) (q (q (w 0x181e1e28621000a 0x278461282c30625 0x336c2ef43138cae 0x133c4bd877d15de) (w 0x30e418d823b0626 0xf143038511172a 0x14310834305fa 0x1b9a17ec6330cae)) (q (w 0x16cc2f584451976 0x13d42b78677035a 0x2cac64e85c5097a 0x1f1c45889d11002) (w 0x1e144ad8aef0f5e 0x188433084610f12 0x162c48f86330cae 0x6b61d38005049a)))) (q (q (q (w 0x24740d680f513ad 0x1d6c06280cb08c2 0x20d20d6c2fd096e 0xbf406581ad14ba) (w 0x1a44002807b13ba 0x1ec34889ea80f7 0x6b62d98cf480f7 0x280217ec24d10a9)) (q (w 0xc4e369842719a6 0x1b4c3e38cd307f9 0xf16126877d0ef2 0xff648e852d0e01) (w 0xc1a03dc68f00f5 0x20643d045df873e 0x269c3af460787d2 0x14339cc310b8a))) (q (q (w 0x1a4635086ad124e 0x1f1c5e089c50be1 0x162c23089470f0a 0x2cc42278005049a) (w 0x162c24286911262 0x1a843568927089e 0x33b4651812a8d23 0x1f7e23b84d909a2)) (q (w 0x1cdc40cc05d15ed 0x14fc28c85131976 0x29944e587df08f2 0x1f0c3e287cb137a) (w 0x314227858b08c2 0x24c428e89da8f97 0x1f2c5e085c51862 0x24ec2c5824d0d22))))))) (q (q (q (q (q (q (w 0x1ab4002892711d2 0xcac18946918d42 0x4643e687c10642 0x146c126858b1782) (w 0x25fc5d94313889e 0x162c5e083130f82 0x1092189c51b049a 0x136426883130b4a)) (q (w 0x14126875b09ca 0x2f2c62c431388c2 0x1f044de897f084e 0x1df2212c4610f86) (w 0x2b423e80591476 0x5a403f83890312 0x30a42ae83950c2a 0x323c22085b3102a))) (q (q (w 0x49c212875f0bd2 0x162c310866108c2 0x247c46a8005049a 0x2802212c5530b1a) (w 0x109c669838b1796 0xcac3698a7512fe 0x1f343e187c10642 0x9342c585ef0232)) (q (w 0x6240e582868643 0x16341c483cd0ac2 0x1fdc5e541cb8aa6 0x72c23e8a75078a) (w 0x143308321088a 0x72e230858b0c42 0x6242f489b5050d 0xe2461485610b66)))) (q (q (q (w 0x14a429283c508fa 0x109441982df0396 0x9342c586210cc2 0x154c2c6891f11aa) (w 0x72e23080050626 0x1c344de80b5038d 0x68c30c87890f02 0x17142bb85790742)) (q (w 0x18d42c685530396 0x1a44126858b0c42 0xff423080050d5a 0x1a4435684610626) (w 0x62c02140b58b16 0x1edc1f087610eae 0x136426887df0b9a 0x1f2c303875f0be2))) (q (q (w 0x9342c5866108c2 0x10e002844f0eb6 0x10c5d989f7168d 0x14126858b0a36) (w 0x109c2e68b4e8087 0x7ec1ca41cb888a 0x17a422585b30f6e 0xa1e126858b0ebe)) (q (w 0x1f044bf832d0d19 0x72c3ad8661050e 0xa1e2c58005049a 0x1b9c0e6805d1975) (w 0x121c3c4895b0e1a 0x15dc2bc83a10346 0x198423082870b8a 0x10c3ad80c50196))))) (q (q (q (q (w 0x162c002824d0396 0x320c57942878aa6 0x121c3af83a10796 0x1fec3868a5b0f8e) (w 0x162c5e587ff0ff2 0xe845304313849a 0x194418985c50aee 0x18d42c68553050e)) (q (w 0x18842308701123a 0x14021891f0b16 0x1ab434880b50a5a 0x9140fe404380f6) (w 0x3b40798200816b 0x146c447816110c2 0x113c3508897000a 0x10c03d86ad1116))) (q (q (w 0x584114886081db 0x113c07680cd018a 0x223c44088971116 0x1ec35686a10086) (w 0x6b44c74043800a 0x166c3c284cf0f8e 0x213c227858b090e 0x198428e88a50786)) (q (w 0x113c2c5867280f7 0x118403d800501db 0xc943c3407b800a 0x21f403d86788403) (w 0x245203dc78f0086 0x14ec21a8005049a 0x23aa114c4610b16 0x7c667828795ba)))) (q (q (q (w 0x21f411486788627 0x10e3c7807b0086 0x17245a9407b8d82 0x195c27e89848453) (w 0x189c00289230d46 0xc843ee883a8643 0x1412688ab00f6 0xc8602189411126)) (q (w 0x9fa1e2c9cf06a9 0x1ec4ce43cd8316 0xff606c8b1680f7 0x136426888231495) (w 0x72c28d84e5068e 0xd1e00282d305ba 0x5da212c4cb0249 0x11f462c817b0ca2))) (q (q (w 0x1a5446980ef1842 0x19842b38269064e 0x11841a382df0396 0xc84296824d0b16) (w 0x22ac449800500f6 0x5de021893311c2 0x14b40bb87011259 0x224c03d858b08c2)) (q (w 0xa020bbc0430642 0x1cfc4bf8a11163e 0x934196834d0e7a 0x224c002832102ee) (w 0x7320bbc0431156 0x14b40bb417b80ba 0x15ec1d641778642 0x5dc065883b0c4e)))))) (q (q (q (q (q (w 0x1402189411156 0x3dc66e432185a2 0x22ac3478320868f 0x22c43f043218086) (w 0x1a8c4d485310a5e 0x20ec4398627075a 0x5dc4a086570196 0xeb600280431156)) (q (w 0x141d68a5d1259 0x1ee02188ab00f6 0x173c13f818b0e2d 0xccc3468b1f0d8a) (w 0x256c4bf8a110182 0xcb41a6873d0e7e 0x334062824d0a5a 0x1449988e11126))) (q (q (w 0x5dc03d832108c2 0x2e3a060c0431156 0x18844154177805e 0xeb62998a708643) (w 0x22c221ac6650981 0xa9469044878c4e 0x13961528d148983 0xc52152c2a51a01)) (q (w 0x34440c942ab8556 0xc561588b2c8327 0x2b8a26bc58b09ad 0x189c14445298a46) (w 0x14c627389d28513 0x26221bdc37b0e6d 0x1a943d4457b8d56 0x18662d187ea8c0f)))) (q (q (q (w 0x8a217bc62f05ed 0x16142d842298b4a 0x19962c287008b63 0x1f220d9c4450365) (w 0x140c2ac467382ae 0xc3c073828b0c56 0x140e2d188e681cf 0x15662c682af1135)) (q (w 0x13742a4468d9272 0x12dc07689268d23 0x3b62ac868d000a 0x10c0768559112d) (w 0x1566598859a81db 0x1a3618780db13d1 0x1624242832510f5 0x225c0d589390786))) (q (q (w 0x1ab600284751262 0x20b2360c46117bd 0x1b9e26784dd140e 0x11844ce84b91a6e) (w 0x1ab43508657000a 0x1a42380c04301da 0x5941aa87451396 0x113c168830f106a)) (q (w 0x226c48e84c7049a 0x1a8423a82af096e 0xc9466a4691800a 0x6ac1d385890e6f) (w 0x1ab400284610d22 0x209426e8d368d23 0x226c44584c7061e 0x1c0434882af096e))))) (q (q (q (q (w 0x11d407686ad0d42 0x3b6021800508c2 0x2743ff85fb15e1 0x3b204ec5c71822) (w 0x23d40be40ed9502 0x1a4615b80ec898f 0x131e2c1859d098d 0x9a425986fb124d)) (q (w 0x1a4444d88af11fa 0x1a3c00280ed098e 0x131c3e844b39322 0x8522cec005055a) (w 0x131c2ce815d0afe 0x3b425982ad000a 0x22bc5848234842b 0x3b400282b71136))) (q (q (w 0x322a259c0ed0b32 0x9b6230826d1636 0xe3435e86f11381 0x24a46338bb502a6) (w 0x3bc12b818904da 0x9a427487e901ee 0xc9c3ad81c108c2 0x155445242578a36)) (q (w 0x1664230825704db 0xe7c015815284af 0x11d46458aa10712 0x14941bc41538aa6) (w 0x109c5c28ce9159a 0xf1c38e896112b6 0x54c0c48a190506 0x247c451891d04d2)))) (q (q (q (w 0x1184348858504ae 0xc9c2cc83c30c42 0x3b410a84b3000a 0x146c3fb8bb282a7) (w 0x169c453891f18ea 0x11840a9817d0b52 0x12dc07684b3000a 0x1834084876a82a7)) (q (w 0xab4310815d0332 0xf0c2cc815304af 0x54e23a80ed042a 0x1c82259c40d0ced) (w 0x122c57344e982a6 0x22ac274853b01ea 0x54c47089330cc2 0x54c426448b800a))) (q (q (w 0x5745508c4e89d3 0x16762a981991a26 0x7322d3cbc70ad9 0x8400043c98792) (w 0x7340e3831d05c6 0x1c341a9835517da 0x150c3d0874715de 0x1e22171c1ab02ca)) (q (w 0x934230848911ba 0x161c0e34543800a 0x224c28e85428b53 0x2cd22a1c0f502a6) (w 0x2672096c34b025a 0x21cc15546918a86 0x1a440a9848b11f2 0x1ab65a585d48d23))))))))) (q (q (q (q (q (q (q (q (w 0x81c18e83230746 0x251c5668bc119ea 0x256c3e3835506a6 0x1e843ca879b0e8e) (w 0x9342c584610a8e 0x5640964701889e 0x1e243a386ef064a 0x1412684610912)) (q (w 0x28cc41d889301ea 0x150c49186a30cae 0x4b60a9848b09d2 0x26f45c28ce903c9) (w 0x1cf439f896112b6 0xe9c10041e588c2 0x13e43f086e3125a 0xd2c16889e109da))) (q (q (w 0x564293852b03ca 0x20ec0968511064a 0x150c49186a31466 0x1184449858b049a) (w 0x18ac00281531266 0x1a4427486570916 0xcc17d8bd8825b 0x6642a98aa70062)) (q (w 0xa42c18585125a 0x11d434883c3025a 0x18ac0a988731266 0x24b2096c4e90916) (w 0xf0c2c185850b3a 0x25fc50883fe82a7 0x249a0f2c7050e06 0x99c1fd42019502)))) (q (q (q (w 0xd2e002830f18de 0x2f0419187b90ba9 0x1f1c1a989d70de6 0x1e6c3a3870d12b6) (w 0x152428c87a10f2a 0x30c0b284dd0e02 0x3d41a5883f0192 0x24ec227858b049a)) (q (w 0x2fc230889711fa 0x2a0413d80050eb6 0x4b425c80430402 0x18cc4294043909a) (w 0xa5c56340c98d42 0x23cc126816505c6 0x1447a86e7105a 0x20d40b287008403))) (q (q (w 0x80460142979252 0x1b9c41680c302ca 0xa5a100c00508c2 0x144410080f50d9e) (w 0xb4417d830f0192 0x160c25c82c90b1a 0x2fc157875b0c8e 0x141a18657025a)) (q (w 0x18cc341807b0c56 0x276a100c0430d42 0xbec44680c90a22 0x160c2ba82c90b1a) (w 0x1a8410082af0c8e 0xd0c09680bf0c66 0x1a0c03d862b000a 0xa1c0e740c98086))))) (q (q (q (q (w 0x11544e684208403 0x277c1a9428782ce 0x58419280f512e6 0x1cda14bc6fb0a3a) (w 0x93414b42c9874e 0x3240028893052f 0x16342eb8bf48193 0xb244ce42e38aa6)) (q (w 0x191c35d85830356 0x1184002807b055e 0x18cc310888b0d06 0x10c06489230d42) (w 0x6ac2c48b708087 0x3262e78a2080f7 0x1d1c37781290299 0x4a60ac89510f12))) (q (q (w 0x1b8c34c8c6b1959 0x18e4094851119e6 0xc94483807b125a 0x195c519883b01ea) (w 0x21cc021812d08c2 0x224c12680c10c4e 0x3b4426800501da 0x3063e3872e80f7)) (q (w 0x2132094cb1516fd 0x3b4021807b0d46 0x1ee546896a8087 0x14263889b11f9) (w 0x2afc2c2817c81db 0x3b400286211276 0x212c15b89c3056e 0x1a3c25c80050086)))) (q (q (q (w 0x22bc2c2826c800b 0x33c44e85831136 0x12e400288a3114e 0x12dc02182b708c2) (w 0xe5c0358380800b 0x1ae60d8c5f02ba 0x10c002847504ad 0x10c2cc82150786)) (q (w 0x1c62076c721000b 0x26ca0a6c249048a 0x1ac0bec0430382 0x4b405f88f901da) (w 0x10c014858310e6 0x54a035c0051266 0x11d403580ed1366 0x24cc02180290382))) (q (q (w 0x7c4019406b800a 0x189c1448553184a 0x195c3518585125a 0x21cc32d868f1282) (w 0x24cc02180290b06 0x4b4065883b09fa 0x14455806b000a 0x23e2035c17d0067)) (q (w 0xcc03581530556 0x24cc02184750052 0x2542002c00510e6 0x32438b402981d2) (w 0x2d416982dd0dbe 0x10e69785468067 0xd4a035c3b9133d 0x1b7c05ac34f016a)))))) (q (q (q (q (q (w 0x1f4072813e8193 0x4b621880aa81db 0x54e1b789ed06e9 0x5f627884ff0fc1) (w 0x307a10ac22d03f1 0x1b7a12bc2b30d5e 0x9b61a783550492 0xaae16b82e90e2d)) (q (w 0x32413681e303f9 0x78e1598c1e8193 0x1232136c4a9113d 0x641c042c9868a) (w 0xe741cc83f5002a 0x60c5800085f7 0x21a2cb65039d 0xd12000c75b04d2))) (q (q (w 0x14da1a2c7470e1a 0x16a1a5c3e307ce 0x119c244405b88a6 0x1af437080d0873b) (w 0x16e43fa40d18eb6 0x1e3422585f10bde 0x11a427b43fb960a 0x162c013831287ff)) (q (w 0xcdc0d28aa48627 0x113c12683c48897 0x9341288806878b 0x160421f805688cf) (w 0xabc44c448b877a 0x341c40044a9856a 0x205c22888f2898f 0x13b64b08b7a89d3)))) (q (q (q (w 0xd060f381eb0681 0x26fa27bc46b0c3d 0x17f454d42b38566 0xa7c2fc85a689f3) (w 0xcf462d44fd957a 0xef42c045438bba 0x15821dec5db0376 0x904675459d90de)) (q (w 0xfd61fa83848b4f 0x16e62c5858711e5 0x3d44b881ed146d 0x1e5452c41ed8672) (w 0x17d433245db89da 0x2f3c42345b18b62 0x196e07084828c8f 0x7b2332cca91001))) (q (q (w 0x92464f41ed8a5a 0x13aa348c355069e 0x154c2cf46a39932 0x2f0a2cfc5630abe) (w 0x8c1c846df81de 0x1a42011c3d3079e 0x2fba0fec76303fa 0x327c38986c50dbe)) (q (w 0x1b7438d4391863a 0x132626485068d23 0x4fc09b84070a96 0x295c23d4407815a) (w 0x152e0d287ac8a0f 0x151a370c58b1781 0xcfc13f46e382ce 0x2ac42bb433f838e))))) (q (q (q (q (w 0x314c5be46e78af2 0xe3450b46f38196 0x8cc5a646fb831a 0xf9c1f6845c8467) (w 0x101620285ec8e03 0x228238dc0611021 0x27fa390c89f000a 0x326a3abc917000a)) (q (w 0xdba3b5cbbf000a 0x161455a4787859a 0x175c1dd8ca08f1f 0x19fc32b86b88f53) (w 0x12a445547ad8cfa 0x7ac0f882628953 0x98e17583cc83d7 0x16c21e6c6a10e29))) (q (q (w 0x16342b047158a36 0x1f2e32686188f93 0x1f462708ba50cda 0xd323e5c64f0f95) (w 0xe9c52347dd85c2 0x5c459f836e8fbf 0xae0158a508fd3 0x6140f4862503ed)) (q (w 0x2a320fac1f50302 0x1ebc3ff896b0b0e 0x6ac66d872f15de 0x28d4038826483ef) (w 0x60400981e903b2 0x7662cc81ef0306 0x1984311858d0e3d 0x61e0c3818103d2)))) (q (q (q (w 0x2bca0f4c0250dfd 0xf60f78183007a 0xa440fa80050dd9 0x4c0c28625055e) (w 0x7d6253885f0302 0x159c0ecc2b703b1 0x1ffc03d46ed90e6 0x1bfe3978aef0f5e)) (q (w 0xc9c37681f70f15 0x7d43e9879f0b8e 0x21cc00b800d0026 0x1bb628888a883ef) (w 0x17143ee88770dd6 0x12e43c883a70ade 0x25843d78ab90e7a 0x217c66d872f0e62))) (q (q (w 0x1f4c0fb87a5094e 0x161c0d5887303ea 0x3400b879f049a 0x1a842d046eb8026) (w 0x1b7c27e471f8c66 0x71c131818d0e26 0x21b442887030e3a 0xc7419181ab04d2)) (q (w 0x1bb434d47eb874e 0x256c515856f0b8a 0x137c5af46ed874e 0x144c02f86190856) (w 0x218c227894715be 0x1a9c2e485f30bf2 0x1bb4555856f0ada 0x1fac4b0895b1456))))))) (q (q (q (q (q (q (w 0x21dc25c8791074e 0xc6c191831d0e3e 0x6ac2c3824d0dd6 0x159c436885103de) (w 0x7dc3d284a710be 0x1e7c43981f50fa6 0x7be009800d002e 0x159c0f781d91085)) (q (w 0x12c43c941d990e6 0x61c43b800503df 0x129c42f81d910ce 0x4c006801710e6) (w 0x7662de8562830f 0x10820facaef0e51 0x31465341f7864a 0x15a438a88628843))) (q (q (w 0x215a215c187096e 0x2af41d385698972 0x1bae0d5846104d2 0x10ac3d28633197d) (w 0x5c009800d030e 0x1bac3c5442b8b32 0x10ac009800d002e 0x10ae0c382b501ea)) (q (w 0x3421584a70f4d 0x5c0f78013002e 0x5c4718013001a 0x191a215c013001a) (w 0x18ae42383030c56 0x129c42f80f51341 0x318442d8bd509ce 0x189414880bf10ee)))) (q (q (q (w 0x61c153862b10e6 0x6042158847030a 0x25a2215c8730ad2 0x148429f46478672) (w 0x1b6636c8bc08dd7 0xf457982e30781 0x1eea01ec1830026 0x5c01e81838856)) (q (w 0x12141e18013001a 0x4c006801711c6 0x94e3488252807b 0xf43d384a710e5) (w 0xf60098017001a 0x238a348cbdb0a7d 0x16d44a946ed894e 0x5c471471f8716))) (q (q (w 0x18aa3c8c013001a 0x15a2154c27b0552 0x60a01ec791007a 0x60e00b8013001a) (w 0x318201ec03d0ba5 0x6160c08185054e 0x238a217c42f0781 0x5c0068013007a)) (q (w 0xdfc672866a801b 0x135433640138b66 0xf6271871e802f 0x17822b4cc0f1401) (w 0x174e2be8577046e 0x18ae1b782cd06e9 0x1e2a335c5c30ac5 0x1634557471f9a26))))) (q (q (q (q (w 0x165c3118a7a8f23 0xe041c384ad0ed6 0xfac1f882990dda 0xa66471800d07ca) (w 0x16142c5871f0f75 0x165e14c800d0702 0x9ec39d80cf03dd 0xfac3768bbf0b2e)) (q (w 0x165e00683f107ca 0x165c1c183870f21 0x2b4a1c1c635001a 0x32722cbc46109b6) (w 0x1dac3d184db096e 0xf9437684b10f26 0x1c7e00683f107d6 0x118425b8ad31939))) (q (q (w 0x2efc1c187bb0e3e 0x1bb425882990f26 0x341f283eb07e2 0x1bb407a8bbe8707) (w 0x341f883e507d6 0x19ae0d0866a8e3f 0x85c2b1820f0421 0x8261048b6c841f)) (q (w 0xc6c64e88410f49 0x1ccc1b586b30d52 0xfac3768bbf02d6 0xa6400683f107ca) (w 0x8460f38305056a 0x69e23e81a70501 0x133c0c48b571a19 0x2fc066820f067e)))) (q (q (q (w 0x9341aa8155034e 0x824108879f05c2 0x25943d78b7d0036 0x1d1c38686d3137a) (w 0x7ec3c487810f0a 0x1e2c33583a713ae 0x160c2c685990f76 0x1cec1c3862314f6)) (q (w 0x1f4c230838106ee 0x143d182990706 0xf941f586ed177e 0x7bc38f800d07e2) (w 0x69e318865a8037 0x13da00dc01b11c5 0x7b44a041ef8cba 0x11e454e878e83f7))) (q (q (w 0xcf418b420988c2 0x63a108c2c303ce 0x9ac13f8281019a 0x38460e418f85a6) (w 0x1b403287a68533 0x19c03787a6862f 0x31740658a30867f 0x290a1bbc9bd1422)) (q (w 0x1bca1c0c66f1346 0x11844a1838385da 0x136c4a14387800a 0x12c448643e5800a) (w 0x2cba1f8c94107d7 0x10cc05144f78356 0x18c60b78433815a 0x196e2c6855314f5)))))) (q (q (q (q (q (w 0x16a2335c259167d 0xb843ae45a9849a 0x9342c586d88ddb 0x13f236cc161064a) (w 0x1f72379c1ab074e 0x14743ef471f849a 0x14642218b3a8e77 0x1e2e3698a968ed7)) (q (w 0x152a3c8c0a7103d 0x16dc337479f85b2 0xb1c09f47a385de 0x154c3e442c78272) (w 0x32540de47a58c46 0x105c2af41bd8aa6 0x2120bbc08b02ee 0x262042c3e709f6))) (q (q (w 0x2c1c34b47a7847a 0x12c425387208f77 0x127c4514721915a 0xc9c0d5809c893f) (w 0xe2c23c409d8b0e 0x25ac5de85f51402 0x1e5c3ca89bd12fe 0x30542a48249048a)) (q (w 0x2e7c28f8b830b0a 0xaa3e4c44f0b8e 0x66c2ae8561081e 0x1e544bf8d348057) (w 0x1c8432584db0a7e 0x136c36047d3889e 0xc1452688088d83 0x300c413815502be)))) (q (q (q (w 0x211c4aa80f518ae 0xdbc23084db0a3a 0x1c84258816b113e 0x22ac33c88ab0d52) (w 0x1f7625b88aa8cf3 0x1eec0af864915a1 0xdcc26d8afd1012 0x12c40b58315113e)) (q (w 0x18cc35487210a3a 0xcf417a82d11156 0x228c4238679167e 0x2a4429f46798fba) (w 0x22823f5c4db0fbb 0x19e645582b50cf2 0x1cca3fac26f0a95 0x19e2403c16b11ae))) (q (q (w 0x22aa33cc8ab094e 0x2b4c4524809894e 0x12a44518623167a 0x1aa41a1889d096e) (w 0x209c455872109ce 0x228444f84610cf2 0x12c445584b91012 0x1f4c44f44a99156)) (q (w 0x146c45589910cf3 0x25323e9c4a9115e 0x91c2f845ab8b56 0x148c33c42478b16) (w 0x22ac25488af0936 0x146c25886789013 0x12a445788091142 0x12b43e946799156))))) (q (q (q (q (w 0x19e444e84a31142 0x188c59e46799156 0x22bc5aa87208fa7 0x228c13688ab0952) (w 0x127a136c8ab0cf2 0x228224fc8ab0cf2 0x1522136c49f04da 0x9dc05e449f82be)) (q (w 0x10fe21f87a684ef 0x17f4232854b053d 0x19e62918a0a8953 0x2fba3d3c4551489) (w 0x18ec263403f807e 0x1a9431d8d08898f 0x131e35284c69013 0x14e2259c40f0965))) (q (q (w 0x9423e453987c6 0x2c82411c191071a 0xe41d948258716 0x14fa1d9c3cf07aa) (w 0x2e7a413c51f0886 0xde423c482b8672 0x210e32e8be09083 0x1a64656823b14d5)) (q (w 0x2e428648478cae 0x32c52b8ac08173 0x1e5c4de87a10da6 0x8ee11d85e09097) (w 0xbe0178411073d 0x178644e80db1059 0x852427c2b71129 0x2d8210ac2c30416)))) (q (q (q (w 0xc7c36e42c38346 0x11bc32c48518652 0x3c1cd81d88cb3 0x158a0ecc62f033e) (w 0xe6e317819f0736 0x52429c93d1111 0x33620f7c5d703de 0x222a42bc62f033a)) (q (w 0x32c298475f8ebe 0xbec2ad45318da2 0x246436888308ab7 0xe0a368c8ff1142) (w 0x162c47c438388c2 0x18b42ad48619126 0x242400289168ab7 0x156c63e87a490c7))) (q (q (w 0xbee2c6855305f6 0x104620b84111851 0x105e23184d50985 0x6a0dec58d0379) (w 0x18bc0cf828f04ea 0x344aa44c38516 0x156e3168c4089ab 0x219e4a6822717c9)) (q (w 0x95a3abc6210ead 0x1aac2a142578c42 0x6f62b381bc8a87 0xff2154c2a91089) (w 0x189c1c943fd82d2 0xf3631083cc8727 0x14c2042c00b0109 0xe8c3b5453185da)))))))) (q (q (q (q (q (q (w 0x1bce2c486f28ed7 0x1e237dc0cd0df5 0x162c1fd407982ae 0x12a61be84a887f7) (w 0x2b4052822f0131 0x8be03a84c08133 0x13063b18d250e2d 0x21161bf8217058d)) (q (w 0x22b2436c0cb1889 0x694600486f8d1e 0x21f63558c7690f7 0x1bf2440c00f0035) (w 0x154c3178d130332 0x20ae291882a8dfb 0x158210dc21b038d 0x27221cbc58f072e))) (q (q (w 0x163e31e85530b1e 0x15ba09ec07f0279 0x2b3a10fc21f044e 0x104c614422784d2) (w 0x223e1e085d28adf 0x2cca44ec4b7127d 0x162c4f248a5817e 0x339a453c93f112a)) (q (w 0x2420f48a9913a 0x174c55783e3115f 0x2ca42f345d38aa6 0x26f43e3847d18a2) (w 0x12f460b87810f0a 0xe242d9840f19fe 0x154c3d2855d0b8a 0x188c171858d1862)))) (q (q (q (w 0x24fc47289370312 0x9a42308695114e 0x12f644e8925112a 0x152c22782070bd5) (w 0x11e41ee81c7071e 0xafc21a86550f1a 0x7146188c750b8a 0x26f449788e5126e)) (q (w 0x33406286c30ea2 0x1f1c13f828318a2 0x1e043c2870d0da6 0x229c49f88e50f12) (w 0x225413484610d2a 0x250c25e889d124a 0x2aba103cc17125e 0x22a410342bf8782))) (q (q (w 0x2b5a103c8ad10de 0x9a40d580f50a3a 0x2254230889d124a 0xe42103c8ad040e) (w 0xabc3e9439197da 0x81e49f892f040e 0x227449282971129 0xa5c5bb89b6852f)) (q (w 0x30c42e2820708c2 0x2274492892f127e 0xebc07b8a6e840f 0x225436788fa852f) (w 0x24fc25c820701ea 0x81e44e89250a3a 0x2e721eec5c51495 0x23ec0e0884f0e2a))))) (q (q (q (q (w 0x24fc49b80030972 0x10d644e8925040e 0x10d425ec7d3125d 0x70442789370006) (w 0x12f22f5c93f040e 0x213c25c88fb0b0a 0xaf423e44bd8382 0x12e447d8427078e)) (q (w 0x256c566895101ee 0x151c3cb8795137a 0x24dc1a189b70a36 0x2274492846111ca) (w 0x65416342bd927e 0x2114614855d005e 0x1cd2163c5530c46 0x12f415e88c5113a))) (q (q (w 0xaf62f5893f040e 0x249415e844f13c9 0x56c15ec93f113a 0x24ba213c89d124a) (w 0xc4db85850aaa 0x22744928461126e 0x11f61a18207127e 0x77c23e82330e65)) (q (w 0x1c4103887704be 0x23ec0aa815f103a 0x249449f82070972 0x5844624233913a) (w 0x81c0e0884f0466 0xaf444e8925127e 0x24ba119c427107a 0x8cc2c18593086a)))) (q (q (q (w 0x1bf2119c207127e 0x161449785530056 0x27ec25c858311f6 0x24fc39082ad08ea) (w 0x24dc1038233019e 0xaf6258893e8467 0x2462213c60317a1 0xaf44858233094e)) (q (w 0x11941bc42bd927e 0x10d623f847b08c6 0x2ee223ec455093d 0x2cdc14e44bd8746) (w 0x1b122aac96112b6 0x105409b45eb81e2 0x227a32ac13b082b 0x13843ce46958266))) (q (q (w 0x2e42399c16505ce 0x1bcc2fd85fd1372 0x332c0248aae8e6b 0x136c23084788f1b) (w 0x11e41e38acc8f3b 0x1e5c3ca89bd12b6 0x22821e3c4610a7e 0x228c25384b10d2a)) (q (w 0x9b444c8721096e 0x91e2db824684db 0x3492136c26d1155 0x210a34aca01187e) (w 0x7fc129472187da 0x31c2129c5e70bde 0x23fa40ec27501aa 0xaf4354891b150a)))))) (q (q (q (q (q (w 0x217c3c1844f0d5e 0x23bc4878173054e 0x102c04548438962 0x85411c88df0156) (w 0x2e2a045c9a505fe 0x1aa4422c91b1662 0x38447f84dd017e 0x213e06d883102b6)) (q (w 0xa9c4278a4d1089 0xc5c045831b017e 0x137442f817301aa 0x37c0ad80e111fe) (w 0x12dc06d8831121e 0x1acc25c88428117 0x217c0b9808b0f06 0x1abc1b7408b854e))) (q (q (w 0x1c3410d48438606 0x9b210dc1a515de 0xc0c1364845934a 0x18e432e86988607) (w 0x21be26e890a909f 0x9407580f101a1 0x9a43768acf17ae 0x10a42604025864a)) (q (w 0x30fa068c94d0d12 0x2e32214c957172e 0x9c43fa44c18a6a 0x2464119890a8ddb) (w 0x1c8629987208feb 0x150243bc4db08f5 0x7b448648999096 0x243c0d58ae0913b)))) (q (q (q (w 0x136c270882e913f 0x31540ad8c049143 0x15740cf83949147 0xf8c53d85c3073e) (w 0x15dc0f381bb0782 0x79e2a986e70af2 0x10343cb8ccd058d 0x136c1c4839f1956)) (q (w 0x1bf21cac58d0dfa 0x16342a98d1307ae 0xf062028354873f 0x1b4c52d84f904fd) (w 0xf5e65e87ff0ff2 0x113c2c58c2b11d5 0x16342a981d30b8a 0x1fec53287c703a7))) (q (q (w 0x2444744058ff2 0x29ec10981a107c6 0x188c31a8c290f4a 0x249227cc58d0aa6) (w 0x14bc42746e7896e 0x213e002890e8a5f 0x1d820f1c6a903c5 0x1840b38573068a)) (q (w 0x223e17287188ae7 0x298a2a8c5b30aa1 0xf1a453c523139e 0xc64001844f1662) (w 0x23f425b892707ca 0x22a648d893b0972 0x196a1fcc3f91401 0x1423084790712))))) (q (q (q (w 0x113c598853e8cb7 0x249c1f284b911fa 0x1e42455c91b096e 0x10442048727047a) (w 0x10dc5078ccb00c2 0x6f42e981d30cb6 0x29943e385530b1a 0x1e5c3cc879b137a)) (q (w 0x249c47e83e51156 0x11d431a84b70972 0x22a444b891b000a 0x1ec411941d38c4a) (w 0x132409b465b800a 0x103c0b5813f026f 0x157401888c7005e 0x62416882e10f4a))) (q (w 0x1df436982830502 0x163425b892710ee 0xe1c41f86230aa6 0x8cc23084750972) (w 0x9b4134891b000a 0x38783a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987502575367690101888523583492),(1,9482387620504831451221),(2,16979255381),(3,1769950938648330244),(6,163),(7,119860593524869),(9,7707939642804406692979977426542714),(10,119860593524871),(11,14020088513048997437500),(12,119860593524883),(13,9798992004),(17,812186592599899358982828531782),(18,37782031208728509599186972),(20,1540314091997552725),(21,76171329691788978980987013),(23,116561655931021),(24,73753035303672658330419349),(25,1000293939048493144324409040928),(29,572010483352567861),(30,14021056788617746817097),(31,108210298305266003730644999),(32,4990064567963310287404148496597126),(33,33249297399070480161701920),(36,9076843046387410083975),(41,1008923427472842921),(42,9076870068535266394247),(45,12101532526851584565255),(53,77078356151939224357576866),(57,7674750854956036792462),(60,47189744013587044282383003896950980625),(61,945894393560854487196821340198),(66,8301958159064376705157),(67,66498484090646673965162644),(68,4138077076589425978151056727736452),(69,75263528346768457698779222),(76,62871743399174749788635270),(78,572013783833649193),(88,421967749342159461738097653846165642330116),(90,122113314174702019548717088),(92,636378258216773486448148144275),(93,12081062043),(96,3023159),(99,16710811732),(100,122113314269300151913193504),(103,6235476935654773530676),(104,519972560685230347577418159904106148741164),(107,9002857885867424587923),(113,6936804533563372576901),(115,1139527816062607517),(118,66498779238544706290983045),(126,963869838073323654),(138,9408708777335999340706),(139,14093884496541143916583),(140,38387453524886736060530736),(148,15680200877151237775377),(149,2150158272886700134584118252052486),(150,67405252188283597323616392),(151,307041168638461097597651427356),(153,563003285574426689),(155,41875225674209645930340890209701494924),(158,66497856833787026402918545),(166,1842030526073356337),(169,5192923329947298464132501670740128),(174,9335097437577800917128),(187,8560063959507563290756),(188,9261364524271848161428),(189,89464347903039054343880711),(190,1139547059999383758),(191,1139511872942538909),(193,1884323),(194,117110941851811),(195,1573027),(199,762659318920865376213167079464),(200,1315079681447600132),(201,73751264213558706180432020),(208,810742502202318980),(211,990909030104334517),(214,13577871048541890682921),(217,4685941416917530648584),(222,136905171460222),(223,126455716831366),(226,27381252195),(228,103669226170917107970375688),(229,4685941416917530648624),(233,76775977064526833765040213),(236,9335070434673412186245),(241,9408961008055008895145),(242,89767428002753391838396436),(243,41875671944174027125256557386442277032),(244,2068969201561778894193766430818310),(245,102816216842384),(246,1040471),(247,42374132442593672772134381995492262023),(249,1711436585126027349),(250,238048629923878),(251,175928370536465),(252,102266259734690),(253,17047683159),(254,53171269989667405922270528087542579232),(256,257520847316015657863791017992),(259,1134999473396310101),(260,31133234447846166000902212),(263,604183051597523993776805355668),(264,9408974489714014150812),(266,105016045478050),(267,8744747577974843482260),(269,15975348769684663377956),(270,136904633532512),(271,13208337187766832455727),(273,1657384043480211504),(274,170427658133519),(275,2398355985748044546068),(276,33551491928950896100589612),(279,905329640121639074),(281,138546787311701),(282,139654687866976),(285,139654017433791),(291,13577366632189015728169),(297,61146719133637255188899671666298519568),(299,1139547610426122409),(304,515041091128496350622567727240),(305,11363757328498919055401),(310,1474612),(315,7748474768760792842387),(316,109960827248721),(323,436899745752399889),(324,9445872497402972487837),(325,846777897163456660),(330,9445881522748867059900),(331,31435871780660140451348487),(332,959370087072440498),(338,77380661164108104280064160),(340,9335174003719268466836),(341,14905446626656480772125),(345,1153058410314866857),(350,2064508),(351,4990047236500344315688311944708230),(352,93998483759847569669636122),(353,1108016365720616999),(355,23021427546559360447953400685447971107703039959188),(356,103372345095982698601963542),(358,105015844151461),(359,9445881518899099820187),(369,140204444541135),(379,70125519857961785946972329),(381,5050891985501732191076794517225604),(382,572017632325673001),(385,139101174472756),(387,76473118397796776538341508),(390,9445872477612233072813),(392,111225861345971598904598576),(393,3578997139463481761797),(394,9445881489758484709533),(395,963850594338021462),(396,140754200354985),(400,1148557009912176828),(409,210015244501051),(415,963863238788849750),(416,17047216301),(418,8782540869556344792471200375939080),(419,3210102804130436554759),(420,111225160369684151410352161),(421,123160269340877),(428,29319919527918515348176916),(431,463922444504735785),(440,9445602263833211363488),(443,15384967400829850394653),(444,262470492295739760873408970758),(445,262470492369558262365773406226),(447,16913375373),(448,37782916774043986845573152),(449,4612077878327770497053),(450,950348591616016516),(451,76775977064526830073716756),(455,1459208065542299652),(456,421967749342211455522532582618571519180804),(457,1139538264241840329),(458,12656163636972339622633755059374137043549458778057341970022460),(459,9003051563742487937157),(461,1062973770632175749),(462,1540282755714834454),(463,76171514154718419666411652),(470,1148538315932745878),(472,487301631484059935004283925654131601096708),(473,6653437518339196800118881595760708),(474,9408884439714182586569),(475,572025877857476637),(476,9408979015304142626978),(478,9076838540037728886919),(480,33249444896445931912036384),(482,29319919442339125835145248),(483,259996728169457777343877218377),(484,732891938021799531370334461990),(486,1148557009912389801),(491,2576175537922622588514282166984740),(492,1855536378629718081),(494,591773726010544204055465934896),(496,15053020595190753755202),(498,9371513496330056687701),(500,12987079838376689066057),(501,139654687866964),(503,15089914069593136472110),(504,17046683732),(505,4686036001857164992553),(506,65894242622850078675615876),(508,4237604392511168465614293986215336967884095532),(509,65804250032556289356926093745115840553),(510,990895282651799685),(511,188022797295635),(513,58337681405931764137042065),(514,115763834747034295970635784),(515,41874982203579477561631076364007342216),(516,73753035303679256004509896),(520,136904701485197),(522,66800715545543184231907476),(523,15385147559110341468186),(525,886471457437845056170932953120),(526,12101532538946816909380),(527,623995532835135331207757758596),(528,14647097636781151133702),(529,262474118076930293647676858374),(530,122608030015634),(531,1130504673687797908),(532,7748194937404919201580806190940204),(533,1335399),(534,129661352860747545828704270),(535,633893310308999296356407574662),(537,7637744768020833730696),(538,841831266642862133021270769670),(540,4686035998007800537108),(543,16040190086),(549,1396185707030372393),(555,1117016417277452433),(556,12986944727637813633041),(563,92368640942129),(569,981902380739747986),(574,193520556802065),(579,1153060609606656157),(581,609136323133350497794323972231),(584,38388006841633956014825492),(591,1585320401323032593),(596,6287809446113082419602002656018436),(601,9445872513900344877253),(606,99135754568063921825587208),(607,15053034108739421585474),(608,1148554259388358860),(609,846777897163325574),(611,9408979006508989161634),(618,140200686117036),(619,1477220814515675153),(626,77077322904560024413290656),(628,8486403073003550941265),(630,227055661408321),(635,1396172512890789910),(636,5152356036371479749994155498438824),(638,31435871731111196553953302),(641,56494725391956002173115378825762603014),(643,102770058275970783923052564),(645,1135030266232471708),(646,77682892848727232232439986),(647,38388006945228844958449744),(660,193522570108945),(663,9445881510652964200638),(664,68725181423645),(668,139653010940109),(673,1148541613930717359),(677,262463237744544753136515039236),(678,963883583378350223),(680,1148557009912037485),(682,1860034479557951510),(683,13577880057941779415088),(684,628938221288788741240998477897),(685,9224480049370997866674),(687,129757942939812),(690,51510160965148391581751650419803832326),(692,487301963791058882442325576713708761366572),(695,1121523315641000132),(696,4612235505416387600413),(697,17281931519695260432695030251784413201),(698,136900472537128),(701,77077322904563873509294228),(703,12148088979),(711,127008023060646),(715,4612149942521160179785),(717,31133418946815949248544841),(718,6004197427546102059795050794393608),(719,74962403890174455469899940),(720,77380661434359820144066734),(723,10921269704093625294886),(724,10920936398134553395236),(725,4686035996358532907030),(726,38387896242240905932324934),(727,169335864131637),(728,572013783833829449),(732,126457259827241),(733,1639378441399271468),(737,138554371571884),(745,42208100642531451549375994778061684904),(746,13503584176538181550126),(749,53332488675393),(751,5132024102214232180264296217116804),(752,900801843922632732),(753,1585320401322639377),(757,1823994134512418820),(767,1945622115810689074),(771,77078356151918331220476061),(774,9445854478608161480873),(778,73753182904654541010378920),(780,37782953658532082238308398),(788,77380661434360918514974908),(789,77378373745327715944538272),(792,62569032400989367489888392),(795,14093884496543895789647),(801,1860056472005386305),(802,1531292598890307652),(803,572013783833550889),(809,32038932580268223836233732),(810,7564011834922329391252),(812,76473634987712128990503090),(813,1531277205459083284),(818,767600205018370130256056737845),(821,7121294490099111927953),(825,47522051017484428944849675546773340177),(828,4686035998008136040480),(830,1153060608667254972),(832,1098984424098644125),(835,614076292537053566372701347893),(838,1139546507760279709),(839,69824827531317),(840,29319919527918515213860884),(841,85771571437601),(842,63473212966838806133918459002341507116),(845,1153061708313116862),(846,108313439240333),(849,2515281262251981731506388558430236),(854,311994441502579288907440308268),(861,77380440032886441267478624),(862,1751936540138848260),(863,124824616366432827151122451),(864,37782510954693660795731988),(865,1787965337157812228),(866,1823994134176776196),(867,1842008532686258180),(868,9298280533713791295624),(869,15385147558010427047996),(870,4612100396326377136148),(871,3800452665382795550742),(872,76170222797047273213313074),(873,3547445),(874,391847256468660244),(876,495449290224181289),(877,3547409),(878,1751958533056086060),(879,1787976885251268612),(880,13577299087540454031401),(881,12986944728737795022865),(882,3318043),(883,138555176222816),(884,3547421),(885,1585320401323032655),(886,32038969419713175794016260),(887,3547423),(889,3800421132487279058966),(890,1744982),(892,3350821),(893,25692699261630871540932613),(894,70126220888283630259216516),(895,93998668443485281087635494),(896,120410550632592),(899,13023869716791220797448),(900,3481897),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,572013784035156041),(907,1819512527466643500),(908,1842030525603495980),(909,7822068051783578886153),(911,11806479192865823432745),(912,9445881518899636953303),(915,139654017433777),(916,170428664815654),(918,1148554809747972277),(921,4612122911576070422557),(922,31435871731112847163596822),(923,31435871731117794966118438),(924,3350845),(925,3800466176181677588502),(931,3547457),(932,990898033041580186),(934,11990861078954968186946),(935,6789217066326187851933),(937,3318087),(938,1472713363241877508),(939,16980549846),(941,67),(942,19647332235247982129479712),(943,911191574958539763466006822977),(945,14942340130748496445506),(946,124825649582289029129879566),(947,2398355979149968146454),(948,3318109),(949,3579060206902842753046),(950,463918595878305799),(951,1896082519909613618),(952,869298094323564692),(954,9076897086833086128283),(955,257513593650417505646485487624),(957,1585336894333091872),(959,2810153),(961,633883637795502616463772221585),(963,633883637721724649018462871712),(965,238048294379556),(966,4990047236500344315688311944708233),(967,12101528030949210136644),(969,954843394345042004),(974,12544348973408069525572),(975,20771337532983820851159295846537904132),(977,1711436584051908637),(979,12986944728738600034321),(980,9408884439714182652111),(982,626472622282292606750177099964),(983,3481959),(987,37480722203628425615786028),(989,42540468498610614810775367169288175760),(995,3481969),(996,172881056756109266926883819886846964908064),(997,4612240021110173220910),(999,1860053722890649650),(1000,7707625167344263710334683779022877),(1001,140754200355000),(1002,1711436586065240109),(1003,9482747976646218530880),(1004,37782953658532082641051652),(1005,77078355922229802220929184),(1006,37783433305411993916276796),(1007,31133418946813199529541654),(1008,136354073264332),(1009,170430141308978),(1011,33249445004549917436936224),(1012,633893309312767021187264168093),(1013,37783433305411993446514748),(1017,4686036011752367030332),(1018,138552828133500),(1024,9445881522749001294014),(1025,12987070831177568526409),(1026,69827377684533),(1027,77380661164109754017267869),(1028,77078356178955873983930530),(1030,1612345848116297775),(1036,12101501001654193168391),(1038,1121502422705283219),(1040,9150287675434296074322),(1041,841887481435206282696890613797),(1042,12544222866021097775177),(1043,12987079838376689000521),(1045,572017632325795872),(1051,436899747228983325),(1052,314470321581096005162735452204),(1056,56494339984085082871243868794341441542),(1057,76473745438473196693528736),(1058,869298643609600052),(1059,633902378470275654318923940002),(1060,1013431426018943123),(1061,13023838211936069525533),(1062,139654620438613),(1063,1139533865389129813),(1064,1751958533525987372),(1065,732925186986868935812146577416),(1066,572017632325673008),(1067,1139534963693494445),(1068,563000535318634528),(1070,188022998622293),(1072,136352864993385),(1073,139104865665236),(1074,123314344747336099095494722),(1075,1720444885033271343),(1076,423386199433396277),(1077,1148554259522642124),(1078,1387155418501259293),(1079,9298113844446847803421),(1080,257519336601526065335468851208),(1082,815249950523097250),(1083,12544348973407935283220),(1084,69518990471412669406175314),(1085,20771337599839837449923810689603149863),(1086,77077323035185856701276317),(1088,981897982155833478),(1089,14942340133497879494722),(1095,123617277219031559224901678),(1096,1720444885033345118),(1100,1967626492090027840564525147619357),(1101,1148557009912398008),(1102,139652204519508),(1103,554661819817235747121922482217),(1104,954848891298914397),(1105,309514329740872988338164047894),(1106,828750301493387285),(1107,4685909887870908629024),(1108,76775977064526832959733845),(1111,623995532835135331207757758599),(1113,170430141308981),(1120,1441187619047702573),(1124,1860038328989302806),(1125,136904633532488),(1127,391848905736101908),(1133,12987503176741796053024),(1137,136349240836228),(1141,12101532540045925842952),(1147,1441220604597878829),(1168,124825428261900238379884585),(1173,2150158270771006118245676664365100),(1178,77077839584549018143350918),(1180,139654687866952),(1186,175926223011869),(1188,12618036870511105556559),(1189,2109610786955640634247433762897928),(1191,210015244755038),(1192,1540282755446382614),(1194,1148524020670759074),(1195,1720444882952806462),(1196,13825794191),(1197,3383639),(1198,2810185),(1199,1481735960290443286),(1200,3383607),(1201,572025878663102544),(1202,3416445),(1203,37782916796576829731733536),(1205,1720444884832018494),(1206,66498963579883003948712076),(1207,1589840493758890006),(1209,1540282755446104086),(1210,170430141284405),(1211,1148557009912430812),(1212,9445881522748330311893),(1213,1531274456680013844),(1214,12544348967910376710164),(1215,3383679),(1216,572025878327517244),(1217,188022327517254),(1219,3121521),(1221,126456656355462),(1222,12415664168),(1225,16710795336),(1226,16643686472),(1227,688200),(1228,16710893640),(1229,391859901523566642),(1230,786504),(1231,9408979022452780179644),(1232,31133234447846165530722324),(1237,1148557007965921461),(1238,2892087),(1239,3137889),(1240,38387896242242555669512224),(1243,141295700901952),(1245,2548021),(1246,3416405),(1247,1153058410314793129),(1251,828761849185075333),(1253,3514721),(1254,1445708812874547232),(1256,1396220894757953577),(1258,115465033918161135642271766),(1259,12618036865013211799574),(1260,12415565864),(1265,2629943),(1267,81919253839900),(1268,1112492474403037332),(1272,500954135271504628011421937738106657964064),(1273,136905774579798),(1274,900801844728102964),(1276,3023207),(1278,136349441753140),(1279,16980549716),(1280,262470492037476332793191841836),(1281,16980549684),(1282,1396185707835727910),(1286,238050106417205),(1288,3416373),(1293,1646678),(1294,704584),(1295,29319845709414273399390228),(1296,38387453479834795660148768),(1297,3514709),(1298,4612122915425703575617),(1299,9445854497302006636713),(1301,3383655),(1302,1720444883154198590),(1303,9335052421375286984858),(1307,115465033918152339079282710),(1308,9445872482560236716189),(1310,5497692734502107316277),(1311,14020097521897922011165),(1312,77682671352606235182931997),(1313,1441187618913329184),(1316,1396185707835703334),(1317,314470019275885660304069607472),(1318,633902376256405123706014400657),(1319,9482747966750613733440),(1321,257511175503540295367743766536),(1322,12101532526851584565256),(1325,3449175),(1330,3449161),(1331,257520848090887012944982867976),(1332,257520848017045989606123896840),(1333,9445881522749001547998),(1339,12654903323865479716872),(1340,95668719894569),(1342,9445881522749001416894),(1343,1139514621721690274),(1344,8523538517),(1345,3449129),(1346,572025878663045200),(1347,828750302433935369),(1350,13208422760010325221414),(1351,4686035996358868451388),(1352,1589839396126556220),(1353,37783433305410893599178784),(1355,169328817643556),(1358,2793801),(1360,1139538264241840292),(1361,76473634987712128386293907),(1362,170428463489062),(1364,38387896215219308503482400),(1365,170430141087763),(1366,1585320401323032641),(1369,175928370536496),(1371,1724931989905834064),(1372,3514711),(1373,1720444884832018526),(1377,436899747228983361),(1378,12544348966810663755796),(1380,37783433354950489835978772),(1381,9076870067985173766183),(1382,1540282755446382662),(1383,19647332235247982129446932),(1384,37783433305411993916112928),(1385,3800466178931396591689),(1386,1148555905367113890),(1387,3468379744108309430294),(1388,12581143382363686453321),(1389,1711436586065338413),(1391,29319144665577229876772872),(1393,193520556818449),(1394,1873612350461542432),(1395,423386199433420853),(1396,114860497212360430753120276),(1397,1531305793096949828),(1398,15975348768584749072392),(1399,3547447),(1402,12986944727638283100177),(1404,572025878663102537),(1405,66497856833787026402869393),(1406,869296994543485073),(1407,631419243840446821342454792354),(1408,12101532540045925859396),(1409,1711436585126035539),(1410,14610298737421724516418),(1414,1711436584052219964),(1415,32644834489262066062721056),(1416,9003056067342383816868),(1417,1747425245675167748),(1418,3481929),(1420,170430141308966),(1426,76774685314995785788989478),(1427,1148557009912004777),(1428,15053020599039849799746),(1429,9445881522749001547966),(1432,139652338819167),(1434,3468402264857574031380),(1437,29319919505397767626555414),(1439,869298643609600157),(1440,554659404659050865896937603208),(1441,554659404659050867546205044872),(1442,990909030104334484),(1444,76170886807767536089759877),(1448,1116998822943662096),(1450,69827377684565),(1452,1035944471051493460),(1453,102767845067537494347259986),(1454,1540298698834763798),(1457,1022420481855627428),(1460,1022418282630906004),(1461,77380661420849018577494191),(1466,14362534021),(1472,1130537662727880868),(1473,4685909893919564873760),(1474,170430141284371),(1475,1531277205727518788),(1476,633902378470284661517708673212),(1477,314466089898014508338383159316),(1480,13208337187768711561257),(1481,210015244632161),(1485,15385147558008279416877),(1487,38387453493361538668937248),(1488,544759510679549847462585974924),(1489,1711436584052031547),(1490,1711436584052023325),(1491,9408965508355497582782),(1492,7464233776522854857858349510787138),(1493,9408979022453853921468),(1494,12101960385859286540296),(1495,1711436584052072507),(1496,8560118005450527875111),(1499,115465402853036562720612384),(1501,10920940888539839766533),(1504,13577299091390355546160),(1506,626471413061253001856599474333),(1508,119688342092277903713206338),(1510,227055460081702),(1513,9076798001593969721415),(1518,31132238211055851418157078),(1521,38388006954232195318513696),(1522,1720444885033402462),(1523,66498484090639526938181777),(1524,2576128491667288936085707345477676),(1525,1589840495839526974),(1526,1396172513696170031),(1528,2576140874392338474293128824471596),(1529,1585320400517718048),(1530,9408961004756541432034),(1531,119859250946199),(1532,1585320401457348681),(1537,29319919527919614859411478),(1539,1950111969327956028),(1540,980480550969046753614878007362),(1541,106115020243101),(1542,1099002564899086405),(1543,1612345298024783945),(1544,1720444883556876350),(1545,31435650392701960785756168),(1546,33249297399069380650074144),(1548,309514329740872988338164072470),(1555,12618036868861838041110),(1558,126039704213774038393856060),(1559,1148557007496159389),(1560,136905171460193),(1563,633883637721724649017456173201),(1565,9445881505702812721327),(1566,124830778394160510945468503),(1567,314468809833471633322033012780),(1570,169328817643540),(1572,1878051627853299780),(1574,136904700715105),(1576,15089819494550180372486),(1579,436899747228958749),(1581,9445881514501254799550),(1585,1914090322020401200),(1586,869298094323605652),(1588,1787953244006555652),(1591,1121499673456427156),(1592,9187347846801680384148),(1593,12544200348022356475909),(1594,1878068121400131637),(1596,175928370536489),(1602,8560158541697680457863),(1603,118209647952019),(1604,136349979156614),(1608,138554371571901),(1609,1441187619047702569),(1611,11806479192865823432736),(1615,1819512527936544812),(1616,9408911461862038323398),(1618,1139540463667921060),(1620,170437120811061),(1621,15385147560759206117436),(1624,1585320401457192977),(1625,5030592243528567713122289257185425),(1626,119687567288493311217205314),(1627,292766964483596310),(1630,14093884498193632993367),(1632,12987070831177568526401),(1633,9076843046387410583591),(1639,10920940892388331790341),(1640,119688268305299409180672066),(1641,11363487112520941248532),(1643,1720444882952634415),(1645,1396172513494868009),(1649,1783483730917580844),(1655,13208364209916567142441),(1658,13577290084189959888937),(1659,1315111018065862660),(1660,7464832944337719897384996607475753),(1661,631421661655170046654875451540),(1667,1148557006153965730),(1669,59243416400319521383055493),(1670,14020088505352482988085),(1671,9408979022452780179613),(1678,13577272069241694453807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c566864d1811 0x8cc230875b12b6 0xe2427c44c9800a 0x32d4264877308f2) (w 0x31442b381c507ee 0xe1c13483470842 0x9b41f288fd0eb6 0x1184454889703a6)) (q (w 0x74e49d891b000a 0x74c2c688af0081 0x18d42a981bd0c46 0x246c454800508ea) (w 0xfac25382350972 0xe1e289839c83a7 0xf621cec2e11889 0x188c0f143d989da))) (q (q (w 0x154c015839e83c7 0x12321cfc63f0b26 0xf6207bc0f70752 0x19343ee43d9889e) (w 0x58401243eb89a6 0x12dc35b402585c2 0x1f4c34186610686 0xf644cb44c9856e)) (q (w 0x1a9c48080c709db 0x12c426481d30632 0x113c6268b9e8993 0x31c0b0851b064e) (w 0x12dc47681d31202 0x12c448584b9079a 0xb2415144c98992 0x1ffc3fc8aef14b6)))) (q (q (q (w 0x146c4a780f50672 0x242c47f81e303a6 0x22dc25b890104ae 0xb2613682690992) (w 0x6dc12a8c850f25 0xc040c980d701c6 0x129c164862501b6 0x132445b82b70b26)) (q (w 0x18d41cf8a2681af 0x1f92071c59304ae 0x38c1368a3f187a 0xadc47f81e303a6) (w 0x95c48580d7105e 0x132445b84b71202 0x74a06bc4b1094e 0x35c0f180e396aa))) (q (q (w 0xb2657c8a1c8327 0x95c3fa84db03a6 0x1fd40c981e308ea 0x64e06b847504ae) (w 0x1fd2264c4b7121d 0x35c23a825701c6 0x64e0f181930992 0x149c29583a90255)) (q (w 0x1d6c573899b119e 0xfdc17081e384d2 0x12e44ce841f04da 0x188c2a9802b073e) (w 0x247c06b84750b26 0x243c45d8319056e 0x95e25b81930cc2 0x95c37380050991))))) (q (q (q (q (w 0x1184512825781ae 0x14741e3431981ae 0x22d422787d30006 0xadc0c98319117e) (w 0x95c06b84db0972 0x1d1c12883548633 0xb840b384590f42 0x19842a9802a878f)) (q (w 0xb1c1ca856e8057 0x164c0158553083e 0x198423a82690da2 0x9b417086cd017e) (w 0x188c22784db1172 0x1b441e3881302d2 0xadc23a826d04d2 0xae45c84db0cc2))) (q (q (w 0x198415b8475073d 0xac2c98635144e 0x64c06b8319143a 0xcfa015c4b904ae) (w 0x576002815d0afe 0x2bbc1a98bb11409 0xc9c2a487a10e8e 0xa1c409807102c2)) (q (w 0x28740ae826d089e 0xf340e983270b26 0x1415b81931172 0x11d401587f504ae) (w 0xb7441c42c781ae 0xec415831985a6 0xb1c26c84d102c2 0x74c227815d04da)))) (q (q (q (w 0xf3448988b9143a 0xadc01587f5000a 0x35c23a85930eb6 0x20aa015c2570326) (w 0x74a06bc44f02c2 0x129c015415d92c6 0x1f4c35480e28057 0xad4253890f01c7)) (q (w 0x12c44804193896e 0x64e0c984b704af 0x12dc253884f1201 0x64e0c986e70962) (w 0x1d6c14e86ed0541 0xe562eb8c5a858f 0x64c25b83251175 0x138c1c58c48873f))) (q (q (w 0x118445981e30e56 0x16dc137887a83c7 0x17a43f18b19088a 0x6f461685c50ebe) (w 0x1cfc3a189610f8e 0x9342c58c930e7a 0x1a0c445891f0eb6 0x243c48080050dce)) (q (w 0x73c02f854a837b 0xffa1e3cb850536 0x6942a587171106 0x2ae40e781c700be) (w 0x1f8c39787310e12 0x1d6c4de8965007a 0x93417282d50b16 0x1cac38283c6879b)))))) (q (q (q (q (q (w 0x99c126858b079a 0x36c1458c6f0312 0xb541368833055e 0xb4417082e705ca) (w 0x240400286e7037a 0x129c4ce84b1121e 0x22ec48f839f0eb6 0x6f6015888b0326)) (q (w 0x9b431282af0d75 0x1adc45d856705c2 0xf1e33081bd0326 0x129c34485c503cd) (w 0x16344bf84b90962 0xf1c649873d0c46 0xac445839f0c6a 0x64c45d864b0cc2))) (q (q (w 0x95a0c9c1bd03a6 0x129c48741bd800a 0x12dc0c986e7037a 0x1d6c175879e8327) (w 0x2b42e08614837b 0x1c342ce41e784c2 0x17bc43887cd0712 0x79c405824f00c2)) (q (w 0x22d42c582af021a 0x22e4230887f0972 0x188c25888b7094e 0x93c0af8c14821b) (w 0x30c42e2887f0b16 0x22dc002820709b6 0x113c25388b90962 0xac0c984b9116a)))) (q (q (q (w 0x14c40b4882884af 0x2c42130c26d03ce 0x9cc0fc839f833a 0x143412b880b04c2) (w 0x1044239810d0fa6 0x44004841f07ce 0x10242e285d90f1a 0x163461882e3057e)) (q (w 0x136c0e986230aa6 0x113c002820716aa 0x12c445c88b5116e 0xac31a84a70972) (w 0x4360c381930a76 0x148c19c815b1551 0x95e35787d2840f 0x43415a84b11216))) (q (q (w 0x11d412b87f484c3 0x43425382b504c2 0x1aa4227815c84af 0x23fc26d82b50fa6) (w 0x5760c984b1094e 0x45652681150f05 0x1c9c20480a70e35 0x1442088887080a)) (q (w 0x107c5aa8cbd086e 0x2402481d30ba6 0x1f4c2e280410d52 0x188c2a9858d1862) (w 0x14ec015863502ba 0x43425382b50326 0x12c425c82570cc2 0x287415a80e280a3))))) (q (q (q (q (w 0x95c08680511326 0x31406681bc80a3 0x1984258841e814f 0x38e2c685530c46) (w 0x4362ec88750a19 0x57631a804117e9 0x16ba0decc6f04d9 0x16cc39f855d1422)) (q (w 0x119c13c85ed06aa 0x95e0b08a0d0f9a 0x79c0b488a10bb5 0x9b417d82e104ae) (w 0x171402883430056 0x102420883e71862 0x64c29d862307c6 0x4320f3c5530b1a))) (q (q (w 0x12c435b8473073e 0xf9c0f382af0fa6 0x44004804901c6 0xac31a84b90082) (w 0x1441a181870a76 0x16342a986230cc2 0x2222020c1931862 0x1714028802b0db2)) (q (w 0x64c0208a1d1862 0x12cc1834041894e 0x1a8444d82af0bbe 0x5743fa80090cae) (w 0x154c2c684b90962 0x129c020802b0c46 0x10417e81d28083 0x1262e2819300a2)))) (q (q (q (w 0xac02480d71109 0x64c028804103a6 0xae0c98c310b8a 0xaa020c161114d) (w 0x6ec57f402b8972 0x14635088468093 0x2202007c00f07e9 0x212427780d7802a)) (q (w 0x6406b40e389f6 0x35e2e68b9e8033 0x43645b80051171 0x5762eb853514d5) (w 0x14641d1895f0979 0x3e00a800e830f 0x56256849b11dd 0x5447684a311fd))) (q (q (w 0x19ec2628018802b 0x195c35086210642 0x13d428280188327 0x79e1698ace83a7) (w 0x95e27884ff0031 0x16a2130c2ad04d9 0x25f411942ad8356 0xc0413642bf800a)) (q (w 0xbee55b889085c7 0x221a011c5b50045 0x147444542fd8962 0x166c2ba4301896e) (w 0x118444a84db0602 0x222c015888d000a 0x222217ec2fd096e 0x293217ec2fd094e))))))) (q (q (q (q (q (q (w 0x171c41543018d52 0x111c28c853e860f 0xbf617e88928643 0x1d921aac451093d) (w 0x4ac21a439f874a 0xf1e0a0829c8257 0x2f20bcc60302f1 0x36c13640bd8c12)) (q (w 0xf3617086cc81b7 0x2e0213ac27504d9 0xa9c13643f58c06 0xbde2c882f6854f) (w 0xfde3be87f115d1 0x9b2185c30b04d9 0x1a0413642af855e 0xa36146826c880b))) (q (q (w 0x9b2148c29104d9 0xbcc136428f851e 0xbfe17f826c85e7 0x9b2070c0e104d9) (w 0xa2c13642938526 0x1026317826c8517 0x9b206ac0d504d9 0x189413640df81be)) (q (w 0x65e0cb826c8823 0x9b2139c27304d9 0x66413642f985f2 0x6760ce826c8333) (w 0xae20cfc19f04d9 0x9ec0d042b984f6 0xc3e187826c8343 0x2ea21bc6c904d9)))) (q (q (q (w 0x1f6c13640bb84f6 0xc36186826c88cf 0x9b2239ca7f04d9 0x271c136449f96b6) (w 0x12ce3c1826c895b 0x9b225ecb6304d9 0x3f413644c596d2 0x13264d5826c81fb)) (q (w 0x9b2271cc6504d9 0x321c13644ef98e2 0xaa6154826c89e3 0x9b227ac74904d9) (w 0x14c13644f98afe 0x13ee396826c80a7 0x9b227fc57b04d9 0x302c136450599f6))) (q (q (w 0x1396272826c8a1b 0x9b2152c2a504d9 0x1d3c136456f93d2 0x5fe0bf826c8aeb) (w 0x9b22bdc60d04d9 0x1a3413640e781ce 0x6160c2826c8aff 0x9b22c6c77104d9)) (q (w 0x69c13642998532 0xe6e1cd826c834f 0x9b20ecc1d904d9 0x9ec36845938dfa) (w 0x130e261826c84f7 0x9b22cec85704d9 0x22c1364427884e 0x16a6421826c8117))))) (q (q (q (q (w 0x9b22d7c81d04d9 0x454136422f845e 0x9b617b826c822b 0xbde484802b1205) (w 0xe5a2e0c84d122d 0x169c08843978aa6 0xcd438b45a786e6 0xf4a2e9c6c5065e)) (q (w 0x342a2edc1cd1596 0x140400c45df81b2 0x64c34c44f389e6 0x27cc32b8d071002) (w 0x64e357885f1236 0x12fa198c3310ac9 0x2e7c1a7854907de 0x9140b08b9f0a3e))) (q (q (w 0x1e543e08bc10bce 0x113c46889130e7a 0xbdc0028910897f 0x9cc17c82928a03) (w 0x1596262856085f3 0x1b122f4c2d5111d 0x19b20bdc54b02f6 0x1411945ed85ce)) (q (w 0x180430882908467 0xa6c01f85d28c13 0x45201fc5fd08ca 0x219c5f84115854e) (w 0x1dea2e9cbe50666 0x322408845fd82b6 0x28444de85068c1b 0x5160a28aa48a0f)))) (q (q (q (w 0x18460d480f1053d 0x5161348145053d 0x113c30ac15b0a91 0x9640b9836a8c47) (w 0x28142e386fe8c4b 0x12dc48b462f864e 0xd4619283508c6b 0xfdc418874702ca)) (q (w 0x90416880bf01b6 0x10dc0f084bd098a 0x166427c8199067e 0x243c15b866109b6) (w 0x23fa19fc9170c6a 0x245c19f84378962 0x10de21b8916867f 0x1fb460387c70691))) (q (q (w 0xb8433789670fe2 0x194c54b434989b6 0x13e606686d3180e 0x16dc27c87a11559) (w 0x113c2c283cd0692 0x70448984b911de 0xcfc170802b1222 0x243c48b843709b6)) (q (w 0x1f2219fc8b90c6a 0x2c9c48d44f9864e 0x244c0b284f90c7f 0x13e6015891111a2) (w 0x194e418819902fd 0x245c15b8a1d09f2 0x194a27cc635121e 0x18d448784f909ba)))))) (q (q (q (q (q (w 0x12fa27cc917056e 0x243c19385c70c86 0xac48885850c6a 0x245c15b863f122e) (w 0x12e447744bf89f2 0x246445c8917097e 0xcfe48b80c7067e 0xfb41f3845b0131)) (q (w 0x2406c807d12da 0x2a1204cc1690016 0x31c50e891b089e 0x18d448789bf0d52) (w 0x36648b833f056e 0x36448c86af137d 0x36648b82b7067e 0x116e29f89af1725))) (q (q (w 0x16cc0ad88db0ced 0x272c51c85e71062 0x1fec3fe82410f8e 0x171c2278c110232) (w 0xadc01589110b0a 0x12e4477860b0c02 0x18d448786331662 0x27cc19f86af0672)) (q (w 0x31a19fc91701b2 0x12e4477844f150a 0x18d4487833f1232 0x36648b80d913e6) (w 0x171c22a824f0231 0x222431a890f0b0e 0x245c015891101b2 0x5cc04e88b88233)))) (q (q (q (w 0x244419c81191026 0x36444489170056 0x27631a890f0a46 0xc0c53e85111131) (w 0x11440c98d0705a2 0x204c0638a1d09ba 0x217c0b581731062 0x27cc0aa8635121e)) (q (w 0x46648b891b0d42 0x336c1568cf719e9 0x258454187c70dee 0x1cf43a087430d8a) (w 0xd4c02f805d01d6 0x6ac1928a530ece 0xcfe227824d0b0e 0x245c015891111a2))) (q (q (w 0x222445c8635121e 0x46450e84bf81b2 0x27648c809d02aa 0xeac05081310a05) (w 0x1b6c4de89650fa2 0x1e5c2e585c914d2 0x305458780610f42 0x11542c38a1d0a92)) (q (w 0x23fc45080a1849e 0x5cc25888311026 0xac48888d102d6 0x3644448635121e) (w 0x287208cc91702aa 0xac48888d1067e 0x3644448635121e 0x46445c891702aa))))) (q (q (q (q (w 0x7d43e6409d813a 0x18d44878a1d0dc2 0x245c01589110356 0x46606c8889049a) (w 0x113c16885510be1 0x1f1c39e8a1d1926 0xc6c66d872f12c2 0x93408c85c51656)) (q (w 0x18d4487802b1222 0x1a844f980d91112 0x6ac31789171236 0x222448b802b1222) (w 0x174429411981b2 0x244c39587050162 0x4c644481ab11a2 0x8a437089f91519))) (q (q (w 0x25945d7866d0c9a 0xd242db85b50262 0x136c1e6844f019a 0x243c46880c7143a) (w 0x46448c82e10c6a 0x245c01589110356 0x364444824d04d2 0x245c01589110b0e)) (q (w 0x31a08cc0d91112 0x245c31a890f09b6 0x3a40b087668263 0x1b14057831683eb) (w 0xc4c40985cb0e2e 0x2ebc22c8bc1048e 0x25944e587cd086a 0x1c341d583a5137a)))) (q (q (q (w 0x214c56f87050e16 0x161c468891300b2 0x243c50e844f049a 0x22240d581310c6a) (w 0x31c06c802b1222 0xc940fa40c7922e 0x20c406d80c70222 0xac48881ab0e66)) (q (w 0x93448b82af013a 0x287422780d91112 0x31e08c8635121e 0x7d650e8343097d) (w 0x8a618780db051d 0x18d4487816503e9 0x33d42a8891a83eb 0x1c344b087cd1492))) (q (q (w 0x62413382ad0e06 0xabc187817f0452 0x113c2c381190822 0x246431a890f143a) (w 0x244444481ab018e 0x31e06c89170056 0x31e06381f51061 0xc3411681eb03f1)) (q (w 0x16a4181808b06ea 0x36442f82a90d5e 0x31c45c82b5013a 0x23440504119922e) (w 0x364444802b1222 0x23fc08c89190262 0x22c409816301c2 0x22e448b8635121e)))))))) (q (q (q (q (q (q (q (w 0x81c487408b818e 0x246c32581310c6a 0x31c45c89170d52 0x9cc31581191232) (w 0x27404584ef0b1a 0x245c06388b9056a 0x7ae32587f28117 0xb4448c82111236)) (q (w 0x204c0b180a083eb 0x12c447f81f50966 0x243c015891111a2 0x27406c88890c6a) (w 0x4c448b8127056a 0x217c42281191232 0x7d606388b90116 0x1f944bf8b311121))) (q (q (w 0x4c431a890f0cda 0x246c08c89190c96 0x1aa448b802b1222 0x245c04582d103ea) (w 0x336a045c0c71172 0x171c19c81ab0dfe 0x1b8428387c283eb 0xdcc1b7824105a2)) (q (w 0x11d415a827b0d5e 0x287401589110b8e 0x49c06388b9013a 0x9a431a890f09ba) (w 0x364444808b0196 0xfa116c917086e 0x11ec010818b0bf2 0x1eac51181cd038e)))) (q (q (q (w 0x141c392872b0e0a 0xdbc12082d10502 0x8b448d86a906e6 0xad404e88d11226) (w 0x243c26e80c71172 0x9a40d585870c6a 0x364444808b0196 0x245c0158911086e)) (q (w 0x64c18888ee807f 0xdd448c84b90482 0xa0416882ed1482 0x1cac3978a110f8e) (w 0x9a401f831b19b6 0xad404e8635121e 0x10dc06580c71172 0x36444485870116))) (q (q (w 0xfe48b802b1222 0x28e44038b251231 0xad431a890f10be 0xfc41880c71172) (w 0xac48888890356 0x7d2045c0d9122e 0xac48888890b0e 0x252a0c9c0d9122e)) (q (w 0x161c26d8a1d00c2 0xac48888890356 0x57c22a808b0482 0x245c06c84b111fe) (w 0x181a0fac635121e 0x19ac180422d8eae 0x8b448c81f51026 0x217c04581931236))))) (q (q (q (q (w 0x31c45c82b5013a 0x22e01f8831122e 0x24644448635113d 0x36401589110d5e) (w 0x245c04586a91236 0x243a045c0c71172 0x246409886350592 0x201a06cc08b0232)) (q (w 0x36448d86a90f0e 0xb8c06d82730b1a 0x20c40458411080a 0x31c45c82b5007e) (w 0xfe42f8917013a 0x1eea045c0e90b4d 0xa3a04ec4270c12 0x58c2f140c784ea))) (q (q (w 0x4661218d1c81b3 0x3a098c79701b1 0x245a007c46d08d6 0x25fc4ea41938a3a) (w 0x1edc2f841f592b6 0x146c2e38be2845b 0xaa601c86c684f7 0x1b8a164c19d0525)) (q (w 0x148c199430188a2 0xc4e6348bc88623 0x14218bc44f173d 0x139c2f640518c66) (w 0xcae1958cd68667 0xcfe2378121145d 0x4421a4c4450bcd 0xf3a1e6c06501f6)))) (q (q (q (w 0x10d2202c38b0892 0x103409b4427806e 0x1d5209bc50b005e 0xecc2328039019a) (w 0x2094202847f11d6 0x10d2202c44f0716 0x2bac149440d8842 0x10741808062886f)) (q (w 0x10840038b050dae 0x13641e78039018a 0x1e2278b8711d6 0xe647c8c27122d) (w 0x218a031c2b105f9 0xac625584a1096e 0x1c5a180c5bd0031 0xc8c18e875b02f6))) (q (q (w 0x1116197897482f7 0x125a039c17300e5 0x121450e4449820a 0x25fc08b8aa488a3) (w 0xd6208bc33712c2 0xcde23084db0a3a 0x171c515897f00f5 0x5e326801680f7)) (q (w 0xf541e7801f0551 0x24fc26d82f6803f 0x20f2154c5670056 0x15f21eac8a110de) (w 0x4fa22cc579126a 0x16c44ce4137826e 0x6660cc82fc897f 0x16320f0c1e105f9)))))) (q (q (q (q (q (w 0xa3a0cfc0df033e 0xa3a27cca030606 0x129c49145038812 0xfc2a8c4a10a17) (w 0x181430d828e8b4f 0x160411e80968b53 0x163202bc0570916 0xa4204bc0db05c6)) (q (w 0x130a2e5c0d504ea 0x9d427c43cd879a 0x20b213ac2a701aa 0x81a2f1c8ed09ba) (w 0x137410345ed8c96 0x26f406188408c03 0x17d43cb85cd1716 0x18042fe882b1706))) (q (q (w 0x148c49984dd02b6 0x2222fec339089e 0x12c24b8539084a 0x4440ce861d04e6) (w 0x25c2bf8229079a 0x23e42fe883b01b6 0x102429d82a7094a 0x9d447180fb006e)) (q (w 0x250424e8909033e 0x20ec2fe84508113 0x238c01b808902d6 0x1274484819f04ea) (w 0x22601f85a71282 0xdd41b782730599 0xa9c0b580970a1a 0x127430089088453)))) (q (q (q (w 0x1ad4114883b0c96 0x9d615e89410a76 0x9d2063c0d5018d 0x2262d3803f0112) (w 0xb8c41d84e103d5 0x25041688303057a 0x7ae270820681ab 0x2262d380d50111)) (q (w 0x35607c80fb11c5 0x22601f84a70111 0x303a07cc15b1525 0x17cc3ca87cb1456) (w 0x3ee549854912ce 0x1a7c2ec892d02b6 0x113c270821905a2 0x81c32480f8840f))) (q (q (w 0xb4431d875b089e 0x21cc17f8955108a 0x129c171883b09c2 0x1b0a07cc303057a) (w 0xd64389838d0186 0x17d432785b71956 0x200c56889670f2e 0x24cc3ad8037089e)) (q (w 0x56c28884e10432 0x12b430d839a8187 0x37c22789670b66 0x56c27880c311c6) (w 0x3e429984c10246 0x138424e8a1d1212 0xbcc42282bd1076 0xa9c168830305c6))))) (q (q (q (q (w 0x22425388730b4e 0x56c50f40c3807e 0x3e606d883b017e 0x26f44b28b03093d) (w 0x48c3cb86148247 0x20ea091c0db1076 0x90c2f742078c46 0x48c2db87170ba2)) (q (w 0x9b417e88611266 0x119460786c5125a 0x127c21a8ba50bf2 0x26f44b28a2b0f8e) (w 0x81c3cb87950f36 0x36c41d80f9071a 0x113c499875b017e 0x102406388e3006e))) (q (q (w 0x3e6484819f054e 0x29a449683a10091 0x113c3ad81630142 0x2874030887303f2) (w 0x130421286548093 0x5ac088804b092e 0x189440d80491076 0x1874139895503f2)) (q (w 0xa3c0ce82fd10c2 0x3e42c685a909c6 0x35425288730c76 0xa9c20480c711c6) (w 0x12744848a1d033e 0x169c044803f094e 0x341c5c440498186 0x102402482bd136e)))) (q (q (q (w 0x129c43986830686 0x12601f80890186 0x133c26d84c90579 0x127448480490097) (w 0xfc04484a70b4e 0xa2044c8370093 0x1a43ca811112b6 0x11d402584bb0a7e)) (q (w 0x13ca014c049090a 0x2484241892d077a 0x14fc53387950712 0x1a740d3404b8b16) (w 0x18402584cf027e 0x14440148909132e 0x8c435a84550d3e 0x248c1b5862516a2))) (q (q (w 0x36c43981f90092 0xcf40fd402982d6 0x674014c1f90052 0x16a430b861d04e6) (w 0x143404b82290ade 0x102443980e705c6 0x12448489fd054e 0x36403087068097)) (q (w 0x2184312881b049e 0x70443981fb12aa 0x1602034c4e111f2 0xa411440a18376) (w 0x67c06388e30cc2 0x1242d4856f10e6 0xa9c147861d0c2e 0x14ec02488210812))))))) (q (q (q (q (q (q (w 0x1024153828f04e6 0x36c044883a8053 0x21cc11782fd0052 0x12bc484846109b6) (w 0x25c41040298092 0x136c2308029033a 0xa602484af1212 0x2263018617051d)) (q (w 0x1ca04bc2a70a05 0x23e422080fd009a 0x2d44401853f1966 0x256c0af87951036) (w 0x3d442e851d1806 0x18ac354892309b6 0x60427f8485054e 0x118411984750b1a))) (q (q (w 0x1ce04b82730092 0x248c41d84db18ad 0xdb2061c4610466 0x31e4aa81f916d6) (w 0x3e635480e7833a 0x9cc039816b0186 0x2242b78049012e 0x16340c084ff054e)) (q (w 0x60415380f880e7 0x9cc073409784e6 0x604153856f0112 0x1a441d40e78b1a) (w 0x130c01481f90096 0xbf407389b7033a 0x25c491890900a6 0x15bc024834304e6)))) (q (q (q (w 0x1a0c0c482a70112 0x1cc2c6818109fe 0x6f414c89088053 0xa615380730052) (w 0x265a025c51d1201 0x12417b89010e2a 0xe8405081f880d3 0x2cec0ce84c30b8a)) (q (w 0x1c54227892d1056 0x146c0c085a90ade 0x12bc47c407381ea 0x20ec0ad80730113) (w 0x9cc03484b11246 0xa41f882a709f2 0xaf402482330b1a 0x2284258883a80d3))) (q (q (w 0x1ff44e583e909c2 0x1ce024851b129e 0x9ea04bc02b1195 0x12e4416815b09c2) (w 0x265204bc049012e 0x12403980970186 0x14b425f891c80e7 0x12403989230056)) (q (w 0x20fc1f2883680e7 0x12403983f1124e 0x13d2034c0690052 0x107c1f38125082a) (w 0x67c25c84b10c82 0x104427785af04e6 0xa415385a90d6a 0x1a6034822902d6))))) (q (q (q (q (w 0x1a400281ed07e1 0x2422034c0290092 0x12424280738b82 0xa404bc4ab096e) (w 0x7b4024402980d2 0x192c0f5883a80d3 0x2cc41ea8aa88143 0x7b449340e78c96)) (q (w 0x4542e040f98092 0x5d4024848510e6 0x3f625b84ab1212 0x2542091c4b71211) (w 0x90428881cf0efe 0xdcc34d88610312 0x844282809d00c2 0x170440d884501ea))) (q (q (w 0xa9c091887311f2 0x5d401482e30606 0x12424284b705fa 0x3f625a80fd0956) (w 0x1aac42684ab1139 0x3f602484b701fa 0x3f404b800d09c9 0x121425d809782ea)) (q (w 0x315a07ec4750092 0x11d4478882d0bc6 0x9e43f5412388c2 0x6ac0e489508303) (w 0x205435d80f500c2 0x192428881230302 0x2743dd869b0312 0x9041b28afd0462)))) (q (q (q (w 0x104417182f305a2 0x211427d85830c66 0x27617e82ff12aa 0x275c3c28b1514a9) (w 0x247407a8061074e 0xac0248461102a 0x6060b984fb0b06 0x228443c851d06bd)) (q (w 0xc0c15e82e30302 0x124015846108ea 0xbf404e83730246 0xaf41718049054e) (w 0x60c4aa80970606 0xa417f80fd0056 0x27623a80fd0af6 0x12425c82e30185))) (q (q (w 0x27604b8029013a 0x306207ec18510b5 0x12c450812381ea 0xb8c16880491202) (w 0x1752025c303057a 0x1efc60a80390ed6 0x12bc38c886111f2 0x1e8c2da8673065e)) (q (w 0x1bbc4b2895b0cde 0x1e9c3d087970f2a 0x147407a8455049e 0x24cc41d881b09c2) (w 0x14c25882fd1246 0xdcc0aa81730096 0x12424282a70eb6 0xc0c15e82e305a2)))))) (q (q (q (q (q (w 0xbfc4aa8683012e 0x27407e88450432 0x138409141818052 0xb44491883b0d26) (w 0x12418182bd05c6 0x20cc0ab88148247 0x12c409141578d26 0x25c17181570096)) (q (w 0x1a6c28882f315fa 0x255442281810462 0xa417f809d01fa 0x146c54887a68097) (w 0x243440888a10c96 0x19e44a0409d905e 0xaf4270845502c6 0x12c441d881b0606))) (q (q (w 0xb8c1688049013a 0x248a04ec303057a 0x27604e89010962 0x249c41984e71301) (w 0xb8c168804901fb 0xaf404b804b013a 0x300a091c0290606 0x9c38985190dbe)) (q (w 0x193c3e585b70cb6 0x2a4c4b389bd1956 0x36422a81630f2e 0x2d5449d883f103e) (w 0x274230812309b6 0xb8c16880490eb6 0x12c04b8303057a 0xa400688450432)))) (q (q (q (w 0x27662b883e804f 0x121426d8b31151e 0xfca06cc0fd08c2 0x12c4481890d0b0e) (w 0x3f617e80490056 0xb8c07e80a11281 0x39a050c303057a 0x14c417890d02b6)) (q (w 0xc6c06c80f90142 0x3401381730966 0xb440248485054e 0xa418182bd05c6) (w 0x3e2013c04b012e 0x1222025c0970d06 0x1aa449140538a56 0x9c04b804b124e))) (q (q (w 0x3d427088a28097 0x124354883b0a3a 0xc0c15e82e305a2 0x2860258029004e) (w 0x9c04b84b10d69 0x9e01483030142 0x228448685ed105d 0x11845aa809c812f)) (q (w 0xb8c01388a1012e 0x2840148303057a 0x33a013c0490096 0x12dc4fe40299266) (w 0x6ac1278aec8097 0x127c40d80610efa 0xbf42c384b7133a 0x10ac35582a5022a))))) (q (q (q (q (w 0x118411981750a76 0x250204bc0270092 0x9c0258097096e 0x12c341884c8097) (w 0x12dc01389fd0092 0x36c06189fc8097 0x12e404bc04b0092 0x25c013409d804e)) (q (w 0x28638a890c812f 0x240404e871513e9 0x9c07080490096 0x119c1ea8c128187) (w 0x204417e816300c2 0x160c0838115054a 0x30c4868a4f09f6 0x24044fa83a7012e))) (q (q (w 0xa9c024834313ce 0x10ac01380e101b6 0xcda04bc09d0096 0x36611980c3889e) (w 0xbf43bc81291029 0x249c06782bf022a 0x161406c891f1066 0x10ac06d80bf074e)) (q (w 0x9c0258049012e 0x26f4098880e819f 0x23c42f18ac5022a 0x2fc06785e111fa) (w 0x10ac01380e101b6 0x27404b84610466 0x342067c04b0092 0x16d41b7897f0636)))) (q (q (q (w 0xbbc16d87730a4a 0xafc2d88ac905a2 0x20cc47884e70922 0x33c3258439123e) (w 0x36c05f82a70eb6 0x25c1198461004e 0x33e0258049013a 0x28ac4bf821f01a1)) (q (w 0x1dcc29285b517d2 0x161456482ef05b6 0x124415f83a70b62 0x247c41988f109ce) (w 0x8cc230864b0872 0x4645d2871881a3 0xe2c1f082fd048e 0x146400187c70fde))) (q (q (w 0x1de451182090a26 0x196c227859b0b0a 0x24ec41f83e511fa 0x118435480d1124e) (w 0x41c06740038466 0x36c05f875b0006 0x25c04e804b004e 0x2b6432d40038092)) (q (w 0xc04e88f8819f 0x9c05f80ce813b 0x274024809708c2 0xe02580031246) (w 0x20da025c06705f9 0x9c06d883b09ce 0x2674033c0490466 0x164c43040978786))))))))) (q (q (q (q (q (q (q (q (w 0xc49680970b06 0x27601380df01c2 0x155a067c84d0091 0x154c2cf85db0b66) (w 0xe240e781890812 0x93c22984d700c2 0x1aac31c81151036 0x19c4918175019e)) (q (w 0x1de43868b150f8e 0x2fc47c82bf0efa 0x20ec439802905fa 0x274496802701b6) (w 0xa604b80030092 0x384014800305ed 0x19e25c8029804e 0x205a04bc4b70051))) (q (q (w 0x41c08a84e915ea 0x247403487d71262 0xafc4de8797012e 0x20d415e84e700ce) (w 0xac0c185011206 0x36c07080030052 0x1242428027017e 0x32c06140038686)) (q (w 0x9e015821d0006 0x2b3463a864d06f5 0x26f44ad81c50f3a 0x1e5c3ca80c518a2) (w 0x9a41a3880306b2 0x1184001875b089e 0x147426d82fd1252 0x20d418a84b7123a)))) (q (q (q (w 0xac0c186a9004e 0xaca013c02b1196 0x20b2014c6330d52 0xdba024c0030a62) (w 0x1df41688aef13a2 0x462033c47b0d9a 0x1c4c13c821b0f9a 0xbac16c827d149a)) (q (w 0x1a6134858705a2 0x252433780170fb1 0x1df43c487f10f3a 0x22a04bc4db08c2) (w 0x1c3466d829f0636 0x334034809715de 0x1db403380bf0842 0x1240b582690356))) (q (q (w 0x60c15a875b11ea 0x161c35480030056 0x266426d802905fa 0xa625c802708c2) (w 0x12613486f305f9 0x1aa400180f50566 0x9e01480270c66 0x26f43a8838f0f39)) (q (w 0xebc3fb844d18a2 0x1c542d68abb05f6 0x146c32584db08c2 0x1562014c439019a) (w 0xa449c8461090a 0x136c01380030eb6 0xa45aa89308053 0x8d2014c0270056))))) (q (q (q (q (w 0xa013c029004e 0xfa013c0270d1e 0x9e0138029894e 0x73438589cb08f9) (w 0xa6119802880cf 0x3d40244027804e 0x23b431980a08093 0xfc17b84b90566)) (q (w 0x9c25b8901094e 0x293c38a899280d3 0xfc25b890100d2 0x9c17b8343094e) (w 0x1a4024800280d3 0x9c25c88ed05ee 0xbf2013c4a7007e 0x12c401340498b32))) (q (q (w 0x1a60ee82fc804f 0x24b2045c3171281 0x14d400c40978b0a 0x2ca45f9409d8a66) (w 0x58416e83ef1402 0x280437c818e8143 0x30e26884d910ca 0x1c82067c3f50cfd)) (q (w 0x18e40ae40d18c76 0x38603685de81b3 0x8ca028c62100a1 0x1b0411940e78ae2) (w 0x3f632b880881f3 0x46208ac5a50d59 0x10242b241198b0e 0x4a60d882968247)))) (q (q (q (w 0x7ba098c63908b1 0x63400041578c72 0x5760ff892a8003 0x8ca0b1c58b0401) (w 0x1984009418183c6 0x60e1be84288027 0xbf20c2c24b0ae5 0x96c17e418f856e)) (q (w 0x67e12a82fc833b 0xbf20d3c25f05f9 0x165417e41bb8b22 0x1c603882fc837b) (w 0xbf203ac07505f9 0x65c17e406f80de 0x6d60da82fc832f 0xbf20dbc1b705f9))) (q (q (w 0x65417e41b98372 0x66e0cd82fc832b 0xbf20e4c1d505f9 0x98417e41d183a2) (w 0x75e0eb82fc83ab 0xbf20eec1df05f9 0x7040d041db83b6 0x1de0e080768343)) (q (w 0x201a0e0c1c10571 0x18b42b141df80c6 0xac01388bc83c7 0x58e126816283d7) (w 0xe843f083ad1281 0xf3c20c841d0656 0x25fc5328b050e26 0x1743e087c50842)))))) (q (q (q (q (q (w 0x16cc227816319ea 0x1fc04081a1019e 0xff409f80d5005e 0x1d6c0c2881b02d2) (w 0x20ec4de8b871266 0x242426c84cf06ee 0x113c0d64163817e 0x6161a189230f5a)) (q (w 0xa0a0d6c4db1a19 0x76c38981890842 0x92416981a30362 0xd3c5f687290482) (w 0x1d1c57786d31566 0x76e192826902c2 0x93466d89e31565 0x16d41c741ef864a))) (q (q (w 0x8062e4834883ff 0x11605680450151 0x15f2016c02d0341 0x201400140a98376) (w 0x1ac448b893f1282 0x2302103c6b30d56 0x6545e2420985ba 0x84631385bd1542)) (q (w 0x89a10dc11d04ed 0x278c38f421d864a 0xab418e8000843f 0x1c2414d8aab17da) (w 0x9a438e872312c2 0x65c14542278356 0x6fc034419781be 0xe2409141bf83c2)))) (q (q (q (w 0x1a402c810907a2 0x6642c287370346 0x2bbc58a80491166 0x22ec4c187890f0a) (w 0x23c41d3818f004e 0x2404230802b123a 0x87a091c4b90962 0xe7413180b1193e)) (q (w 0xd1c07786c5044e 0x235413486fb0de6 0xac48e81ab123e 0x2b6a058c4610466) (w 0xab42b688230be6 0x26f44b287090f5e 0x6ac2c4872b0e5e 0x2fc54381cc831f))) (q (q (w 0xe04564870d02aa 0x172456d8cd10fe2 0x6ac2b68cef0be6 0x87e17285b7049a) (w 0xf40f982011609 0x28ac4de89650f82 0xe442db821f0f56 0x1b1437b818f0536)) (q (w 0x6ac1d385890dbe 0x3bc074823308c2 0x17c3bb40ef8de6 0x2b6c411418f871a) (w 0x1c344de8965055a 0x1b143d987ab0dee 0x17dc2fd82711722 0x63c119846101de))))) (q (q (q (q (w 0x16241d381ab049a 0x4a42fd876c81df 0x118405882af01de 0x247c46a84b11202) (w 0x23c42c480271176 0xac48e81230972 0x91c08a85e68163 0x7242e5801a81df)) (q (w 0x248a091c04b00de 0xc044bc40b18162 0x131c07e82570a66 0xe5429780188253) (w 0x16fc0ca855c831f 0x1bc00d41c98c4e 0x84c0f042018096 0x2564051420d841a))) (q (q (w 0x2c448740a38866 0x5360a683e08163 0x7a003c477000d 0x23aa109c0c508ee) (w 0x87e36383790042 0x2192113c5c9073d 0x4da10fc4d1043e 0x32ac23f82d1017e)) (q (w 0x136c4de8389005e 0x8be22186ea8453 0x6211ac517082d 0x11405580810126) (w 0x24e2fc8c0e808b 0x3f2055cc0f0c31 0x1034389424b801a 0x2b542e28ba684ab)))) (q (q (q (w 0x9040ce819f1782 0x111c5f9425786d6 0x88c1fc85f084b7 0x186c21b422383e6) (w 0x10242af855d0712 0x2c3443b425f8b66 0x98626d89bd12ca 0x131c06884870031)) (q (w 0x98e00686a50cae 0x197456a80950031 0xa5400c4095801a 0x1a94263862701a2) (w 0x69c20140d1801a 0xdcc0cf87e884db 0xefc21f417182e2 0x9d64ac85790afa))) (q (q (w 0x2a8c00d819b072d 0x72400c81f908de 0x154c0de83930c4e 0x9de2c781b70372) (w 0xa5429981d30a11 0xee431380fd00d6 0x36635280d9001a 0x57c1ac88a51805)) (q (w 0x3f628e846108aa 0x9da0e9c6750515 0x6f431c8553076a 0x103c648828a837b) (w 0x10242ae85610062 0x9de2a981bb0332 0x2b8a13cc2730519 0xeac40c427b8a3a))))))) (q (q (q (q (q (q (w 0x8bc28b812a851f 0x1d6c401803d051e 0x9d45a0412b89b6 0x5a60b48be684eb) (w 0x26f43228c0d03e5 0xc2c16441f392ca 0x12f401842958812 0xa666678c72852f)) (q (w 0xf6c2dd417b82f6 0x34606c80d0853f 0xde2152c8511625 0xb645d142a780ba) (w 0xace03f8406855f 0x2d0a15ac16f1685 0x5a2023c04d008e 0x2cc08d404d81ba))) (q (q (w 0x2ce0468151029e 0x18e0b5806306d5 0xbc107802d019d 0x189c33f813f0c26) (w 0xf3c15383d2805b 0xa0c0c582f0819f 0x90c370411b8502 0x4bc141414f8b9e)) (q (w 0x9ac0f3412f8502 0x195c243809c83cf 0x35a107c0510d42 0x272c00340d78a3e) (w 0x1d043a289bd14ca 0x2ca003c0cd0e7e 0x1e843728b410dde 0x1c5c20c852100e2)))) (q (q (q (w 0x9140a6881b0142 0x49c29d824104a2 0x28616e81611266 0x272c2f8825b0f6d) (w 0x2acc3a187450f8e 0x79c56782dd0142 0x584134844f0786 0xd3c16980a08167)) (q (w 0x2cc00380a186a6 0x1364268866102c2 0x1d6c1e184a71266 0x10845674007864a) (w 0x1ca45f681b107de 0x2c1405a873d12c2 0x136426888650ec6 0x2d6192816104d2))) (q (q (w 0x106a003c00708a1 0x1e843d987ff176e 0x79e057801a829b 0x30c12482050781) (w 0x1cfc3ae85d51422 0x1d8c0fe83ef0f7a 0x9a426c84d110ca 0x1e843a380a08187)) (q (w 0x23e422788e10a8e 0x136426880c30a42 0x113c2c288e11266 0x286192800711f2) (w 0xcb434185230115 0xa240db85790b8a 0x133c05086830d72 0x154c2c1853b0686))))) (q (q (q (q (w 0x1c47c80970c7a 0xcfc00c408b801a 0x7e435c84c10f52 0x154c0e482890422) (w 0x1c45a140a1801a 0xeec118823d1036 0x15f42bc815502ce 0x28410c81b70116)) (q (w 0x23e404b85530c7a 0x160c29d8343099e 0x1e8412d408b800e 0x160c05a807503b6) (w 0x1c04588e11266 0x1c0de892c800f 0x35a003c00d0116 0x13441f78a011652))) (q (q (w 0xb4c16e832709b2 0x1d0c29e8c628117 0x9142e783531442 0xb4433e85b30116) (w 0x24cc26783270076 0x1c4a086b911c2 0x1e0b0853b0686 0x1a045c00d041d)) (q (w 0x12744844007894e 0x32205ac0070143 0x13ac0a687690e8e 0x16f404e40c38d46) (w 0x34486897700a2 0x145432889b080a3 0x1f9a04ec44f0186 0x241404e84010a46)))) (q (q (q (w 0x1984476844f119a 0x1445ac82f7024e 0x2d40b0802b099e 0x126c05a84a3000e) (w 0x161400a4051816a 0x14424d848505ee 0x1bd2003c007016a 0x25c0444015890a)) (q (w 0x20ec26e80a080a3 0x24fa003c4a7000e 0x24fc26d84e1004a 0x92003c4a7000e) (w 0x102012c4db09c2 0x2422020c24d089e 0x58c3cb40898dea 0xb4416e82d304fa))) (q (q (w 0x162c23a83c50a8e 0x11dc31388f9089e 0x9449f80070142 0x1d8402e8344813b) (w 0x1484432821318a2 0x23844998161013a 0x1c2c580a1049a 0x61202ec8f9089e)) (q (w 0x151c168879b0f8e 0x113c2c5853b078a 0x1f1c669822c813b 0x93439f87431422) (w 0xd4c19483ee816b 0x148443280b51486 0x24cc2678161013a 0x93426c84d111c2)))))) (q (q (q (q (q (w 0x24fc313844f0b16 0x9400388f900ba 0x1a02ec4a50142 0x104498409d83de) (w 0xbdc26e88350116 0x1c26788f30936 0x1740158025125e 0xec18c8854816b)) (q (w 0x22c49888d91252 0x134426e84d9106a 0x93405a849905ee 0x944978007099e) (w 0x1e04e805d0056 0x1542012c4a11245 0x136c4624007800e 0x108a02ec8b71176))) (q (q (w 0x1f542e9408b8442 0x1e5c3ca896512fe 0x5bc09e409d8c96 0x109409c40b5860a) (w 0x5bc076807d05ea 0x4b2061c0e50016 0x2c542ed40c9887a 0x87c14140e58e12)) (q (w 0x1b4c53280eb01e2 0x1e843cc896f01ae 0x9a4227852902be 0x322206bc3390a46) (w 0x3540ee81110372 0x5ac1fe8071034e 0x187c05d813a81db 0x154324848f1912)))) (q (q (q (w 0x25fc2e2868b0aee 0x14a40af87951056 0x148c19c80ed1036 0x263431e81bb0aa6) (w 0x2874227816b0612 0x189c6878941090a 0x230c05084dd1076 0x2d0a02ac4cf000e)) (q (w 0x10641d2842d011a 0x206c3e380711752 0x57c3fd87fd0482 0xce41838b931496) (w 0x148c2e3844f0eb6 0x15449680971246 0x13443138d0f1282 0x137441d816b09b2))) (q (q (w 0x248c267893f0142 0x287425280071186 0xcec1b74055890a 0x201c32b819d018e) (w 0x26344a089b70c76 0x230c0b5893f0612 0x148c323408d801a 0x160412783dc818f)) (q (w 0x241fe8a791036 0x1afc38e40ed8b16 0x3144363811b01d6 0xaec076801b006e) (w 0x11c437d812503e2 0xc243ad84cf08be 0x148c49f84dd1076 0x24b431e833904d2))))) (q (q (q (q (w 0x44c00388c3018e 0xdc42c040378e72 0x1dd421d867103f2 0x219401b84490c3e) (w 0x196400c84190776 0xb405d85bd0b7e 0x24cc3ad810b0276 0x12940b5830908ea)) (q (w 0x31c49685530c7a 0x343c4a08485143a 0x24fc26e883b0c4e 0x3426780071186) (w 0x62c0f281c681db 0x17342c08a010346 0x292c15d85c50b9e 0x162c499824116a2))) (q (q (w 0x2a944dd811a824b 0x7e40d187390576 0x10641de848b10ca 0x46e006826909ba) (w 0x2d0411d89590b01 0x4941b583410236 0x40406b83bf1036 0x1d6c05f8c890212)) (q (w 0xc2426c84d11266 0x162c252852302d6 0x24b42a9863d0672 0x25042428a1d018e) (w 0x137441d86271a1e 0x133c00388c3127e 0x248c02a80a101da 0xdc20c886481af)))) (q (q (q (w 0x196430f8019091e 0xb405d85bd0ce2 0x3b40a980d70276 0x31c496863d0aa6) (w 0x1d6c24284a5143a 0x5ac18484751266 0x20ec3138d0f1282 0x248c02a80a109ba)) (q (w 0x133c00388c3127e 0x136c0444007801a 0x12842428923000e 0x4bc4ab4007894e) (w 0x1e5408b86d312fe 0xd6429f85f50f42 0x340fc401984d2 0xde0068ad4805b))) (q (q (w 0x11ca02ac00d167d 0x345264089801a 0x3b60068afc81af 0x30da084c00d0709) (w 0x3457f4117801a 0x49600685748237 0x1aa096c00d1a0d 0x34403406b801a)) (q (w 0x4e60068214825f 0x5c2094c00d0251 0x343f4413d801a 0x54e0068256829b) (w 0x2422006c00d03bd 0xc4c0c141638a62 0x9a414281350406 0x60c28f8694826b)))))))) (q (q (q (q (q (q (w 0x118c09a82e905ae 0x26f44bf847b0bea 0x1e5c3ca86d30dd2 0x15241c6838b0f42) (w 0x56c065844f143e 0x20ec4708933000e 0x1e209ac8f91246 0x28ac40d847b0126)) (q (w 0x1e540b986e9137a 0x15041b987a10f2e 0xb4410c819f02b6 0x3442d08511125a) (w 0x18ec125812d01b2 0x1c09a8941136e 0x198422788e11266 0x28441d80cb08ea))) (q (q (w 0x230c47c898d1246 0x6a43428aa480f3 0x145420284351752 0x1cac3ac87c31446) (w 0x141c392853f104e 0x162c227886d1096 0x2a741d940938196 0x28043a9838b08fe)) (q (w 0xb5c17480cb0556 0x112c060814e826b 0x145428f81348183 0x118c4bf8182826b) (w 0x14fc1ac838b0f2a 0x24c17481350d22 0x304065858b089e 0x24cc0038485018e)))) (q (q (q (w 0x28433088f911c2 0xb4444c40939246 0x242412580d10a22 0x25044db815b0252) (w 0x1c33080790126 0x23e422788c31076 0x540b140799246 0x129441d8079127e)) (q (w 0x15244258908802b 0x59400384850dea 0x23e4491844f05be 0x87203cc0151076) (w 0x59425789090196 0x248c00a883b05be 0x116a00ac4a100f2 0x113c00380798a46))) (q (q (w 0x25042e3892311f2 0x6bc12a4093925a 0xa7414d82af01e2 0x2bbc4de89651736) (w 0x30613487a10f2e 0x31e05f84271911 0x1c43958111137a 0x11f40a0881b053a)) (q (w 0x238406088030a92 0x306134844f1266 0xabc112809104a5 0x2bbc4b282270f8e) (w 0x1e843cb87950f36 0x16142e48521045e 0x16a048c269089e 0x2994389840d0756))))) (q (q (q (q (w 0x1e5c3cc89bd1736 0x28f202dc58508fa 0x1c4136811105a2 0xcbc19a805b1036) (w 0x238404880c10636 0x2634461816b1266 0x24cc063405b84d2 0x23e4003805a8123)) (q (w 0x54341808d1246 0x75a02dc49d1212 0x1a7c1b38055046e 0xfd426a869902a6) (w 0x1f1c01a837f0106 0x18ec3cb879b0452 0x75a01ac19b0cc2 0x206c0d3807d0146))) (q (q (w 0x124c0cd803508fa 0x16c080810301aa 0x1614003849d1212 0x2634461816b11f2) (w 0x248c3418015011a 0x1841278066806b 0x230c131893e80b7 0x2c540954067802a)) (q (w 0x1cac39789bd12ca 0x200c2a4814319b6 0x89c500407d889e 0x4640a38149046a) (w 0x13dc0a2803d055e 0x25945cd87c719b6 0x1e543cd8aef137a 0x113c03e87a10f2e)))) (q (q (q (w 0x242403382690356 0x24cc4708007093a 0x24b44918035125a 0x2ca01ac09311f2) (w 0x103421083db07be 0x325c0d882d30e26 0x1ca4104834f17da 0x24cc4708269064a)) (q (w 0x1e8457787470b0a 0x5842a48797137a 0x5400380a1089e 0x248c01a88f9125a) (w 0xb742068ce280cf 0x29945218353051e 0x1e5c3cc8747137a 0x30542a485c90f42))) (q (q (w 0x19c12680a102c2 0x1c2c2844f006a 0x248c496893311c2 0x26bc413403591f2) (w 0x129401a40678c6e 0x3c407586c2806b 0xd6250803480fb 0x6ec2b081d10af1)) (q (w 0x11e431383890aa6 0x25fc04889570222 0x17142e6893f137a 0x1e44b187970f2a) (w 0x1c291853f0672 0x263422780350c7a 0x242400a88c302d6 0x20e4918941093a)))))) (q (w 0x1e8457782c30545 0xce403c853f0b8a 0x3a424a852304d2 0x18f400389410106) (w 0x20e491844f006a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287809446716622969688733140688914),(1,1581108),(2,16979255381),(3,14429167669),(6,9445881489758954430504),(7,117112150016204),(9,940906066828989230396113657978),(10,136353871527989),(11,1711436583985127484),(12,1416266117774925925607621287934467385548046356),(13,9798992004),(15,8296317647994327530687072294838290),(17,6653432572926158547058609550336070),(18,16644759648),(19,2040001),(20,16711123029),(21,2040039),(22,12483674284),(23,116561655931021),(24,73753035303672658330419349),(25,1000293939048493144324409040928),(26,136354878644277),(27,140204578291884),(28,103372308125991632708026390),(29,572010483352567861),(30,14021056788617746817097),(31,1753174),(32,572010483889479721),(33,33249297399070480161701920),(34,539804727765020336780639010951),(35,554659404659050867546607722631),(36,16712015912),(37,9195020328),(38,8117526771865392226449),(40,136354878627945),(41,1540278906820091926),(42,106115557081245),(43,4990044759108075236537775745466503),(45,31435650392701958839648273),(46,9298167936027263213632),(49,7121298999746992775208),(51,38387896242242555535286345),(52,8560118003803140194344),(53,9408979022453518598337),(55,9195003944),(56,9731907624),(57,139654621479124),(58,13490004008),(59,7379346223155702169641),(60,572017632325894224),(61,15237582619218283053094),(62,218257487486980),(65,628948501622898945735820484648),(66,8301958159064376705157),(67,66498484090646673965162644),(68,139100905914420),(69,262474118076921284249331556358),(70,74961333623193122990719016),(74,9408969993260071264399),(75,136354877743177),(76,67707963366617912855036037),(78,7160005064641861142331840312918069),(83,309517049491786097645614063637),(84,9076838540037124833320),(85,59485488382477503791283538533353472046),(88,15034138720),(90,8117436682278578372753),(92,636378258216773486448148144275),(93,12013756469),(94,9039850436711890976915),(97,67405731970280842731856005),(100,8228180198765087563912),(103,446468079780808867878734050117595882135570),(106,136353871487108),(107,77380661164111953577377937),(108,77078356093388580575674561),(109,10537312308),(111,10000310324),(112,882795697455374469),(113,123709890871453),(114,578520902354251256326222122609544324784136),(115,549486988999696413),(118,106115355779217),(119,4103508639613941002927021329086858671801352233),(123,1540282755446284295),(124,3579091736499086163988),(125,20771276762516662503198412539448115232),(126,455610296507755814126092984337),(132,116008275722372),(134,1139528367697559616),(138,38085258954455229361668140),(139,77378373745327715944472721),(141,77077544414117043620905126),(145,9003060547847702609960),(146,828757999954927668),(150,140204712665279),(151,9445881489759491457181),(152,631419546256495281921452195974),(153,563003285574426689),(155,41875225651923098187490784342059417740),(156,12819341489),(158,77379554359468630515884072),(166,77379554359468630516023453),(171,5172618635912188359347474317852807),(174,2211045117290069552543044051877937),(180,8117490733720443977873),(187,8560063959507563290756),(188,1130524467044843668),(189,31060210447868074948668517804270711267657223839762),(190,1139547059999383758),(191,1139511871801630772),(192,32039744336102603455168565),(195,31435650370187261385031688),(199,9445881510652964077758),(200,1315079681447600132),(201,136353803935839),(202,11611185192),(203,846777893941313576),(204,11073388584),(205,11074052136),(206,106114751766568),(207,106114751782952),(208,774709854475821097),(211,106114751537192),(214,114852565035850290759737397),(217,4685941416917530648584),(218,96218475716648),(219,127005338427432),(220,127004801294376),(221,15638257704),(223,70126183868674899044253736),(224,1116998273119723561),(226,27381252195),(229,4685941416917530648624),(232,91820295004200),(233,77682819030195499271618612),(234,136901613223976),(235,6789194543930004275240),(236,9335070434673411792948),(238,8560118009300832550952),(240,8560118009300698333224),(241,1062973771169169572),(243,8993669139),(244,2068969201561778894193766430818310),(245,16710942784),(246,1040471),(249,126039519723836745852870741),(250,15237582622516214161430),(251,175928370536465),(253,17047683159),(255,11954053169645426876420),(256,9799016488),(259,141302345416897),(262,8744801627218558124072),(267,8744747577974843482260),(269,7748474770410060284051),(273,34714767686530264332668718887793937254802530877484),(276,567632863249777280155096209878090454409301),(279,1585320401323024457),(281,8322211925),(291,13577366632189015728169),(303,841869351348310657406776025140),(304,15385147560759206051860),(310,58337681405931762861875240),(313,12550823988),(314,2743307479841812034824983430398710624839409800),(315,76170849986356776333115432),(316,9002857887516893413428),(317,193520556761105),(323,436899745752399889),(325,846777896022474804),(326,9002857885867223318580),(328,9002839868169239298100),(329,9002857882567748780084),(330,801735851965055028),(331,4949482411549683983873408609984564),(332,6896752157180290783000830541111301),(335,1639378441399296044),(338,32038932580272622151180292),(340,1135034113918247005),(342,1333122118912909348),(343,1711436584052023349),(344,2072801),(345,41874982203579478041259938027341488264),(346,4543769842967571968301209161416840),(350,2064508),(352,93998483759847569669636122),(355,93695662009124756369096708),(359,9445881518899099820187),(379,14227914836),(380,9002853371271070253108),(390,9445872477611964604468),(391,139100905775156),(392,210015244525627),(400,1585320401323089999),(408,51510160965148391766219091156899348486),(409,14020088513048594620445),(421,123160269340877),(424,1441187618913386528),(426,1585320401322975249),(449,4612077878327770497053),(451,1540284404982276118),(458,9445881510652964102334),(472,487301631484059935004283925654131601096708),(475,572025877857476637),(478,9076838540037728886919),(483,1396168115448332321),(484,732891938021799531370334461990),(491,2576175537922622588514282166984740),(492,53332153016385),(496,15053020595190753755202),(501,4612122919274396909628),(507,15938549880221713530900),(509,65804250032556289356926093745115840553),(511,188022797295635),(516,2007092),(527,623995532835135331207757758596),(528,14647097636781151133702),(535,633893310308999296356407574662),(543,16040190086),(546,170430141259829),(555,1117016417277452433),(596,6287809446113082419602002656018436),(606,1022420481855488052),(610,1022418281489924148),(618,140200686117036),(630,53332153106497),(638,31435871731111196553953302),(645,15034146912),(647,38388006945228844958449744),(660,193522570108945),(663,9445881510652964200638),(673,1148541613930717359),(677,262463237744544753136515039236),(678,963883583378350223),(682,1860034479557951510),(685,9224480049370997866674),(687,129757942939812),(692,487301963791058882442325576713708761366572),(715,4612149942521160179785),(718,1139534963693428788),(725,4686035996358532907030),(732,126457259827241),(737,138554371571884),(741,1098979475155214388),(756,15089999660526313381934),(757,1823994134512418820),(767,1945622115810689074),(774,74960189938588396056281222),(776,170427658084359),(780,37782953658532082238308398),(788,77380661434360918514974908),(792,62569032400989367489888392),(818,767600205018370130256056737845),(835,614076292537053566372701347893),(845,1153061708313116862),(862,1751936540138848260),(865,1787965337157812228),(869,15385147558010427047996),(871,3800452665382795550742),(873,3547445),(874,391847256468660244),(878,1751958533056086060),(886,32038969419713175794016260),(887,3547423),(889,3800421132487279058966),(896,120410550632592),(900,3481897),(902,3547433),(903,14352044320389790793794),(904,14499618272979467206722),(905,1783483730447679532),(906,572013784035156041),(908,1842030525603495980),(922,31435871731112847163596822),(925,3800466176181677588502),(931,3547457),(934,11990861078954968186946),(941,67),(949,3579060206902842753046),(951,1896082519909613618),(954,9076897086833086128283),(965,238048294379556),(967,12101528030949210136644),(980,9408884439714182652111),(995,3481969),(1002,1711436586065240109),(1004,37782953658532082641051652),(1007,31133418946813199529541654),(1008,136354073264332),(1009,170430141308978),(1011,33249445004549917436936224),(1024,9445881522749001294014),(1025,12987070831177568526409),(1030,1612345848116297775),(1068,563000535318634528),(1070,188022998622293),(1073,139104865665236),(1076,423386199433396277),(1077,1148554259522642124),(1086,77077323035185856701276317),(1104,954848891298914397),(1124,1860038328989302806),(1137,136349240836228),(1141,12101532540045925842952),(1147,1441220604597878829),(1186,175926223011869),(1191,210015244755038),(1192,1540282755446382614),(1196,13825794191),(1197,3383639),(1198,2810185),(1200,3383607),(1201,572025878663102544),(1202,3416445),(1203,37782916796576829731733536),(1205,1720444884832018494),(1207,1589840493758890006),(1209,1540282755446104086),(1210,170430141284405),(1213,1531274456680013844),(1215,3383679),(1217,188022327517254),(1219,3121521),(1221,126456656355462),(1222,12415664168),(1229,391859901523566642),(1230,786504),(1231,9408979022452780179644),(1232,31133234447846165530722324),(1238,2892087),(1239,3137889),(1243,141295700901952),(1246,3416405),(1253,3514721),(1254,1445708812874547232),(1260,12415565864),(1272,500954135271504628011421937738106657964064),(1279,16980549716),(1280,262470492037476332793191841836),(1288,3416373),(1293,1646678),(1297,3514709),(1301,3383655),(1302,1720444883154198590),(1307,115465033918152339079282710),(1313,1441187618913329184),(1321,257511175503540295367743766536),(1339,12654903323865479716872),(1344,8523538517),(1345,3449129),(1353,37783433305410893599178784),(1362,170428463489062),(1369,175928370536496),(1377,436899747228983361),(1385,3800466178931396591689),(1387,3468379744108309430294),(1393,193520556818449),(1394,1873612350461542432),(1399,3547447),(1405,66497856833787026402869393),(1408,12101532540045925859396),(1410,14610298737421724516418),(1415,32644834489262066062721056),(1418,3481929),(1420,170430141308966),(1434,3468402264857574031380),(1437,29319919505397767626555414),(1441,554659404659050867546205044872),(1442,990909030104334484),(1444,76170886807767536089759877),(1448,1116998822943662096),(1454,1540298698834763798),(1466,14362534021),(1477,314466089898014508338383159316),(1485,15385147558008279416877),(1488,544759510679549847462585974924),(1493,9408979022453853921468),(1494,12101960385859286540296),(1495,1711436584052072507),(1501,10920940888539839766533),(1504,13577299091390355546160),(1510,227055460081702),(1513,9076798001593969721415),(1518,31132238211055851418157078),(1525,1589840495839526974),(1526,1396172513696170031),(1531,119859250946199),(1532,1585320401457348681),(1546,33249297399069380650074144),(1548,309514329740872988338164072470),(1559,1148557007496159389),(1565,9445881505702812721327),(1567,314468809833471633322033012780),(1596,175928370536489),(1604,136349979156614),(1616,9408911461862038323398),(1618,1139540463667921060),(1620,170437120811061),(1624,1585320401457192977),(1627,292766964483596310),(1632,12987070831177568526401),(1633,9076843046387410583591),(1660,7464832944337719897384996607475753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xefc0dc85530151 0x47c05e40918c7a 0x157a049c7e1083e 0x6dc0e8802d042e) (w 0x21c01640a18376 0x2842bc85d900aa 0xb2043c1bb0aa6 0x6542bc80a18bb2)) (q (w 0x21c209855f03a2 0x154c0dd87a90126 0x206c1aa87970452 0x1bc03884710436) (w 0x24464481110402 0x263401a863d000e 0x127448488c302d6 0x20c341808d0cc2))) (q (q (w 0x21e491801511f2 0x17640178055026d 0x6ec0cd8ca11692 0x40c06a84950aa6) (w 0x23433080870202 0x5ac24e80830d06 0x23e401a80151186 0x33406285ea805f)) (q (w 0x15245c5896f0066 0xc940b085230076 0x23e4227893311c2 0x2504003849d1212) (w 0x9d2019c923005e 0x18f42a981bb0f52 0x2acc14382411036 0x15243d08747064a)))) (q (q (q (w 0xcc00a803502c2 0x23e4491844f005e 0x7dc40d4033800e 0x1e843a3803300e2) (w 0x113c00381610a92 0xbe47c8923005e 0xfea019cbeb1005 0x1f1c2108311145a)) (q (w 0x1e543cd80f112fe 0x173429f896f0032 0xce403c852312c6 0x2504227893311c2) (w 0x248c00a8127000e 0xd200cc49d1212 0x2f4c067403b81b2 0x272c401822f0a22))) (q (q (w 0xa6c3978731162a 0x117c23184650a96 0x113c141847b031a 0x2e6c4de8a110b16) (w 0x1e64b282af04d2 0x33c12183c9003d 0x8bc28b8a0107c2 0x1c2458a89cb1006)) (q (w 0x162c227872f0e62 0x3142a58aa5003f 0xabc01e8079019a 0x9a44de89651736) (w 0x200c1e3854880f3 0x9a4227872b0f2e 0x38402d881a8107 0xa0c23281890a96))))) (q (q (q (q (w 0x162c49988e108f6 0xa8202dc01d04d2 0x16c062854b003e 0xf407480d5003a) (w 0x2e6c1148079055e 0x20c50889bd12ca 0x5449988e1000e 0x248c47c80350c7a)) (q (w 0x24fc01782691212 0x12a44d6822e803b 0x118c0c68a0100fa 0x1c4c134847b0506) (w 0x152c00f861080b7 0x16c06680c50842 0x25945cd803d0e26 0x7e1348a11137a))) (q (q (w 0x1e5c40181430a91 0x741978335003e 0xbc49988e1000e 0x242447c8923089e) (w 0x127400c803b127e 0x230c0b5802f11f2 0x17140724015802a 0x1ed414f40198f36)) (q (w 0xb8416e86dd022a 0xd4c521831f0652 0x305458787a10e8e 0x162c22780410a92) (w 0x1c00a8161049a 0x23e401a85671266 0x1294250802f1246 0x7b448b4007894e)))) (q (q (q (w 0x764a08015800e 0x7e34d85d900a9 0xea407b895d1601 0xd60038192805f) (w 0x232201dc1a703b9 0xa0413f846903d2 0x7d44b984890b9e 0x1e843ca86d312b6)) (q (w 0x146c59d85470752 0x245c47089410e2a 0x16e47c844f000e 0x18e4577866502f9) (w 0x151c49687a100d6 0x16c352851d0e76 0x24fc4ff88631186 0x113c00389170466))) (q (q (w 0x11a4198405b91f2 0x25cc2448a3704fe 0x2bbc369895b12fe 0x151c1d487a10f2a) (w 0x23844a0851b1676 0x113c00389171266 0x4b4400407991f2 0x24b4035863902fa)) (q (w 0x1e435280350fbe 0x27fc43188c300b6 0x1c48b8233127e 0x56c41d405b91f2) (w 0x30bc0fd406b985e 0x230c02d815b1076 0x1c49f8863122e 0x1c49f8863095e)))))) (q (q (q (q (q (w 0x9a40d584fc80b7 0x68c0dd803a80f3 0x2bbc29482a31036 0xce426f87ff013a) (w 0x24cc4708963129e 0x113c38a892d07d6 0x245c134851b11f2 0x67c02a403b800e)) (q (w 0x253c4d78cb080fb 0x23e401d80711036 0xee00389170a36 0x17bc01185c90e99) (w 0x177402340238be2 0x183c23681090d3e 0x20e0bc8b45008f 0x42400784310089))) (q (q (w 0x2d14022c46b08da 0x18c02a80830696 0x18e06e8111000e 0x20e1ad8afb09a9) (w 0x206c041809900c5 0x8c120809f001a 0x137c270883b01ba 0x14fc1c48059099e)) (q (w 0x1f1c3ca878f07a6 0x5543c2895b162a 0x1443ef83a70072 0x250449988e1125a) (w 0x113c29d83eb0076 0x11d4003891711f2 0x256c5ae866c8047 0x2fe43cb879512ca)))) (q (q (q (w 0x6e405c801a80a3 0x6ec2a9857d1942 0xe84244845f0c5a 0x57c3ca8b3b12b6) (w 0x18e31c844f1962 0x1540db81bb03b9 0xdba043c1a704da 0x206c031837300fa)) (q (w 0x5ac06e8111010e 0x245c02884e11076 0x18c40d407d800e 0x67409f800d00fe) (w 0x1f419e84d500aa 0x374267811116ea 0x144270883b02d6 0x1572031c007122e))) (q (q (w 0x6ec2a9813103a2 0x12242fa80130c5a 0x1e5c3ca896512b6 0x12c038881b1962) (w 0x20ec06e816b00c6 0x8c02884cf09c2 0x2504003891711f2 0x136c02840138076)) (q (w 0x23e401a80131212 0x245c4c6805b1186 0xc843ec4013800e 0x1b2c3ca80170cde) (w 0x3343c0895b12ca 0x147426d885d166a 0x12bc4848007122e 0x16c00980238786))))) (q (q (q (q (w 0x1f544c382468027 0x72c0e183d68077 0x30fc2e683a30366 0x1441f584df0076) (w 0x113c28d864b0b56 0x6402140638b16 0x184127815f15c6 0xb0200cc58b089e)) (q (w 0x44c5008445065e 0xdc09d803b0432 0x1a7c03f83630c92 0x10642eb86310d36) (w 0x55a021c63904d2 0x1540b4813b0176 0x15342c085d9087e 0x18e40218b4312b2))) (q (q (w 0x4ea021c0dd02d6 0x3b41b08369059e 0x3740b586390086 0x4ec162811a8087) (w 0x25642a6855b016a 0x14dc5a1865d0996 0x18e42a980450192 0x238a022c0c30696)) (q (w 0x1a5c05d811d02ae 0xd841b480370276 0x11412c825d01da 0x2384021834b0186) (w 0x23e400389171266 0x5ac31686390aa6 0xd5c57d404381ba 0x43c021407d89aa)))) (q (q (q (w 0x37400c881b00fa 0xaa4270883b02d6 0x1441f584cf09be 0x18c4a086390a3a) (w 0x9a4379892d0aa6 0x245c330893311c2 0x23e4227853b000e 0x24cc47080628087)) (q (w 0x1c48b894111f2 0xe9c53b803880c7 0x1e2043c91711f2 0x245c47c858b074e) (w 0x1c0c5dd4079800e 0x2bc46486d50d86 0x280400d81a3065e 0x25410c83bd047e))) (q (q (w 0xdac05a802f00aa 0xec5a88bf70712 0x1a7c324865f02f2 0xfb420c85d7160a) (w 0x162c49988e107c6 0x137c267844f07d6 0x5ac26d890901ba 0x2dd402884e11076)) (q (w 0x14742a980191036 0xee00389170c72 0x197426680bb0c3d 0x11a007c7e1001e) (w 0x154241817904b2 0xec007804d0732 0x6440d862d16ea 0x24b403186390aa6))))))) (q (q (q (q (q (q (w 0x242406e811100f2 0x138441d816b09b6 0x10c28e8051099e 0x1c48b88f90a76) (w 0x20c02a8116801f 0x206c007833d0676 0x24b431c85530032 0x136c48480dd00f2)) (q (w 0x133c270883b02d6 0x245c47c851d00a2 0x3e0318043000e 0x4ec0f184810ee9) (w 0x3b402a81a10b86 0x206c022825904ba 0x2dd42a9862d0032 0x245c28e88f90cc2))) (q (q (w 0xd2c31c816b01ba 0x24b4007853b000e 0x18c021811100f2 0x136c48480dd099e) (w 0x144270883b02d6 0x1c48b88f90a3a 0x1d840c6878a801f 0xe2401788eb0d86)) (q (w 0x6c057846d0906 0x6440d806500da 0x162c47085530c5a 0x16400389170a3a) (w 0x21c582892d0c72 0x3740078059030e 0x136c27089091076 0xfac02884cf09be)))) (q (q (q (w 0x113c2c580630a3a 0x230c49988e111f2 0x1c48b801300b6 0x245a007c05b0046) (w 0x3e007800701ea 0xad2009c16b0c19 0xb45fb823907da 0x9b403f81110596)) (q (w 0x8e0b58071034e 0x2c3c3f382430229 0x147407a815b0d9e 0x22c0a8402f8b16) (w 0x1bbc400831b0546 0x24b43d0863915de 0x2cec3ef85450752 0x24cc07a806b0a3a))) (q (q (w 0x113c017844f127e 0x16cc4cf84cf11f2 0x245c11989ff1756 0x20ec17482d70832) (w 0x26dc3148269185e 0x218c00782d10d06 0x74461893f000e 0x1bbc047814a805f)) (q (w 0x9ec3b587a11402 0x44c011881b02be 0x242406e813b027e 0x133c26d84d309be) (w 0x14ec47c893311c2 0xa8a011c51d02d6 0xcd40dd85531986 0x18e433486190077))))) (q (q (q (q (w 0x24b42fa83a10746 0xe41c38489091a 0x1e54577896512b6 0x8c5fc87a10f2e) (w 0x230c470826901ea 0xb6400e88f905a2 0xbc176883b05d6 0x245c28e898d001e)) (q (w 0x6940004023800e 0x18412781cf039a 0x154c00c40018b16 0x3d4367892d0c72) (w 0x23e400389170a3a 0xda00cc01d0046 0x175c500869f0432 0x1a7a01bc6390832))) (q (q (w 0x1f8432e81210142 0x18e449988e1006e 0x33e45e687c0806f 0x1c4450087b9034a) (w 0xdc26587e10832 0x1f409d813f00fe 0x199c15480dd009a 0x238426784d309be)) (q (w 0x198434182d11266 0xe6496851d02d6 0x6941d1861901dd 0x2f343e38387091a) (w 0x2fe43ca879b12b6 0x6440d80390087 0x238428e80f50d9e 0xb6400e86831186)))) (q (q (q (w 0xbc176883b05d6 0x113c0038917001e 0x6647c80230b16 0x1c344ad83ff0001) (w 0x9ec3d0879515de 0x28040d28bcc8073 0x14dc2f884190f82 0xdac01b82410996)) (q (w 0x4ec09f808300fe 0x199c15480dd009a 0x238426784d309be 0x245c330853b1266) (w 0x10c168816b01ae 0x1b3c49680391036 0x230c49988e101ea 0xbac16c801d0d06))) (q (q (w 0x3c01782ed1076 0x162c2278007122e 0xd400c88f90046 0x218c011c4af0033) (w 0x9b2017c007127e 0x1e2440d8aef1952 0x245c168885d01fa 0x12bc48484db000e)) (q (w 0x5ac00c898d00ea 0x230c00782ed1076 0x29c56b4019805e 0x242423084db166a) (w 0x24cc13480f50046 0xd40078007122e 0xf64007c019005e 0x12bc003891711f2)))))) (q (q (q (q (q (w 0x242409982328033 0x245c00780190047 0x1d2c0ff400f800e 0x259436586bd035a) (w 0x1e5c06280cd01e6 0x58466080f91832 0x6611982e109b6 0x3c017c4ab1245)) (q (w 0xac41db893e806b 0xea01bc00f1246 0xe8449686190c72 0x19bc4c189a100a6) (w 0x288c577895b0fde 0xfdc326864f0ee6 0x9a447080e712f6 0x139c065846105da))) (q (q (w 0x2674003891701ea 0xd448480371282 0x248c158893f1076 0x67426a4037801e) (w 0x1cc103800d027a 0xdc017898d1186 0x360078923000e 0x242411982e10301)) (q (w 0x24cc47c802f806a 0x12d4003800d122e 0x15a006c00f1246 0x1e140d18b15175a) (w 0xde230895115ae 0xc6c072872f12e9 0xe631c83950bae 0x102c09f8357003d)))) (q (q (q (w 0x38c355887d08ba 0x401b81e6803f 0xcbc3c48aef0e1a 0x21ac4348951010a) (w 0x114c01c801f0a22 0x162c04d8061049e 0x24b42a986390d56 0x70408580f50de6)) (q (w 0x741c1883b02da 0x23e4007892304d2 0xd448482331266 0x60068007122e) (w 0x15426a835d0565 0x7e3558543072a 0x2040b483610159 0x1f4297818f08ae))) (q (q (w 0x440d801f01c6 0x1bcc49686ab10c6 0x5b40e0810b01ea 0x7411983831076) (w 0x2424007892304d2 0x1c48b88f9006a 0x532000c10f001a 0x2e8200fc6ab1876)) (q (w 0x102c00f833b0272 0x38c43e870108ba 0x53411880e4803f 0x21a44a8831b0f0a) (w 0x114c01c801f0a22 0x1aac2c5809b00c2 0x7e31c80f50482 0x206c5a882f501ad))))) (q (q (q (q (w 0x4403b8012806f 0xdc04d801f0016 0x3d4379892d0aa6 0x5b400e86ab025e) (w 0x3447c83831076 0xd4484823304d2 0x3c4918007122e 0x242411986870002)) (q (w 0x1c48b8933006a 0x7c097400191f2 0x1aac0ba80d301fe 0x24b42a983831076) (w 0x1c48b82690de6 0x544a080351212 0x24fc47c800101d2 0x3400789230562))) (q (q (w 0xc14115811a8017 0x10bc09d82f500aa 0x4bc00f8011016e 0x2c01c80e3020a) (w 0x206c030824f08a6 0x154c35581750b16 0xe0c41d86f3125a 0x1c48b8269001a)) (q (w 0x24fc07480351212 0x23e400a89410562 0x2e00789230002 0x26c0828037025d) (w 0x24241c1883b0016 0x544a086ab006a 0x245c0ba82b1127e 0x9a40078923000e)))) (q (q (q (w 0xbc46140018002 0x23e448b89330002 0x12d44914001800e 0x22da000c001001e) (w 0x12e4000400b804e 0x3e2588000801b 0x401f82330016 0x58439d4011800e)) (q (w 0xfc11984ec8027 0x12dc00880070162 0x9c45a40118002 0x2c2cb81ea802b) (w 0x1c058803f002a 0x4600780110002 0xf64476851d0031 0x2c43ad8011001e))) (q (q (w 0x12dc0068007007e 0x154c65240018002 0x12ac05840078376 0x12bc1ec88f8801b) (w 0x3600684b1007e 0x127400684b11185 0x1572006c0010006 0x3d4009400f897a)) (q (w 0x3d41d387348023 0x1bc0df40138b12 0x44ec40198036 0x22413c802c803b) (w 0x784034830d036a 0x22200fc0010096 0x1bc0cb8069036e 0x172c00f801b0032)))))))) (q (q (q (q (q (q (w 0x68c03d401f8002 0x1524120879503ae 0x113c26e8165182a 0x20ec47c85c7064e) (w 0x48c49689091282 0x129400f85830376 0x3420482bd02fe 0x1ae401f801d0332)) (q (w 0x9e000853b0686 0x113c17381651525 0x23e44a0883b0c96 0x1a40da81251142) (w 0x10242e580190096 0x3433082770332 0x5745e0402f8002 0x14544b287c7175e))) (q (q (w 0x25ac01987f70ff6 0x143c2da80670b8e 0x136c193864b089e 0x24cc4a088f9125a) (w 0x9dc01785831212 0x1d6c00680270cc2 0x401f801d094a 0xb440b080fa804f)) (q (w 0x36c092828b0432 0x449688f9089e 0x28ac40680aa805f 0x1e542f9864d0c9e) (w 0x5944b385491526 0x25c017883b05ce 0xaf413b84db125a 0x242447c844f0332)))) (q (q (q (w 0x97a017c001001a 0x9040da8b0f0112 0x6402581e100d2 0x26f40cc84090b96) (w 0xce00085490f2e 0x14d429984c503b1 0x262c00d869f01be 0x171412081d7036a)) (q (w 0x10242e585e70be2 0x432b863b0332 0x14d429981d8806b 0x15ac00d869f0a9e) (w 0x68c0da82371316 0x66412085e503ae 0xd4400086570c76 0x172c1688089006a))) (q (q (w 0x1e5451587a10e8e 0x24b42a4879b0f8e 0x13740b280330246 0x24240cc817f1076) (w 0x6e0008409001a 0x158c01685b30069 0x2fc23f83890b3a 0xa3425e828b04e6)) (q (w 0x25c01981230036 0x1f1c3cb89bd0812 0x13740b285490f36 0x24240cc817f1076) (w 0x6e000844f001a 0x1c01881d3003d 0xbc00d85530376 0x1024252802711f2))))) (q (q (q (q (w 0x740cc875b001a 0xec2003c001007e 0xa6c15685fb0042 0x3ac4b08a2b1506) (w 0x294c39e874101e2 0x5841928ab317ba 0x6e2c381ab049a 0x136c0b089cd1565)) (q (w 0x113c0068909057a 0xc3c41d401f91f2 0x42a489f109ba 0x1d143e389cb02c2) (w 0x7c32b8c790e86 0x162c22780411282 0x24241268a1b11f2 0x40068409000e))) (q (q (w 0x7e00188c2800f 0x3a003c001000e 0x784204820b041a 0x8a007c0010332) (w 0x400f8007001a 0x7e561803e800f 0xfa010c2970515 0x2c17b84a70022)) (q (w 0x3400384b911da 0x3420480208017 0xa400540118002 0x128c00f4021800e) (w 0x1c005802109b6 0x98457280a4803f 0x9cc14880bf020e 0x494016826502ee)))) (q (q (q (w 0x3c034822b009e 0x64004804b03c2 0xd0c01584090b96 0x1240ea819909b6) (w 0x441688001000e 0x1c0cc81d50092 0x6c47940098002 0xab40e2876e801f)) (q (w 0xa9438c827108ca 0x2ebc331832302f6 0x259452183530532 0x168c3a3870d137a) (w 0x2c3c3d087970f32 0x2164126844f0a92 0x3a008c00109b6 0x16e400884db1586))) (q (q (w 0x8400f80090056 0x58400580070eb6 0x118402e8ad28013 0x54253803f021a) (w 0x14ec00680030972 0x1c00481eb0016 0x414840078002 0x2e00082928013)) (q (w 0x642007c0010811 0x406d40118002 0x6600082f8802b 0xa00dc0010331) (w 0x413b40038002 0x60008294803f 0x7e006801d003d 0x142a010ca81121d)))))) (q (q (q (q (w 0x344808021000e 0xfa010c4a1000e 0xcca010c02103da 0x8e39f85f712ca) (w 0x15a2013c0071339 0x17dc2f985b517da 0xccc3378baf002e 0x21644b08a2b12ca)) (q (w 0x25140ac873d0e7e 0x9200bc2e709ce 0x266a012c917000e 0x3c00a800904ce) (w 0xc461801d0036 0x1400f892d074e 0x5c41d40098786 0x7c461892d0012))) (q (q (w 0x8cc1e1875b0006 0x944998027000a 0x2c2002c00d1212 0x1c2538009896e) (w 0x8c65b4005800a 0x8cc17380f5128a 0x149c50040179076 0x14c47b81a504de)) (q (w 0xf458c829d12a2 0x25944b0895b0e86 0x1c143818709137a 0xc9407a823308c2) (w 0x1f1c33182228037 0x2bbc2ff89bd12ca 0x1bb40e2872b0e5e 0x23dc16a85e9058e)))) (q (q (q (w 0x760d2824d069a 0x1f1c16383cb048d 0x1cf43a189610aaa 0x73c0e3805f003a) (w 0x162c126823308c2 0x7600d832501ea 0x1bc40e6805f0021 0xf4500870f034a)) (q (w 0xe8c4de896503e6 0x99c3f1899b0e56 0x23dc16882d50016 0x934119800f069a) (w 0x1400d83250b16 0x46a005c1890eb6 0xe840d182670002 0x25842aa8b19053a))) (q (q (w 0x62400c800b0e7a 0x3c07a8325003a 0x24b42a980050eb6 0x230c00280150026) (w 0x9c4a089330006 0x340108909004a 0xc01288c3002e 0x129c000c00d1212)) (q (w 0x400380088007 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h44 h56 h58 h59 h64 h76 h91 h108 h114 h120 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3896,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2145 108),Z3210⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4115,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1538,Z2373,Z3506⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2646,Z3718⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3941,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R u37 Z1962 37),(R u121 Z2973 121)⟩,⟨⟨Z379,Z4040,Z379,Z379⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u108 (R u76 Z2256 76) 108),Z3291⟩,⟨⟨Z654,Z4136,Z654,Z654⟩,Z1557,(R u15 Z2391 15),Z3566⟩,⟨Z930,Z1765,Z2700,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2011,(R u108 Z3095 108)⟩,⟨⟨Z465,Z4074,Z465,Z465⟩,Z1470,(R u37 Z2284 37),Z3321⟩,⟨⟨(R u15 Z731 15),(R Z4166 u60 60),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z1605 u79 79) u91 91),(R Z2457 u44 44),Z3616⟩,⟨Z989,Z1813,(R u114 Z2798 114),Z3826⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R Z1230 u120 120),(R u57 Z2067 57),Z3158⟩,⟨⟨(R u76 Z501 76),(R Z4097 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1513,Z2345,Z3412⟩,⟨(R u15 Z787 15),Z1643,(R u114 Z2591 114),Z3660⟩,⟨Z1041,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1331,(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4121 u60 60),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1542,Z2377,Z3512⟩,⟨Z883,Z1712,Z2657,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1145 21),(R u37 Z1972 37),(R u121 Z2978 121)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1433,(R u108 Z2261 108),Z3297⟩,⟨⟨Z677,Z4148,Z677,Z677⟩,(R u15 Z1561 15),Z2399,Z3572⟩,⟨(R u27 Z944 27),Z1774,(R u37 (R u21 Z2720 21) 37),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1197 56),Z2022,Z3105⟩,⟨⟨Z477,Z4079,Z477,Z477⟩,(R u85 Z1484 85),(R u101 Z2311 101),Z3328⟩,⟨(R u15 Z743 15),Z1614,(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z1012,Z1822,(R u56 Z2812 56),Z3830⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4005,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1517,Z2353,Z3458⟩,⟨(R u76 Z814 76),Z1650,(R Z2615 u59 59),Z3666⟩,⟨(R u85 Z1061 85),(R u101 Z1892 101),(R (R u56 Z2881 56) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨(R u15 Z309 15),Z4029,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1338,(R u108 Z2201 108),Z3239⟩,⟨⟨(R u76 Z612 76),Z4126,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1546,Z2382,Z3519⟩,⟨(R Z908 u50 50),(R Z1737 u50 50),(R u114 Z2677 114),Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u76 Z1437 76),(R u108 (R u76 Z2265 76) 108),Z3306⟩,⟨⟨Z688,Z4153,Z688,Z688⟩,(R u27 Z1566 27),Z2416,Z3578⟩,⟨(R u27 Z956 27),Z1787,(R u101 (R u85 Z2746 85) 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1202 56),Z2029,(R u57 Z3117 57)⟩,⟨⟨(R Z481 u12 12),Z4083,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1500,Z2330,Z3337⟩,⟨(R u15 Z749 15),(R Z1630 u64 64),(R Z2511 u50 50),Z3641⟩,⟨Z1018,(R Z1842 u44 44),(R u56 Z2816 56),Z3835⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4011 u60 60),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2106 121),Z3186⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4105,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1524,Z2361,Z3488⟩,⟨Z819,Z1656,Z2630,Z3686⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),(R (R u56 Z2885 56) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z1958,(R u121 Z2942 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4035,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u27 Z1358 27),(R u108 Z2251 108),Z3260⟩,⟨⟨(R u15 Z622 15),Z4131,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1551,Z2387,Z3525⟩,⟨(R u114 Z924 114),(R u114 Z1755 114),(R u114 Z2688 114),Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1442 u91 91),(R u108 (R u76 Z2269 76) 108),(R Z3315 u120 120)⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R u27 (R u15 Z1572 15) 27),(R Z2432 u79 79),Z3604⟩,⟨Z972,Z1801,(R u56 Z2769 56),Z3820⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z1216,Z2052,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z496 76),Z4089,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1507,Z2340,Z3353⟩,⟨(R u15 Z780 15),Z1634,(R u114 Z2586 114),Z3653⟩,⟨Z1037,Z1867,Z2850,Z3854⟩⟩,⟨⟨⟨Z261,Z4015,Z261,Z261⟩,(R Z1282 u91 91),(R (R Z2138 u44 44) u58 58),Z3206⟩,⟨⟨(R u76 Z542 76),(R Z4111 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1532,Z2369,Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2642,Z3712⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u57 Z2926 57),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1082 21),(R u37 Z1915 37),(R u121 Z2931 121)⟩,⟨⟨Z290,Z4021,Z290,Z290⟩,(R (R Z1312 u28 28) u58 58),Z2168,Z3211⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4117,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1539,Z2374,Z3508⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2647,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3942,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R (R u27 Z1367 27) u59 59),(R u108 Z2257 108),Z3293⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4138 u60 60),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u27 Z1558 27),(R u15 Z2392 15),Z3568⟩,⟨Z936,Z1770,(R u37 (R u21 Z2710 21) 37),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),Z2016,(R u108 Z3097 108)⟩,⟨⟨Z466,(R Z4076 u60 60),Z466,Z466⟩,(R u85 Z1475 85),Z2299,Z3322⟩,⟨⟨(R u15 Z734 15),Z4167,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1606,(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨Z1001,Z1818,(R Z2803 u120 120),Z3827⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4000,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1231 u120 120),(R u57 Z2070 57),Z3167⟩,⟨⟨Z502,(R Z4098 u60 60),Z502,Z502⟩,Z1514,Z2346,Z3415⟩,⟨Z792,Z1645,(R u114 Z2592 114),Z3661⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),(R u56 Z2862 56),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3903,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R u121 Z2935 121)⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1335,(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4122,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1543,Z2378,Z3514⟩,⟨Z894,Z1723,(R u56 Z2666 56),Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u121 Z2979 121)⟩,⟨⟨Z404,(R Z4047 u60 60),Z404,Z404⟩,(R u76 Z1434 76),(R u108 (R u76 Z2262 76) 108),Z3300⟩,⟨⟨Z678,Z4149,Z678,Z678⟩,Z1562,(R u15 Z2400 15),Z3574⟩,⟨(R u27 Z945 27),Z1775,(R u101 (R u85 Z2736 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,(R u56 Z2023 56),(R u57 Z3106 57)⟩,⟨⟨Z478,Z4080,Z478,Z478⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3331⟩,⟨(R u15 Z746 15),(R Z1627 u28 28),(R u108 Z2472 108),Z3632⟩,⟨(R Z1013 u28 28),Z1825,(R u56 Z2813 56),Z3831⟩⟩,⟨⟨⟨Z177,Z4006,Z177,Z177⟩,(R u57 Z1242 57),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4102,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1518,Z2354,Z3460⟩,⟨(R u76 Z815 76),Z1653,(R Z2616 u59 59),Z3668⟩,⟨(R u85 Z1062 85),(R u101 Z1894 101),(R u56 Z2882 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨⟨Z333,(R Z4031 u60 60),Z333,Z333⟩,Z1339,(R u108 Z2203 108),Z3242⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1547,Z2383,Z3521⟩,⟨Z920,(R u114 Z1750 114),Z2682,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z417 1),Z4066,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1438,(R u108 Z2266 108),Z3309⟩,⟨⟨Z694,(R Z4156 u60 60),Z694,Z694⟩,(R u15 Z1569 15),Z2420,Z3579⟩,⟨Z959,Z1791,Z2753,Z3792⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,(R u56 Z2030 56),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z486 76),Z4084,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1501,Z2332,Z3339⟩,⟨(R u15 Z750 15),(R (R Z1631 u28 28) u64 64),(R u121 (R u114 Z2516 114) 121),Z3649⟩,⟨Z1020,(R Z1843 u44 44),Z2823,Z3837⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4012 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1268 121),Z2112,Z3198⟩,⟨⟨(R u15 Z530 15),Z4107,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1527,Z2362,Z3489⟩,⟨(R u76 Z820 76),Z1657,Z2636,Z3707⟩,⟨(R u85 Z1068 85),(R u101 Z1901 101),(R u57 Z2923 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3915 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u108 Z2252 108),Z3261⟩,⟨⟨(R Z643 u5 5),Z4132,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1553,Z2388,Z3545⟩,⟨(R u114 Z925 114),(R u114 Z1757 114),(R u114 Z2689 114),Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3958 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,(R u108 Z2270 108),Z3317⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1583,Z2435,Z3613⟩,⟨Z981,Z1808,(R Z2778 u50 50),Z3823⟩⟩,⟨⟨⟨Z148,Z3996,Z148,Z148⟩,Z1219,(R Z2058 u120 120),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z497 76),Z4090,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1510,Z2341,Z3399⟩,⟨(R u15 Z781 15),Z1636,(R u114 Z2588 114),Z3654⟩,⟨Z1038,(R u37 Z1873 37),Z2851,Z3861⟩⟩,⟨⟨⟨Z262,Z4016,Z262,Z262⟩,Z1288,(R (R Z2140 u44 44) u58 58),Z3207⟩,⟨⟨(R u76 Z547 76),Z4112,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1533,Z2370,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2643,Z3713⟩,⟨Z1076,(R u37 Z1907 37),(R u57 Z2927 57),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨⟨Z291,Z4022,Z291,Z291⟩,(R Z1313 u58 58),Z2170,Z3231⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4118,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1540,Z2375,Z3509⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),(R u56 Z2653 56),Z3721⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z2976 121)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1431,(R u108 (R u76 Z2258 76) 108),Z3294⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4139,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u27 (R u15 Z1559 15) 27),Z2394,Z3569⟩,⟨(R u27 Z941 27),Z1771,(R u37 (R u21 Z2716 21) 37),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1191 56),(R u56 Z2017 56),(R u108 Z3098 108)⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3325⟩,⟨(R u15 Z736 15),Z1608,(R Z2459 u64 64),Z3618⟩,⟨(R Z1010 u28 28),Z1819,Z2806,Z3828⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4003,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1232 u120 120),(R u57 Z2074 57),Z3168⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,Z1515,Z2347,Z3447⟩,⟨Z793,Z1646,(R u114 Z2593 114),Z3663⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u56 Z2863 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨Z300,Z4027,Z300,Z300⟩,Z1336,(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4123,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z1544,Z2379,Z3515⟩,⟨Z897,Z1727,(R u114 Z2675 114),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3949,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z1983,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1435,(R u108 Z2263 108),Z3302⟩,⟨⟨Z681,(R Z4151 u60 60),Z681,Z681⟩,(R u15 Z1563 15),(R u15 Z2401 15),Z3575⟩,⟨Z946,Z1782,(R u101 (R u85 Z2742 85) 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3989,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1200 56),(R u56 Z2025 56),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4081,Z479,Z479⟩,(R u85 Z1490 85),Z2325,Z3333⟩,⟨(R u15 Z747 15),(R (R Z1628 u28 28) u64 64),Z2485,Z3635⟩,⟨(R Z1014 u28 28),Z1831,(R u56 Z2814 56),Z3832⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4007,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1245 57),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4103,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1519,Z2358,Z3465⟩,⟨(R u76 Z816 76),Z1654,(R Z2618 u59 59),Z3670⟩,⟨(R u85 Z1064 85),(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,Z1340,(R u108 Z2205 108),Z3258⟩,⟨⟨(R u15 Z619 15),Z4128,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1548,Z2385,Z3522⟩,⟨(R u114 Z922 114),(R u114 Z1752 114),Z2683,Z3758⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨⟨Z429,Z4067,Z429,Z429⟩,(R u76 Z1439 76),(R u108 (R u76 Z2267 76) 108),(R Z3311 u120 120)⟩,⟨⟨Z697,(R Z4157 u60 60),Z697,Z697⟩,(R u27 (R u15 Z1570 15) 27),Z2425,Z3593⟩,⟨Z968,Z1797,(R u56 Z2767 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u56 Z2031 56),Z3129⟩,⟨⟨(R u76 Z488 76),Z4085,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1504,Z2335,Z3341⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),(R u114 Z2568 114),Z3651⟩,⟨Z1031,(R Z1844 u44 44),Z2832,Z3840⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4013,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1271 121),Z2117,Z3199⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4108,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1529,Z2365,Z3491⟩,⟨(R u76 Z822 76),Z1658,Z2639,Z3708⟩,⟨(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨Z359,Z4038,Z359,Z359⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u108 (R u76 Z2253 76) 108),Z3262⟩,⟨⟨Z650,Z4134,Z650,Z650⟩,(R u27 Z1554 27),(R u15 Z2389 15),Z3563⟩,⟨(R u114 Z927 114),(R u114 Z1758 114),Z2693,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R u21 Z1449 21),Z2276,Z3318⟩,⟨⟨Z721,Z4161,Z721,Z721⟩,Z1588,Z2437,Z3614⟩,⟨(R Z983 u91 91),Z1810,(R u114 Z2796 114),Z3824⟩⟩,⟨⟨⟨Z151,Z3997,Z151,Z151⟩,Z1222,(R Z2060 u120 120),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z498 76),Z4092,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1511,Z2342,Z3401⟩,⟨(R u15 Z785 15),Z1637,(R u114 Z2589 114),Z3656⟩,⟨Z1039,(R u37 Z1875 37),Z2852,Z3866⟩⟩,⟨⟨⟨Z284,Z4017,Z284,Z284⟩,Z1305,(R (R Z2141 u44 44) u58 58),Z3208⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4113,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1536,Z2371,Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),Z2644,Z3715⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),(R u57 Z2928 57),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R u121 Z2933 121)⟩,⟨⟨Z293,Z4023,Z293,Z293⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4119,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1541,Z2376,Z3510⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R u76 Z1432 76),(R u108 (R u76 Z2259 76) 108),Z3296⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,(R u27 Z1560 27),(R u15 Z2395 15),Z3570⟩,⟨Z943,Z1773,(R u37 (R u21 Z2719 21) 37),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1195 56),(R u56 Z2019 56),Z3100⟩,⟨⟨Z476,Z4078,Z476,Z476⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3327⟩,⟨(R u15 Z741 15),Z1609,(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R Z1011 u28 28),Z1821,(R u56 Z2811 56),Z3829⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4004,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1235,(R u57 Z2076 57),Z3178⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,Z1516,Z2348,Z3449⟩,⟨Z797,Z1647,Z2594,Z3665⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),(R (R u56 Z2880 56) u64 64),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨(R u15 Z308 15),Z4028,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1337,(R u108 Z2198 108),(R Z3237 u59 59)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4124,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,Z1545,Z2381,Z3517⟩,⟨(R Z906 u50 50),(R Z1735 u50 50),(R u114 Z2676 114),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3950,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u76 Z1436 76),(R u108 (R u76 Z2264 76) 108),Z3303⟩,⟨⟨Z687,Z4152,Z687,Z687⟩,(R u27 (R u15 Z1565 15) 27),Z2411,Z3577⟩,⟨(R u27 Z954 27),Z1785,(R u101 (R u85 Z2745 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1201 56),(R u56 Z2028 56),(R u57 Z3112 57)⟩,⟨⟨(R Z480 u12 12),Z4082,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1493 85),Z2329,Z3335⟩,⟨(R u15 Z748 15),(R (R Z1629 u28 28) u64 64),Z2488,Z3637⟩,⟨(R Z1015 u28 28),(R Z1839 u44 44),(R u56 Z2815 56),Z3833⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4008,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4104,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1520,Z2359,Z3467⟩,⟨Z817,Z1655,(R Z2619 u59 59),Z3680⟩,⟨(R u85 Z1065 85),(R u101 Z1896 101),(R (R u56 Z2884 56) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4033,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u27 Z1353 27),Z2222,Z3259⟩,⟨⟨(R u15 Z621 15),(R Z4130 u60 60),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1550,(R u15 Z2386 15),Z3524⟩,⟨Z923,(R u114 Z1754 114),(R u114 Z2687 114),Z3759⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u76 Z1440 76),(R u108 (R u76 Z2268 76) 108),(R Z3314 u120 120)⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,(R u27 Z1571 27),(R Z2430 u79 79),Z3602⟩,⟨Z969,Z1799,(R u56 Z2768 56),Z3816⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z1214,Z2046,(R u121 Z3132 121)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1506,Z2336,Z3352⟩,⟨(R u15 Z779 15),Z1633,(R u114 Z2580 114),Z3652⟩,⟨Z1036,(R u108 Z1859 108),Z2849,Z3841⟩⟩,⟨⟨⟨Z190,Z4014,Z190,Z190⟩,(R u121 Z1280 121),Z2135,Z3205⟩,⟨⟨(R u27 Z532 27),Z4109,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1530,Z2367,Z3495⟩,⟨Z830,Z1659,Z2641,Z3710⟩,⟨(R u85 Z1073 85),Z1905,(R u57 Z2925 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2945 121)⟩,⟨⟨Z370,Z4039,Z370,Z370⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u108 Z2255 108),Z3263⟩,⟨⟨Z651,Z4135,Z651,Z651⟩,(R u15 Z1556 15),Z2390,Z3564⟩,⟨(R u114 Z929 114),Z1760,(R Z2698 u120 120),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u101 Z2000 101),(R u108 Z3090 108)⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R u21 Z1456 21),(R u37 Z2278 37),Z3319⟩,⟨⟨Z723,(R Z4165 u60 60),Z723,Z723⟩,(R (R Z1600 u79 79) u91 91),(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨(R Z988 u91 91),Z1811,(R u114 Z2797 114),Z3825⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,Z1225,Z2064,(R u121 Z3144 121)⟩,⟨⟨(R u76 Z499 76),Z4093,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1512,Z2343,Z3410⟩,⟨(R u15 Z786 15),Z1641,(R u114 Z2590 114),Z3658⟩,⟨Z1040,(R u37 Z1879 37),(R Z2855 u120 120),Z3868⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3209⟩,⟨⟨(R u76 Z594 76),Z4114,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1537,Z2372,Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),Z2645,Z3716⟩,⟨(R u21 Z1080 21),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

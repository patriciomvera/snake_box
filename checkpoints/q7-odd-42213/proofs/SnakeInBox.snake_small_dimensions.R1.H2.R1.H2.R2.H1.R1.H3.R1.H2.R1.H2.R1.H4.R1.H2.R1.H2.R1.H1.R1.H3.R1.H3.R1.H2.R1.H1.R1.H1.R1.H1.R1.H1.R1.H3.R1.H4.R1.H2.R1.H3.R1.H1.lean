import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2569887 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1581121) (lf 1139548161054703836) (lf 141838207991812)) (node (lf 972878685320429704) (lf 53331750412305) (lf 1474612) (lf 972878685320429704)) (node (lf 3288703013) (lf 69825364451415) (lf 3288703013) (lf 3288703013)) (node (lf 4161159190) (lf 16980484269) (lf 4161159190) (lf 4161159190))) (node (node (lf 10134560903) (lf 112163609419908) (lf 9408965512754617893054) (lf 10134560903)) (node (lf 6510092321) (lf 1522266157846519826) (lf 126458870415456) (lf 6510092321)) (node (lf 7449468967) (lf 53332622934048) (lf 7449468967) (lf 7449468967)) (node (lf 33539064504349) (lf 130857454665904) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 13490266249) (lf 8560262142083443769540) (lf 3309867) (lf 13490266249)) (node (lf 99517413531813) (lf 123709622509769) (lf 99517413531813) (lf 99517413531813)) (node (lf 106114751783081) (lf 1099008067021340836) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472891) (lf 2023603) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12147990677) (lf 13758931085) (lf 85771570872336) (lf 12147990677)) (node (lf 126455515504774) (lf 123709890977949) (lf 126455515504774) (lf 126455515504774)) (node (lf 417811) (lf 1908967) (lf 417811) (lf 417811)) (node (lf 4362592315) (lf 8389615707) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 1409359877) (lf 35738289045536) (lf 1139544861982818492) (lf 1409359877)) (node (lf 119859250954395) (lf 12396576851988690042896) (lf 123158187999296) (lf 119859250954395)) (node (lf 7315234853) (lf 123710025195735) (lf 7315234853) (lf 7315234853)) (node (lf 12416622761) (lf 1648378493358686254) (lf 12416622761) (lf 12416622761))) (node (node (lf 13355901063) (lf 127007486189767) (lf 3252619) (lf 13355901063)) (node (lf 53330676293649) (lf 1761367) (lf 139654889193596) (lf 53330676293649)) (node (lf 11879702695) (lf 1013431976714764496) (lf 11879702695) (lf 11879702695)) (node (lf 35738221977629) (lf 811091) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 7674638256168252850312) (lf 181425459019852) (lf 3195211) (lf 7674638256168252850312)) (node (lf 12148056197) (lf 6376104027) (lf 12148056197) (lf 12148056197)) (node (lf 11879702673) (lf 468430992672604198) (lf 11879702673) (lf 11879702673)) (node (lf 106115557138605) (lf 1859795) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 188423) (lf 6376005711) (lf 123154966773776) (lf 188423)) (node (lf 468396903785332744) (lf 139103322218653) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 1482805) (lf 128108608430249) (lf 1482805) (lf 1482805)) (node (lf 4362592303) (lf 17114833147) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 13221568645) (lf 869299194305118384) (lf 69827176546366) (lf 13221568645)) (node (lf 8117414157133615890572) (lf 123709085556937) (lf 117661166649416) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 140202833862863) (lf 15906250925) (lf 15906250925)) (node (lf 4501284810151336230938) (lf 17114718415) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 110510650499207) (lf 127008023109831) (lf 3178773) (lf 110510650499207)) (node (lf 106113677893777) (lf 47834259308566) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226767) (lf 1013431976446263456) (lf 12819226767) (lf 12819226767)) (node (lf 33538661785629) (lf 2023669) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 7748434236364146507923) (lf 6241787981) (lf 3227987) (lf 7748434236364146507923)) (node (lf 2751782919) (lf 16846119067) (lf 2751782919) (lf 2751782919)) (node (lf 11879686289) (lf 8781695141208057757862) (lf 11879686289) (lf 11879686289)) (node (lf 139101174472877) (lf 2072821) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14429642887) (lf 14027448519) (lf 105563585773596) (lf 14429642887)) (node (lf 8560118009301034123428) (lf 1826911) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 32988905898004) (lf 1941613) (lf 32988905898004) (lf 32988905898004)) (node (lf 8523341883) (lf 17114816699) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 7231862348606289805445) (lf 869298094524989600) (lf 1148555360443678910) (lf 7231862348606289805445)) (node (lf 4362346525) (lf 15101206729) (lf 1884262) (lf 4362346525)) (node (lf 4228259887) (lf 1144037465621479630) (lf 4228259887) (lf 4228259887)) (node (lf 16845856923) (lf 130857723298000) (lf 16845856923) (lf 16845856923))) (node (node (lf 11342520453) (lf 1035941177416278150) (lf 3162411) (lf 11342520453)) (node (lf 1351717) (lf 9076798002144061571222) (lf 1351717) (lf 1351717)) (node (lf 26941189333009) (lf 1099008067021586596) (lf 26941189333009) (lf 26941189333009)) (node (lf 95507501207548606221221916) (lf 2007219) (lf 95507501207548606221221916) (lf 95507501207548606221221916))) (node (node (lf 1243008891726479364) (lf 14832771277) (lf 3342703) (lf 1243008891726479364)) (node (lf 96218610196615) (lf 68725987057741) (lf 96218610196615) (lf 96218610196615)) (node (lf 434227) (lf 1908841) (lf 434227) (lf 434227)) (node (lf 139100905971869) (lf 17114783959) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 828750302433935496) (lf 16040714439) (lf 123155772080156) (lf 828750302433935496)) (node (lf 163831125229612) (lf 69825498701911) (lf 163831125229612) (lf 163831125229612)) (node (lf 9002839869819446395028) (lf 16980484301) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140200686117051) (lf 68727664902236) (lf 140200686117051) (lf 140200686117051))))) (node (node (node (node (lf 1106053) (lf 35738221944865) (lf 1139548161054703804) (lf 1106053)) (node (lf 972878685320413320) (lf 53331750395977) (lf 109964048269376) (lf 972878685320413320)) (node (lf 4094042157) (lf 8523604059) (lf 4094042157) (lf 4094042157)) (node (lf 3355754518) (lf 1957999) (lf 3355754518) (lf 3355754518))) (node (node (lf 11208302727) (lf 1630279) (lf 3162371) (lf 11208302727)) (node (lf 35736342732817) (lf 14698602707) (lf 139653010145376) (lf 35736342732817)) (node (lf 4228243471) (lf 436900847076114464) (lf 4228243471) (lf 4228243471)) (node (lf 68723570860085) (lf 129757943038128) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 7379454313395251101828) (lf 8560262138234951729288) (lf 3326251) (lf 7379454313395251101828)) (node (lf 12148088997) (lf 15101272279) (lf 12148088997) (lf 12148088997)) (node (lf 11879702697) (lf 1892455) (lf 11879702697) (lf 11879702697)) (node (lf 103916399665309) (lf 2056419) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 12147925125) (lf 15906611405) (lf 109960827043856) (lf 12147925125)) (node (lf 1384489) (lf 139103053766813) (lf 1384489) (lf 1384489)) (node (lf 12550840499) (lf 15638257865) (lf 12550840499) (lf 12550840499)) (node (lf 4362592303) (lf 8389615675) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 2483200005) (lf 35738154827808) (lf 2089087) (lf 2483200005)) (node (lf 1286173) (lf 123709085573321) (lf 126456722931776) (lf 1286173)) (node (lf 7315365933) (lf 140202833862875) (lf 7315365933) (lf 7315365933)) (node (lf 12953526441) (lf 17114718439) (lf 12953526441) (lf 12953526441))) (node (node (lf 13356032135) (lf 127008023060679) (lf 3293443) (lf 13356032135)) (node (lf 10805813393) (lf 52232641372183) (lf 10805813393) (lf 10805813393)) (node (lf 12819243183) (lf 8302034753247350751392) (lf 12819243183) (lf 12819243183)) (node (lf 68723839311925) (lf 811059) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7674638256168252833928) (lf 1695949) (lf 3293515) (lf 7674638256168252833928)) (node (lf 810742502202318980) (lf 4501428942933745877018) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 106114751766697) (lf 495453140528185382) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115557138589) (lf 1859763) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 712727) (lf 7449747535) (lf 126453501706256) (lf 712727)) (node (lf 468400752277372936) (lf 139103053652125) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 32988906012708) (lf 1908937) (lf 32988906012708) (lf 32988906012708)) (node (lf 69823350956079) (lf 16980599003) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 13221601413) (lf 869299194305118368) (lf 69827176415294) (lf 13221601413)) (node (lf 6375612443) (lf 14027432137) (lf 126457259802696) (lf 6375612443)) (node (lf 12684992677) (lf 140202699612375) (lf 12684992677) (lf 12684992677)) (node (lf 12819341499) (lf 17114718383) (lf 12819341499) (lf 12819341499))) (node (node (lf 11342520455) (lf 118211393151111) (lf 3178789) (lf 11342520455)) (node (lf 12953329809) (lf 51682885550102) (lf 12953329809) (lf 12953329809)) (node (lf 16040583343) (lf 1013430876934635680) (lf 16040583343) (lf 16040583343)) (node (lf 68723570810925) (lf 2056437) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1220629) (lf 7315529805) (lf 3318163) (lf 1220629)) (node (lf 6912548903) (lf 9224371956933029675162) (lf 6912548903) (lf 6912548903)) (node (lf 12953460905) (lf 9076843046387410583718) (lf 12953460905) (lf 12953460905)) (node (lf 139101174472861) (lf 16980549813) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10805764233) (lf 14966989007) (lf 109961632350236) (lf 10805764233)) (node (lf 8560118005452542083208) (lf 53332690034775) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6936804533563976614036) (lf 2072813) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 516143) (lf 16846119099) (lf 516143) (lf 516143)))) (node (node (node (lf 1105927) (lf 13758963909) (lf 1148555360443547838) (lf 1105927)) (node (lf 6509830173) (lf 14027399313) (lf 2064508) (lf 6509830173)) (node (lf 7449485359) (lf 1144036915530088654) (lf 7449485359) (lf 7449485359)) (node (lf 1548349) (lf 130857723297968) (lf 1548349) (lf 1548349))) (node (node (lf 13490004101) (lf 1646665) (lf 3195179) (lf 13490004101)) (node (lf 29140078370853) (lf 9076770979996205891734) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737416605737) (lf 1062977070576468132) (lf 35737416605737) (lf 35737416605737)) (node (lf 95509714830349899919622172) (lf 2056439) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 10537312403) (lf 15906513101) (lf 3252619) (lf 10537312403)) (node (lf 127005338443943) (lf 53332555702301) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959857203) (lf 7047274569) (lf 3959857203) (lf 3959857203)) (node (lf 139100905906333) (lf 16577781975) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 972865490509791368) (lf 16040845519) (lf 126454307012636) (lf 972865490509791368)) (node (lf 1433773) (lf 6510338135) (lf 1433773) (lf 1433773)) (node (lf 9002857884217955877012) (lf 16980484269) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140200686117039) (lf 68727664902204) (lf 140200686117039) (lf 140200686117039))))) (node (node (node (node (lf 9798992004) (lf 35738289143856) (lf 1139548161054572732) (lf 9798992004)) (node (lf 3959660571) (lf 53331750395921) (lf 1572928) (lf 3959660571)) (node (lf 7315267629) (lf 8523604055) (lf 7315267629) (lf 7315267629)) (node (lf 4161060886) (lf 69826438291535) (lf 4161060886) (lf 4161060886))) (node (node (lf 13355786375) (lf 56630687899719) (lf 3187075) (lf 13355786375)) (node (lf 53328528777233) (lf 14430134419) (lf 138553901154406) (lf 53328528777233)) (node (lf 7449600047) (lf 53332622835744) (lf 7449600047) (lf 7449600047)) (node (lf 68723570860061) (lf 1007699) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 8560262142083443769480) (lf 3178813) (lf 112710479126669)) (node (lf 99517413499013) (lf 14564384969) (lf 99517413499013) (lf 99517413499013)) (node (lf 106114751783057) (lf 61029808365607) (lf 106114751783057) (lf 106114751783057)) (node (lf 139100906021045) (lf 2056403) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1237015) (lf 15906480269) (lf 1179664) (lf 1237015)) (node (lf 26940786663461) (lf 139103322218701) (lf 26940786663461) (lf 26940786663461)) (node (lf 12148170899) (lf 15638257833) (lf 12148170899) (lf 12148170899)) (node (lf 532543) (lf 8523833435) (lf 532543) (lf 532543)))) (node (node (node (lf 10000343173) (lf 106115691421857) (lf 69826438225983) (lf 10000343173)) (node (lf 33537319477275) (lf 14027448521) (lf 139650862661696) (lf 33537319477275)) (node (lf 11879686309) (lf 123710025162959) (lf 11879686309) (lf 11879686309)) (node (lf 105565532881064) (lf 16040911055) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 1122313) (lf 118210990497927) (lf 3326211) (lf 1122313)) (node (lf 12953329821) (lf 51682885648454) (lf 12953329821) (lf 12953329821)) (node (lf 16040468655) (lf 1013431976714764448) (lf 16040468655) (lf 16040468655)) (node (lf 68723839311917) (lf 679987) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1543675923) (lf 1794255) (lf 3342667) (lf 1543675923)) (node (lf 1368103) (lf 14967087323) (lf 1368103) (lf 1368103)) (node (lf 11879686313) (lf 9076870068535266394310) (lf 11879686313) (lf 11879686313)) (node (lf 139101174472885) (lf 1728691) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 5838659591) (lf 7449731143) (lf 138548129792016) (lf 5838659591)) (node (lf 468400752277356552) (lf 1008927827197264028) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 32988906012692) (lf 1908905) (lf 32988906012692) (lf 32988906012692)) (node (lf 8523358271) (lf 16980598971) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 13221666949) (lf 869299194305052832) (lf 69826371108926) (lf 13221666949)) (node (lf 1318945) (lf 15101206733) (lf 1753174) (lf 1318945)) (node (lf 15906349229) (lf 140202699579599) (lf 15906349229) (lf 15906349229)) (node (lf 16845873339) (lf 140203773452495) (lf 16845873339) (lf 16845873339))) (node (node (lf 13490004103) (lf 127008023044231) (lf 3195173) (lf 13490004103)) (node (lf 15100813457) (lf 9076798002144061571270) (lf 15100813457) (lf 15100813457)) (node (lf 1450033) (lf 1892579) (lf 1450033) (lf 1450033)) (node (lf 68723570810909) (lf 2007267) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 29139004465171) (lf 7315628109) (lf 3211631) (lf 29139004465171)) (node (lf 6912598055) (lf 1810525) (lf 6912598055) (lf 6912598055)) (node (lf 11879653521) (lf 9076870068535266164902) (lf 11879653521) (lf 11879653521)) (node (lf 103915996946589) (lf 2007221) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 10805747849) (lf 16040730831) (lf 1277980) (lf 10805747849)) (node (lf 8560118009301034123400) (lf 69825498701915) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9002857885867424759972) (lf 1941709) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523341871) (lf 1144052860663316666) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 2617434119) (lf 13490495621) (lf 1148555359906676926) (lf 2617434119)) (node (lf 4362346513) (lf 15101206673) (lf 2080894) (lf 4362346513)) (node (lf 4228243495) (lf 1843297) (lf 4228243495) (lf 4228243495)) (node (lf 35738222026805) (lf 1071986469257216176) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 11342585993) (lf 114912455614661) (lf 3244331) (lf 11342585993)) (node (lf 29139809902597) (lf 9076798002144061472918) (lf 29139809902597) (lf 29139809902597)) (node (lf 26941055115281) (lf 1099005867595432100) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115557187765) (lf 2023651) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12147925139) (lf 14832738501) (lf 3187075) (lf 12147925139)) (node (lf 127004935774343) (lf 68725987057693) (lf 127004935774343) (lf 127004935774343)) (node (lf 3557187603) (lf 7047274537) (lf 3557187603) (lf 3557187603)) (node (lf 1564735) (lf 2056315) (lf 1564735) (lf 1564735))) (node (node (lf 972878685320429716) (lf 1712209) (lf 139648446742556) (lf 972878685320429716)) (node (lf 12483674284) (lf 6510338127) (lf 12483674284) (lf 12483674284)) (node (lf 9002857885867424645268) (lf 15906480301) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105565935583406) (lf 68727664771132) (lf 105565935583406) (lf 105565935583406))))) (node (node (node (node (lf 1089541) (lf 35738289143840) (lf 1139548160517701820) (lf 1089541)) (node (lf 120409073885339) (lf 53331750363153) (lf 117660629778496) (lf 120409073885339)) (node (lf 4094009381) (lf 8523604047) (lf 4094009381) (lf 4094009381)) (node (lf 12953526453) (lf 69826438291503) (lf 12953526453) (lf 12953526453))) (node (node (lf 11208417415) (lf 56629748359175) (lf 3227907) (lf 11208417415)) (node (lf 53330676293661) (lf 14698569875) (lf 139653412798566) (lf 53330676293661)) (node (lf 4058562945784431820814) (lf 53332488618016) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 35738221977645) (lf 1007667) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 918828892453732493) (lf 8560262142083443753096) (lf 3277117) (lf 918828892453732493)) (node (lf 12148121765) (lf 15101272265) (lf 12148121765) (lf 12148121765)) (node (lf 12953460911) (lf 495453140528414758) (lf 12953460911) (lf 12953460911)) (node (lf 139100906021021) (lf 2056371) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 188435) (lf 1695823) (lf 117657408552976) (lf 188435)) (node (lf 468400752277372964) (lf 123709890863261) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12550824083) (lf 15638257865) (lf 12550824083) (lf 12550824083)) (node (lf 8523358271) (lf 8523833403) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 11074084997) (lf 106115557171377) (lf 69827176546398) (lf 11074084997)) (node (lf 8117414157133615939732) (lf 15101206735) (lf 1638472) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 140202833862871) (lf 12685025453) (lf 12685025453)) (node (lf 4228358203) (lf 16040911023) (lf 4228358203) (lf 4228358203))) (node (node (lf 9731907719) (lf 127007083520135) (lf 3350935) (lf 9731907719)) (node (lf 15100813469) (lf 51682885648406) (lf 15100813469) (lf 15100813469)) (node (lf 12819226791) (lf 1013431976714698912) (lf 12819226791) (lf 12819226791)) (node (lf 68723839311901) (lf 67076786634802) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403111059) (lf 14631420108) (lf 3293521) (lf 10403111059)) (node (lf 3154452519) (lf 14967070931) (lf 3154452519) (lf 3154452519)) (node (lf 12953460909) (lf 9076870068535266394278) (lf 12953460909) (lf 12953460909)) (node (lf 106115557073053) (lf 9224480056518695862450) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 14429642899) (lf 7449862223) (lf 139647641436176) (lf 14429642899)) (node (lf 101716705222823) (lf 1135028616763637916) (lf 101716705222823) (lf 101716705222823)) (node (lf 29140413874196) (lf 15638012073) (lf 29140413874196) (lf 29140413874196)) (node (lf 516155) (lf 17114816731) (lf 516155) (lf 516155)))) (node (node (node (lf 13221798021) (lf 869299194036617376) (lf 1148555360443678942) (lf 13221798021)) (node (lf 2214830097) (lf 14027432081) (lf 1835104) (lf 2214830097)) (node (lf 15906218125) (lf 1008928926708973774) (lf 15906218125) (lf 15906218125)) (node (lf 12550824091) (lf 1144045712428351662) (lf 12550824091) (lf 12550824091))) (node (node (lf 9731907717) (lf 963883583378350214) (lf 3309861) (lf 9731907717)) (node (lf 15101075617) (lf 8191327264458147414166) (lf 15101075617) (lf 15101075617)) (node (lf 35737416622121) (lf 1099008067021586628) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723570745373) (lf 2007251) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 29139004465157) (lf 14027432133) (lf 3285391) (lf 29139004465157)) (node (lf 6912532487) (lf 68725987057755) (lf 6912532487) (lf 6912532487)) (node (lf 12953460881) (lf 9076870067985174806694) (lf 12953460881) (lf 12953460881)) (node (lf 139100905971885) (lf 17114783975) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 14563844233) (lf 14966972615) (lf 117658213859356) (lf 14563844233)) (node (lf 8560118009301034107016) (lf 6510338139) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9002857885867424759956) (lf 1941677) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1040447) (lf 2072701) (lf 1040447) (lf 1040447)))) (node (node (node (lf 4765048839) (lf 13758931077) (lf 1148553160883421374) (lf 4765048839)) (node (lf 6509830161) (lf 6107619411) (lf 139652339056726) (lf 6509830161)) (node (lf 3154436111) (lf 53332622934096) (lf 3154436111) (lf 3154436111)) (node (lf 68723839311931) (lf 130857723101360) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 13490069641) (lf 119311039013063) (lf 3260715) (lf 13490069641)) (node (lf 1315075283132653572) (lf 9076798001593970114710) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 35737416572945) (lf 1099008066618687652) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557187741) (lf 2023635) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10537312389) (lf 15906480325) (lf 3219847) (lf 10537312389)) (node (lf 95668787273862) (lf 139103322218715) (lf 95668787273862) (lf 95668787273862)) (node (lf 483379) (lf 7047028777) (lf 483379) (lf 483379)) (node (lf 4362592315) (lf 8523849851) (lf 4362592315) (lf 4362592315))) (node (node (lf 972878684649324680) (lf 53331750412361) (lf 1376296) (lf 972878684649324680)) (node (lf 1417261) (lf 8523620447) (lf 1417261) (lf 1417261)) (node (lf 4161159206) (lf 16980484301) (lf 4161159206) (lf 4161159206)) (node (lf 139650796044462) (lf 68726725247036) (lf 139650796044462) (lf 139650796044462))))))
set_option maxRecDepth 65536 in
private def p2569887 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264255c1e5040d 0xab611282ac895b 0x5ce0b983b902f9 0x7dc1dcc3df0825) (w 0x7e40fd80fc895f 0x12c61d2841283f3 0x101e20483b3080d 0x10261ec83150569)) (q (w 0x12ce1a483ab0305 0x12ba25ac2250565 0xed41a044b785fe 0x33c0bf433b8676) (w 0x10f405f80f903ea 0x109c21284290866 0x105a1a0c0010846 0x602219c3bf078a))) (q (q (w 0xaba25cc413074e 0x5640c044bb875a 0xff225fc06b097b 0xefc15e44c187be) (w 0xdcc24d42b7856e 0xefe1f48404857b 0xefa224c45f0891 0x123a1dfc1cd07a6)) (q (w 0xd4a261c497058e 0x8ac15d44c58456 0x13261f48402898f 0x5da265c1e70825) (w 0x52c07e44cd8782 0x13460fc849c899f 0x47e091811f02fd 0x5ba091c2990665)))) (q (q (q (w 0xdcc203416f82b2 0x1104229844a89a7 0x1226ac0f90492 0x10bc22144d7845a) (w 0x774104444381f2 0x136e030848089b3 0x43407e44dd88ea 0xbac1bc840689bf)) (q (w 0x125c05b848485d7 0x138e0a980f689c3 0x139605780ad0911 0xe62273c3e50825) (w 0x110407c44e986e6 0xb3412e824e8883 0x9de198833304ee 0x20a258c4b1055d))) (q (q (w 0x3d2275c0ad00c2 0x862276c36f02a6 0xff2277c0ad03a6 0xfc04044f185ba) (w 0x13d60f3817e89e7 0x11521f9c3f3079d 0xe24224c2490892 0x13e605c80e689ef)) (q (w 0x82227dc3a70995 0xfa420b44fd83da 0x1406035818289ff 0x109a281c1290741) (w 0x1416000843d08b6 0x3f2283c0e301bd 0x5aa0ebc1c503ae 0x5640bf450982b2))))) (q (q (q (q (w 0x71c0ed80fc8a17 0x76e217842c838f 0x822216c02b01bd 0xf7c1fc442f8142) (w 0x5640fb817e8a1b 0xe62288c0cd0a1f 0x3f2289c3a10222 0x9c41d043f187e2)) (q (w 0x145e13e83268a2b 0x228cc37107f1 0x612213c429084e 0x141407c442980ca) (w 0x10f621e80f88a0b 0x3f228dc3ab02fd 0x70c07e451d837a 0xdcc19c41d583aa))) (q (q (w 0x14861d384128a3f 0x108e21284230001 0x612212c2f10641 0x13e419e452383ca) (w 0x14961f4841889f3 0x127a293c1ed040d 0xeb4158452985f6 0x14b60f2850a8a57)) (q (w 0x65e0cc8197079d 0xe6a0ccc1c90a39 0x66228ec3a104b6 0x51610b8213028a) (w 0x14be15183090569 0x43610c810d02e5 0x6fe0df81cf01f9 0x73e1c2838709a9)))) (q (q (q (w 0x12ba1c2c0230101 0x51c10b4531860a 0xa3c18683308a67 0xc24170832c8a6b) (w 0x204006807c8a6f 0x3400781728a73 0xd7c1ae8492801b 0x4bc01380de8a77)) (q (w 0x14f61b9840281bf 0xd4a26fc12b09bd 0x58c26f453f804a 0x5f610c817702fa) (w 0x137e1da83cb02e9 0xed61da83cb02f1 0xcca1e5c12d0831 0x76c000425b84b6))) (q (q (w 0x85c099839e83b7 0xf6c1a94541828e 0xe7a1a9c33506c2 0xfc420c454386ea) (w 0xa641b382448a8b 0x7440e080fc8a8f 0x152e19a834c8a93 0x151a2a6c3df0821)) (q (w 0xe4c1f84547845e 0x8622a7c41f0836 0x84a2a8c1c9029e 0x107a0bec1cd02fa) (w 0x13aa20ec41d0776 0x1ac291441f830e 0x6215800089d7 0x3e2215c43901f1)))))) (q (q (q (q (q (w 0x10fc07c44398876 0x10ee225824881f3 0xa82124c44d0491 0x117421542a188a2) (w 0x10d622f84348857 0xa8221cc45f0871 0x115c07c42a188b6 0x10fe229844e81f3)) (q (w 0x10ea000c4530001 0x79425f443b88a6 0x113601a85468897 0x2f40ae815b0a09) (w 0x6020aec17102da 0xe62227c1e500d6 0x12fa228c375052a 0x5640b6445383ee))) (q (q (w 0x30c0b2817888af 0xa641b7824488b7 0x117e0d4852688bb 0x13fc20d813303f9) (w 0x6a425641fd87d2 0x7ee0fd8216895b 0x139a282c3e90835 0xf1415d42f585ea)) (q (w 0x14161ec850489cf 0x1052291c0d30691 0x104a2a3c1f705fe 0x11140dc455383e2) (w 0xf8e1f183fc8373 0x46c2084445834a 0x46c20a45558232 0xeac1a445578232)))) (q (q (q (w 0x156608c817e8693 0xf8a2adc10307fd 0xe2c1d043e3833e 0x157e1c5841c8abb) (w 0xd9c2b0c22b0699 0x78410345638716 0x2c07441e1833e 0x156e082855a8acb)) (q (w 0x159e1ec838b06a9 0xe222b4c39109fd 0x4ec220445988b2 0xf241a6456b826e) (w 0xd9c115838b057e 0x37c1e184208adb 0xe2c2b3856d069a 0x60206fc22b07b6))) (q (q (w 0x7e42a7442189f6 0x51c0fc854489f7 0xd9c06f4545829e 0xd9c1c5851c81bf) (w 0x100a2a7c38b0a8a 0xa14193456787da 0x15b616e8320850b 0x53e0a7814701f9)) (q (w 0x5e22b7c28708c9 0x79c2104571878e 0xc414d82448843 0x91400882408063) (w 0x10a621482b68537 0x103a2b9c2a50009 0xe4c20c440f87be 0xbf617e83248aeb))))) (q (q (q (q (w 0x158a2bbc3130569 0x6ac1fd456387b2 0x15ee13c82388af3 0x20a2bec28b0661) (w 0x4322bfc03b00c6 0x5f2086c1f90392 0xe2c2a2417d87a6 0xa54127454587ae)) (q (w 0x14fe011853e8b03 0x20a2c1c3750745 0x7e41094037806e 0x8404145858aa2) (w 0x31c19c458780fa 0xcd419c458986ee 0x163613e839e8b17 0x163e0d6855b0415))) (q (q (w 0xcb22c8c2990661 0xe4c20e4593816e 0x165e04d83208b2b 0x79425e459985f6) (w 0x8a41a6459b80ca 0x105a2cec3d7072a 0x10022cfc3d70716 0xfa42d0c37307a2)) (q (w 0x116e1ea845a8b47 0x131a2d2c3db0575 0x74420144c787b6 0xe061c083d107d2) (w 0x8222d3c1b502d9 0xa415c45a9827e 0x8cc15b4029856a 0x10be0f2842e8467)))) (q (q (q (w 0xa22d5c0270575 0x101a2d6c3bb078a 0x5642d3425b84b6 0x59415280508b4f) (w 0x82a028c06f00ba 0xdcc2b345af8146 0x16c6095839e8acf 0x8ce18680710465)) (q (w 0x60229ec3d10a79 0x143a2d9c15903ce 0xa8c014450f81a6 0x131e15284c68b6b) (w 0x12a2dbc3e90a79 0x134a022c297008a 0x76429e404b83b2 0xa341d041d987d2))) (q (q (w 0xe861c883a08b73 0x23e0568061011d 0x12aa2ddc0a1040d 0xa8c15c45bd812a) (w 0x91e14c82468b7f 0x117a2e0c0350101 0xc442b4445f8132 0x170e19a85628ad3)) (q (w 0x122e2c4bb0305 0x15ca2e3c05d00c6 0xf6c15b82b9046a 0x5060a084ce8573) (w 0x922267c3d70699 0xd522b9c2550592 0x32a2e4c38b07ae 0x64c07e40cb802e))))))) (q (q (q (q (q (q (w 0x4562028401022a 0xfec00581db0ae5 0x10160b583fd02da 0x15ce1ec82a30aed) (w 0x13c61ef81b509e1 0xa1c2bbc09f0649 0x5ac08483fe8b97 0x7c15845cd8366)) (q (w 0xe2200fc06d0306 0x264103406d88aa 0x66c2934455835e 0x17461bc84c88b9f) (w 0x14922e9c3cd02f1 0x15822eac38b07ae 0x97c1104561866a 0x175e05b821684bf))) (q (q (w 0xc9a2ecc3d70835 0x7e429945db850e 0x14ce2c285510332 0x48a2a8c3910b71) (w 0xe4c2a44123858e 0x16e6020807a8b0b 0x20a2eec2730665 0x131a2efc18b0072)) (q (w 0x5c11044c780de 0xde414a83a2802f 0x96e172825a8bc3 0xcc22f1c1d30a79) (w 0x131a14ec0b5053a 0xb1c22644c7858a 0x159e1e88566889b 0x153a047c1cb011d)))) (q (q (q (w 0xa3c2c0454f87ae 0xd441de83548bcb 0x12e174804a86a3 0x5a1aac0d30305) (w 0x146c1a3425d84ba 0xef608d8119068f 0xa7618782c30539 0xafa158c2250561)) (q (w 0xda151c3d90546 0x17403e403780c6 0xbfc294451b80de 0x118416e846c8a53) (w 0xc140fb84b08bcf 0x27c23044b180d6 0x177419645e98136 0xf6418782be8bbb))) (q (q (w 0x8401282b68bd7 0xf6c115852e8043 0xc9412883208a5f 0x17b613f84d484a3) (w 0x15822f7c2cd0631 0x7b42dd456186c6 0x2fc00084368b77 0xde41498398886f)) (q (w 0x76e0ed82488be3 0x12fa058c0b10429 0xfac176421583ba 0x14922f9c403080e) (w 0xb0c19945258b0a 0x2c21b4585816e 0x15fa21bc16b02da 0x46c1c4457f830e))))) (q (q (q (q (w 0x45e08b80468713 0xd3a2fac05302dd 0x34c0bf45f786c2 0x3ae06980ea8bf3) (w 0x12f22fcc1590bf1 0xf5c20c45fb80ca 0xce406583368bfb 0xe1601383848197)) (q (w 0x1ec02f805b0009 0x14840bf40ab8156 0x17fe15581848a43 0x1806069834909e9) (w 0xd26069834902fd 0x1482301c2f10a41 0x34c0f386010bfe 0x16ae01585aa8a43))) (q (q (w 0x10522ffc3df07f5 0x6ac284460583ce 0x18260ad816a8c0f 0x109a305c15f02fd) (w 0x1582213c43d01a2 0x28c103456187b6 0x140606985008c1b 0x113a307c26b09a9)) (q (w 0x184617d806b0976 0x1712142c2d90509 0x3940b545c580d6 0x882072c2050a16) (w 0x163419240118022 0x184e05485a88b1b 0x185614382d5064d 0x111a2dcc2c50b71)))) (q (q (q (w 0x40c07cc1bb01f2 0xd9c14c82408377 0x111e1b185c88483 0x3b22b2c0090ac9) (w 0x5c2004c0090016 0x154a0b8c0bb034e 0x2ec1a0455387ce 0x63c209434182b2)) (q (w 0x40c07345c987ce 0xe2c19a84ce8c2f 0x68c304461986c2 0x186e0c381728c13) (w 0x17da2c8c2c70b21 0x17de1eb83350716 0x3b21a5c0d30695 0xe0c1a5461d8212))) (q (q (w 0xcd41b083368c3f 0x78e0f184408c43 0x105a0dcc42b0371 0xdbc123442b8786) (w 0x52c0fc46238082 0x85a0a5c2130432 0x7440e081f90282 0x13320a0c0b70296)) (q (w 0xe9c0b5414b8762 0x6740d384408383 0xb1c020845c833b 0x1336163862288bb) (w 0x105a311c3830839 0x4b40eb427984f2 0xa4c2f884030746 0xe7a096c3d306f2)))))) (q (q (q (q (q (w 0x4d426c44038726 0x2bc05a846089b3 0x10441c482048be3 0x1896147832e8713) (w 0x6e22aac5550409 0xd3a0dcc1250216 0x7540b94627871e 0x5412f406180c2)) (q (w 0x10420b9c33d0672 0x4cc08a41d58242 0xf5c27f411589fe 0x86c19d425f872a) (w 0xb34176433986ea 0xb7c172824e8c53 0x15560f585548c57 0x1332070c12901c1))) (q (q (w 0x117614c845d04ee 0x133605681bf0431 0x3e20efc1df03c5 0x2f41a04107820e) (w 0xd061c081f883c7 0x4440fc43818836 0x2b427784c90426 0xe341a8411183a6)) (q (w 0xe6c1bd81f883a7 0x18b62a2838b0baa 0x86c127828d0745 0xa3619b83eb029e) (w 0x147a0a7c567029d 0xf0c146451f87a2 0xdcc1e8853d0ace 0x8a40e9428d86d6)))) (q (q (q (w 0xecc04382d283a7 0xd842c54087876e 0x676000819c85a7 0x45a2c5c0bb02d5) (w 0xb04297411784ca 0xa8e18982a284cb 0x74a19cc36b0671 0xd7407541d386ce)) (q (w 0x1176163845c81d7 0x93a1dec0d50779 0x1072145c2910516 0xe6c176812b059a) (w 0x16841b9836b025a 0x14f40eb839303b2 0x95c110412d87d2 0xe4c1cc41d9847a))) (q (q (w 0x4b429e829903ae 0x32a096c37307d2 0x32e19a82d30226 0x82c09a85170745) (w 0x4ae09580fc8227 0xb2a11ec2e908e9 0xa46180829f07ca 0x6c60d081b10881)) (q (w 0x16214fc29f055d 0x142a02cc4230862 0x1082157c1f5019e 0x1162165c30500d6) (w 0x15c00042ed8886 0x12020d8c1b100aa 0xf44169430188a6 0xc06180849c8737))))) (q (q (q (q (w 0x96c11e85dd049d 0xaca11ec19b0352 0x5641aa42b380d6 0x32e1b080ca86ab) (w 0xf9623582870925 0x10860e881f90a49 0x9ec1cf44238b6e 0x167a218c28f0c4a)) (q (w 0xc4412f430b8616 0x113c1d682b084bf 0xdfc12742b180d6 0x62c0a0437f8802) (w 0xeb605b845c8283 0x2602c81bb0011 0x6ee14182db064d 0x132a0a4c14901f9))) (q (q (w 0x564280445987ba 0x85c098854888bb 0x2fa024c0490432 0x66c08940bf8016) (w 0xdcc2d1853d05aa 0xbc4159411387d2 0x85e0f582048263 0x152a026c04d00b1)) (q (w 0xedc15a4059871a 0x132e14d80048927 0x109a255c0a10955 0x2140c84427819e) (w 0xd3c216834c810b 0xfac16f85a0885b 0xa601482388a2f 0x7461bd81d1080d)))) (q (q (q (w 0xdee160830d0af9 0x93a203c3d909fd 0xb9416180b70a6a 0x16042c244ff85be) (w 0x13fc19683090bba 0x124a27fc2c3016e 0xeec27344938762 0xaec16783188777)) (q (w 0x8c426742bb856e 0xac2fb42cf872a 0x6cc2c543198c32 0x133e0d485ba872b) (w 0x131c16285ab0995 0xe6a265c22b07b6 0xb0c198439b86e6 0x1f42dc818c89cf))) (q (q (w 0x139e18784e68a4b 0x6dc09e861d07f5 0xa0c16c83268a5f 0x16611880588a97) (w 0x42e08581050415 0x165a2bec2dd0bb5 0x15f22c5c47d05ba 0x8ac120457d814a)) (q (w 0x168e04e85a88483 0xd5a2d4c05f00f5 0x51c1cb442b8856 0x57c21343978732) (w 0x2b40fd84cc8733 0xe5e1cb83a283f7 0x65c1e782d107e9 0xdac1498582832f)))))))) (q (q (q (q (q (q (q (w 0x39c05c833885a3 0x53a19cc2d1026a 0x1620a3c1470a92 0xdd4310405987b6) (w 0x15cc2da8238829f 0xf3e17f86048473 0x8de30c8319046d 0x9d413884330811)) (q (w 0x9d617f859684e3 0x2c21c0c3d90701 0xc5420340b182ae 0xd8402c43f58722) (w 0xfe40dc840e80b3 0xf7c1dc84c1031e 0x6e616e8598831f 0x1692204c3d909f5))) (q (q (w 0xbdc26a4235846a 0xfa408a841a884f 0x9fe13f82fc822b 0x4e00982610441) (w 0x43e0c9810f0255 0x11d2095c2a707e5 0x16220c9c485035e 0x87c19f41af87aa)) (q (w 0x11a210fc3d50192 0x94c26a4261813a 0x82c10383ff0232 0xe6a08cc58f07c6) (w 0x9761b9862104ba 0x1122153c3a709e9 0x13041fd838904aa 0xf7c1fe82c907be)))) (q (q (q (w 0xbf62a683b904de 0xc8419282d70bd9 0x4141fd433f84a2 0x139a082c1ad040a) (w 0xb041204205816e 0x9c618a82708483 0xd2a096c36b0259 0xb14292438986ba)) (q (w 0xf8e05b85908737 0x10b20a7c21b029d 0xe761ce834f0252 0x48a185c3ef0615) (w 0xfce05b83e3059a 0xd3a1fdc5450ab9 0xf5c1e183f10252 0x17fc08485088253))) (q (q (w 0x86c12741098366 0x86e120805904ca 0x90624c835d08fd 0xb261f082c907f9) (w 0xbb2073c55901cd 0xc7c0e7812504d6 0xcf20e7c3b9081e 0x1312135c363043a)) (q (w 0xd3e1ed833506c6 0xe721b1c0630c35 0xd3406480c303b2 0x1884169833507b6) (w 0xcc20ecc3d506c2 0x124a196c32d04b2 0xec2d440298052 0x91e13b8246873b))))) (q (q (q (q (w 0x6c628481b102dd 0x9de2b083830a8d 0xf8630082230851 0x174a1f8c3b30ae1) (w 0xb142e043ff876e 0x7dc25c440f80e2 0x10b60c385328853 0x11b4224c1e50b45)) (q (w 0x1304046818e88db 0xbe416b82910642 0x63e05984f2811b 0x522148c52b0301) (w 0xedc014414982a2 0x8b401f80aa8053 0xc9a055c2c5056e 0x94c1fc41198232))) (q (q (w 0xf820a8c2d9063e 0x94e0f380d306ba 0x94419281030c1d 0xf3c2ab82f50aa6) (w 0x7b405082090a4e 0x39e06780e68413 0xa3c20e810f073d 0xb9412783110722)) (q (w 0x16841b9853d05be 0x10b4240410f87d2 0x6660cc848085b3 0xb7e14c836707f5) (w 0x1042172c1cd0901 0xa9e0f380d3054e 0x6be19a8361035d 0x8620b0c1610731)))) (q (q (q (w 0x12720e6c1cd028e 0xef409343118962 0x7d408f838701aa 0xf6418985be81ab) (w 0xcc41668332823f 0xdcc0a383a2824f 0xbdc12442cd86c2 0x2340a881ce863f)) (q (w 0xf7c26081b7034a 0x3141b1408d85ba 0x69616e8474818b 0x91a095c12b049d) (w 0x6ac22b41b78532 0x91e179829e839f 0x61214fc1ab0955 0x3920b0c18102c2))) (q (q (w 0xa2c14d40e582b2 0x88c178842a8517 0x4ae0b3812a8537 0xecc24982790051) (w 0xcc405782ee8053 0x59e126824b0652 0x10da0e5c1cb0901 0x115c1d28055003e)) (q (w 0x5640da85cd07fa 0xf7428c401f85ba 0xa2a13cc417073e 0xbfc104426584ca) (w 0xe4c2d884188413 0x93418982388517 0x5960b284808473 0x175216bc2d70641)))))) (q (q (q (q (q (w 0x11d2179c3110682 0xfa42f143298136 0xcc619484b1093a 0xe7a1a0c2f30931) (w 0x9f415581470c3e 0xc841938183057a 0x5641fb833101a6 0xaae16a83410902)) (q (w 0xaf414683d10195 0xfdc1af8241091e 0x140424c40cb88fe 0x125c315828f059a) (w 0x12040ac80cb0556 0x61c0e640cb88fe 0x125c27081230196 0x61c24040cb8402))) (q (q (w 0x15e408081c0830f 0x4060d3810b0416 0x1202085c2710409 0x5d424040c18182) (w 0x5e60bc848082eb 0x12020bbc1770901 0x72424041a7837a 0x5ee0bd8480837b)) (q (w 0x12020e0c3d50901 0x18c240405d80ba 0x7261e9848080c7 0x12020c4c1890901) (w 0x70c240416382c6 0x7160e284808387 0x1202061c0c30901 0x32424040c7818e)))) (q (q (q (w 0x6360b4818c8193 0x1202105c41f0901 0x75c240400d801a 0x5160a2848083af) (w 0x1202138c4df0901 0x5f424042ab876a 0xb3622d848082fb 0x1202198c3bf0901)) (q (w 0x144240410d821a 0xd062e3848080a3 0x1202047c08f0901 0x146c240404b8096) (w 0xde01b848086c7 0x12021c8c57f0901 0x184240414b8296 0x4b6096848080c3))) (q (q (w 0x1202180c1690601 0x5a41cd43938c36 0x87e10f848082d3 0x12020ecc1d90901) (w 0xffc240439987e2 0x7360e684808737 0x1202062c0c50901 0xb0c11c41af835e)) (q (w 0xa641b582448473 0x9ae19a826a874b 0x40f781f30881 0x6fc10784028003) (w 0x95c19d41bf86ea 0x5ea0f9c3750746 0xe420bdc1630386 0xeac29141c3816e))))) (q (q (q (q (w 0xd74247822502fe 0xeb4065420f81a6 0xbcc24a40cb863a 0x134410842578932) (w 0xa36172828c8757 0x6f408b821f008d 0x6415580ad0166 0xe4401d821d0726)) (q (w 0xb6200cc1870192 0x6fc0fd40478166 0x11940ab80b1022f 0x69419285cb04fa) (w 0xce20dfc48f0642 0x153c24c824101a6 0x126a0dfc0e3037e 0xa5c08b421f8846))) (q (q (w 0x119423a81570162 0x87c0df809f0136 0xc4c18a8497049e 0x102426882f1061e) (w 0x105a058c49d07b2 0x45e1ec83ef0626 0x5e201bc0b5006d 0xa1205ac3b10782)) (q (w 0x188c1a540a5814a 0x60a0abc34903ba 0x1772068c0d100d2 0x60e125824d05de) (w 0xc3c10282590b25 0xb14038807a837f 0xbdc21d4205806a 0x87e19383210506)))) (q (q (q (w 0x49609081250a15 0x119a125c09908ed 0xbfc2a9409d813a 0xc0c1838248849b) (w 0x142c00e84bc8493 0xa0e056817c803b 0xf2412782930995 0x15cc2238563062a)) (q (w 0xd9c11582c501be 0xbac14581c681bf 0x12520e3c29306f2 0x11fa065c4ff0196) (w 0x50418842858316 0xab20a0c4ff092a 0x55c1d4849d081a 0x11fc10783890a46))) (q (q (w 0x8941ad81310282 0x13fc24a848f04ae 0x32411040cb8196 0x4ce09981fe8263) (w 0x12620a0c2cb0939 0x18ac1bf41ff8562 0xf441f4851704be 0x7fc06584850282)) (q (w 0x12fa0a0c0cb090a 0x75428541ef83de 0x9fc10f41d583ea 0xcfc13f842683ff) (w 0xe040888628841f 0x62e0c584e28223 0x177a10fc1a50935 0xff2110c2c3016e))))))) (q (q (q (q (q (q (w 0x11fa12bc2d5036a 0x11642d0425f8186 0x32c243810f093e 0x92e174824a8527) (w 0xbc406584870526 0xab609a84fc8527 0x127c0658527090d 0xcba165c19b021e)) (q (w 0xa4e16582950526 0x93c21881490139 0x16841f583ed0526 0xb2c1b980cb090e) (w 0x32c24382cb0496 0x27404a85ce813b 0x43c24f80cb090e 0xe7c1c18410813b))) (q (q (w 0xa3c04c81ed055a 0xba431583dd08ee 0x127c04e84d30a7a 0x32c243810f06e6) (w 0x27607b847e8133 0x3de187810d0835 0x7dc1af852f02c1 0x1194247847507be)) (q (w 0x2d40e580f7093a 0xb4007800d0732 0x1f4041849b00ca 0xb0c0e1803708fe) (w 0x125c11080b702fa 0x12540c3800700c6 0x2dc1b18004806f 0x5da041c2c3030e)))) (q (q (q (w 0x20c24b40b58382 0x132201bc037092a 0x20e172833104c6 0x3de0cc820d0ae9) (w 0x5d2041c1c90105 0x3b41db83cd0172 0xcc03b847f046a 0x11f2086c071005a)) (q (w 0x98c2a0410f895e 0x5260cc85e50666 0xee4075810d094d 0x436019847f005a) (w 0x4d408683530a75 0xe14109821903ba 0x93c0a4847f004a 0xbc4184830f061a))) (q (q (w 0x1c404080330042 0xb0c207849b0b0e 0x125c0c380b709fe 0x127201bc495006e) (w 0x87c193410d896e 0xef41c5846a8293 0x1114178844104f2 0x11840ff855b0642)) (q (w 0x52413e82870bce 0x5261ec813507ee 0xc9c1908281063d 0x29622182dd014a) (w 0x4f409c82dd088a 0x2cc0a4846308e6 0x43416c8095015a 0x2b416c413d88fe))))) (q (q (q (q (w 0x111409c80a48293 0x6942ad847b08d6 0xe4c1cc80f6814b 0x29406980e90172) (w 0xf6423f818701be 0x1d416c80950292 0x4f401f802d05b2 0xfe01b8495021a)) (q (w 0x1426384b7094d 0x140448050814b 0x1d408f8393034e 0x2940a482d900e6) (w 0x1ce01d82c5006a 0x1740b281c102f1 0x22605c818700eb 0x6f40d284c10161))) (q (q (w 0x61c006819b0396 0x340448004801b 0x3623f802d01da 0x8415f80770735) (w 0xc841f282f107b6 0x940178071064e 0x136c0e58392804b 0x6942f4802480ef)) (q (w 0x1cc0c3800d005e 0x3b405c807701d6 0x125401f802d08fe 0xdd4008400d806e) (w 0x70419a82d3067a 0x12008c3590a76 0x5940bc4025898e 0x1d4002403f80ba)))) (q (q (q (w 0x61c008803b006a 0x94120401188fe 0x1ce008800f006a 0x594152819700a1) (w 0x14fc0218005008e 0x14ec0e0833507b6 0xd64008800f00e6 0xfdc23f8495001a)) (q (w 0x3e0de80c4801b 0x125416280630031 0x1254038806f000a 0x135c21282b68023) (w 0x17a4031805d034a 0x82c008818f00fe 0xdc24a8187058a 0x9d424e4011801a))) (q (q (w 0x15f423280b305b2 0x136c0d284dd091e 0xc9a00cc011006e 0x10e04a80b30ade) (w 0x1425b800f0161 0x10c03c806f00e2 0x13c002400f830e 0x1dc03c80c900e2)) (q (w 0xb5410f808f015a 0x11fc0c3848f001e 0x34008801907ee 0xa0a006c037092a) (w 0x150a007c18709b6 0x17cc10882590266 0x51c1b9856709a6 0xdc18e8187001e)))))) (q (q (q (q (q (w 0x3424d82e50392 0xfa40418110801f 0x126c0e4800f0662 0xc7424a8187001a) (w 0x17a4190400d806e 0x341b6818a801f 0xb32008c00d0186 0xcc0c3800500ba)) (q (w 0x3600680110072 0x461d983c702ed 0x84200cc1870169 0x31c0fc80fd0796) (w 0xe4c0c380110296 0x3a008c01902c6 0x3e1fb8497043e 0x3200cc2fb092d))) (q (q (w 0x12c425140378962 0xdc24e404f801a 0x60c18d40118022 0x18e16c849c80a3) (w 0x1ce00680b70962 0x11c2ca82f1001d 0x6f40e5819903f2 0x1cc00882e50936)) (q (w 0x11e404b8468801f 0xee42c540758bd2 0x51402781dd0a52 0x72c00682a9030e) (w 0x1cc00882e50936 0x11f203bc0b3001e 0xaa429480370ada 0xb9424d81cb001a)))) (q (q (q (w 0x1dc03a800f009e 0x3e00881cb00e6 0x130c1f183f300a1 0x1ac18284b5091e) (w 0xc7426d82a90816 0x3c00680cb016e 0x126a008c0b700c6 0xde24b828d0372)) (q (w 0x44007800d09ba 0xb9415e84c8809f 0xb62028c1c10936 0x137402882dd0086) (w 0x13c2478011092e 0x172c2324043801e 0x23424d81cd0166 0x804021849d05f2))) (q (q (w 0x13c24784dd030e 0x34008800f092e 0xce019847e8023 0x119402385310939) (w 0x126c03984970afa 0x3426e848f05e6 0x10e00780110932 0x1264021844d006d)) (q (w 0x3c00684dd0682 0xa542c2400d8022 0x1174006400f85ce 0xde079847e8023) (w 0x1452021c4ed08fd 0x18641c582370a8a 0xf0c2cf404786c2 0x1472027c315059e))))) (q (q (q (q (w 0x42a028c41909b2 0x2c02640638586 0x13625e801d0017 0x13a2039c0a104c1) (w 0xb5a03bc29906d6 0xdbc23f407f8592 0x22616181be8107 0x8e2046c3d104b9)) (q (w 0xec4014408f87b2 0x25e1ef85548053 0x11fa052c14d08fd 0x54c23f40b58182) (w 0x3061b6847e8173 0x11fa061c36508fd 0x55423f40c586d2 0x3260a1847e818f))) (q (q (w 0x11fa06fc0ef08fd 0x10423f403d807a 0xe601c847e8083 0x11fa06cc0d908fd) (w 0x37423f40db81b6 0x3a60c4847e81bb 0x11fa075c0f108fd 0x38c0c640ef81ea)) (q (w 0x3c614281fa81c7 0x3ce16280410485 0x46207ac12f0a0d 0xc8419382690592) (w 0x42e0a0849681ef 0x30a086c0cd0b89 0xf0c1a683570a0e 0x3f2088c59f0716)))) (q (q (q (w 0x91208cc0a50192 0x5b2097c0410106 0x68c0ad8609017e 0x90a05fc4350872) (w 0x3741a84133843a 0x31c0394139845e 0x4f6033819c80e7 0xda0a1c60304a5)) (q (w 0x1e2070c09d01c2 0x77c3054079807a 0x15320a2c13b0ad6 0x13ba0a3c1eb070e) (w 0x10820a4c0b9050a 0x15940b7414b87b2 0xa2a000c001017a 0x174420081d704b2))) (q (q (w 0x5360e483e906f2 0xb8c0fe80870229 0xa8a043c3d90626 0x4e208fc11f047e) (w 0x27209cc0830716 0x36401180fd016a 0x30c06d86268047 0x3660698346816b)) (q (w 0xcdc28f85e1002d 0x16840ca83c30232 0x3041e8837309a6 0x32e0658484802f) (w 0xe8a06dc37303b1 0x2960608377014a 0xcea08cc28f02cd 0x11420a9c0c104be))))))))) (q (q (q (q (q (q (q (w 0x144c094415586c2 0x175a094c38b0aba 0x23c1274161850a 0x17aa031c08900c6) (w 0x88c1c180650866 0x34c0ab80d9030a 0x8c0754089861e 0x1474147824e8047)) (q (w 0xc2c06180b90aba 0x9c2f540eb8716 0x10cc1eb811106ae 0xc3c2cf83c30716) (w 0xa541be839e804f 0x9e0138231049e 0x446254850f0949 0x14d429b800f049d))) (q (q (w 0x98c127400f816e 0xb041bd81270666 0x55e01c8004824f 0xad203cc05300f1) (w 0x10741e285ad0af6 0x2720b2c3d90836 0x93a0b3c0c7007a 0x3040894045808a)) (q (w 0x31c01e80448227 0x29c2328475010e 0xfd408980950152 0x8c0ab809c808b) (w 0x136c030817b0192 0x3a40e0803f0182 0x64c07b406184be 0x28403080a9834a)))) (q (q (q (w 0x116022849b053e 0x11407bc6110929 0x18aa022c497090a 0x93a089c1150ad2) (w 0x23c08c80af065a 0xe82047c30f0586 0x97c0f9824f051e 0xc3c08941158182)) (q (w 0x183423a411387b2 0x44c24d808f0326 0xa40b2846503ba 0x11418782c3053a) (w 0xa415884948053 0xa6242848f0932 0x89c03480d70965 0x74430a8464808b))) (q (q (w 0x52c10c83ab0166 0x1540ed40698816 0x6d42d3807f00ae 0x9fc0dd80690936) (w 0x3c423a809b008a 0xa405c835b050a 0x3424b848f0932 0x11601480630052)) (q (w 0x123c11280190565 0x1560228499092a 0x125405c821502c1 0x34022802900aa) (w 0x71c12740298052 0xf641f483f5010e 0x6ac0d4849b08ea 0x16f40b44045890a))))) (q (q (q (q (w 0x5b402984850b36 0x116014804502b2 0x121423a80a70151 0x15e225849480ab) (w 0x126a022c045090a 0x4b4030806380aa 0x1a60228029092e 0x97c01b802b01c1)) (q (w 0x1a414c82c7025e 0x3a401480410106 0x17ec08f402b808a 0x102420d80a503ba) (w 0xb44127831307de 0xf6404180b90aa2 0x43201bc02b0052 0x10414280ef0032))) (q (q (w 0xa40418037092a 0xe9200cc02b0172 0x10416380b7036e 0xa400c80378106) (w 0x66015800d0056 0x314079821d0049 0xa61a780dd0456 0x93c28e807300a1)) (q (w 0xae1f483f5022e 0xf0c09482cf0b01 0x116185830f0b3e 0xe2c08b804f049d) (w 0x53408b824e809f 0x58c0bc405187ea 0x70405a817301fa 0x30c19a81af04be)))) (q (q (q (w 0x3f4095800480d3 0x53c13580b50b3a 0xcd40d7825f0382 0x1ce09c80c307ae) (w 0xe2c061851d009d 0x37c034404f8172 0xf5c2fb811500e6 0x79402640698616)) (q (w 0x22c24d81cf0c0e 0x30c1c5802b00c6 0x13c242849707ae 0x113c24a402b8032) (w 0x11d2026c1590056 0x18b4078849b003e 0x125c02684850172 0xac24a80190186))) (q (q (w 0x30c0228056803f 0x6400f80eb090a 0x13c02a8061003f 0x126c0618045092e) (w 0xf5c00f838b00a2 0x1a424b80f70032 0x1212015c019003e 0x7c0158045801a)) (q (w 0x12f409e80e4803f 0x34429681e5019e 0x152c107402b82b2 0x56407381b0809b) (w 0x34c0338000809f 0x56406885f906aa 0x17dc18c80f48003 0x15e0ac839480ab)))))) (q (q (q (q (q (w 0x3941bc82030b19 0x45c0ee82f1049e 0xfd42ea8051080e 0x1a61c583d7026a) (w 0x93c1f783130bb1 0x16402a81d906ea 0xc2c01340598716 0xc3c20480fb0716)) (q (w 0xe0c0ee80d8804f 0x132039c4070a0a 0x123c21780a1026e 0xe9c0af80ab020a) (w 0x6140bf846500ca 0x126c06981e50c26 0x80400f807300c6 0xa24107849a80c7))) (q (q (w 0xe0c136815f00a2 0x5fc1928251087e 0x4ec0a280d90692 0x284296813f026e) (w 0x18c178842f03ca 0x125c00f80d307b2 0x14624b80f70932 0x7a402685c3091d)) (q (w 0x2840f08101040e 0x13624b81ab00a2 0x126a031c069085d 0x14424b8063009a) (w 0x13624b80f7003e 0x7c02880590929 0x13624b8611009a 0x1252028c155049d)))) (q (q (q (w 0x34c0f284eb0112 0xa4202cc01f009a 0x1ac06684bb0536 0xa7424a84eb089e) (w 0x1340f2844908ca 0x12641c583d7003e 0x170c07b404d80b2 0xd7424c835f091e)) (q (w 0x14202cc01f009a 0x125a028c38b0616 0x1864114805100b2 0xd741af8499091e) (w 0x32026c01f009a 0x2c407f835d0002 0x134242801f0816 0x134008848480a3))) (q (q (w 0x12640288495003e 0x7c02a841c8023 0xa5c23240518716 0xdf4247839f0b96) (w 0xbc418a824f0a9e 0x1441c581170a8a 0x125c00f840b0162 0x14602684850022)) (q (w 0x91c08e826709a9 0x12fc0f785c5062e 0x15c0a882f100d6 0x126c17883dd07de) (w 0x8542ea855f0bfa 0x7c0268485001a 0x1254008838b092e 0x9c023401f80a2))))) (q (q (q (q (w 0x7c00882df0a8a 0x2008c04d090a 0xbfc24e401f80ae 0x11e008849c804f) (w 0x1360b7810708ad 0x12140a484af0935 0x14602382ff0412 0x9a024c0b30091)) (q (w 0x133c23a40278022 0x12202ac011093a 0x31c02a8485050a 0x9f41438465007a) (w 0x13c424d8027064a 0x14423a8011093a 0x49420a4027891e 0x19403c403d83ea))) (q (q (w 0x27c214804d08ca 0xf42a98095095e 0x28417f8485050a 0x4424e808b004e) (w 0xbb2013c0270652 0xb0c007403d8236 0x68c0d9843c801f 0x14611582648093)) (q (w 0x57202ac2c30465 0x24c0c84057812e 0x68c0ad855303e2 0x32c24d405987be) (w 0x5e046801680c7 0x125a034c0110945 0x4423e406380c6 0xd7410d848a80d7)))) (q (q (q (w 0x15e0d5805680e7 0x153405f830700d9 0x4240ea81f7095e 0x5c24d406d87be) (w 0x127424a802900da 0x5e24b80110932 0x1e600b80110601 0x2e0b5800b02d9)) (q (w 0x13da036c34300d9 0xbd416d827f0242 0x151c13a809b0a16 0x1fe03c849103ee) (w 0x1214041c2090939 0xd0c03c80878022 0xa601480268113 0x1fa036c06d008d))) (q (q (w 0x126c0a4847508a6 0x11c1a1808900da 0x2e428880ee80db 0x1040628047050a) (w 0x1e4014806d0112 0x6424e40298686 0x6624a84b10052 0x92402c81050885)) (q (w 0x6ac1ef81ed0a4e 0x130412a81ed0772 0xa61ef81ab0af2 0x8f202cc0110105) (w 0xb0c057800b0a2e 0x126c0ac8475092e 0x7404385b308be 0x11c242801903ce))))))) (q (q (q (q (q (q (w 0x5c0a3802880db 0x21c24280190552 0xa6008849d00da 0x7dc28580cd0085) (w 0xa40138041050a 0x8040314027808e 0x101415080488083 0xc0c1a28067075e)) (q (w 0x142c0c0801d060e 0xaa40fb84af0a9a 0x641ef815901aa 0x6415480170082) (w 0xde01b84968083 0x5c020835b091d 0x127401b80190552 0x5e0148011004e))) (q (q (w 0x85a00cc087092d 0x5c40ae8017026e 0x1c0154027802e 0x1f42c3806f000a) (w 0x2bc161801701c6 0x11b400b40078032 0x84184824f04b6 0xb0c0718081005e)) (q (w 0x66c0388055015e 0x1400d8057004e 0x16c02f801702e2 0x6e00c800700a6) (w 0x204224802f08dd 0xb0c008801701c6 0x140388019015e 0x6c003805b00be)))) (q (q (q (w 0x2f42fa807c800f 0x7b42d1802b0be2 0x7b42fd801708be 0x64161801701c6) (w 0x6c256806a8037 0x17240f14007800e 0xae422b816f05e2 0x122c03e853900a6)) (q (w 0x6042fc806500ce 0x38c0ac81f701a2 0x1c24680190586 0xc7427280170022) (w 0x21200cc0070032 0x19c0f183e70342 0x7dc0688181009e 0x123400dc01702b2))) (q (q (w 0x1c00c84710022 0x8601d80248033 0x1262012c0510049 0x9dc246402786ba) (w 0x12241ae848b0022 0x641af848300e6 0x87a003c007002e 0x6603a83230b42)) (q (w 0xa6008857708dd 0xabc0b784b7020d 0x14c014824d08ae 0x6404580ad040a) (w 0xbc41dd80070402 0x17bc13e8031002e 0xd41b5824504e6 0x8b403882b70022))))) (q (q (q (q (w 0x143c2504019858a 0x64014c01700d2 0x2ec30b85088033 0x600b800101a6) (w 0x1ec081802d01d9 0x14284805b01f2 0x19c056839d03c6 0x10a423d801d00ca)) (q (w 0x12dc00d81f7055e 0x425382ff049a 0x1c10080290032 0x600b8011058a) (w 0xae415d827b0ac1 0xf6c162800300e2 0xd9c09940038456 0x8426380050456))) (q (q (w 0x400882c50006 0x48c12b810e8003 0x4400783e305e2 0xf7c0038001016e) (w 0x13fc00b80110222 0x129a00cc0070002 0x440888019003e 0x1c00084ff002e)) (q (w 0x9c000c0010436 0x840994019802e 0x131c1158003000a 0xd6416280110032) (w 0x113401240038002 0xa641868127072e 0xc16280b707c6 0x1c008800106b2)))) (q (q (q (w 0x19c004800a8003 0x12dc126804d097a 0x56400d81f701a2 0x80424e8017055e) (w 0x11d2001c011000e 0x4424e801b001e 0xe0018497000e 0xc1af8001091d)) (q (w 0x12742298495002e 0xbc412940018022 0x79c06981428007 0x40e28566800f) (w 0x8c02e80048013 0x75c0e280150192 0x147c0a982710556 0x4060825f06e6))) (q (q (w 0x1401c80e08017 0x79c00183b8800b 0x16400080448007 0x12541618002801f) (w 0x18424d835d0a42 0x3424280470096 0x16bc23240038002 0x64c04e8135018e)) (q (w 0xfc002849b0066 0x97c06080e90016 0x3424283430382 0x3c24b800308ea) (w 0x79c22a40058002 0x26416180068023 0x126c03b848f0216 0x1415383830022)))))) (q (q (q (w 0x125c023800308ea 0x40068485001e 0x28c0b384648007 0x126c23a8193040e) (w 0x97c074800b00c2 0x16000800d090a 0x1dc04c8141091d 0x2407e838f01b6)) (q (w 0x1e00081af0936 0xa6419582f10825 0x12140f3848f0986 0x2bc02383df001a) (w 0x13e2004c001092e 0xbb404880cf0026 0x66c0cf81ad007a 0x153417e83b904de))) (q (q (w 0x704004823b06be 0x34242804703ce 0x2bc24c8361066a 0x426d800f092e) (w 0x74c28185068013 0x2e1c6828f089a 0xdc416981310c41 0xb84127800b0a1a)) (q (w 0x70400482d505ce 0xd84023800f092e 0xbf2004c0010932 0x1400380090326) (w 0xc0f3849906c2 0x125c0068485008e 0x1001e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569887 : (runProg 5 (evenMask 217) (s2569887,get4 s2569887 0) p2569887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h42 h44 h58 h59 h60 h64 h76 h91 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2569887 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1606,(R Z3205 u128 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z616 76),Z2020,(R (R Z4039 u42 42) u106 106),(R u76 Z616 76)⟩,⟨(R u21 Z1077 21),Z2394,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u114 Z2797 114),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1760 u97 97) u106 106),Z3263,(R u65 Z116 65)⟩,⟨(R u15 Z787 15),(R (R Z2086 u33 33) u42 42),Z4134,(R u15 Z787 15)⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1506,(R (R u120 Z2910 120) u128 128),Z1506,Z1506⟩⟩,⟨⟨(R u76 Z187 76),Z1865,Z3524,(R u76 Z187 76)⟩,⟨Z920,Z2254,Z920,Z920⟩,⟨Z1213,(R u114 Z2593 114),Z1213,Z1213⟩,⟨Z1530,(R u121 Z2938 121),Z1530,Z1530⟩⟩,⟨⟨(R u76 Z497 76),(R u101 Z1938 101),Z3896,(R u76 Z497 76)⟩,⟨(R (R Z988 u81 81) u91 91),Z2359,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u120 (R u114 Z2674 114) 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u15 Z1556 15),(R u57 Z3111 57),(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3210 u128 128),(R u1 Z37 1)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z2034 u56 56),Z4070,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),Z2409,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u76 Z1434 76),(R (R Z2829 u53 53) u56 56),(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩,⟨⟨(R u65 Z129 65),Z1797,Z3322,(R u65 Z129 65)⟩,⟨Z797,Z2170,Z4167,Z797⟩,⟨(R u85 Z1156 85),(R Z2482 u128 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1512,(R u57 Z2926 57),Z1512,Z1512⟩⟩,⟨⟨Z404,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3663,Z404⟩,⟨(R u114 Z929 114),(R u37 Z2278 37),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R u120 Z1218 120),(R (R Z2618 u59 59) u179 179),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1537,(R u121 Z2942 121),Z1537,Z1537⟩⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1960 37),Z3909,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2371,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,Z2683,Z1288,Z1288⟩,⟨(R u15 Z1561 15),(R u121 Z3132 121),(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1654 u128 128),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨Z723,Z2048,Z4104,Z723⟩,⟨(R u85 Z1106 85),Z2416,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1470 u157 157),(R u120 Z2840 120),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z174,Z1808,Z3412,Z174⟩,⟨Z817,(R (R (R Z2194 u44 44) u59 59) u171 171),Z817,Z817⟩,⟨(R u85 Z1169 85),(R Z2486 u128 128),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1517,(R u121 Z2930 121),Z1517,Z1517⟩⟩,⟨⟨Z455,(R u37 Z1907 37),Z3701,Z455⟩,⟨(R u27 Z944 27),(R u101 Z2322 101),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u120 Z1224 120),Z2643,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1541,(R u121 (R u114 Z2977 114) 121),Z1541,Z1541⟩⟩,⟨⟨(R u76 Z547 76),(R u101 Z1985 101),Z3946,(R u76 Z547 76)⟩,⟨Z1037,Z2382,Z1037,Z1037⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2753,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u15 Z1569 15),(R u121 Z3144 121),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩⟩,⟨⟨⟨Z87,(R Z1658 u128 128),(R Z3259 u128 128),Z87⟩,⟨(R u15 Z780 15),(R u120 Z2054 120),(R (R Z4117 u42 42) u106 106),(R u15 Z780 15)⟩,⟨(R u21 Z1131 21),(R Z2432 u79 79),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u85 Z1493 85),(R (R u120 Z2906 120) u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1814 u97 97),Z3517,(R u76 Z181 76)⟩,⟨Z883,Z2219,Z883,Z883⟩,⟨Z1188,(R u114 Z2589 114),Z1188,Z1188⟩,⟨Z1521,(R u121 Z2934 121),Z1521,Z1521⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R u101 Z1933 101),Z3825,(R (R Z481 u12 12) u42 42)⟩,⟨Z968,Z2343,Z968,Z968⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2647,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1545,(R u121 Z3037 121),Z1545,Z1545⟩⟩,⟨⟨(R u76 Z612 76),(R u101 Z1996 101),Z3952,(R u76 Z612 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2388,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1338,(R u120 Z2793 120),Z1338,Z1338⟩,⟨Z1583,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1583,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1620,(R Z3206 u128 128),(R u65 Z19 65)⟩,⟨(R u76 Z617 76),Z2022,Z4067,(R u76 Z617 76)⟩,⟨(R u21 Z1078 21),(R u15 Z2398 15),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2806,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z117 65),Z1765,Z3317,(R u65 Z117 65)⟩,⟨Z791,(R u121 Z2102 121),Z4140,Z791⟩,⟨(R u21 Z1143 21),(R (R Z2459 u64 64) u176 176),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1507,(R (R u120 Z2911 120) u128 128),Z1507,Z1507⟩⟩,⟨⟨Z190,Z1868,Z3525,Z190⟩,⟨(R u114 Z924 114),(R u76 Z2256 76),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u120 Z1215 120),Z2594,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1532,(R u121 Z2939 121),Z1532,Z1532⟩⟩,⟨⟨(R u76 Z499 76),(R u101 Z1939 101),Z3906,(R u76 Z499 76)⟩,⟨Z989,Z2365,Z989,Z989⟩,⟨(R u121 Z1268 121),(R u114 Z2676 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u27 Z1558 27),(R u57 Z3112 57),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3211,(R u1 Z43 1)⟩,⟨Z671,Z2042,Z4072,Z671⟩,⟨(R u21 Z1085 21),Z2411,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u76 Z1437 76),(R u120 Z2837 120),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨(R u65 Z130 65),Z1799,Z3325,(R u65 Z130 65)⟩,⟨(R u76 Z814 76),Z2188,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R u85 Z1157 85),Z2483,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1513,(R u57 Z2927 57),Z1513,Z1513⟩⟩,⟨⟨Z405,(R u101 Z1889 101),Z3668,Z405⟩,⟨(R Z930 u81 81),(R Z2299 u173 173),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1219,(R (R Z2619 u59 59) u179 179),Z1219,Z1219⟩,⟨Z1538,(R u121 Z2943 121),Z1538,Z1538⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1961 37),Z3911,(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2375,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 (R u114 Z2685 114) 120),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1562,(R u121 Z3137 121),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1655 u128 128),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z68 65)⟩,⟨(R u15 Z728 15),(R u120 Z2049 120),Z4107,(R u15 Z728 15)⟩,⟨(R u85 Z1107 85),Z2420,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R u120 Z2841 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1809,Z3488,(R u76 Z175 76)⟩,⟨(R u76 Z820 76),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u85 Z1170 85),(R Z2487 u128 128),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1518,(R u121 Z2931 121),Z1518,Z1518⟩⟩,⟨⟨Z459,(R u37 Z1908 37),Z3756,Z459⟩,⟨(R u27 Z945 27),Z2325,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u120 Z1226 120),Z2644,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1542,(R u121 Z2979 121),Z1542,Z1542⟩⟩,⟨⟨(R u76 Z596 76),(R u101 Z1986 101),Z3949,(R u76 Z596 76)⟩,⟨Z1039,Z2383,Z1039,Z1039⟩,⟨Z1335,(R u120 (R u114 Z2790 114) 120),Z1335,Z1335⟩,⟨(R u27 (R u15 Z1570 15) 27),(R u121 Z3150 121),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩⟩⟩,⟨⟨⟨Z88,(R u114 Z1750 114),(R Z3260 u128 128),Z88⟩,⟨(R u15 Z781 15),(R u120 Z2056 120),(R (R Z4122 u42 42) u106 106),(R u15 Z781 15)⟩,⟨(R u21 Z1133 21),(R Z2434 u79 79),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1500,(R (R u120 Z2907 120) u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u76 Z182 76),Z1818,Z3519,(R u76 Z182 76)⟩,⟨Z894,Z2220,Z894,Z894⟩,⟨Z1193,(R u114 Z2590 114),Z1193,Z1193⟩,⟨Z1524,(R u121 Z2935 121),Z1524,Z1524⟩⟩,⟨⟨(R u76 Z486 76),(R u101 Z1934 101),Z3854,(R u76 Z486 76)⟩,⟨Z969,Z2344,Z969,Z969⟩,⟨(R u57 Z1242 57),(R u60 Z2655 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1546,(R u121 Z3039 121),Z1546,Z1546⟩⟩,⟨⟨(R u76 Z613 76),(R u101 Z1998 101),Z3954,(R u76 Z613 76)⟩,⟨(R u85 Z1060 85),(R u15 Z2389 15),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1339,(R u120 Z2794 120),Z1339,Z1339⟩,⟨Z1588,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1588,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z3207 u128 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u15 Z621 15),Z2026,(R (R Z4068 u42 42) u106 106),(R u15 Z621 15)⟩,⟨(R u21 Z1080 21),(R u15 Z2401 15),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2823,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z118 65),Z1773,Z3318,(R u65 Z118 65)⟩,⟨Z792,(R u121 Z2106 121),Z4152,Z792⟩,⟨(R u21 Z1144 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1510,(R u57 Z2924 57),Z1510,Z1510⟩⟩,⟨⟨Z288,Z1869,Z3598,Z288⟩,⟨Z926,(R u76 Z2258 76),Z926,Z926⟩,⟨Z1216,Z2607,Z1216,Z1216⟩,⟨Z1533,(R u121 Z2940 121),Z1533,Z1533⟩⟩,⟨⟨Z512,(R u101 Z1941 101),(R (R Z3907 u42 42) u106 106),Z512⟩,⟨Z990,Z2369,Z990,Z990⟩,⟨(R u121 Z1271 121),(R u114 Z2677 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u27 (R u15 Z1559 15) 27),(R u57 Z3117 57),(R u27 (R u15 Z1559 15) 27),(R u27 (R u15 Z1559 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1635,Z3231,(R u65 Z63 65)⟩,⟨Z674,(R u120 Z2043 120),Z4078,Z674⟩,⟨(R u85 Z1103 85),Z2413,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1442 u91 91) u124 124),(R u120 Z2838 120),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨Z141,Z1800,Z3327,Z141⟩,⟨(R u76 Z815 76),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨(R u85 Z1159 85),(R Z2484 u128 128),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1515,(R u57 Z2928 57),Z1515,Z1515⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1895 101),Z3670,(R u1 Z408 1)⟩,⟨Z936,(R u101 Z2304 101),Z936,Z936⟩,⟨(R u120 Z1221 120),Z2641,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1539,(R u121 Z2944 121),Z1539,Z1539⟩⟩,⟨⟨(R u27 Z532 27),(R u37 Z1970 37),Z3916,(R u27 Z532 27)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2377 u106 106),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 (R u114 Z2686 114) 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u15 Z1563 15),(R u121 Z3138 121),(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1656 u128 128),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z70 65)⟩,⟨Z777,(R u120 Z2051 120),(R (R Z4114 u42 42) u106 106),Z777⟩,⟨(R u85 Z1111 85),Z2425,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1482 85),Z2849,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1811,Z3489,(R u76 Z176 76)⟩,⟨(R u76 Z821 76),Z2217,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1182,(R u121 (R u114 Z2516 114) 121),Z1182,Z1182⟩,⟨Z1519,(R u121 Z2932 121),Z1519,Z1519⟩⟩,⟨⟨Z465,(R u37 Z1913 37),Z3820,Z465⟩,⟨(R u27 Z954 27),Z2329,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u120 Z1227 120),Z2645,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1543,(R u121 (R u114 Z2981 114) 121),Z1543,Z1543⟩⟩,⟨⟨(R u76 Z602 76),(R u101 Z1987 101),(R (R Z3950 u42 42) u106 106),(R u76 Z602 76)⟩,⟨Z1040,Z2385,Z1040,Z1040⟩,⟨Z1336,(R u120 (R u114 Z2791 114) 120),Z1336,Z1336⟩,⟨(R u27 Z1571 27),(R Z3155 u117 117),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u114 Z1754 114),(R Z3261 u128 128),(R u1 Z102 1)⟩,⟨(R u15 Z785 15),(R u120 Z2057 120),(R (R Z4123 u42 42) u106 106),(R u15 Z785 15)⟩,⟨(R u21 Z1140 21),Z2435,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1501,(R u120 Z2908 120),Z1501,Z1501⟩⟩,⟨⟨(R u76 Z184 76),Z1845,Z3521,(R u76 Z184 76)⟩,⟨Z897,Z2221,Z897,Z897⟩,⟨Z1194,(R u114 Z2591 114),Z1194,Z1194⟩,⟨Z1527,(R u121 Z2936 121),Z1527,Z1527⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1936 101),Z3866,(R u76 Z488 76)⟩,⟨Z972,Z2345,Z972,Z972⟩,⟨(R u57 Z1245 57),(R u60 Z2656 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1553,Z3105,Z1553,Z1553⟩⟩,⟨⟨(R u76 Z614 76),Z2011,Z3960,(R u76 Z614 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u15 Z2391 15),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1340,(R u120 Z2795 120),Z1340,Z1340⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z3208 u128 128),Z35⟩,⟨Z654,Z2029,Z4069,Z654⟩,⟨(R u21 Z1081 21),(R u15 Z2402 15),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u76 Z1432 76),Z2824,(R u76 Z1432 76),(R u76 Z1432 76)⟩⟩,⟨⟨(R u65 Z128 65),Z1775,Z3321,(R u65 Z128 65)⟩,⟨Z793,(R u121 Z2109 121),Z4153,Z793⟩,⟨(R Z1154 u151 151),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1511,(R u57 Z2925 57),Z1511,Z1511⟩⟩,⟨⟨(R Z297 u69 69),Z1870,Z3602,(R Z297 u69 69)⟩,⟨(R u114 Z927 114),(R u76 Z2267 76),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u120 Z1217 120),(R (R Z2616 u59 59) u179 179),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1536,(R u121 Z2941 121),Z1536,Z1536⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z1958,Z3908,(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2370,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),(R u120 Z2679 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u27 Z1560 27),(R u57 Z3118 57),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1643,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z64 65)⟩,⟨Z720,(R u120 Z2045 120),(R (R Z4103 u42 42) u106 106),Z720⟩,⟨(R u85 Z1104 85),Z2414,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u21 Z1449 21),(R u120 Z2839 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1801,Z3328,(R u76 Z172 76)⟩,⟨(R u76 Z816 76),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨(R u85 Z1166 85),(R Z2485 u128 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1516,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z443 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3694,(R u65 Z443 65)⟩,⟨(R u27 Z941 27),(R u101 Z2313 101),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u120 Z1223 120),Z2642,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1540,(R u121 Z2945 121),Z1540,Z1540⟩⟩,⟨⟨(R u76 Z542 76),(R u37 Z1972 37),Z3917,(R u76 Z542 76)⟩,⟨Z1020,(R Z2380 u106 106),Z1020,Z1020⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2692 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R u121 Z3143 121),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1657 u128 128),(R Z3258 u128 128),(R u65 Z71 65)⟩,⟨(R u15 Z779 15),(R u120 Z2053 120),(R (R Z4115 u42 42) u106 106),(R u15 Z779 15)⟩,⟨(R u85 Z1112 85),(R Z2430 u79 79),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u85 Z1490 85),(R Z2858 u117 117),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1813 u97 97),Z3495,(R u76 Z178 76)⟩,⟨(R u76 Z822 76),Z2218,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1187,(R u114 Z2588 114),Z1187,Z1187⟩,⟨Z1520,(R u121 Z2933 121),Z1520,Z1520⟩⟩,⟨⟨Z476,(R u101 Z1932 101),Z3823,Z476⟩,⟨(R u27 Z956 27),Z2332,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u120 Z1228 120),Z2646,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1544,(R u121 Z3036 121),Z1544,Z1544⟩⟩,⟨⟨(R u76 Z606 76),(R u101 Z1995 101),Z3951,(R u76 Z606 76)⟩,⟨Z1041,(R u15 Z2386 15),Z1041,Z1041⟩,⟨Z1337,(R u120 (R u114 Z2792 114) 120),Z1337,Z1337⟩,⟨(R u27 (R u15 Z1572 15) 27),Z3158,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u114 Z1757 114),(R Z3262 u128 128),(R u1 Z104 1)⟩,⟨(R u15 Z786 15),(R u57 Z2076 57),Z4132,(R u15 Z786 15)⟩,⟨(R u21 Z1141 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1504,(R (R u120 Z2909 120) u128 128),Z1504,Z1504⟩⟩,⟨⟨(R u76 Z185 76),Z1849,Z3522,(R u76 Z185 76)⟩,⟨(R (R Z906 u17 17) u50 50),Z2222,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1199,(R u114 Z2592 114),Z1199,Z1199⟩,⟨Z1529,(R u121 Z2937 121),Z1529,Z1529⟩⟩,⟨⟨(R u76 Z496 76),(R u101 Z1937 101),Z3868,(R u76 Z496 76)⟩,⟨(R (R Z983 u81 81) u91 91),Z2358,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u60 Z2667 60),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u27 Z1554 27),(R u57 Z3106 57),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u76 Z615 76),Z2016,(R (R Z4023 u42 42) u106 106),(R u76 Z615 76)⟩,⟨Z1076,(R u15 Z2392 15),Z1076,Z1076⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u114 Z2796 114),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569887 ok2569887)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 15302156388) (lf 141841429446660) (lf 141841429446660)) (lf 12550840499) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 114910844559503) (lf 1925187) (lf 114910844559503) (lf 114910844559503)) (lf 139100905971885) (lf 1843297) (lf 3244303)) (node (lf 10805797007) (lf 5436399685) (lf 136905372803241) (lf 3342663)) (node (lf 1532079) (lf 7583965261) (lf 8892402629997261095088) (lf 3539313))) (node (node (node (lf 4630683653) (lf 1753256) (lf 4630683653) (lf 4630683653)) (lf 12148056213) (lf 53332555767885) (lf 17114816735)) (node (node (lf 5704491029) (lf 16644735060) (lf 5704491029) (lf 5704491029)) (lf 17114341567) (lf 15504023779) (lf 3490077)) (node (lf 123708011454621) (lf 1794253) (lf 68727060930605) (lf 3424597)) (node (lf 15906218149) (lf 1728595) (lf 2023603) (lf 3408255))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 8254873627) (lf 123709890977949) (lf 16980582593)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 680003) (lf 9003074085041038983332) (lf 3178801)) (node (lf 99517145063557) (lf 14027432077) (lf 9298226494919463764140) (lf 3440993)) (node (lf 12819243183) (lf 121510330785989) (lf 16443547829) (lf 10940022812))) (node (node (node (lf 112710479126669) (lf 15772155968) (lf 112710479126669) (lf 112710479126669)) (lf 35738221912093) (lf 69825498701903) (lf 3227907)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 125908377247941) (lf 9076870068535266164902) (lf 3244349)) (node (lf 1035923583015338118) (lf 14027448519) (lf 140203773452495) (lf 3539303)) (node (lf 97318524493969) (lf 1108007568621101266) (lf 8389615675) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 16107462768) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 14832853147) (lf 139105067180221)) (node (node (lf 7674638256168252850316) (lf 2031811) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9298023808194401632412) (lf 193520556818524) (lf 3408153)) (node (lf 122058542678170) (lf 7046995977) (lf 909419) (lf 3457353)) (node (lf 1053944579064430754) (lf 6510223377) (lf 811091) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1376363) (lf 13221568645) (lf 13221568645)) (lf 516135) (lf 53332555702301) (lf 17114833145)) (node (node (lf 46731190509573) (lf 15302574180) (lf 46731190509573) (lf 46731190509573)) (lf 1581121) (lf 59930430971941) (lf 3309861)) (node (lf 417827) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3391835)) (node (lf 1433647) (lf 14295916691) (lf 1859795) (lf 3539327))) (node (node (node (lf 139273) (lf 131953475846196) (lf 139273) (lf 139273)) (lf 12550824091) (lf 123709890928845) (lf 16712081633)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 61029808136231) (lf 3424565)) (node (lf 125906229436549) (lf 15906611405) (lf 62129856897071) (lf 3539297)) (node (lf 16040452263) (lf 119311307415701) (lf 16712130775) (lf 10469531676))) (node (node (node (lf 148439304617999) (lf 139650862661696) (lf 148439304617999) (lf 148439304617999)) (lf 68723570810925) (lf 15101321435) (lf 3326211)) (node (node (lf 10478164998020038606868) (lf 2031851) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 954875284410613892) (lf 7584161895) (lf 3350935)) (node (lf 11879653541) (lf 14966972615) (lf 9372026984762366017710) (lf 3342701)) (node (lf 97318390276241) (lf 123709622509781) (lf 16980599003) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 4362592303) (lf 15101321437) (lf 3522841)) (node (lf 10805813393) (lf 1477237857080344584) (lf 1958123) (lf 3195211)) (node (lf 3288702989) (lf 132505178595473) (lf 2023669) (lf 3375485))) (node (node (node (lf 11074183301) (lf 16912810108) (lf 11074183301) (lf 11074183301)) (lf 16711590057) (lf 68725718556701) (lf 17114800369)) (node (node (lf 99516339626131) (lf 16107880560) (lf 99516339626131) (lf 99516339626131)) (lf 175926223028284) (lf 13134550210374361710628) (lf 3162411)) (node (lf 1859747) (lf 5436448781) (lf 132507057823917) (lf 3342685)) (node (lf 4228243495) (lf 8043744303020015894674) (lf 16980582645) (lf 105562780467216))) (node (node (node (lf 92368641532038) (lf 12885450816) (lf 92368641532038) (lf 92368641532038)) (lf 35738222026805) (lf 139103322218653) (lf 1144052860462170304)) (node (node (lf 10537361555) (lf 16644866148) (lf 10537361555) (lf 10537361555)) (lf 6778626117) (lf 13208364209366475784230) (lf 3359031)) (node (lf 8412526040113556504708) (lf 1695823) (lf 69826438291503) (lf 3457381)) (node (lf 1450033) (lf 9003002018649834406036) (lf 2040055) (lf 123155772080156))) (node (node (node (lf 13892722831) (lf 1753283) (lf 13892722831) (lf 13892722831)) (lf 106115557187741) (lf 15101321423) (lf 3482023)) (node (node (lf 86322065875085) (lf 17047576702) (lf 86322065875085) (lf 86322065875085)) (lf 6912860231) (lf 136904835916005) (lf 3473729)) (node (lf 483373) (lf 16040714383) (lf 62129856946225) (lf 3309935)) (node (lf 106114751733905) (lf 136354476007636) (lf 16846119099) (lf 1335363)))) (node (node (node (node (lf 872488965) (lf 12886278208) (lf 872488965) (lf 872488965)) (lf 12148170917) (lf 53332555816989) (lf 1720444884831944766)) (node (node (lf 945853788618653843) (lf 126458065109076) (lf 945853788618653843) (lf 945853788618653843)) (lf 8523341871) (lf 15101304993) (lf 3293467)) (node (lf 15100813457) (lf 745551) (lf 68727060930661) (lf 3342667)) (node (lf 7315365933) (lf 1080987069898670284) (lf 2007219) (lf 3506557))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 1531963) (lf 105181121531399715726917660) (lf 17114734785)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 1581245) (lf 9003074085041039229092) (lf 3309867)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 130307497500845) (lf 3318163)) (node (lf 7449600047) (lf 1531274456545771540) (lf 16980549861) (lf 16644177936))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 68723570860085) (lf 139103053652125) (lf 1135043461647171776)) (node (node (lf 120407060603027) (lf 15772467302) (lf 120407060603027) (lf 120407060603027)) (lf 6778560517) (lf 9076870068535266394310) (lf 3506487)) (node (lf 127005338443943) (lf 6375989319) (lf 140203907735783) (lf 3408231)) (node (lf 62126769446957) (lf 122610110881991) (lf 16712016089) (lf 15771861020))) (node (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 139100906021021) (lf 140202699579599) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 16913465468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127007486173319) (lf 136904835915945) (lf 3227973)) (node (lf 1417379) (lf 7583965263) (lf 13577312605488510795824) (lf 3441009)) (node (lf 1466419) (lf 6376087635) (lf 68726792364093) (lf 1753123))))) (node (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905971869) (lf 53332690051153) (lf 3457297)) (node (lf 12819062927) (lf 7047012421) (lf 1117024664621465828) (lf 3375433)) (node (lf 1925295) (lf 62128917192781) (lf 1007715) (lf 3359091))) (node (node (node (lf 4630814725) (lf 15033761888) (lf 4630814725) (lf 4630814725)) (lf 9002857884217955877012) (lf 68725987057749) (lf 17114783983)) (node (node (lf 3556941829) (lf 138552693194836) (lf 3556941829) (lf 3556941829)) (lf 17114325179) (lf 8634112179769926238370) (lf 3522845)) (node (lf 1008911880453062800) (lf 1925325) (lf 68726792429645) (lf 3473749)) (node (lf 15906349229) (lf 6107603027) (lf 2056419) (lf 3441023))) (node (node (node (lf 891803995215036551) (lf 126455917625396) (lf 891803995215036551) (lf 891803995215036551)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 16980517089)) (node (node (lf 954862087049461892) (lf 16644833376) (lf 954862087049461892) (lf 954862087049461892)) (lf 811075) (lf 1892455) (lf 3211569)) (node (lf 125906229469349) (lf 14832738501) (lf 1957999) (lf 3473761)) (node (lf 16040468655) (lf 117112149942421) (lf 16443416757) (lf 11275567132))) (node (node (node (lf 95118293049477) (lf 131954281152576) (lf 95118293049477) (lf 95118293049477)) (lf 68723839311917) (lf 1576312652513886286) (lf 3252619)) (node (node (lf 51131384569877) (lf 16107044971) (lf 51131384569877) (lf 51131384569877)) (lf 117111747289221) (lf 1908841) (lf 3277117)) (node (lf 11342766245) (lf 14966989007) (lf 140203773452463) (lf 3309929)) (node (lf 132503030849705) (lf 1108004270019068102) (lf 8523833435) (lf 1376291)))) (node (node (node (node (lf 1204359) (lf 2031651) (lf 1204359) (lf 1204359)) (lf 33538661720085) (lf 16846151899) (lf 16980484317)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564735) (lf 1585320401457348688) (lf 3424537)) (node (lf 999903581619568782) (lf 7047094281) (lf 876643) (lf 3490121)) (node (lf 1417261) (lf 7583965201) (lf 811059) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1925288) (lf 10000375941) (lf 10000375941)) (lf 170428463464486) (lf 68725987057693) (lf 17114833137)) (node (node (lf 46732801187861) (lf 15436791910) (lf 46732801187861) (lf 46732801187861)) (lf 35738356260913) (lf 59930162274341) (lf 3211559)) (node (lf 1351843) (lf 1679437) (lf 110016824868412175078228012) (lf 3178845)) (node (lf 3288719399) (lf 14698602707) (lf 1859763) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 16644472884) (lf 92918464454791) (lf 92918464454791)) (lf 16845856923) (lf 139103322218709) (lf 16712081601)) (node (node (lf 155035032059931) (lf 15301697636) (lf 155035032059931) (lf 155035032059931)) (lf 1859779) (lf 13208364209916567371846) (lf 3473717)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 69826572574799) (lf 3375461)) (node (lf 12819226767) (lf 121510330671253) (lf 17114783975) (lf 13087506460))) (node (node (node (lf 9731956871) (lf 14227767363) (lf 9731956871) (lf 9731956871)) (lf 68723570810909) (lf 123710025162959) (lf 3350935)) (node (node (lf 10478164998020038606860) (lf 16912449643) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1026932878448541828) (lf 7584161893) (lf 3375425)) (node (lf 11342749833) (lf 16040714439) (lf 8855513644349823500462) (lf 3211631)) (node (lf 132503030833321) (lf 136903762043093) (lf 16980598971) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 1387137825643986964) (lf 1810525) (lf 69826438225983)) (node (node (lf 14161191059) (lf 14363033684) (lf 14161191059) (lf 14161191059)) (lf 8523358271) (lf 15101321425) (lf 3162395)) (node (lf 12953329821) (lf 1477237857751449608) (lf 1925347) (lf 3244363)) (node (lf 7315267629) (lf 123709085556881) (lf 2056437) (lf 3391869))) (node (node (node (lf 13221666949) (lf 17047027838) (lf 13221666949) (lf 13221666949)) (lf 16711688361) (lf 68725718491165) (lf 17114800353)) (node (node (lf 117108525670547) (lf 2031830) (lf 117108525670547) (lf 117108525670547)) (lf 175926223028272) (lf 13134568226422339960868) (lf 3195179)) (node (lf 1351717) (lf 6241755205) (lf 132507057627309) (lf 3211615)) (node (lf 3154436111) (lf 1744981) (lf 16712114405) (lf 116557896908816))) (node (node (node (lf 92368641532036) (lf 13087801408) (lf 92368641532036) (lf 92368641532036)) (lf 35738222026781) (lf 139103053717709) (lf 1144052860462039232)) (node (node (lf 12550643867) (lf 138553766936676) (lf 12550643867) (lf 12550643867)) (lf 5167947781) (lf 128108608413863) (lf 3408183)) (node (lf 1368103) (lf 5436465223) (lf 69826438094895) (lf 3506533)) (node (lf 35737416622097) (lf 9002984002601856041108) (lf 2040053) (lf 125354795368476))) (node (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (lf 139101174472891) (lf 140202699612375) (lf 3490053)) (node (node (lf 103914386186381) (lf 16644964464) (lf 103914386186381) (lf 103914386186381)) (lf 1468229558850871362) (lf 128108608659625) (lf 3506497)) (node (lf 483375) (lf 8781650092566125265038) (lf 62129722499121) (lf 3342703)) (node (lf 132504104607913) (lf 1794139) (lf 9372081034554964132026) (lf 1597603)))) (node (node (node (node (lf 2483101701) (lf 1376323) (lf 2483101701) (lf 2483101701)) (lf 12148170901) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 14227955796) (lf 1220629) (lf 1220629)) (lf 11732696719620923932718) (lf 8302034753247350751392) (lf 3326235)) (node (lf 15101075617) (lf 12175328519692063703106) (lf 62129722662989) (lf 3457359)) (node (lf 15906250925) (lf 1080978823360118928) (lf 2056439) (lf 3539325))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 4228358203) (lf 105181121517887267174711324) (lf 17114603713)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 1581233) (lf 8707908163813707907236) (lf 3326251)) (node (lf 10773348927599370608674) (lf 14027432133) (lf 139104127393965) (lf 3342687)) (node (lf 7449468943) (lf 1531270608053633044) (lf 16980549845) (lf 138548129792016))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 35738221977645) (lf 9298167940976811278492) (lf 3162371)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 9076870068535266394278) (lf 3522871)) (node (lf 127004935774343) (lf 7449731143) (lf 132507192058063) (lf 3424615)) (node (lf 62126769446929) (lf 135804250415303) (lf 2056315) (lf 131951865233436))) (node (node (node (lf 26939175854089) (lf 15435874371) (lf 26939175854089) (lf 26939175854089)) (lf 106115557073053) (lf 14967038159) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 17047683198) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 127008023044231) (lf 136905372803301) (lf 3293509)) (node (lf 1532077) (lf 62128917192783) (lf 13577312605488242360368) (lf 3457393)) (node (lf 434227) (lf 8255168603) (lf 1711436586065690716) (lf 1753251))))) (node (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 14832853203) (lf 16980599021)) (node (node (lf 7674566190327676371080) (lf 16107724912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905906333) (lf 1585320401457348688) (lf 3277077)) (node (lf 104464343318670) (lf 5436399625) (lf 1925227) (lf 3408201)) (node (lf 1532067) (lf 53331750395921) (lf 1007699) (lf 3391859))) (node (node (node (lf 78582687194285503361908741) (lf 15302197348) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228276263) (lf 53332555767837) (lf 17114718431)) (node (node (lf 5704425477) (lf 139652204838996) (lf 5704425477) (lf 5704425477)) (lf 17114325167) (lf 1876069) (lf 3178789)) (node (lf 303139) (lf 1695939) (lf 68726792429613) (lf 3490133)) (node (lf 15906218125) (lf 14430150867) (lf 2056403) (lf 3473791))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 12685107355) (lf 121510733455517) (lf 16980517057)) (node (node (lf 172041) (lf 138553498501216) (lf 172041) (lf 172041)) (lf 1614019) (lf 61029942616103) (lf 3375413)) (node (lf 125905424130181) (lf 15906480325) (lf 69826572574823) (lf 3490145)) (node (lf 12819226791) (lf 121510599237829) (lf 17114800375) (lf 98966515908636))) (node (node (node (lf 112710479093893) (lf 16644571200) (lf 112710479093893) (lf 112710479093893)) (lf 68723839311901) (lf 1576329145188302926) (lf 3260675)) (node (node (lf 10478020865789331144716) (lf 16108052592) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 125907840311429) (lf 62129454243941) (lf 3309885)) (node (lf 11879653543) (lf 16040730831) (lf 131407143362735) (lf 3178861)) (node (lf 106114751783057) (lf 1108007568621101254) (lf 8523833403) (lf 1376419)))) (node (node (node (node (lf 1335431) (lf 2031779) (lf 1335431) (lf 1335431)) (lf 11363464594523139899412) (lf 14698569883) (lf 16980484285)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362592315) (lf 193520556818512) (lf 3473689)) (node (lf 122058542678158) (lf 1477237857751449668) (lf 1007723) (lf 3539273)) (node (lf 3288703013) (lf 62128917192721) (lf 679987) (lf 3187075))) (node (node (node (lf 11074117765) (lf 16107503728) (lf 11074117765) (lf 11074117765)) (lf 12953493673) (lf 68725718556749) (lf 17114833121)) (node (node (lf 46732801122309) (lf 1753195) (lf 46732801122309) (lf 46732801122309)) (lf 1441187619047702576) (lf 13134568226422340206660) (lf 3227943)) (node (lf 1368227) (lf 5436448837) (lf 139104396091621) (lf 3277149)) (node (lf 4228259887) (lf 14430134419) (lf 1728691) (lf 11275468816))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 9224227824150620029082) (lf 123709890928797) (lf 16711950529)) (node (node (lf 155037179543579) (lf 15772450916) (lf 155037179543579) (lf 155037179543579)) (lf 1613893) (lf 13208364209916567371814) (lf 3506485)) (node (lf 8412526040113757855906) (lf 15906480269) (lf 69826572574767) (lf 3391845)) (node (lf 16040583343) (lf 9003002018649834406084) (lf 17114783959) (lf 116558702215196))) (node (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 95509714830349899919622172) (lf 140202833862871) (lf 3416479)) (node (node (lf 10478164998020038557708) (lf 16913358972) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1026937276495052932) (lf 1621357445551800420) (lf 3408193)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 9372026984762365821102) (lf 3244399)) (node (lf 106114751766673) (lf 136904298930391) (lf 17114816731) (lf 12886237248)))) (node (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 11363464594523139899412) (lf 53332555817045) (lf 1720444884832075870)) (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (lf 69823350956079) (lf 15101321377) (lf 3244315)) (node (lf 15100813469) (lf 1477237857751433224) (lf 2056427) (lf 3260747)) (node (lf 4094009381) (lf 132505178579089) (lf 2007267) (lf 3416479))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 12886376616) (lf 105180088500219139439820828) (lf 17114800321)) (node (node (lf 117110136283283) (lf 16913186940) (lf 117110136283283) (lf 117110136283283)) (lf 175926223011888) (lf 130307766132933) (lf 3244331)) (node (lf 55528894341157) (lf 7315497029) (lf 139104127590605) (lf 3277151)) (node (lf 7449468967) (lf 51132995624981) (lf 16712114389) (lf 14362476560))) (node (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723839311931) (lf 121510330736797) (lf 1144052859925168320)) (node (node (lf 14698127515) (lf 139653278580836) (lf 14698127515) (lf 14698127515)) (lf 6778691653) (lf 127008828350631) (lf 3424567)) (node (lf 6912598055) (lf 6376005711) (lf 110620845065368920025317422) (lf 3539301)) (node (lf 62126769446959) (lf 9003002017000365523092) (lf 2040041) (lf 126454307012636))) (node (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (lf 103916399665309) (lf 14967070935) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 127008023109831) (lf 136905372803303) (lf 3522881)) (node (lf 10994736881380318609442) (lf 1712209) (lf 13577312605488510992464) (lf 3375473)) (node (lf 132503030800529) (lf 6376104027) (lf 2072701) (lf 14227767331)))) (node (node (node (node (lf 4630585349) (lf 1597608) (lf 4630585349) (lf 4630585349)) (lf 12685058213) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 1946329093) (lf 15772319828) (lf 1946329093) (lf 1946329093)) (lf 12953575611) (lf 1859683) (lf 3375389)) (node (lf 106113677893777) (lf 1695949) (lf 62129722662957) (lf 3375445)) (node (lf 12684992677) (lf 1080987069898670224) (lf 2023651) (lf 3359103))) (node (node (node (lf 11208351879) (lf 14362771508) (lf 11208351879) (lf 11208351879)) (lf 4094124083) (lf 105181121531399715324264476) (lf 16980582641)) (node (node (lf 117110136283269) (lf 15033262176) (lf 117110136283269) (lf 117110136283269)) (lf 565315) (lf 9003056068993060733092) (lf 3457327)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 8855504637150434525356) (lf 3375457)) (node (lf 91277957943850287122137102) (lf 12544200348022960848916) (lf 16980549813) (lf 139647641436176))) (node (node (node (lf 112709673787525) (lf 126456722931776) (lf 112709673787525) (lf 112709673787525)) (lf 35738221977629) (lf 1826911) (lf 3187075)) (node (node (lf 12550627475) (lf 16644882534) (lf 12550627475) (lf 12550627475)) (lf 55531042021381) (lf 8781695141208057757862) (lf 3359035)) (node (lf 127005338427527) (lf 7449862223) (lf 132507192058031) (lf 3457383)) (node (lf 11215908654132681342992) (lf 9076798002144061571270) (lf 8523849851) (lf 16644276252))) (node (node (node (lf 44531361882121) (lf 15436636262) (lf 44531361882121) (lf 44531361882121)) (lf 139101174472861) (lf 17114587351) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 139654889193596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 963883583311200390) (lf 132506789388457) (lf 3211591)) (node (lf 1925293) (lf 53331750412305) (lf 13577312604388730732592) (lf 3482023)) (node (lf 3959857203) (lf 6376087579) (lf 1711436586065690684) (lf 15033172003))))) (node (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 837768498751226002) (lf 16846135515) (lf 16980599005)) (node (node (lf 7674638247921714299016) (lf 2031683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9298023808194401697964) (lf 1585320401457348688) (lf 3375385)) (node (lf 122056529363086) (lf 5436383241) (lf 893035) (lf 3424585)) (node (lf 1925307) (lf 7584096337) (lf 1007667) (lf 3506547))) (node (node (node (lf 11074084997) (lf 15436415078) (lf 11074084997) (lf 11074084997)) (lf 417831) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 5704687637) (lf 15034138720) (lf 5704687637) (lf 5704687637)) (lf 1144019871287689390) (lf 59930162520101) (lf 3227941)) (node (lf 319523) (lf 1794243) (lf 110016382146554406048989228) (lf 3539285)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 2056371) (lf 3506559))) (node (node (node (lf 73733) (lf 15772057652) (lf 73733) (lf 73733)) (lf 12819325083) (lf 139103053766813) (lf 16980385985)) (node (node (lf 18790645768) (lf 139653010145376) (lf 18790645768) (lf 18790645768)) (lf 1630403) (lf 61029808365607) (lf 3391797)) (node (lf 125906229502117) (lf 13758931085) (lf 62129856897103) (lf 3514795)) (node (lf 11745419407) (lf 121510599237781) (lf 16712130791) (lf 105563585773596))) (node (node (node (lf 918828892453707908) (lf 138551351017536) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661785629) (lf 123710025195735) (lf 3293443)) (node (node (lf 10478164980977407000588) (lf 2031723) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125908377182341) (lf 7047274597) (lf 3277119)) (node (lf 11342766217) (lf 14027448463) (lf 140203773255855) (lf 3309933)) (node (lf 132503030849681) (lf 1108007568553951430) (lf 17114833147) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 1387141674136125476) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 69823350956091) (lf 193520556802128) (lf 3490073)) (node (lf 122058542629006) (lf 1477224662940811272) (lf 1941739) (lf 3162443)) (node (lf 4094042157) (lf 123709085573265) (lf 1666398938913718322) (lf 3219847))) (node (node (node (lf 13221601413) (lf 2031784) (lf 13221601413) (lf 13221601413)) (lf 16711688373) (lf 51132995575837) (lf 17114833089)) (node (node (lf 10182981059645553156100) (lf 1925334) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1441187619047702576) (lf 13134568226422340206628) (lf 3309863)) (node (lf 1466531) (lf 6241787981) (lf 132507057823949) (lf 3293533)) (node (lf 7449485359) (lf 14698569875) (lf 9224480056518695862450) (lf 98965710602256))) (node (node (node (lf 92368171745412) (lf 139650057355316) (lf 92368171745412) (lf 92368171745412)) (lf 1548349) (lf 123709890863261) (lf 16175079617)) (node (node (lf 155037179789339) (lf 131956697071716) (lf 155037179789339) (lf 155037179789339)) (lf 5704884293) (lf 13208364209916567142438) (lf 3522869)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 69826438291535) (lf 3424613)) (node (lf 16040452239) (lf 8117540287063797563540) (lf 16577781975) (lf 14362574876))) (node (node (node (lf 11745239183) (lf 1753155) (lf 11745239183) (lf 11745239183)) (lf 95509714816837451367415836) (lf 15101321431) (lf 3449251)) (node (node (lf 88521223397525) (lf 17046683755) (lf 88521223397525) (lf 88521223397525)) (lf 1630279) (lf 132506789404901) (lf 3440961)) (node (lf 385069) (lf 16040845519) (lf 1974385) (lf 3285391)) (node (lf 132503030833297) (lf 136904298930389) (lf 17114816699) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 12080971828) (lf 1089541) (lf 1089541)) (lf 1387141674136010772) (lf 68725987057755) (lf 1720444884832075838)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 8523341883) (lf 15101305041) (lf 3277083)) (node (lf 12953329809) (lf 745549) (lf 1941613) (lf 3293515)) (node (lf 7315234853) (lf 132506252353681) (lf 2007251) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16644571316) (lf 105181121531399715726983196) (lf 17114734817)) (node (node (lf 99516339626117) (lf 17047404670) (lf 99516339626117) (lf 99516339626117)) (lf 1581247) (lf 9003074085041039229124) (lf 3260715)) (node (lf 55528894275589) (lf 5167947789) (lf 139104127590573) (lf 3293535)) (node (lf 4228243471) (lf 1531274456545771588) (lf 16712114357) (lf 123154966773776))) (node (node (node (lf 9887797121271134814221) (lf 14362869824) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 33539064504349) (lf 139103053717661) (lf 1144050660901912768)) (node (node (lf 102814874558611) (lf 15435915366) (lf 102814874558611) (lf 102814874558611)) (lf 5704818693) (lf 131407143297191) (lf 3473719)) (node (lf 1324114368627269666) (lf 7449747535) (lf 110621361574202983892762670) (lf 3359079)) (node (lf 35737416605713) (lf 9003002018649834291348) (lf 2040025) (lf 10469859356))) (node (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 139100906021045) (lf 17114587355) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 118211393151111) (lf 132506789404841) (lf 3547567)) (node (lf 1433773) (lf 6510223439) (lf 13577312605488510992432) (lf 3408241)) (node (lf 132504104607889) (lf 6241869851) (lf 68727732019261) (lf 14228414548)))) (node (node (node (node (lf 2483200005) (lf 14228455508) (lf 2483200005) (lf 2483200005)) (lf 12685058197) (lf 68725718605853) (lf 17114816751)) (node (node (lf 3557007381) (lf 131955623329876) (lf 3557007381) (lf 3557007381)) (lf 12953575599) (lf 6913040483) (lf 3440925)) (node (lf 123705863938193) (lf 1679555) (lf 68727060930637) (lf 3391829)) (node (lf 11611185293) (lf 1080987069898653840) (lf 2023635) (lf 3383707))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 4228341787) (lf 123709890978005) (lf 16980582625)) (node (node (lf 810733704834072708) (lf 15772418144) (lf 810733704834072708) (lf 810733704834072708)) (lf 581699) (lf 9003074083391570215076) (lf 3506479)) (node (lf 125905692598437) (lf 15906513101) (lf 9298240007368015970476) (lf 3408225)) (node (lf 11879702695) (lf 1531274456545656852) (lf 16443547861) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 12885778496) (lf 95118293082253) (lf 95118293082253)) (lf 68723839311925) (lf 69825498701915) (lf 3195139)) (node (node (lf 14698111123) (lf 138553901154406) (lf 14698111123) (lf 14698111123)) (lf 97926681115943859833552900) (lf 9076843046387410583718) (lf 3391803)) (node (lf 783718705347707014) (lf 100949364644900102929432590) (lf 140203907735727) (lf 3506535)) (node (lf 11216124826914795126800) (lf 999917878962176198) (lf 8389615707) (lf 138548935098396))) (node (node (node (lf 10035389090457605750792) (lf 876611) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103915996946589) (lf 17114587343) (lf 3293453)) (node (lf 8117414157133615890572) (lf 1035941177349128326) (lf 136904835899561) (lf 3227975)) (node (lf 1433763) (lf 6510223437) (lf 16175194349) (lf 3506545)) (node (lf 483379) (lf 8255135771) (lf 1711436586065559612) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fe345878b0e81 0xeda480c5dd0c31 0x1862481c5fb0b0a 0x1e543a649058b0a) (w 0x842484c777120f 0x24360fd890b814e 0x243e2e6847907b9 0x1a1c488c79f0da1)) (q (w 0x24563ca87929227 0x12242fd89178e7e 0xd1c1a180fc9233 0x12ec2ca84c09237) (w 0x1974352813c8977 0x1da260c0010cb6 0x151430b491d839e 0x11c42348328923f))) (q (q (w 0xcc05980149243 0xf3a491c3cd07a2 0xf821e7c3d70b2e 0x173c17f43d78b9a) (w 0x1e72492c3df07c2 0x24a63c889278f3e 0xf7e1ef859f07c9 0x15d42fd89150eed)) (q (w 0x167e04f821087cb 0x16f62db85bd11f1 0x24ae320863f10b1 0x24ac462864d10cd) (w 0xa7414f8188925b 0x24c624f84ca925f 0x46e461811b10c9 0x24ce364878b0d3d)))) (q (q (q (w 0x163a49ac20d01da 0x1bb249bc6790f06 0x18a443349398f2a 0x1904434493b8c6a) (w 0x1c4249dc93b11fa 0x1e7c39e493d8f1e 0x2506246893f8f3a 0x1aca4a1c78b0d91)) (q (w 0x11f41eb49458f1e 0x213c4a4c3a5128f 0x12324a5c83d1076 0x253637986750e8a) (w 0x23e447d862f10c9 0x2444362494f9276 0x254e2c484b092a3 0x1cfc4aac7950e3d))) (q (q (w 0x19b4363821292af 0x256e39f848e92b3 0x1b44115495d8cda 0x25764ae871e92bf) (w 0x1d124b0c6790d89 0x259637989638e8e 0xab44b3c9390d8d 0xffc12080ce855b)) (q (w 0xffe2ee86148483 0x1a7c4b4c78b0e41 0x84a4b5c0ed077a 0x25b639286750d9a) (w 0x1cfa4afc67912bd 0x177430b496f8f2a 0x25ce37682b492e3 0x17744bac2930c31))))) (q (q (q (q (w 0x25e60ad804292ef 0xaca4bdc79f0dd5 0x25f63ce86790dd6 0xfde1fe83f70915) (w 0x8aa245c9110dd5 0x84a0d9c1b70366 0x7ec10641b783f6 0x25fe3cf8774841b)) (q (w 0x26062db85b11099 0x1a824c1c48b0565 0x95c0ba46a18cea 0x16ec450498584ce) (w 0x1e543bb49878b62 0x1ae439c87169313 0x524c5c1750636 0x19ac35d498d816a))) (q (q (w 0xe941e846bb82ea 0x26462c584b0931f 0xf424c9c5450c35 0xca24cac4570b76) (w 0x1b1a4cbc44508aa 0x222400a49998f2a 0x1d1c3664889901a 0x25b41dd499b8e4a)) (q (w 0x1c8a4cec1fb12db 0x1e724cfc7510efa 0x25f430d497b92f6 0x25764ae83be9343) (w 0x1d5a4d1c7470e49 0x178c30c47578f3e 0x269e2f48410934b 0xeea4d4c4470651)))) (q (q (q (w 0x1ae40ba49ab8b1a 0x25fe4bf879c8d73 0x26b620183430651 0x3661d780d90821) (w 0x247a4d7c5430c35 0x10ac076497d92fa 0x57c0c082069363 0x26ce0968233045e)) (q (w 0x1e5a245c48b0561 0x17fc10889b59286 0x26de04f842b04d6 0x1e5a4cbc9971245) (w 0x26d42ff49b98f16 0x263605e898c9377 0x97445a864110ad 0x259c10849bd84d6))) (q (q (w 0xf4c4d683d0937f 0x102c31085f2935b 0x1e42310c1830302 0xa4c2ff822b1222) (w 0x11744ba49c18bba 0x1e741158587124a 0xacc37586790da2 0xa4c11549c38526)) (q (w 0x271e37582b0938b 0x272642a86351149 0x8aa4e5c9ad1249 0x1e4a245c2930916) (w 0x273615889399272 0x8424e7c5f10b5d 0x102c1f049d18b1a 0x2444e549d3874a)))))) (q (q (q (q (q (w 0xe942da82351366 0x18d40c085f29367 0x272e096823502be 0x155418d893d0ed5) (w 0xbf41d2899693ab 0x275e020812d058e 0x1c1a4ecc4130799 0x27763a089db8f16)) (q (w 0x1b524efc48d0626 0x8ac4f0c7a30f16 0x1e2433049e38c32 0x279e00086b513cb) (w 0x12dc25e81a10a7d 0x35e06b80fc93d3 0x9de13b82810311 0xc6c00089e50e25))) (q (q (w 0x26412585f293cb 0x17fa4f5c2030b5e 0x27be24789ed922e 0x83a4f8c2e713d1) (w 0x160c25749f383f6 0x1c7c3ca870493eb 0x10424fcc30d13ef 0xaca4fdc0d5088e)) (q (w 0x14d425c49fd8526 0x8142f585ae93ff 0x280e2c5822a9403 0x622502c1fb0455) (w 0x26a2503c279050a 0xcc1a749a988b2 0xca40c480150a76 0x3ec06a80d3011e)))) (q (q (q (w 0x28264d48a0701fe 0xca400a85e901b1 0x26a4504806100b2 0x69a504c11101b3) (w 0x23c0c480150062 0x183c07f80fb0bd6 0xe6419f83410102 0x71c03b8a0701b2)) (q (w 0x1862040c9a9025a 0x91c15340d9927e 0x19a2123c10d020e 0x17b42d742a78cd6) (w 0x8cc0bd8655040e 0xeac17480050a7e 0x5ee118832913d2 0x5ec1a281630979))) (q (q (w 0x19a60968481058e 0xedc335c5890959 0x1d36336871f0e9a 0x19bc3d185550c2d) (w 0x278c11584610daa 0x1e9c4b184849353 0x283639f84889417 0x2812507c2190469)) (q (w 0x2ac1dc4a118526 0x17742ff4a13884a 0x25be4b786c6942b 0x123250bc211091e) (w 0x245c2474a19870e 0x28764b282b09437 0xb5442d4a1f8912 0x288e16382fc9443))))) (q (q (q (q (w 0x20824b7c96f0421 0x27342ff4a258466 0x259e4b382b0944f 0x7ec12f8a298422) (w 0xe1c2474a2b814e 0x19b4517c73f145b 0x210412f885a9463 0x17fc28b8519096e)) (q (w 0x27b42444a338bf6 0x19e43688a0493db 0x97c51ac2b10dd6 0x28e6118881e946f) (w 0x28ee0df816502bd 0x17f251ec5ef0311 0x97c15a8a3f9272 0x7ec12f848a9483))) (q (q (w 0x291629085fc9487 0x17f2523c7470e15 0x290c42a4a498ae2 0x54c11882331076) (w 0x1a4633b86909497 0xeda526c2d5077d 0x2843e24a4f85aa 0x294e4b4879694a3)) (q (w 0x145c16685fb077e 0xee252ac4b9097a 0x1c9452bc5ff0b0a 0x1b3433786750f2e) (w 0x296e4868a598d92 0x297633186610001 0xee252fc5b314a9 0x1e5c2c6866f0e42)))) (q (q (q (w 0x298652c85ff0422 0xc3a531c5b3096d 0x422532c3bf13ee 0xeac4e74a6781a6) (w 0x29ae16a884094d3 0x29b6053825f14c1 0x98c12a86bb0ee5 0x20a4149848b1352)) (q (w 0x16024d4c5dd0fc6 0x123c2fd83750a2e 0x19bc39f879714df 0x108c38f87210cda) (w 0xedc2c689a894e3 0x1774538856f0846 0x29ce22e83e09353 0xe842c6829313c6))) (q (q (w 0x1cf43c88a6e93c7 0x1e3c32f4a6f8846 0x14242aa80010ed6 0x25d430b812908c2) (w 0x1e74149876b8456 0x29453786790da2 0x26a415e89e30772 0x57c0d481bf14e2)) (q (w 0x54c09685c70986 0x177426b84d30082 0xaa432a856f0846 0x175c24086110bea) (w 0xb3425e8a6a9353 0x1b44115858d076e 0x29c453782930cf2 0x26a4118816302ca))))))) (q (q (q (q (q (q (w 0x134c0a985d314da 0x108c2ee84d509ae 0x18442fa82a90caa 0x26c1df49a98902) (w 0x1b6e33b86da93c7 0x29be24789dd061d 0x212253ac1590311 0x210441a85190c96)) (q (w 0x29e6325881894ef 0x6da53dc0d301f5 0x31418741b7814e 0x1b3e33b86ce94fb) (w 0x29fe16082c30b1d 0x233c011838714c9 0x29fc000801b026e 0x5d435a86630cc2))) (q (q (w 0x6dc14c8507024a 0x1e5c366822b0bf6 0x19bc33a86d10f06 0x1c7439087250cf2) (w 0x298412c826903f6 0x1c8621180a70bba 0xc323c1c9e702e9 0x13ac1c3866d0e0a)) (q (w 0x192c2fd88490f26 0x108c41a8a7714d6 0x8d40b28a7093cf 0x54c1df87210c96) (w 0x17744f380a70846 0xbbc26b84d305aa 0x216c11988248e43 0x1c864d4872113cf)))) (q (q (q (w 0x1e5c33786c9036d 0xd453185170bf6 0x4b40af81770296 0x29c52f81630266) (w 0x8cc40b4a5f8bba 0x1c8452f883514c3 0x108c26a84d30082 0x145c2fd47219352)) (q (w 0x17cc0c0815e94bf 0xeb410183210b5e 0x12e401a801505d2 0x10409682c714c6) (w 0x103c0874a658b66 0x71c0e286210be6 0x17d4096815f0302 0xeb410185af0c22))) (q (q (w 0x171c25e8149002a 0x14fa207c5b3025a 0xd140af817714f2 0xb1c2878231081e) (w 0x13542698041025a 0x103e39089a90bea 0x50c174832314c9 0x103c53184b9006a)) (q (w 0x171c16386110e42 0x17d41d984d509a6 0x2774247440f8b66 0xe1c0248a6e94e3) (w 0x6fc043882d0f5a 0x17bc3188189038e 0xcec1a385af14ca 0x13c1d682030646))))) (q (q (q (q (w 0x50c0a3801505d2 0x298c25c82cd006a 0x10409682ef058e 0xe1c4164a658b66) (w 0x1cfc4198631091e 0x176c2fd87930cda 0x541d682030b5e 0x10409682c70292)) (q (w 0x20ca537c5170b66 0x5dc29f8a778c62 0x29bc25e834502be 0x4b4532850f0462) (w 0x29962d985f50082 0x842537c2cd0979 0x29c2c38a7994b2 0x205c536ca6d04be))) (q (q (w 0x20cc31a8a7f9032 0x19a425c4a818846 0x16ba334c5b30766 0x6241d685ef040a) (w 0x2a0e0a2813f002a 0x120416386550cd2 0x21842d98041025a 0x2a1631888688cd3)) (q (w 0x108c2fa8a6d0cd2 0xb342c28a328cd3 0x1e4c38f895d0772 0x108c247873f0cda) (w 0x5412780d69467 0xd241a686030312 0x27a428b81a1028a 0x16cc2fa8a63097a)))) (q (q (q (w 0x35c1668a7c81af 0x28cc04d80a10f8a 0x19b433787930e0e 0xe1c247873f0e82) (w 0x211c42786311092 0x10409682c70cd2 0xbbc54085b30846 0x299454081590466)) (q (w 0x135426985c7081e 0x35e21182f50766 0xe1c16a89f9077d 0x103e47b88d509d6) (w 0x13ac334c3870619 0xefc39186710e12 0x18d442d8a2110c6 0x192c542440f881e))) (q (q (w 0x29c5368721081e 0x35c21182ef0412 0x27e61c38848881f 0xee2519c6b502e9) (w 0x29f62fd8a6594a6 0x2062540c5830959 0xc6a542c64b0462 0x8bc32a47138e26)) (q (w 0x2a1e30885f50902 0x9d613f82750311 0x26a43908a85150d 0x1c8649c860284ff) (w 0xedc4d4c5850bfd 0x2a16336871f0f26 0x1d0c3bdc77d0ef5 0x2a264ee830c950f)))))) (q (q (q (q (q (w 0x2a362758a8b891e 0x2094547c38705aa 0x108c318882d1523 0x2a4e17782311066) (w 0x18c442483871519 0x2a4c427884114d6 0x108c06b840f04fe 0x13ac18640d785de)) (q (w 0x18a446a427f85aa 0x18c447a440f91a6 0x18f447b4a8d8c52 0x2a3c546ca8d11fa) (w 0x8c44194a93881e 0xbbc5494a95909e 0x257e4af87029527 0x17b423b80d50821))) (q (q (w 0x2a661c3827e952f 0x8c442681fb12bd 0x4b414581c502be 0x8c44184a9b82a6) (w 0x189a54fc84d153b 0x175c1eb85a51536 0x2a8602280c69537 0x1042e38a9b11f9)) (q (w 0x1d04246845d09ae 0xe1c13f87070cde 0x213a54dc2ef151a 0x2a960538aa38462) (w 0xa2c08880810219 0x1634024895f0f7a 0x20cc55283bb018e 0x16c431488f10fc2)))) (q (q (q (w 0x1a34246845d1536 0x19bc338871f0e82 0x1c1438387090cda 0xb1c16a838704fe) (w 0x1040a9848105de 0x103c546856f05ea 0x5ea207ca93084a 0x5ee25c84bd068a)) (q (w 0x19c62d9812d02c6 0x20c20bdc5b302f5 0x23b447e86310ce2 0x134c24085c7058e) (w 0x28024afc2f509aa 0x4fc00a8189075a 0x10944ae4a01828a 0x16bc12480fd0fc2))) (q (q (w 0xba41d58033005e 0xb3455281890652 0x182c30285370a6a 0x280425c84bd0c1a) (w 0x23c41c3883302b2 0x171c1638a8d0c52 0x13542698041025a 0x103c4af85b305ea)) (q (w 0xe1c4ae440f8766 0x1b1c3ca86888c1b 0x28060b18a0e92bf 0x283e25989070e09) (w 0x53610e819d0299 0x21a549c9ab0425 0xd419d8347009e 0x2a6e523830c809f))))) (q (q (q (q (w 0x20c21281110f85 0x2094013802d151e 0x1eb40278a63029e 0x6fc41689c303b6) (w 0xca40af8177038e 0xb1c2d785150bd2 0x134c020812d0b8e 0x35c20782f509aa)) (q (w 0x206450085d70b62 0x54c320863d02c6 0xbbc548402785de 0x534307882d0826) (w 0xeb400a803514c6 0x4b416380270b4a 0x16c426a84d30082 0x9fa013c63d02c6))) (q (q (w 0xe1c16a84eb141e 0x19dc3c0402d904a 0x20b2027c6f50afa 0xeac1948535005a) (w 0x143c28b86050b5e 0xb1c0b18a01004e 0xbd426a85c705de 0x18f432081330b62)) (q (w 0x6dc4a889c4804f 0xb6431884903f6 0xb20a6c0a70425 0x218a016c1530c7a) (w 0x161430b46058c7a 0x77c16a81af0776 0x197435286c1027a 0x220c02480010cb6)))) (q (q (q (w 0x31c159801b0c7a 0x1a1c375871d0f46 0x1b4436a86790cde 0x7ec24589c504b6) (w 0x181405381250526 0x35c207802d02a6 0x181631e8848805b 0xb61198231005a)) (q (w 0x19de14989831389 0x9fc1878a6f10b5 0x2041234951870e 0x1c263be87088103) (w 0x31c4a889838d1a 0x206088808092a3 0x81a4e1c0a714a1 0x1c1c13f4095812a))) (q (q (w 0x7ec37788410cde 0x280614986770566 0x24924c1c983018d 0xb344ae4a0f858e) (w 0x1f1c0608425006e 0x1243d8805d0102 0xe1c19480a712a2 0x12041778861106a)) (q (w 0x15bc09680150766 0x254616380410c22 0x19743528a990279 0x49415e80010cb6) (w 0x1c0c38e814d0776 0x1b440ec86790d8a 0x29c0fd8a050cee 0x2040604a518526)))))))) (q (q (q (q (q (q (q (w 0x18441d98481006e 0x10409680150ade 0x1f12040c847058e 0x21040888a8f084a) (w 0x20419d82e5011a 0x4b400a82ef00ba 0x280202ec2c70082 0x1743d781db13fe)) (q (w 0x29444238329070e 0x5400b815305de 0x25441638041025a 0x283c1d083ad0756) (w 0xbd426a84d30082 0x1174246405d82b2 0x216c50888408103 0x19bc368870704fe))) (q (q (w 0x20439e87410cf2 0x161c4ba4081870e 0x306368879d138a 0x123439e89518cf2) (w 0x54c17780809403 0x143c23a83288103 0x17404084b913fe 0x5940b382310bae)) (q (w 0x16c417a84d5058e 0xb42698233004e 0x122a016c0d7081e 0x4443d6405d84ba) (w 0x7ec33b81db021a 0x76c0fc86768103 0x44407787ad0446 0x205c141810d021e)))) (q (q (q (w 0x2062d888190102 0xb34336871f077d 0x2a4424784bd0e7e 0xe1c3e184250142) (w 0x59637782b281df 0x20238fc0d30499 0x71c0e28a0108ba 0x4b417780ef02be)) (q (w 0x1354269804102a6 0x103c40c83870b62 0x1904016802701ae 0x20647f848e804f) (w 0x14dc25c40ef818e 0x294631e882c941f 0x29c5028913018d 0x2a662c386189523))) (q (q (w 0x9e016802714a1 0xeb406f808f13d5 0x1dac0878017002a 0x4b40d481c7038a) (w 0x54c4e285870c22 0x2554344402d8526 0x27ae21083b68ed7 0x2604016823102bd)) (q (w 0x304502845d109a 0x171c26186d10f3a 0x222c4768153025a 0x196c000402d8526) (w 0x7ec54f465b8cba 0x4cc0a68a9e954b 0xb5446985b3097a 0x175c4924a9f859a))))) (q (q (q (q (w 0xeec1d0890508ba 0x2a7c54e884d014e 0x271436a866f0f46 0xa4c0208153058e) (w 0x19e4362871d154a 0x134c02082c7005a 0xb620782f509aa 0x219c36ac2331061)) (q (w 0x422016c02d153b 0x7543c14a9f81a2 0x19dc023825b04a2 0x2a460fd8a910916) (w 0xa4c4188231109a 0x23ac0a986d510ce 0x103c016888b101e 0x22d4013c0d7004e))) (q (q (w 0x35e28a8a3c805b 0x103e09281290299 0x29b451eca2510ad 0x20f2552c0270846) (w 0x9c0168aa50462 0x19b422e8a0c805b 0x9c0168820941b 0x19040138856805b)) (q (w 0xa4c5484aa5805a 0x2a9e3c5868a9523 0x2a444584aa98dde 0x21bc3fc88ad116e) (w 0x2a4631e862902a6 0x31c1df8307091d 0x2ab611888209557 0x2a945488aaf907a)))) (q (q (q (w 0x28ea013c027005a 0x11c063402d825a 0x57a548c0a31477 0x2ac60208aa5825a) (w 0x10ec504832b0731 0x197422e845f0e56 0x1cf43588a01091e 0x1f340ba87b3070e)) (q (w 0x9440ed81d50cf2 0xbd4368825b04ba 0x224c115848b0cee 0x8d414981fb02b2) (w 0x54c0968481058e 0x226c3fa85f50082 0x227c31488a5113a 0x20ec32088550c7a))) (q (q (w 0x19760138a39004e 0x1f3c3da8111048d 0x19dc0ac89bd03b6 0xdb40fd88210916) (w 0x215c17e883d1162 0x11740208153058e 0x26f620983d08f67 0xe941f04a098136)) (q (w 0x171c55ac3eb1567 0x18a432087b3156f 0x12323d9c45d0c7a 0x2ae61c384eb1512) (w 0x1f6c55dc3871401 0x9744fc4abd8f8e 0x280433c86eb0562 0x1ecc55e82930182)))))) (q (q (q (q (q (w 0x3060a986410c7a 0x198c35a89850421 0xa6402380010cc2 0x1b1c345822b018e) (w 0x19e4336866f0da2 0x123439e873f0e82 0x218c0fd809f070e 0x1fac428885f106a)) (q (w 0x18f40a98abd0182 0x22c2060c6410f66 0xe94330c8571576 0xb1c06084571246) (w 0x19040208153025a 0x19742d887b30c7a 0x198e1c388b08183 0x1ecc06083eb0cc1))) (q (q (w 0x197431e864102a6 0xe1c4b7848c8183 0x198604f825d03f6 0xbd41f589d70fc2) (w 0x22da337c8f1116e 0x16c4337845d156e 0x18a44278a8d0cba 0x3062fa80c11276)) (q (w 0xf441a184430651 0xbf41f583a507a6 0x2082337c5b1058e 0x2634415866f05ea) (w 0x8c4163812d0082 0x20ca060c65d0182 0x16bc31381f90916 0xd0c1328329080e)))) (q (q (q (w 0x26b41e883d30f86 0xb1c17a83a5132e 0x135c0208153025a 0x714410882b09aa) (w 0x175c117815f1032 0x26342db85c71062 0x8c4163812d0082 0xb9c25e41c58182)) (q (w 0x17741498a268cbb 0x19d43a28a2c8cdf 0x71451c46758de6 0x16cc25c41c5804e) (w 0x1a2e05180c68cf3 0x18c442a8a431149 0xb1c33846b58c96 0x228c35a889d0902))) (q (q (w 0xa2c51a467182a6 0x1b462ed847d0c4e 0x11940ba89450e65 0x15d414683f506ba) (w 0x1ddc158848d091e 0x1e4c33686ed0e7e 0x29042fe81d903aa 0x22944e4825f0da2)) (q (w 0x227c449889b0fea 0x14642758a4b0d6a 0x227c1c38671112e 0x224c17a881f0d6a) (w 0x54c2e388a31076 0x9c26a84d709a6 0x1f1a338c1c50182 0x1f0a35ac861132e))))) (q (q (q (q (w 0x8cc0af8183132e 0x10409682c70d6a 0x26dc54e46d18b6a 0x272a368c1fb0da2) (w 0x8cc4d985af13a6 0xe941f586d08f67 0x251653984888da3 0x23b412e89970fbd)) (q (w 0x1b440fd8a430916 0x1040a9812d058e 0x1b461d283eb0b6a 0x8cc3ef805d10cd) (w 0x16bc47689b3132e 0x1b442c385db0bba 0xb1c17a83eb074a 0x1040a9812d0b8e))) (q (q (w 0x16d40e280c109aa 0x104511405d8ce2 0x25be06880f88da3 0x17445a8a431479) (w 0x22202ec1530182 0x161c2ff498580be 0x19b436387930422 0xac24cbc73f131b)) (q (w 0x189c336828b0dda 0x26dc10885db0d8e 0x1b1a4d6c09f04be 0x97c10889ad141a) (w 0x1a4a4d6c42b013e 0xfac4eb46938f1a 0xf4a368c5b50da2 0x12e400280b305d6)))) (q (q (q (w 0xe942d78163040e 0x4b416382fd07d6 0x14540af85b50082 0x60c0c383230a1e) (w 0x10409685c70da2 0x198a0afc4d509a6 0x19b439f848f05ea 0x248a0c1c5ff0f26)) (q (w 0x176c0c184130bae 0x28dc14586270b4a 0x4b42e382c70c62 0x16d426b804102a6) (w 0x22dc1b4825f0ce2 0x19c40e2815f05ea 0xfac4a4415f80ba 0x19c43f087cf0307))) (q (q (w 0x25120afc15f00ba 0x22dc39f83eb074a 0x26b410886c70cda 0x97c0af809f0856) (w 0x17433884d70b8e 0x29cc330415f83f6 0xfac1d286d10fbe 0x23b433885c705ea)) (q (w 0x57c54688b50182 0x285a0afc05d0182 0xe1c04f842b04d6 0xbd41f583a50d6a) (w 0x219c318886310ae 0x4b4163815f10d2 0x19c42da80c10082 0x1b1a0afc1fb00ba))))))) (q (q (q (q (q (q (w 0x27c13582111462 0xbd445b432383f6 0xc8c330c7e10da2 0x1982191c8f10ce2) (w 0x23c433883230856 0x18d4325893b11ee 0x17602e815f0552 0x23520afc2e7079d)) (q (w 0xa8c3134323897a 0x71402e883c8cc7 0x19bc4a5466d85ea 0x213421583eb04ca) (w 0x1ad43d988348d6b 0x17442386d10f8a 0xb1c17e83a507d6 0x9c0e280c109aa))) (q (q (w 0x104338866d0b6a 0x259424740278b8e 0x20c1a0839880bb 0xeac19440c18116) (w 0x19b606a80f8838b 0x19c613580ab14f1 0x83a35ac08f020d 0x14642fd46c792ce)) (q (w 0x92c12485ae8f67 0x148413485fc8497 0xe243a2848e9247 0x24f4399493b8e8e) (w 0x2516232893d8636 0x198a143c245050d 0x71c03b46638bde 0x1d1c37982b4838f)))) (q (q (q (w 0x15da3a2c48f0e8a 0x22da4a4c61512fe 0x12e446a494b87da 0x22924b2c5170a32) (w 0x844486809f0cc2 0x1934434825f11e2 0x9c463863f11fa 0x714492466183f6)) (q (w 0xb1c45b892105ea 0x9c46388f10082 0x17f42c283ba838b 0x1d1c3cb87251243) (w 0xb5436486cd0f16 0x229428c80a7121a 0x24962d985b511aa 0xeec16682d50645))) (q (q (w 0xf841d288a5014e 0x1c942fe858508de 0x25943c587470f2e 0x58c36486cd05fa) (w 0x24940e28661063a 0xb1c2e388331296 0x23dc26a84d30082 0x1934434825f0c92)) (q (w 0x9c463863f11fa 0xbf61a284b8838b 0x11343f04323897a 0x24961b0849a8cc3) (w 0x22520e2c1c51529 0x27c05387d10da2 0xad2368c027117e 0x10c4338494b84ca))))) (q (q (q (q (w 0x71431988a68ce3 0x8c44114965804e 0x259e01381c50c66 0x248628c82d51241) (w 0x248445c8a8302f5 0x22fc31888c1112a 0x5ee3198629118a 0xe94490c47d07c1)) (q (w 0xb1c096817b07d6 0x1d1c3cb87250082 0x84436486cd0f16 0x20fc12f81fb0da2) (w 0x135426985c712ce 0x18d442c8629118a 0x259417a882302b2 0x5ee01381c50c66))) (q (q (w 0x5ea0e2c79f0e95 0x162c257417b8ba6 0x13561ee883c89a7 0x22a364c38b0625) (w 0x151430a46d180de 0x259621883b88e4b 0x15ea0e2c1c50f39 0x1e8a4b3c61512fe)) (q (w 0x128426f49ad8f16 0x1d3a4d9c5c709e2 0x11ac1ee49b99372 0x272e1d683e29393) (w 0x6224e9c7470ebd 0x12fa138c27104f6 0x29942ff49d7859a 0x28062ee843113f3)))) (q (q (q (w 0x28024e9c9d30e15 0xdac2b64a018142 0x153c2a8898a941b 0x28c63c58778942f) (w 0x132a51ac9090aed 0x294c3004a398b06 0x1e2c3a74a41877a 0x292e4cf84ac8e9f)) (q (w 0x1d6a3cec9610f39 0x17744b34961935a 0x1d763be875c92cf 0x12ca4d6c5190bf9) (w 0x1df43a84a65860e 0x1c1e51887068ea3 0x3e2518c3e91565 0x151444c4a7981a6))) (q (q (w 0xec26f4a83913e 0x1d1c38583129567 0x2ade1c583148e17 0x255dc34d00cd) (w 0x11b41ef42a7854e 0x2afe037810c957b 0x1332560c4310bfd 0x26242bb4ac3893e)) (q (w 0x1bdc37a47938f26 0x26261c5857c8deb 0x183a1cbc3970119 0x1d6a562c5170bb6) (w 0x112c1e8475b8f16 0x259605589648f17 0x12e2563c4a109b1 0x168c25f4ac98336)))))) (q (q (q (q (q (w 0x2b3616a88d29597 0x71a48ec3711239 0x4bc103403d807a 0x81e28a85f2838f) (w 0x15a22b5c5110ad5 0xb1c17f45698a22 0x128e16584a285ff 0xba21d8c2c90761)) (q (w 0xb1417542e9858a 0xbb616282ec85d7 0x15b20b0c12d02c1 0x143c29e456d8a22) (w 0x14fe287853e8a7b 0x53a2a0c50f0a81 0x4ac0a5414f8256 0x54609581508297))) (q (q (w 0x283204ac2490129 0x141c29542498a22 0x14a628385288a57 0x55a293c5070a4d) (w 0xaf416f4157824e 0xbce15f82f285bf 0x155a09cc1250271 0x14242aa45578a12)) (q (w 0x4f6092813c8aab 0x27fa09dc1250275 0x16e450745f38b72 0x19762df865c93ff) (w 0x285a4f8c5bf13e1 0x4942604a0d8a12 0x199e33380008983 0x232fc65f0001)))) (q (q (q (w 0x19cc01240018cca 0x19963588174804b 0x5d2339c6b302e9 0x1af40de41758d6e) (w 0x6f635f81bc8d63 0x90a359c6dd0485 0x1c3c18d42438dbe 0x1af6388831a8d6f)) (q (w 0xc6a35fc7150635 0x1c6418d46dd8e2e 0xd7e38d835e8637 0x163a200c7290801) (w 0x1e1c2c746df8f0a 0x1ace3cf86b28b1f 0x1002121c7950485 0x1e5436f44018f2a))) (q (q (w 0x1a0e3be86828dbf 0xd7a358c77d0d61 0x1d1c347435f8efa 0x963a380248d1f) (w 0x1992351c6f70d45 0x1e3435b46658f1a 0x197e3c7865e8d6f 0x1af2339c78f0ce5)) (q (w 0x1e2435346bd8f1e 0x1ab63c486ac8d4f 0x1bfa37bc7890df1 0x1dbc00046f98f12) (w 0x5d63b781748003 0x19fa35fc76f0d7d 0x1ce434c467f8e72 0x1bee39c86fa8d33))))) (q (q (q (q (w 0x1cda37fc7390e5d 0x1ce4333470f8e72 0x1b7639c86dc8ccf 0x5234dc6e90d35) (w 0xb2400a4325864a 0xb1616280148593 0x52163c2c70029 0xc7c00a42cb8596)) (q (w 0xc9e1938014863f 0x52374c81d0029 0x21b400a471190f2 0x1c5e42980148e2b) (w 0x5238cc88d0029 0x221400a471b9122 0x1cbe43880148e53 0x5239bc87d0029))) (q (q (w 0x20e400a473990ea 0x563e580148e8f 0xca2009c0130651 0x24194476f8fe6) (w 0x3e00783288013 0x128a194c8070edd 0x4bc04a44a38262 0xb2e09882ca812b)) (q (w 0x1c42374c7e50dd1 0x1fdc38a47119002 0x1c5e3f687168e2b 0x1c6a38cc8110e31) (w 0x2024394471b902a 0x1cbe3fd872e8e53 0x1ce239bc8030e6d 0x1fa43a347398ffe)))) (q (q (q (w 0x563e080148e8f 0x22223b7c1fd0f05 0x23a4004800f0026 0x76c28c89888efb) (w 0x21242a288428f0b 0x1e2616a88d48f0f 0x1e3612f82650f89 0x1e3e0e081cb0105)) (q (w 0x245425785830bf5 0xe8c4f24795920e 0x1f0605083be8f3f 0x25723e5c3870629) (w 0xefa3f9c4250142 0x2843b5c0c70ed6 0x29c418a47fb884a 0x207622e83e6900f))) (q (q (w 0x26644aa89ab0421 0x7b40f281889073 0x21b622f89a490a7 0x21c61bd83830635) (w 0x15da38fc2010e3d 0x27ea43ac5070a12 0x21e62f484750756 0x26243ec6910f01)) (q (w 0x2c40688203075a 0x1b743b3852a8133 0x223649f8488910b 0x224620a845f10da) (w 0x12224c4c415076d 0x26ae20a89a588be 0x255449389050771 0x2796244873f0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x1b8a4fdc4730ef9 0xb12507c26f02ea 0x43424a1780d6 0x269620c89a494e3) (w 0x1f1a567c34700cd 0xf72568c7b10222 0x1c1c18a4ad388fa 0x2b5e05e83d095ab)) (q (w 0x2b6623d84750ef9 0x2b6e24f85450995 0x2400780130e2d 0x15d4562861495bb) (w 0x161c1154ac58a96 0x24007871a95bf 0x145c2ba4ae191e2 0x1ac02f808295c7))) (q (q (w 0x2b9e1c1848e95cb 0x1a1a574c35d0ae9 0x14642564aeb924e 0xaf416188771116) (w 0x2bbe211848e95db 0x1b9a578c5dd1359 0xa6e11d829b02ea 0xf541a3802f05d5)) (q (w 0x1b9e2e180bb01fe 0x17fa579c50d0bf5 0x17343134af58bc2 0x6b40d7861695ef) (w 0xb0415e83b695f3 0x6b40d7861a95f7 0x2bfe04d80c695fb 0x141c35b87650a51)))) (q (q (q (w 0x6ac56f8af89603 0x64c2944adf835a 0x2c1628584ae9607 0x4b428881c904ed) (w 0x2bce2838af2960f 0x1494584c18f0c05 0x2c3612a8af49617 0x21a2538ca71015d)) (q (w 0x6ac5614b0f88fa 0xb6c3cf4b11835e 0x2c4e57d83b9077e 0x2c561ac835d0995) (w 0x12b258bc47d11f9 0xddc3894b19893e 0x2c761d283d49637 0x2c1258fc24f0561))) (q (q (w 0xa3c1584b058a0e 0x2c8e54085fc9643 0xc52592c0350589 0x3c3884b278712) (w 0x17ea388c0090026 0x64c5844b298a4e 0xe9405d83d49613 0x2c960958b249657)) (q (w 0x2b72596c45d07bd 0xbbc5964add90c2 0x2cbe2308618965b 0x142e283850b0959) (w 0x222598c5e50c2d 0xdca599c0710722 0x1c41c8855b05ea 0x1d9c2934b3588f6))))) (q (q (q (q (w 0x1dcc2aa4b378dba 0xbcc37c87128ee7 0x2c8612a8b208df3 0x4c004800f0e5d) (w 0x277418a4b39915e 0x44455f49dd891a 0x2cee1278a14957f 0x2c7259ec3a507cd)) (q (w 0x1d24166869115fe 0x2cfe24689dd15ff 0x31a5a0c3a3076d 0x17ac3074aa99552) (w 0x2d1656c83de9687 0x18625a3c2d90621 0xcac3be4b49924e 0x2d364dc84ac9697))) (q (q (w 0xf441e9834305d5 0x2d4600280b5169f 0x24024e6c9cd1429 0xd54244488d911a) (w 0x2d5655482b296a7 0xd0c5abc00905d5 0x1d825acc3d107a6 0x2d761158b5b8db6)) (q (w 0x289e2158265144d 0x1b7251fca3f0561 0x1c4a5afc46108be 0x27925b0c46108be) (w 0x11925b1c4250142 0xe8c4c4446587ea 0x23c40098ae09313 0xe941f583d095c3)))) (q (q (q (w 0x2d9e3d4861a96cb 0x2b724d7c927135d 0xe625b4c47508f6 0xe142474b6b86c2) (w 0x10ac2444b6d8842 0x31c47f848c96df 0x108c28c874c91ff 0x2ec05e801496e3)) (q (w 0x2dd605a82c696e7 0xad25bbc5df0bf5 0x1c8613185210e42 0x2dca5bcc47b07b9) (w 0x7245524b73816a 0x5925bdc4df09b2 0x144c2514165954e 0x12244ab83b88947))) (q (q (w 0x25f62ee897c96fb 0xb22203c407040d 0x24fc30a4b7f875a 0x18407f4b818912) (w 0x2e1620b89449707 0x15b25c3c06b0105 0x1245934b8986ca 0xc341ac848c964f)) (q (w 0x148c2564b8b86ee 0x11f43134b8d85a2 0x28cc3568156971f 0x2e461a282ea8d5b) (w 0x2e4e15f82bd0619 0x12325cac2f30619 0xb6c4814b97962a 0x2e6648a89550a46)))))) (q (q (q (q (q (w 0x8aa5a9cb53091d 0x132a5cdc29102aa 0x2e5c1abc35706a6 0x75e0eb82b4972f) (w 0x4e25cec47307b9 0x2941df4b9f832e 0x5ec26d4ba185ba 0x171430884d91747)) (q (w 0x2e9e12f85fc974b 0xf925d4c3890919 0x1da1f2c5450bba 0x1de08481070396) (w 0x25220e5c6df0f41 0xf4a4a4c5450bba 0x2b543c24bab8b6a 0x162452047858716))) (q (q (w 0x268c1de4a418b06 0x180425685850ea6 0x148c30043bd9482 0xe601c8ab28c03) (w 0x1b72520c06f0209 0xda417f4ab38a8e 0xeb456ac3e307c2 0xbc42654bad8b92)) (q (w 0x2a1c2474baf8a8e 0x286c3014bb18af6 0x2ece02f808c9437 0x133a5dac5370c1d) (w 0x51c25c4bb78eae 0x9c26d4bb98a62 0x128425c4bbb89b2 0x13c42508a62977b)))) (q (q (q (w 0x2f061d283e2977f 0x1f025e1c0b10dd1 0x36424447c185aa 0x13c42508bba81b3) (w 0x152c30a4bc58b8e 0x2f264bf8574978f 0xf325e5c5450e4a 0xfa44c74bcd859a)) (q (w 0x2ade0248ab6931f 0xeea5e7c9610c2d 0x1394257466b8cd6 0x2dc5e14bd1893e) (w 0x28b448b86029787 0xad248bc4270a3e 0x2f4e1318b099612 0x2f561fa83f90771))) (q (q (w 0x16cc5ebc4a10b5d 0x2f6e0fd821097b3 0x2f761e6803307a1 0x8cc40d4bdf8b6a) (w 0x8c440d4be190a2 0x10c43374be3906e 0x28b44ab8afa97cb 0x8c441b49578846)) (q (w 0x28421283be95f7 0xabc524861697cf 0x24dc37687a10f22 0xb040fd825f0dbe) (w 0x1b7e14985dd0586 0x842524c969076d 0x46424d499b9336 0x271e49b89c697d3))))) (q (q (q (q (w 0x432492c46b1249 0x2ac1084beb86ce 0x2fbe2e783e297db 0x183a5f8c1a10295) (w 0x5b25f9c5bb08ae 0x54c0e8881b0baa 0x223c1498a110566 0x1a4406380450c52)) (q (w 0x1c9c09986f50db6 0xb0405383bb133a 0x1b3c3aa499d857a 0xf841b483e297eb) (w 0x1bb44aa8be697ef 0xf4a5fcc2930562 0x5b25fdc3d10686 0xc425fec13303a2))) (q (q (w 0x291c5c94bff8e12 0x132a600c4cb0ebe 0x1bd41594c0392c2 0x2bb427f881a980b) (w 0x301e367821295db 0x19a2604c3450a79 0xf7a605c2bd057e 0x29c57d4c0d85ee)) (q (w 0x255415e82c10776 0x19044ce885095f7 0x2ad62e48ab4933b 0x15b2607c03b07c5) (w 0x137c26c815d06de 0x206c57d870482bb 0x2bee1f5886b1816 0x2af41ef864902b9)))) (q (q (q (w 0x2af62e482fb07da 0x15d2605c52d0971 0xf9a608c4ad1212 0x16941f04c1385ee) (w 0xf4260bc59b182b 0x69429f4c198752 0x220c36f88509837 0x1924326888f1116)) (q (w 0x1ab260ec6330c7e 0x1ab643f87ef03b2 0x126a3f7c2631489 0x15ea43fc44f022a) (w 0x14fa522c1db0716 0x30745f14c1f8346 0xeac1f04be3910e 0xafc2748c00983b))) (q (q (w 0x83a600c5450586 0x241c5764c2184be 0x2bb62718b930e0a 0x308e1f5895710d5) (w 0x1724539ca730919 0x9c5fe4c25874a 0x97c1ee82b5041e 0x2f1441b862503f6)) (q (w 0x206c43d88770462 0xc3c27484eb008a 0x1bd436789db061a 0xe9461287490e82) (w 0xaf415f895710d6 0xaa432a8aed0b92 0x21bc611856f0bea 0xe1c5f08be310e6))))))) (q (q (q (q (q (q (w 0x2d9a15fcbe310e6 0x1ab44e249578db6 0x2cc42bd858703aa 0x29ca356c2930c2e) (w 0x13e45dd85a915f6 0x1c243a1886f0b92 0x291c3bf86ad0a86 0x1c3436d8703124e)) (q (w 0x21ec32088511726 0x18a444783871802 0x2f8c43982bf1116 0x250430d46ad9036) (w 0xe941f0845d14e7 0x20dc4ce886b07d6 0x21dc5e285430462 0x21ec35684eb1036))) (q (q (w 0x223c14983871802 0x222c320862910a2 0x17245f18873057e 0x18404642bf90de) (w 0x271a43bc3950d5b 0xa4c2ee81fb04be 0x2144445888f106e 0x192c31e86310462)) (q (w 0x220c40d82c30582 0xf8215fc887057e 0x116a161c3ab08ea 0x16ec1e6445b8c16) (w 0x374126499d8896 0x93612f82b081bb 0x9d438fc2a30e3d 0x7bc0f3818901ae)))) (q (q (q (w 0xf8417d8b7e83df 0x25e24e3c5cf07be 0x15b24bcc2fb00d6 0x172c26c4aed8386) (w 0x13742e78a2295f7 0xfd418d4b6789b6 0xa644c54b7f8672 0xd40a54b93852e)) (q (w 0x108c2ee8b8097c3 0x2ebe2748bae97c7 0x2d0e0c48a071685 0x227a542c4231509) (w 0x27c05387db08ae 0x24410d81c697fb 0x1dbe3b782108437 0x2e762e683ab1739))) (q (q (w 0x308e0e783710ad5 0x3082612c2310fc5 0x27b2610c1250252 0xba2613c42b04ca) (w 0x12c4bc4c298292 0x30ae36d89c492f3 0xba24f0c9e10c2d 0xbbc40e4c2d868a)) (q (w 0x30c622e8724985f 0xba2612cc251015 0xe242474c338a5e 0x30de1b58a22986b) (w 0x30843f34c3989b6 0x2e92610c999184a 0x69429e4c3b8ab2 0x10845734c3d869a))))) (q (q (q (q (w 0x309420787e695cf 0x30fe2d283d4881f 0x49c4e289590da5 0x30943f381250252) (w 0x25660f086d0824b 0x30ea620c32f0875 0x8cc3f54c3b89ea 0x2d9404d81249887)) (q (w 0x122c12e87bf08ae 0x28443698c21101e 0x30943f38129024e 0x1fe411987eb0b6a) (w 0x248440941258fc6 0xfac1d285c9024a 0x108c52d41258ff2 0x203c3fe825f0253))) (q (q (w 0x29c40986290c66 0x30943f381271422 0x1b1448881250fea 0x1fd2093c7e31886) (w 0x202c0938125081e 0x16ec1f4878a824b 0x81c2d74127874a 0x103e125809501aa)) (q (w 0x2d923c5c34d1835 0x170c59547bf8b6a 0x1f9e2e38bba8fc7 0x2b5a3f5c5c717b1) (w 0x141c5bf47f58b86 0x1ff62728ada8ff3 0x2e62405c5c316a1 0x2c5d6480f885a)))) (q (q (q (w 0x221628388849027 0x1e12390c1d90e41 0xc029478589d6 0xc741ce405180a2) (w 0x16742704053873e 0xea4405439d89ba 0x1054210831a873f 0x49404e866689bb)) (q (w 0x202e09b821289c3 0x24861098bf50961 0x8f611d823d0455 0x6b4501ca030999) (w 0x146450d4ad7835e 0x23343884adb870e 0x28b43ca873e8e23 0x146c25647958a32))) (q (q (w 0x2dd2595c58905a2 0x187c2d74b51817a 0x158c313461f8c46 0x2d96228860e8c47) (w 0x2dd62e6846d07cd 0x2dfe0d581b50af5 0x26725ccc585178d 0x64c442499d87d2)) (q (w 0x1c92442c5750af6 0x98c2ff4bad9282 0x2f1e02083de9777 0x271a5ecc03b07bd) (w 0x2fd6008800508de 0x12bc19a851d1315 0x242a60dc1250962 0xe3c0044c2183fa)))))) (q (q (q (q (q (w 0xcbc2444c258726 0x4945064c43891a 0x196e092865a941b 0x197a000c1250001) (w 0x4943cf465f824a 0xa9e09282a68f3f 0x199a52ec12514b9 0x49435c4667824a)) (q (w 0x1aee09286ba8d73 0x1992519c1251465 0x4943394665824a 0x5d609281748ce7) (w 0x262a589c1251625 0x494507498b824a 0x29c60928a70941f 0x1e0a14dc1250535))) (q (q (w 0x4945c94783824a 0x496092876e9727 0x55a3b7c3771315 0x1cb2622c6670d5e) (w 0x31066208c478d7e 0x28a2624c6a50279 0x1bd41584c4b814e 0xe1c2bd4c4d8f52)) (q (w 0x17142e388e0989f 0x2400787388b8b 0xc6a628c8bf0026 0x27845024c53854e) (w 0x27860aa85510532 0x1f3262ac5231315 0x3fa62bc0a7013e 0x29d262cc1a50346)))) (q (q (q (w 0xe761ce8a75825a 0x1cae35b872b0869 0x316e4e382ff07bd 0x83c108801f0981) (w 0x56c17d84de98bb 0xcfc24d4c5f8b9e 0x9745f64c618692 0x318e1678c5297db)) (q (w 0x1362632c4ef09b5 0xf9a633c4db0082 0x25545274c6985f6 0x31b62cb83e698d7) (w 0x262a637c5dd123d 0x27c3ec4c718a42 0x23b45f987d898e7 0x31d601982e88fb3))) (q (q (w 0x2f8625c8be1096d 0x5f6289850f02fa 0x267263bc2ef04fd 0xe945ee499d874a) (w 0x1f6263cc44b0b76 0x1454127825d04be 0x2e3c47847d98a1e 0x7c09c4b8f8526)) (q (w 0x14541458b8e98f7 0x17344784b8f8a22 0x1aea5c7cb8f0526 0x3e263ec25104b6) (w 0x29b2015c0fb0056 0x16fc25c4c7f8846 0x177c20d85fa9903 0x321602083e29907))))) (q (q (q (q (w 0x262a643c04105fd 0x143c33c4c898a92 0x8cc41546798a26 0x20ae118882a9917) (w 0xa4c4ca8c731451 0x1f640fc81870436 0x22bc1d285af0bae 0x16c42e885130a2a)) (q (w 0x18a44788c8b10c2 0x28ba3ecc82b108e 0xf841d083b912aa 0x183c20989e508ba) (w 0x29c0fd8a29049e 0x1454149882b108e 0x18f447285b10a1e 0x322c430862911e2))) (q (q (w 0x1f6444e85d70ba2 0x143e457863f117e 0x1fbc4d681fb18b9 0x1ea436785dd04be) (w 0xa4c63787a1122a 0x136c0a98a108fb3 0x1e0a3f7c5130a22 0x4dc09a89111736)) (q (w 0xac436385e10dd6 0x7ec4578b8f147e 0x1464415884704be 0x143c47688810a0a) (w 0x144c2888ba511b2 0x322c430863111ca 0x189c22e8a188a0b 0x1b1c366828b12c6)))) (q (q (q (w 0x211c12f81fb041e 0x233433c81331056 0x18c445f88e50a0a 0x218428885150c66) (w 0x174428788ed1916 0x86c4de866e8a0b 0x22bc1d285af030e 0x211c12f8c7f113a)) (q (w 0x174c2e885151056 0x144c43088ed0bae 0x322c282850f11e2 0x86e3ec88d8830f) (w 0x26b43cd86db0fde 0x2204415884704be 0x17742e88c8b10c2 0x143c476850511e2))) (q (q (w 0x61c45f864911ca 0x58c26d821a8a2b 0x19e4415884702fa 0x19244728515119a) (w 0x14144788187117e 0x143c47685d10ba6 0x144c2888c8b10c2 0xaac48f417d9102)) (q (w 0x1dd43d289ad0aee 0x1d643ab875d122a 0x61e2ee85450a32 0x262a10dc1f90455) (w 0xad2115c51d0a36 0x294c52745059552 0x17540be450f8bf6 0x144601f82fe82fb)))))))) (q (q (q (q (q (q (q (w 0x29c289c2d50775 0x17460238a5c8a2b 0x174e2588b9f0959 0x19e6230854f0c29) (w 0x1fbe05382d51071 0x20ae23783e90935 0x1e0a423c41b1681 0x19943b24861803e)) (q (w 0x11c32f86c29103 0xa3c598465f83be 0x22be21685fa913b 0x22fe2f082590bf9) (w 0xaba466c5dd0e49 0x15d246cc26303b2 0x23b62bd88e58326 0x2512478c421091d))) (q (q (w 0x19cc35549bd86ba 0x2d06197857c8d57 0x2e3e1aa83590619 0x1aac0ab4b9f859a) (w 0xa5414786b88d57 0x322e51c891e98e7 0x2e40af4c8d8a8a 0x323e01780fe82bf)) (q (w 0x1332580c9ab1601 0x6642be4c918b06 0x254e16a89529927 0x23a264ac0ad14b9) (w 0xd542bd417d82fa 0x99456048e986ba 0x1afc39684389583 0x149629285fc8873)))) (q (q (q (w 0x325e30785db0c29 0x238a64cc5e10bf9 0xa4c30b4c9b8aea 0x9b40ba86e2993b) (w 0x1496131852484db 0x3262113c227126d 0xd6c2ba46e384aa 0x1ac021435386a6)) (q (w 0x15642508afa8087 0x106c3894c9989de 0xce45a04c9f885a 0x2d0647483f50872) (w 0x172c250855918c9 0x328627784b698cb 0x3282651c0e30561 0x5f40c44ca18942))) (q (q (w 0x24be0be892e8313 0x281a4f8c17d13e1 0x5f413a4a0782fa 0x27a60be89e884eb) (w 0x9da138c17d04e1 0x5f4004427782fa 0x214e0be88528013 0x4a007c17d001d)) (q (w 0x5f45ac401382fa 0x2d5e0be8b5696b3 0x2d0a0f7c17d03dd 0x5f46124b4382fa) (w 0xe760be839c984b 0x1d1a0bec17d14e9 0xa4435c4a758012 0x329e0098718994b))))) (q (q (q (q (w 0x1cda39ac1750e69 0x32a60048013001e 0x2b4408b81130f55 0x4c0078a748f57) (w 0x4fc29884b894eb 0x4c3744ad189fa 0xa940c44cab8012 0x32be12f8602995b)) (q (w 0xeda658c587041d 0x3c6534cb3859e 0x6341574ca78012 0x1ae262ec20f18ba) (w 0x1f0a65ac25104b6 0x29c41f4cb784ca 0x32ee65885fe9973 0x12c265ec52d0975))) (q (q (w 0x18429e4cbf893e 0x14f607f860f00be 0x188e2e582a50c45 0x622660c06f0105) (w 0x3fc07c805f01a6 0x3c00a40f9940e 0x1002661c0090026 0x14ec30744018bbe)) (q (w 0x96c09a820e8a77 0x32ae0078caa998b 0x331e011825b0981 0x15ea664c4250fc1) (w 0x29e40c44ccb8a92 0xb5c6314a79940e 0x333605282a698c7 0xaf46314ccf8776)))) (q (q (q (w 0x33462a6861698c7 0xaba0cbc197041d 0x65409e4cd395f2 0x30e661c84de99ab) (w 0x92426d4cd789f2 0x336e05087dc99b3 0x1e1616a80490f09 0x1ee266ec13f13fd)) (q (w 0x157426d4cdf8092 0xe3c1c9877c99c3 0x62406b871e99c7 0x1c7e32188f881af) (w 0x2b9223bc4770ef9 0x151451c4ae58096 0x7060e0810c9473 0x35a540ca810f65))) (q (q (w 0x1bd43c040d784ea 0x2b0c1128c6e99cb 0x333e667831a844b 0x15da673cccd0635) (w 0xcc6164ce9831a 0x2cc2019c4bd0972 0x72e2f281ff0396 0x2b925adcb5b1585)) (q (w 0x5542664ae583d2 0x147c63845498a92 0x11042278012985b 0x292e52583b698e3) (w 0x2b8a675cce50565 0x2b8e5e28bbf0a86 0x1942676c1b50c2d 0x18dc47d46518bea)))))) (q (q (q (q (q (w 0x33c60ea82b299df 0x213a679c5670c4d 0x27a267ac2930c66 0x1c241894cf785d2) (w 0x33ee314884c99f3 0x292a23bc47f08ed 0xa546694a4b85aa 0x8de104823699a7)) (q (w 0x15c45d34cfd8552 0x434611862699ff 0x4fc564816c9a03 0x1bd43678c5c9593) (w 0x16442ce84bc98bb 0x3416382827e9a07 0x14fa561cbcf1585 0x31743d44bcf8336))) (q (q (w 0x341e36d8b9a98bb 0x262a684c54b1315 0x149a685c42d0836 0xa8c53348819102) (w 0x1240ed850494cf 0x2aa655482b09a1b 0x335a687c0d501ed 0x25844c94cd78b8e)) (q (w 0x344e0ed82b29a23 0x15d2027c04f055d 0xb3c21c47078e0e 0x62221cc3bb0772) (w 0x344a68ac1e903c2 0x5324a6c38d129a 0x331e0538211198e 0x9b2652c28d1949)))) (q (q (q (w 0x123211dc23b032a 0x422136c575150e 0xdc41234a87925e 0x2dea68bc56506de) (w 0x13a442e4c37986e 0x1ce03981889a33 0x346e46884eb11e5 0x136a605c5b91815)) (q (w 0x1cfc2424d1d8ac6 0x336666c84de9a3f 0x2432690c5b911a1 0x1a9466ac1b719aa) (w 0x6240be8d1c9a47 0x79c368417d8b96 0x1b464bd8a9883cf 0x32b254cc0030295))) (q (q (w 0x13bc5de42a38546 0x28d651a8bd0977b 0xaba656c54d1a11 0x75465a4d0999ca) (w 0x32262a38c889a3b 0xec2368c6d11451 0x84204bc097081a 0xab60fd8293055a)) (q (w 0x31e21d8c02f159d 0x13ac595440d87d2 0x2cae160879e959f 0x345a0c3c4e5030d) (w 0x141c6164c798ac2 0x8ae283822a985b 0x2b5a644c5091911 0xa5c0e54ad782aa))))) (q (q (q (q (w 0x28d62728a348397 0x2d023cac4eb0f29 0x2c1460d487590ea 0x2b960888ae4960b) (w 0x12ea43ac875077d 0x1240634b4185d2 0x345e31f883e9837 0x230a692c6331065)) (q (w 0x168c3074d278c5a 0x1b4636882b09a53 0x1f0a695c5e31315 0x1746894d2d8142) (w 0xa94679405d871a 0x15845d2438d88fe 0x268223fc4a109e2 0x7041234cf38a9a))) (q (q (w 0x15444ab8b9a8383 0x18ac47d42478526 0x7640ea86ba92af 0x1bee37d8ca49a5f) (w 0x1ae2698c63d105d 0x94412d8c7319e6 0x31cc1584cf39a3a 0x110c2298caa9a67)) (q (w 0x2cc1d489949a6b 0x34e601883ce9a6f 0xaca69dc2e70cba 0x31cc68ec2b11a3a) (w 0x16405c80fe9a7b 0x4341b1808a9a7f 0xb8425f436380e2 0x1df26a0c5bb0a6a)))) (q (q (q (w 0x1a326a1c44308a6 0x1241c58cf999f2 0x7646394d459836 0x12840a2865c9a8f) (w 0x94c13086b89a93 0xac46a382b49a97 0x95c13386b89a8f 0x264616c89909a9b)) (q (w 0x32d26a7c33b05d5 0x5be69e8d4702de 0x84269ec1d30565 0x2cc4b74d4783fa) (w 0x354631488c692df 0x96c10b818d0569 0x355631488ee9aa7 0x355e12d81d90559))) (q (q (w 0xb126acc3a90799 0xb84194800f0026 0xb241ea4d5b85ce 0x3c0048b570026) (w 0xbac61f4b578652 0x357e31f88949abb 0x21546b0c233103d 0x14f40308d5c9ac7)) (q (w 0x115c2dd80ff1a7e 0x357611988328a7b 0x29d26b2c6291149 0x3e26b3c44308a6) (w 0x269458d40f98222 0x1eb258dcc43091a 0x1ac0424d6983b6 0x1dce35d8772810b))))))) (q (q (q (q (q (q (w 0x31a4ebc51713ad 0xca41644cf999f2 0x20b427488268653 0x346668c88629ad7) (w 0x123a6b6c03f0219 0x35c61bf8d6f8852 0xad415881d91949 0x31c00c80e49ae7)) (q (w 0x3963518691013a 0x10ea1c1c3831add 0x10644384c47988e 0x33c26b7c48d0912) (w 0x35cc6a58d758522 0x326a6bcc6dd1aef 0x35ca64dc5070a12 0x7416f4d7b9a96))) (q (q (w 0x35ca6bec313061a 0x35e26bfc6dd196a 0x28c1534d818706 0x361601184ac9b07) (w 0x361e19f833b096d 0x154430b4d898732 0x2a5e1d38a969b17 0x199a5a3c047168d)) (q (w 0x183a270c4e11476 0x19144324d8d868a 0x199436046458c7a 0x20ba6c8c1df1b1f) (w 0xa4c4194d938c7e 0x179414b86189b2b 0x13ac16a8b708c33 0x238c1c38c9a96e3)))) (q (q (q (w 0x21145d3885e9937 0x142e16a850a9b2f 0xf72563c55b158d 0xe841f34d998b2e) (w 0x36761c38bac9b37 0x185a6cfc9d10771 0x1b3c493879b19fe 0x7ec10882ad0d8a)) (q (w 0x2fac24d42ad8bba 0x23c50b447188e2 0x42408683d10736 0x356c23483a70936) (w 0x23e17382e108e2 0x2b6a19ac3350a4d 0x55456144718856 0x2ac426c4a178532))) (q (q (w 0x266c4b24ab189b6 0x33942bc49658156 0x4bc09885ae9337 0x2fae4838b189587) (w 0xbfa67fc2d51631 0x32aa6d0c361001e 0x16446cc4da38726 0x11842a5861a8b23)) (q (w 0x31c00e83be9b33 0x25543a48691014a 0x111454b4da58e7e 0x158417a8afa952f) (w 0x2f4c5868a3295f7 0x2e865d08b129b4f 0x36a630785e70cad 0x51425e802902d9))))) (q (q (q (q (w 0x128427884d89b57 0x9cc06e4dad8b8e 0x10463240dd8bd6 0x91414442739932) (w 0x17045a883d0848b 0x2d4620b831a8513 0xefc1dc801d1655 0x2ec4c74c65818e)) (q (w 0x8cc374498f8b86 0x1c543f180149b5f 0x36c620984230856 0x14ae35d87690a55) (w 0x12f25a4cb490dd5 0x32242ba4db389e2 0x4b409884de9b6b 0x11e42398a749b6f))) (q (q (w 0x12f45f88a629b73 0x1ba25f8c4fb0b66 0x13fc3744dbb89f2 0x21fe1c9887e9b7b) (w 0x4c4096800d1871 0x24f649e84629873 0x32026dfc3930935 0xc32640c1310256)) (q (w 0xd5e1ab8dc185e2 0x1d7a6e1c535097d 0xd8417f470b8e16 0x4c409583229b8b) (w 0x2ebc4b08d988647 0x2a46548878292c3 0x31bc0ec8d81141e 0xacc158886d1662)))) (q (q (q (w 0x1bc434687a50e86 0x371e14988050fe2 0x16e425c84ff1019 0x31bc11588111002) (w 0x4c4095886d1662 0x372628b85450fe2 0x35fc6e5c2310fd1 0x1234406833907ea)) (q (w 0x1e9c37a8963145a 0x1dec2ba8dc90f52 0xa4c40287f11b8e 0x13a41c385450fca) (w 0x33ae6758c4e900b 0x11844b085831759 0x151467581d5100a 0x201627483870526))) (q (q (w 0x258625c83230a7d 0x3400880071111 0x2ba6574898a975b 0x20526e3c5d1018d) (w 0x1cdc402880d0c52 0x20160068011000e 0x1c0088dbb09b5 0x3726098812d001a)) (q (w 0x3400380111b75 0x36dc31482489b9b 0x17244028dc91b9a 0x1c008856f0e5e) (w 0x2016406817f001a 0x446e4c2310dd1 0x1fa46e7c00d000e 0x20343a486f5049a)))))) (q (q (q (q (q (w 0x1cba6e8c8051022 0x123422e880d156a 0x28b42118715070e 0x1c40288111ba2) (w 0x1f9a402c00d0022 0x16d4098812f0c3e 0x1f9c6db8249074a 0x36ec2e3817f0262)) (q (w 0x3400380110ade 0x25844004dd19006 0x1fa417785b7151e 0x37342118c7f1b6e) (w 0xa4c40a86291022 0x5e42b78dd10fee 0x200c2e381310256 0x1ba20bcc805175a))) (q (q (w 0x44401817919ae 0x4c4096800d000e 0xe9456a4179975a 0x31fc38a83eb1003) (w 0xa4c40a86291022 0x44003872f0b92 0x130c4028bad001a 0x1ba45d68dcb02f2)) (q (w 0x5e60068011000e 0x1fb4401c2330fc9 0x347a0bcc80d02f2 0x772402c42316e2) (w 0x20124b0c6730d86 0x2dcc1114805870e 0xa5c5984a8f8fd2 0x2dce3bd888495ab)))) (q (q (q (w 0x2eb6167851f1205 0x202a5bbc41716ed 0x4dc4cc890709a6 0x347e2368a3089a7) (w 0x136c6dbc6330491 0x372e2e384f11366 0x15bc26d8db709bd 0x171c0bf8131025a)) (q (w 0x446dd81790ffe 0x33fa096c00d000e 0x1f62098c7970e9e 0x1c5c09687370fe2) (w 0x3400380111006 0x4b43198814825b 0x373c3a381790ffe 0x3400380111022))) (q (q (w 0x97c1328a8e825b 0x4ac006812f049e 0x5e431f87fe825f 0x7543c1412d825a) (w 0x5fe0ed82b482f3 0x22223f8c44d131d 0x44003800d025a 0x17241f683dc825b)) (q (w 0x3292401c46d1112 0x200a4c7cd7304c6 0x200e09682c9058e 0xc7c19286290ef9) (w 0x2b4a547c12d064e 0x36f44f44db78b9a 0x28b439f8b710e22 0xc9416583eb0e2a))))) (q (q (q (q (w 0x36c42b78327063e 0x16dc38c812d058a 0x314416482c71b6e 0xc943be8a8f1006) (w 0x1c46096831f064e 0x2a3e1f58c7f0e29 0x2b4a6d8c6291111 0x4b42e682c9058e)) (q (w 0x2b4c547888895a7 0xc7c192880318a2 0x1c443a3812d064e 0x1c446d887188e23) (w 0x200e18084ac8e23 0x4b416482c71039 0x13e426c481d8b92 0x186c4c985430e6e))) (q (q (w 0x1cde09682c70596 0xf8c1f68a1918a1 0x1cdc3d389630b92 0x172414986e9103a) (w 0xc7c19282c7064e 0x1c4438d812d0592 0x10b45d646e99112 0x1cde05286668e23)) (q (w 0x137c26c81c90ad9 0x137e1f58baa8393 0x1df43748daf15b9 0x4b418f8327064a) (w 0x20761f483cc8dd3 0x3d2547c5850f65 0x4d46584ad380be 0x2ce25d6c92304d2)))) (q (q (q (w 0xc9c18f83250dd2 0x2dc468246e9825a 0x82c5914cb1870e 0x241c48a85130966) (w 0xf82682c2d512aa 0x160c5254daf88d6 0x16a43f34a4b8b0a 0x168c1a18d8c9b63)) (q (w 0x292c2fd45958b2a 0x9fc1a986f89b1b 0x1be62108415070e 0x8542c3858d13f1) (w 0x245465d421594b2 0xe4c57049f99332 0x9ac4b24a59871e 0x32ee1f588b692cb))) (q (q (w 0x213c65d80a71149 0x241c4a983b69977 0x13846bd495392aa 0x2a8e55188fa9af7) (w 0x36de1bf8427091d 0x20ca563c2f5158d 0xd469c4aa39546 0x2341b380829a73)) (q (w 0x1cfa6ddc11d06cf 0x1b1a6deca2d13f2 0x8cc4344dcd84be 0x23ec6e8c8331b9f) (w 0x113441588b69ba7 0x23c1e64dd5918e 0x205424b8a59074e 0x46432483ef0b6a)))))))))) (q (q (q (q (q (w 0xd2c6ac408f918e 0x1ac03383b10e36 0x23c045808d1baa 0x4641f785b502a2) (w 0x37c2084067918e 0x29642ed871b074e 0x26b403584970926 0x67c46a8083011a)) (q (w 0x1ef408c8067027e 0xa2c376879b02fe 0x27cc36389990d9e 0x4cc0b5816903f6) (w 0x97c32488f70412 0x19e463863f11fa 0x1b3c28c879b195d 0x34e44f988d50826))) (q (q (w 0x23f412f8067028a 0xfbc324863f11ee 0x137a033c133118e 0xc445b808f874a) (w 0x37e45288fb006a 0x15cc16689d9091d 0x127c2728bd10962 0x1b344b186cb0ea2)) (q (w 0x2ad422e8d6e833f 0xa3469b86bb0fc2 0x67c47089790e36 0x258c2da888f11de) (w 0xfac0ec81d50d9a 0x1ef406f88b7074a 0x4cc15a82b102fe 0x15bc32a89990dda)))) (q (q (q (w 0x374c03384810552 0x229447d8aa31066 0x2b9460d87bc81bf 0x34dc04d81510e36) (w 0x115c1f587bf1a72 0x37c12e87e1116e 0xaa4104856f0caa 0x20cc6e980670902)) (q (w 0x2a8c46a88a511f6 0x2ea206fc6cd0d1e 0x1b0c0ef8ab508ba 0x23bc0a8818b0ce6) (w 0xd401884de833f 0x22dc146819f074a 0x93415a81ad0412 0x1bb406f8a8d04be))) (q (q (w 0x19c366899912c6 0x23ec55188331ba6 0x32ec4ca4067914a 0x97404d88fd0fc2) (w 0x7ec4f9821304be 0x1f8206fc1330412 0x97c12e88fd17e6 0x67406f85a513e6)) (q (w 0x82409981510342 0x32ec22b83ce81bf 0x97c12e88fd0fc2 0x8240fd89f30426) (w 0x19c06f80350062 0x23ec5518dd30266 0x11ec5704067914a 0x1efc55a8bfb0806))))) (q (w 0x37e2da83eb074a 0xd2405f8bbf1025 0x2b846ad83cd08aa 0x2ad406f847b08ea) (w 0x16d445b83eb074a 0x20cc03381450412 0x19e47d88a51546 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26911195140),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,129659803073003585993244677),(19,1121523314164293729),(21,8117414157133615939717),(22,11879637126),(25,73753035317191154599231637),(28,9076843046387410083975),(30,113260906021007),(33,891803995416363143),(39,279807093712908628154984661040),(40,11275468937),(41,131956429430928),(46,4169401060404111065105),(51,139649050722388),(57,837764099563708551),(59,8191282198221545406598),(64,154487894016080),(66,7674566190327542120583),(71,1121514519011033236),(74,12081062043),(75,117661972979867),(76,118209647976595),(96,594278926303732231058777817224),(107,9408654724793481052317),(108,4686022487209388245054),(110,9334921800491271078035),(114,1950091625946628101),(119,436899746758688776),(124,76472675441733133644497041),(141,136350247157824),(146,6247244621162532862840330510303236),(147,1139534415213011092),(148,4612122914324513988628),(150,1335409),(151,9002970464309477908541),(152,14056905430107952029781),(156,1315079681447600132),(157,1315106070263595045),(158,1315106069726666756),(165,810742502202318980),(166,1387155418031472676),(167,1026915284316102788),(171,161635054764071),(174,5152341178370962201361577613508743),(175,8449599696438547423365),(176,126455515504774),(178,154485746286640),(183,122113314269304002955452469),(186,1806001728584532012),(188,279806487847978713394897584132),(189,1121523314164293758),(190,631419546256495266526410383522),(191,1441214007528095761),(193,140204444410069),(195,108505778346419773397311553),(196,102266259734690),(203,11363685274753373192237),(217,170427658133519),(219,169330495365156),(222,129359121261711106125381646),(224,9371945894126724317326),(226,3137893),(227,102266662445202),(228,628947897750361596845895565510),(229,572017632392921147),(235,1441187618913361937),(243,8892267488468502978696),(247,77077913146324988097437841),(259,1144052860663316666),(262,1387141674136010772),(266,37782326446705681499455508),(269,170436315299878),(274,63477898215842393308977721029321072691),(275,1860053722890649639),(277,279807395833728110513388732462),(283,16644571189),(285,307041168638461097597651427356),(286,170428396429350),(288,18925707291),(289,126035017979635242799349786),(290,9298023808193461977243),(291,4685936917165254262831),(292,1144046262788087982),(293,9076897086833086128283),(294,1441220604597878837),(310,34156213174255431157792848),(312,869298643609600157),(313,1148550411634647175),(314,851279847053607069),(315,1139514621721690274),(319,12101573074642400837702),(323,9298023808193998979227),(324,4645216558143371612435587165077638),(333,38085074315869460290191404),(337,140200551743650),(339,27448066052),(342,314474553079606475709112295444),(351,67),(353,135254628827351),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(367,11953940565911115702276),(372,116561924366468),(373,125358017388676),(374,125358554259588),(377,179227241070663),(382,73753035317191154129739940),(383,126457663250566),(397,15053020595190753755202),(399,923326993851793540),(401,1099005867796832419),(402,932334193106534532),(403,986377388634980484),(404,65894242622850078675615876),(410,13429734148748914237484),(425,13577312604388730724423),(427,108210962388052657274740804),(431,128452427041132916653998094),(433,7637807827212716613768),(435,7637744768020833730696),(449,1585329197751574557),(454,1148555360443424943),(459,72846082459336082153635976),(462,71939646596761015184359593),(463,1026939476591943827),(472,108313439338637),(478,63140865368410444705342629295335899156),(487,990910679573102740),(491,1148539965267435730),(495,122060287959238),(498,314474553079800153585719410768),(507,1585320401255923739),(511,1720444885033402462),(512,126035128804232467466305562),(515,1144052860663341242),(518,1139534415213011077),(519,5152356035465265054677792078405787),(540,462804624196584106184806590227570263031828),(557,8744765618765524730012),(562,1576329145188327502),(568,4612194980717128024093),(571,140204377366732),(575,1148554809681158351),(581,571992890830897190),(593,15436906723),(605,1062977070777794724),(608,450396249573859332),(617,126034501659974902866935813),(618,74357129233561402807320628),(622,123314344747336099095494722),(624,222669895647261),(642,292766964349304840),(645,1603340298196131925),(647,37783433354955438108090450),(648,126457663250575),(649,1531279404348096532),(650,1531279404348096565),(658,14020088513049668362285),(659,13429734148748914294828),(660,13429788193594314162220),(661,307042076882518952194490089516),(669,76473782561661419192287405),(670,5132043909859360477564570795409553),(671,1135039063399170220),(672,1135037413527748780),(676,13208377720715449483311),(682,13503521126143398363182),(683,13503584176538181550126),(692,1144046262788341934),(693,1080995317645164718),(694,1144046262788145326),(711,1927607717301207090),(712,1103503968993730758),(714,1139535514053419196),(719,1387141674136125469),(734,16443154556),(738,136905774579814),(744,26642759689),(745,881501563393400308432514744324),(761,9335097462319832735908),(768,114852565098902885036040252),(770,1139547607002906676),(774,4169401060405453291540),(780,210015244501051),(783,9408938487307757568178),(784,138555311251631),(785,1148555359436914863),(802,16980516928),(808,1144050660901650557),(813,26105888772),(814,8560320698775009263749),(815,33852358140129020014100489),(816,9371959420870940672028),(817,1148553160883421371),(818,1751958533056086060),(819,27179630596),(820,12101573076292473503812),(821,881516070650823149021578166292),(822,8117553784115428565140),(823,572025878327337020),(824,562996686222671901),(825,1769972931565568044),(826,176479200354396),(827,571992890159792166),(828,14093884496543895789647),(831,3318029),(833,3481873),(837,153935184723973),(839,3514649),(840,3547417),(841,3186971),(844,3318043),(845,3350811),(848,3514653),(849,3547421),(851,3252517),(853,3911169142677341306919),(854,62871706577752443885592712),(856,128452426897000134244352014),(857,124826092160020613624643610),(858,999887088206897294),(859,14352044320389790793794),(860,1819512527466643500),(861,1842030525603495980),(862,14499618272979467206722),(863,14794766178158820032578),(867,2398355985748044693540),(868,12101573076290661130248),(871,3547445),(872,38386863053418398359134228),(874,138555176788092),(877,3547447),(878,14942340130748496445506),(879,4686036006802551218229),(881,1711436585125814331),(883,564567156693471044646867304605),(884,80273342496881),(890,3547457),(891,3252549),(892,4103783585772571132480491358225616595417997378),(893,1463728157374275628),(895,3318109),(899,12138466567739165966416),(900,3481929),(901,1616849446199934984),(903,3318111),(904,14021056788619625930829),(905,14610298737421724516418),(906,954843394345042004),(907,864771401797632064),(908,1134987379439861884),(909,1143994578694602878),(911,136355616923772),(912,563012082002829357),(914,14093884496544566927454),(916,1080944183911415920),(917,2150173130585465956269840052797468),(919,117657543164036),(922,1580821747216007212),(923,222656809418773),(924,1008886589873487968),(930,3579082725450198777904),(931,810728206269186100),(934,126034501659974905484714052),(935,3449189),(936,3481957),(939,3383655),(941,3449191),(942,3481959),(949,414377899525832712),(951,2150175605558518084890695901233196),(953,277332120402588641210264829996),(957,3481969),(958,136354073264332),(961,3911007013090755969028),(962,4612194980716322758673),(963,8855473082259450224692),(964,1144039658134085701),(965,138554573168781),(966,810733703222796349),(967,7047444454062500708488),(969,14056927951404959334448),(970,4612194980717128286244),(974,3137845),(975,32039670540121858879537156),(981,88514981232656),(985,14020088513050473963612),(991,1121517267924459668),(992,1531279404817883165),(997,12101573076292473487368),(1004,38388006967746290856239157),(1009,8117535783463230546077),(1011,9187550532977523703905),(1013,9224493560170953719986),(1015,1878056575655444533),(1016,1013428127954018461),(1017,436895898468384797),(1018,8117540287063797440645),(1020,15053034108739421585474),(1021,436895897662758920),(1022,13208440776058035019846),(1024,9076834030941080559750),(1025,107598382910851810973065287),(1026,4612194980717128302677),(1027,3837359667078345818120),(1029,11363649242107861958661),(1031,1878069770868924493),(1033,1121522765549723795),(1038,73752777022235678772707524),(1045,8302025743299115614368),(1052,15384967400829514850324),(1059,1531292598890307652),(1065,869296994543485073),(1072,32038969451239472898547733),(1078,1720444883154198590),(1080,123314603042287727034376258),(1082,33618328954093348772453064021560416958756012916756),(1083,72845344589573134576918664),(1084,139102919516317),(1086,3023129),(1087,8302034751047588880529),(1088,277331515939669825596911108140),(1090,500916249433740747871160036878566971506754),(1092,136349240836228),(1094,4686035998008270356542),(1096,572010485097603134),(1102,1720444884026400827),(1111,14020088513050138288205),(1119,1711436585125765173),(1126,14093884498193834369118),(1132,11806479219254303899693),(1138,111225344864159681416142893),(1140,13577312602189103489072),(1142,13577312605488242360365),(1144,1585320400853270605),(1151,436900846270316552),(1152,1720444885033271358),(1153,114860497212369227316109380),(1154,1720444882952806462),(1155,3416421),(1156,3023205),(1157,1387155418501259314),(1158,169330495422517),(1159,9408812373322977894598),(1160,3383607),(1161,2547993),(1162,3416445),(1163,563012082338471996),(1164,4612235516962065334364),(1165,7564052382712138514580),(1166,131401304367238),(1167,14093884496544566927422),(1168,257522057164172478927826354196),(1169,14020088513050473570349),(1170,68010194893611054185111712),(1171,3383679),(1172,3137917),(1173,139104931807296),(1174,136897519943744),(1175,106115691282594),(1176,13208364209916567396422),(1177,2531613),(1178,227799103071384261606796066828),(1179,1860053722890649650),(1180,3121473),(1181,235851754471441),(1182,32040076422541273222185026),(1183,3137889),(1184,210562987049040),(1185,3449141),(1186,38085074455495893286748226),(1187,140202229817554),(1188,314474553079800153585719427120),(1189,1441220604597764125),(1190,4169401061503622692881),(1191,8456732736),(1192,1860056471401144358),(1193,126034354072506568653963300),(1194,3416405),(1195,139104865886334),(1196,7674633757517434462344),(1197,228704928890960),(1198,3579082728199984545812),(1199,2531609),(1200,32038895664264827462058000),(1201,3514721),(1202,4612068869479248314397),(1203,314474553079809160784370073648),(1204,3449173),(1205,227806659927749087301724176396),(1206,25692699239112873404039188),(1207,8117526762517664342163),(1208,1720444885033402430),(1209,228702781145136),(1210,1720444884831944769),(1211,1720444885033271361),(1213,3137857),(1214,38388006967746290789105712),(1215,3137905),(1216,136905640345652),(1217,22078980104),(1218,62870636653085369849487502),(1219,16980549716),(1220,1531277205727518788),(1221,262470492037476332793191841836),(1222,15385147558008749203476),(1223,122113314260296803700711487),(1224,13134550210371207331845),(1225,14093884491596093440062),(1226,9335025395928627650708),(1227,13023964316573926596628),(1228,3416373),(1229,11843318662559812943920),(1230,1139534415213011140),(1231,2924885),(1232,4685968442362645954608),(1233,3514709),(1234,1585336894333083677),(1235,9335052421375286984858),(1236,1711436584052219964),(1237,1585336894333083733),(1238,14020088513050473963580),(1239,1860118046267129918),(1240,85838345315539249942134796),(1241,1121523316177813670),(1242,3121461),(1243,4612235510911798231069),(1244,3121509),(1245,1391681012522254396),(1246,38085258972478975867715650),(1247,1445688469291941908),(1248,38388006873149807557754918),(1249,98966516178965),(1250,1396185707835703334),(1251,8523395679932774629508),(1252,74357239914028594649227462),(1253,1108004270018969747),(1254,4686035995257544884284),(1255,74357940935341590908985522),(1256,1387154318989631508),(1257,2941257),(1258,2271904730338006202848682145497134),(1259,9003042556540749717573),(1261,3449161),(1262,3837359668177857445896),(1263,3837359668177857462280),(1264,572024229797994543),(1265,1531305793096949828),(1266,38386973864503724162400276),(1267,136904499298368),(1268,623995533130310267332200071364),(1269,12544222866021097775172),(1270,4612235510914550038588),(1271,4612235510914415722556),(1272,623994323909329235074650570885),(1273,169328817643556),(1274,13134635782615975370788),(1275,2793801),(1276,15385147558008749203492),(1277,9408956492909435797708),(1278,175930383802416),(1279,9335097462319832473764),(1280,4686035991410395021341),(1281,108210298332288151586324518),(1282,170428463489062),(1283,1139514621251829917),(1284,9002984002601855197205),(1285,1724931989905834064),(1286,314470321470415540720478142508),(1287,307041168527758110209454997532),(1288,1396185707835727910),(1289,12544222866021097578525),(1290,1711437685778513980),(1291,38387896273771601955954735),(1292,193521630584926),(1293,4612172460519632535612),(1294,194068164886588),(1295,3579091739246523301948),(1296,1026926273861558336),(1297,117661570228358),(1298,16711860417),(1299,4612235510912603635741),(1300,2398355985748044693524),(1301,562996687028076597),(1302,193521630584924),(1303,228706002673756),(1304,1108009218291196117),(1305,1783483730447679532),(1306,34156213174254881670037540),(1307,562985691710398502),(1308,108203546882508916916019270),(1309,18790645765),(1310,16711860288),(1311,4612235516959917588540),(1312,855780147206504593),(1313,572025876515299366),(1314,13577312605488242237457),(1315,3514697),(1316,1896066026362781764),(1317,4538385488073689104469),(1318,1531279404817883156),(1319,1531279404817883218),(1320,139104932397168),(1321,3121493),(1322,40546159957512829663711936759556907028),(1323,114860497212360430753120276),(1324,9371959419221404950654),(1325,4612100396326377136148),(1326,26642759684),(1327,1711498158918287452),(1328,136902151143476),(1329,9187541525778134745284),(1330,107598382910851809831845897),(1331,1148539963320828061),(1332,74357940935341591244529842),(1333,1026919676791791668),(1334,563000536660975669),(1335,9003056068993060470853),(1336,3099350270547792666628),(1337,4685968444013859700798),(1338,981897982156111924),(1339,136905372270718),(1340,626464157218722869561577939092),(1341,8117414171977224265868),(1342,37783433354950489835978772),(1343,7084360464604760604757),(1344,7708197100478707265419444872773700),(1345,8855473099851636269140),(1346,15385147560759206117436),(1347,8191223658023996358810),(1348,1589827848435712068),(1349,3837359667078345834564),(1350,136897654390896),(1351,14020088508101866258515),(1352,84628718380037133455179820),(1353,102770058244436240212721684),(1354,139654687866932),(1355,140202431127709),(1356,810742502202318983),(1357,1932101420115869764),(1358,138555176222784),(1359,999903581619593363),(1360,18791604244),(1362,95668787273862),(1363,3449113),(1364,292768064666238984),(1365,106398017173118718021640212),(1366,16711860405),(1367,16711860276),(1368,74357719601440902301991080),(1369,1002765588071216758497387053122),(1370,136904097587413),(1371,1477242807164370961),(1372,4169419077553345839172),(1373,1067447680156934276),(1374,75264192600716641195188359),(1375,999903582626226321),(1376,14020088513048594620445),(1377,1126035163149123747),(1378,4259943270605241460843237250735485208987566159),(1379,74357830281905344760963279),(1380,604184865318429917036764512392),(1381,9261364533069014925476),(1382,1135032458745126981),(1383,1603343596529541197),(1384,9003096601389706879145),(1385,56825896815999337094086801),(1386,210015244632123),(1387,13209264929842041069615),(1388,136354408882380),(1389,4612194980717128286268),(1390,981897982156210240),(1391,1720545490481061935),(1392,1144034165945630846),(1393,7464543298107294409687738402742352),(1395,1585329197751640141),(1396,33615797797734080989287648863071428972138501357612),(1397,3137817),(1398,1144046262788145329),(1399,1585335794821406800),(1400,14020097521898996146236),(1401,208915598762076),(1402,1711436584052031547),(1403,9408965508355497582782),(1404,1720444884831576111),(1405,9408884439714182652111),(1406,1720444882952527919),(1407,106696706583009124745256968),(1408,479138676634410564464328488649847200038956),(1409,13429788193594314162225),(1410,484580867950477526198262923972349360717860),(1411,1139542110049312935),(1412,114859759342597481028878381),(1413,14020088501504192159789),(1414,1711436584052072507),(1415,1004420927289540672),(1416,13208337187768912715823),(1417,841831266974935055394060533764),(1418,13208337187768711766095),(1419,1135029716073300092),(1420,13134568226422474448964),(1421,980554901272097694702830632989),(1422,9003002018100078477460),(1423,175934544551998),(1424,1441221708136063035),(1425,940942028867007175288410374204),(1426,108312969494662),(1427,1477237858892283921),(1428,7708216907519667890909368912805932),(1429,3911092595229719101444),(1430,118761684983879),(1431,14093884496543492988990),(1432,1720444884026376251),(1433,8892262985418631422092),(1434,1085494518219399313),(1435,2271899778577775274351287710793772),(1436,119861130412236),(1437,1711471770773463132),(1438,1108007568553976006),(1439,4949452701895914736453497207259144),(1440,71335183677954199131553924),(1441,626471413061253001856599474333),(1442,1117011469273759942),(1443,1477237859160735749),(1444,1445725307562344510),(1445,136354073264205),(1446,14056905430107817787460),(1447,73752887684684622807072900),(1448,1010196854899879905402200621122),(1449,193520556802127),(1450,292768063860932616),(1451,604183656060532902276514807956),(1452,604183655986736918782690312340),(1453,11474370266987869544486),(1454,197366498344998),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,4685909895568832315421),(1458,76473782561670216627486877),(1459,71939646596776409689276550),(1460,1004420928095387712),(1461,1080987069898653895),(1462,1585320400853245969),(1463,1585335794821480477),(1464,15385147569556373119061),(1465,578500629091714717540809447373010123718722),(1466,1148541614467727558),(1467,1711436585126076507),(1468,9076770979996205965510),(1469,74357498236005667501834374),(1470,3579091739247865643028),(1471,13577312602188096593959),(1472,4686022494356415168604),(1473,66498484090639526938181777),(1474,2555893127110045134517148351823938),(1475,6493974569610130817159),(1476,1144046262788169902),(1477,12987985065750416711748),(1478,13134644787616005505101),(1479,1477237858758156356),(1480,130307430326404),(1481,314468809833471633322033012780),(1482,99143944953966092662456388),(1483,108211847831768195333365839),(1484,14093884491595489370191),(1485,1396172513696170031),(1486,1148538315999994054),(1487,1477288986652958799),(1488,102762605831901251879157780),(1489,616568497283720817802066059390),(1490,9408961004756541432034),(1491,14020088513050138124341),(1492,193520556818449),(1493,9187451443338951557268),(1494,114859316620751259287593005),(1495,1612350795918622799),(1496,34156213156237184021954608),(1497,62870636653085369849487496),(1498,76473782561666368001245357),(1499,15237506058024617820198),(1500,73753367372096930460377261),(1501,14020088513049064382509),(1502,9003096605238333579428),(1503,1121526065091354820),(1504,1108004270019092678),(1505,815243902068105350),(1506,1121527164602982497),(1507,999917878961823879),(1508,14130714927699797540944),(1509,314473646385435442613838397520),(1510,9003002018649834405957),(1511,1135039063399170225),(1513,14020966716625669070893),(1514,1531276106215890964),(1515,75566940623003906559590578),(1516,999917878961578119),(1517,169328817643540),(1518,9003002018649834406021),(1519,9187469459386929922181),(1520,604186074354943536044875022504),(1521,4686036005155297280085),(1522,4686035991409254170653),(1523,1531277205324726301),(1524,8302034753247350751377),(1525,15385071003415039746116),(1526,11363577191111095369757),(1527,1040450275608510662),(1528,616566985794377865346520776836),(1529,9335178530960543547549),(1530,1040455223477985427),(1531,1108004270019068111),(1532,38386973823958132034338845),(1533,9002984002601856114836),(1534,9335133486711153532949),(1535,1914087020935282696),(1536,572019281995890755),(1537,14130701413602044952646),(1538,238048629997616),(1539,1950087779065298964),(1540,1080994217999245484),(1541,9335137996365948010660),(1542,999917878962151559),(1543,9076770979996205392007),(1544,279807698323500494243930701892),(1545,9076798001593970188423),(1546,1130538761300148439),(1547,138003609223383),(1548,9003002018649833898131),(1549,18790645777),(1550,1108007568822436055),(1551,1135039063399170237),(1552,1387155418501308469),(1553,131957436235919),(1554,1013429776952729733),(1555,4612235510914549817373),(1556,8449563661043385147557),(1557,1950128462002274342),(1558,309519165997544756919495245870),(1559,1108003719926767687),(1560,14094316844858177626215),(1561,8892398122548000759940),(1562,193520556802065),(1563,609138741206458775317888958598),(1564,1108013067185864867),(1565,1148554810352263394),(1566,131957302001805),(1567,9261364524271848161428),(1568,20605184100368234344513846969725632540),(1569,193520556818509),(1570,459403448962834436),(1571,2515281262251981731506388558430236),(1572,1747451633954234372),(1573,3136239260595290284082),(1574,210560839303228),(1575,13577312605488242499632),(1576,1008926177124515936),(1577,3911115110478942584836),(1578,20771398479259925572409333558976823340),(1579,116558701961237),(1580,8744747577974843482260),(1581,67103352950438942177542276),(1582,948292295673354642096424132658),(1583,8560329705974398263431),(1584,8744770122914773704864),(1585,477431044229414981),(1586,841883855432555732500256227348),(1587,9076870068535266394247),(1588,9076838537839242788999),(1589,1878056576125411410),(1590,1108020213407473862),(1591,14093884498193834369086),(1592,1013431426018943123),(1593,14905541226988472623148),(1594,116561924366485),(1595,12101960390808498249808),(1596,1076487318427664544),(1597,1315079681447600149),(1598,15089914069593136472110),(1599,563003285440045109),(1600,1062977070777933987),(1601,1711436585126027349),(1602,9076770979996205637767),(1603,126457663250599),(1604,279808000370424893023302664236),(1605,7748766872050630666602952947974206),(1606,945894393560867997995703517246),(1607,66498188942734347585355909),(1608,13208422760010325221414),(1609,111225344837124888237309997),(1610,1787975785739886613),(1611,7748506940007999354957400151801950),(1612,1148550411634647238),(1613,1657456611449176161),(1614,1720444884832075841),(1615,119688268305299409180672066),(1616,9003096605238333579460),(1617,11806335077677747380245),(1618,1819512527936544812),(1619,1135026966690889852),(1620,1035947774888738918),(1621,119860593524904),(1622,2576145827664243249198766473297964),(1623,14020088505352482988085),(1624,4612194980717128228934),(1625,1531274456545771597),(1626,14905446628856040955950),(1627,756690507694350397),(1628,1008905279020638229),(1630,9335137996365947764900),(1631,13134550211474074664996),(1632,6494042131851214160008),(1633,981897982155915292),(1634,11363649248705133297709),(1635,762601290481541892260386742322),(1636,9371648620262064889941),(1637,111225344837137533896097839),(1638,224855832674325),(1639,6896281735733863701920086604939330),(1640,14093884496544566591535),(1641,115464222261428487545389103),(1642,11364509455477562056708),(1643,75264155684703894810968198),(1644,628947897750361596845895303334),(1645,136349911523349),(1646,9335097462319832473769),(1647,16644177929),(1648,74357830281905344559308966),(1649,1117016417277452433),(1650,3023169),(1651,32039855016569795229794325),(1652,111225344864161882049978405),(1653,34156213156237182209867824),(1654,14093884496541143916583),(1655,136355616923774),(1656,1441214007528112175),(1657,1000293939306801620495058313269),(1658,9187491957583924158516),(1659,5111771407403501709985383521550468),(1660,468418346409426952),(1661,1148554806257745972),(1662,16643530805),(1663,13134568226422474448981),(1664,631424986976148929156377723040),(1665,1112516666678870180),(1666,1032479775680835256241130979381),(1667,1950115267862741039),(1668,1661864000788856880),(1669,2535563671855448907461402672087084),(1670,508942496047464465),(1671,8117553768722064375948),(1672,13245334264205454065726),(1673,1441214007528112145),(1674,837766848812695697),(1675,1139547607002775604),(1676,1080990367291875392),(1677,136355549839465),(1678,122113314206249757130080309),(1679,1148553160010948821),(1680,139104865919076),(1681,14316060564865128243204),(1682,136904298528894),(1683,140204713115744),(1684,9335151509363719110844),(1685,2576170584952838601561957374214188),(1686,92369446412309),(1687,15089945617330784911409),(1688,16980517032),(1689,122113314269300151913250860),(1690,1139532216055480488),(1691,1139529467276009619),(1693,70126147164368727669645445),(1694,1441187619047596049),(1695,66498779238544706290983045),(1696,9335083949870810767524),(1697,1139547059999383758),(1698,508963937195294737),(1699,1387141674538803220),(1700,8560329707623531487365),(1701,14905446628856040898589),(1702,14905446626656480772125),(1703,125358352932996),(1704,1139547609955811424),(1705,11807303351597028188180),(1706,139104932053099),(1707,4685981937217804017684),(1709,1031444175731146949),(1710,139654688415870),(1711,1139547609150259284),(1712,136903426318420),(1713,136903425425472),(1714,1139547609150505044),(1715,9335047913926496256052),(1716,756683909819277361),(1717,131956831748201),(1718,999908531435208839),(1720,193520556679197),(1721,14906410425567597305916),(1722,175929444278319),(1723,14906410425567597305885),(1724,6490650879657268016648745269075997),(1725,792366254119457978484775043101),(1726,812186592599971418776158175302),(1727,53171412006152339592386521244270764078),(1728,58492522465415955934092620724578033693),(1729,224854557499413),(1730,107598382910851810972704773),(1731,9003056068993060839629),(1732,604187283280763150677002821838),(1733,14093884496543895502895),(1734,114852565035854140124397653),(1735,1373656164356964396),(1736,33853833920188962826453008),(1737,16980385960),(1738,139649251549247),(1739,114855037223830736656498795),(1740,14093884491595690663998),(1741,1108007568553853011),(1742,4686022496006085288030),(1743,102770058275970783923052564),(1744,1035947775090065607),(1745,8302016732800855900305),(1746,194069977014277),(1747,980563370873363782899528638510),(1748,5132063721736688662495436910100668),(1749,604184865318429918686031954053),(1750,1121527164602982598),(1751,9076811512942943682767),(1752,9187550532977523581025),(1753,75264635322576059558822052),(1754,500914421643819640010504582637496452988972),(1755,193522435891277),(1756,9408843898519966613556),(1757,62569032400989367489888392),(1758,37783101264017565485015076),(1759,68010268698602297154076817),(1760,12101532543344930578500),(1761,76473561133181838802059428),(1762,126457864577158),(1763,218271849136148),(1764,1121495822816559236),(1765,616566683636723465278641782950),(1766,4611978786491584626724),(1767,1144051205892194368),(1768,139654687866944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x356a06fc47b1ab5 0x271c1f1840306d2 0xf720a8c5cf074a 0x6762e784d906de) (w 0x67e1b5836f07bd 0x68622a84450011 0xda62e782f51391 0x363a1b7c0870f79)) (q (w 0x3fa249c1df051a 0x3072143c0f7050e 0x12846d9449788ce 0x11d46ad44b18b66) (w 0xea405a83d089bf 0x63410b488f8b86 0x16c46904979831e 0x17145d18dac9393))) (q (q (w 0x27c51445c58942 0x99414989d983f6 0x2b962378c5a9547 0x29cc5d1c45d1569) (w 0x18a4427829317a3 0x8cc2a18835107a 0x205c4258843178a 0xe1c27584e91082)) (q (w 0x100c1a4845a9977 0xf345df80b30922 0xfac1d285b5011e 0x1fac2058d5a88b7) (w 0xe942e3809117ee 0x5441e84d2187d6 0x317c3a3845b1a42 0x16d43f483a507d6)))) (q (q (q (w 0x29d222dcd490942 0x143a690c393071e 0x152c685450f9496 0x61e0c387fc9497) (w 0x15da685c9630ea5 0x2f444274ce599ca 0x2f461c3883d19f6 0x130c67d884f0f0e)) (q (w 0xa4c426863d1092 0x33ec4278233106a 0x33ec149884e9a73 0x35be3488dc69ab3) (w 0x1ae46668b310f52 0x13a467581d903aa 0x2d7c5b0846109ba 0xe1c2a28a730842))) (q (q (w 0x213c6ac8845106e 0x363e69c883b19f6 0x2cc42c28cb31315 0x1cf44aa8927123e) (w 0x123c0ec81d50e7e 0x118444884e91762 0x32ce1c3854514e6 0x213c42288371b1e)) (q (w 0x356469c883b19f6 0xe240408c1a9a73 0x213469c86048103 0x181411988348c0b) (w 0x29ac1848ae28c0b 0x1dec0638be7059a 0x1cfc3a1869112aa 0x270c2128a2d0e92))))) (q (q (q (q (w 0x1f141c386051086 0x359c17a8b7895c7 0x17244c0884d079a 0x36024c0c3a507d6) (w 0x1bd4493874310da 0xc3438687030e12 0x260416683e305de 0x32ec1498bd10a96)) (q (w 0x2b8c41d83eb074a 0x213c2e48845106e 0x210c119883519f6 0xe1c41e884d0c0a) (w 0x2d82381c8490f8a 0x283a4c0c48d15ce 0xac411e81d903aa 0x2b8e37a86db0566))) (q (q (w 0x44441d845b0a79 0x31c04d80a5138e 0x93c6228017008e 0xacc15887af03aa) (w 0x1bd43488ae31a26 0x212442288370fd2 0x13e441e870301c2 0x8cc41a85d70526)) (q (w 0x213c42686051086 0x5c52e445b99f6 0x20ec4c0853d938e 0x1d24246845d156a) (w 0x20dc3f485d708b6 0x210c67d884f108a 0x21241c3883d0c0a 0x1816622823c88b7)))) (q (q (q (w 0x116e426863d08b5 0x280a05fc003017d 0x205a381c6db0eb6 0x116e4268d1708b6) (w 0x1d5c3a788031261 0x200e24f87910f2e 0x260628c84e51631 0x92a501ca611095)) (q (w 0x2dc45174097812e 0x1ea438187a28497 0x117426a47038c2e 0x4c60988d8c89ab) (w 0x2d32530c0d50215 0x13ac52787b30b12 0x29ae4208a6b0a32 0x136426d80410059))) (q (q (w 0xf8420585ae805b 0x5441e9440b8122 0x16fc1d2840b07a2 0x2b1a0a8c4a10b9e) (w 0x14bc65043d38b9e 0x36e41eb440b9ab6 0x2b8e0a289c6958f 0x9ce64c82731445)) (q (w 0xf72573c5431939 0x2d362e483eb074a 0x322a5b8c1110215 0x2de62a28757124e) (w 0x29d25e8c5851939 0x2512645c47508f6 0x132a64cc48d082a 0xe842c483dd05de)))))) (q (q (q (q (q (w 0x32ee23e884e9943 0x27aa032c065069d 0x13bc1e9434f859e 0x11841bb848487a7) (w 0x12842798c5e890b 0x29459583b693d7 0x2fbe17d8bee99f7 0x19525f5cbeb0eed)) (q (w 0x18442fa8a0308de 0x21268bcab508b6 0x1d1c1a38111181e 0x1efc1e680b305d6) (w 0x1f141ba841317be 0x2dbc24684890f5e 0x16d422d83a51752 0x21641f845d0b92))) (q (q (w 0x21439e892712ed 0x20d468b864908b6 0x21655a845d1406 0x122439e892712e9) (w 0x280c41a845b0bba 0x345c324883f1746 0xb8464547478826 0x2143a383cd156a)) (q (w 0x2fba042c5b5074a 0xfd449e4747874a 0x2fe00580be981f 0x343a042c0851095) (w 0x2d8458d4c8b888a 0x22603580889637 0x794429827114f5 0x2141f5884a83cb)))) (q (q (q (w 0x16fc1738b1c810b 0x29ee0428cba90a7 0x126a574c1d515d1 0x2ad44254d0f823e) (w 0x284a53dca7b1a2f 0x1b3c05589d193a2 0x2ae39f89550e92 0xf661ec83db0c4d)) (q (w 0x15da1edc1cd0ad9 0x2fae2a284e517d6 0x337625084f319b9 0xbe017834705d1) (w 0x255416a85190cd5 0x15fc5e7466b920e 0x1f3a5e7c4db02da 0x16244904d39813e))) (q (q (w 0x10f418b84369ab3 0xebe1d789ce886f 0x51c25c81a30445 0x17045dc41a38b82) (w 0x12f432e82c4887b 0x1ca63748728939f 0x273e2e089cf0292 0x370a096c12d1011)) (q (w 0x17040a4800905ca 0x13cc278882e9013 0xde05b80369773 0x359e05880b70e51) (w 0x36062df8d5b096d 0xd361a68347177d 0x81e1248181040d 0x10061d1841b0801))))) (q (q (q (q (w 0x17126c7c09f018d 0x170c3f445c589e2 0x2f5a097c12f04be 0x6a45194bd78b7e) (w 0x173468f4db394ba 0x123420b876e9a3f 0x1a923b7cc430912 0x370e0238db98cb6)) (q (w 0x332a67dccfb077d 0x17f2665cda703aa 0x374e13182af0326 0x375621f84490ef9) (w 0x99415789391429 0x13cc6a449398526 0x171626185c489e7 0x1f6206ec29d01b9))) (q (q (w 0x141c295429d8dbe 0x67617a819c8a57 0x372a36fc5090ee5 0xb544a947738942) (w 0x79608e81e48fb3 0x200a197c32f1881 0xaf4663480389ce 0x2bce5798da692a7)) (q (w 0xa1a620c0a71099 0x365a62cc78b18b2 0x6fc5584cc78a0e 0x75a0dfc58109b6) (w 0x2439441d784c6 0x352606a80d10b03 0x365e2ef83f50bfd 0x108c2ee8dd31651)))) (q (q (q (w 0x1e8448a87a90dea 0x369e66680c69653 0x2d846e5c31b0ba2 0xdfc4784dd788c2) (w 0x372e6e5871291e3 0xa9a6ecc421082a 0x12ba6edcda7008e 0x17743d9418d831a)) (q (w 0x377622e89c68f67 0x3ea2cfc26b0b3d 0x24bc1388ddf80be 0x313464e4de1853e) (w 0x2cc60c4c4d8526 0x378e29585749833 0x28ca5eacbd51279 0x7342b44de58ba2))) (q (q (w 0x73617b810d06e6 0xdce1c7846b0935 0x12f22b4c63f11b9 0x30ce6d584b91866) (w 0x2caa6f3c46f1569 0x8cc433435786ae 0x37ae09981b69bd3 0x370c59585150ba5)) (q (w 0x9fc188851b06f2 0x241c5238cff168e 0x24c43ac875f12aa 0xfec115427f893e) (w 0x152464e899319fe 0x1c8c3ab89270ea2 0x15140e585130e3a 0xf8a0e5c293093e))))))) (q (q (q (q (q (q (w 0xbbc17881cb0742 0x23ac5668c4104fe 0x129427485451116 0x72c55a88a28397) (w 0x254c1dd41cb8b92 0xbbc5bc86c50e3a 0x72c1f083df0742 0xa4c2e481fb09d2)) (q (w 0x2320e5c84d1882 0x15b4653802d0696 0x16a417a849b12b2 0x125c1f083df184a) (w 0x20444e3804d0232 0x228c0e588df09f2 0xfb42e4856f1bce 0x18cc47e823108de))) (q (q (w 0xb6418823310ce 0x1240ed8c4116a9 0xb46f387bb1146 0x23f4149864911ea) (w 0x8c411988670c66 0x76c4fe402d9062 0xb601688b48397 0x9fe55e85a917dd)) (q (w 0xd2e06a84410821 0x2dec18e800319ed 0xa1a1fdc4a10392 0x2efc25c802f027e) (w 0xa1e25085b318b2 0xefc1dc83a318c5 0x146e22b87e28823 0xefc28983391655)))) (q (q (q (w 0x2e34673433985aa 0xa3415847bb893e 0x2c343cd86f50fc7 0x2136501883504aa) (w 0x24c62118a7b1075 0x20d24acc2e3079d 0x292253dca0319ea 0x17ec20787970742)) (q (w 0x145c60f841301ea 0xa1c166802f05ca 0x51401984b10972 0x17242fa8115138e) (w 0x12842d983ed09fe 0x24e62188938881f 0x1f14207897d1085 0x21243f4893908de))) (q (q (w 0x20ec22d85dd0c92 0x280c41a8a7b010a 0x18cc427883d102e 0x25f624b8d209273) (w 0xee4524c7370d71 0x25f424d8413161a 0x255448a875b1942 0x13a463787a10f46)) (q (w 0x11bc20788430f0e 0x172441b88450fd2 0x21441d845b0bba 0x205c53d8633109e) (w 0x7640ea883d07da 0x24e40ed87af023e 0x19244248a03106a 0x1f143c68be48f0f))))) (q (q (q (q (w 0x20ec50188350f0e 0x20f4319884f010a 0x294c3d9478788b6 0x1e3642085dd14d6) (w 0x11bc08c897d0935 0x1e143d7878d0826 0x280c41a87871082 0x192442483ed0b92)) (q (w 0x213c042883b08b6 0x3623c3c83d0c66 0x20ec60e842308ba 0x116c2ee80850526) (w 0x20fc50188350b92 0x2b1c427478d8f0e 0x1e361d583210f1a 0x17d4501856f0ca9))) (q (q (w 0x1f163c3845b0c22 0xacc3d7893b0de5 0x1e1c41f81d103ea 0x2fda3d7ca03106a) (w 0x24e60a28c330b52 0xc49c8db302c1 0x20dc4228a75002e 0x2734131884d0f1a)) (q (w 0x212428085b30f5e 0x20ec21185c90f8a 0x1e1c41f808508b6 0x1ebe50188350526) (w 0x1ebc29782e50975 0x1f144248501028a 0x262c5068a168f5f 0x2734426846104c6)))) (q (q (q (w 0x20dc422889101b2 0x280c41a82930bba 0x1e1c41f845b0846 0x213627380851076) (w 0x21341bf880f12b5 0x108c42187af1082 0x20fc22d80851076 0x36c426a47af8f0e)) (q (w 0x1e1c41f82f50ab6 0x1a446ed44d58b92 0xe8452787271273 0x20fc22d8423106e) (w 0x172442083e10f0e 0x24ee41b88450636 0x24ec29782e5177d 0x118426a80090656))) (q (q (w 0x1e3444880d908ba 0x108c3e288490a02 0x177414980851076 0x20d43c3883f08b6) (w 0xeda042c7af1406 0x21044aa814514de 0x21245168cb10e7e 0x16a417785d50c62)) (q (w 0xf5c1ef85970742 0x20ec22d8787107e 0x214427847d1a2e 0x20fc498845a810b) (w 0x21604284d58f0e 0x271c42184e91995 0x1bd448a877b14ba 0x1d2439f87431b4a)))))) (q (q (q (q (q (w 0x21143f48387145a 0x20fc04284d5106e 0x20ec50188350f0e 0x29f22cbc45b1a2e) (w 0x213418d8b37199a 0xb2417b800f0656 0x98c23088430742 0x271c1f0881307be)) (q (w 0xa4c33780d91122 0x2124318884f0bba 0x1fa468b883b0b2e 0x172422d8837108a) (w 0x20fc3c6808509aa 0x21650188350f0e 0x1cf449389771975 0x116c042845d0912))) (q (q (w 0x20fc26a8a03106a 0x32c20040858f0e 0x98c6398a0d0d32 0x3645f1873f04aa) (w 0x177424489ed184e 0x20f404288168197 0x10061328470810b 0x116e132842b0e89)) (q (w 0x23c2139c47f04e5 0x2eec63944d58e7e 0x17743d08b29122a 0x35d451945978ece) (w 0x1bd43908da514ba 0x1cfc48a8b0d0e92 0x175c0424699945a 0x135640784d4810b)))) (q (q (q (w 0x1d161bb82f11515 0x1e642fd8bbb166d 0x32c67d845f1346 0x1774178837f0602) (w 0x31cc6c586b88f0f 0x255449384110e6e 0x1cfc39e825504c6 0x1cde2ee8aef13de)) (q (w 0xbc439b83870f0d 0xc6c2938c828e6f 0x16e45da47878ed2 0x15f40ca8a648f1b) (w 0x6560ec851d056a 0x11c6e185890ba5 0x123a3d7c0c70a26 0x179c32c47c58856))) (q (q (w 0x203e01781a68fd3 0x183a409c3770919 0x6bc26745998b32 0xa4433244cf8356) (w 0x20d65c58dd8902f 0x2aea41bc2ef1b35 0x11c18a41a5834a 0x20ee6e18138862b)) (q (w 0x15d42bd819312c1 0x1cee666873a907b 0x1442042c0851095 0x8b4042436d86da) (w 0x125c6d7800e845b 0x1284277843c8a23 0x7fc14b824289df 0x109445142438bca))))) (q (q (q (q (w 0x9c40f28cc0907f 0x19b6222866c9083 0x4440798a4104e1 0x262c0ea8b3681e7) (w 0xd742b88b369087 0x240430b82af174e 0x1b3c49386ed0f36 0x28b22b8c6c51332)) (q (w 0xa7c1384845943a 0x24145cc8b92853f 0x212e23c89fa9093 0xee2426ca390e49) (w 0x2cc394484f8846 0x29c09449058172 0x167c4af8d8e8253 0x24ee52e8b609263))) (q (q (w 0xd2a4adca0d0dbd 0x2b5c358434b88d2 0xa640d9855102aa 0x1ac656f86b088d3) (w 0xa640d9855102aa 0x17342398c1c92c3 0x27ee5a98ba092fb 0x262a2a0c3490a81)) (q (w 0x16fc58e4a03917e 0x108c21587cc9473 0x293e05388989483 0x299632586350ad9) (w 0x12c425c82e10a7d 0x29ae27884a10b66 0xdc44c24a6f8296 0x29d60bb8b890ada)))) (q (q (q (w 0xad20a5c1770295 0x27dc1df499b9336 0xba418e8a6493ef 0x298c5f0803502ee) (w 0x9446104a7b8b66 0xebe1d7801294fb 0x27c41738349177d 0x27c627884a11a76)) (q (w 0x227a545cc7f103d 0x2a4a55dc8f518fe 0x1e043bb86cf12aa 0xb961728008958f) (w 0x229a594c6331045 0xb44624b378c7e 0x2d4e4da8ba6968f 0x10162f884050fd5))) (q (q (w 0x143a2f8ca531b19 0x1f2a287c51909d6 0xb6405184d30e0a 0x5ba16cc4eb008e) (w 0xe841ee44d396be 0x201428782ef08ba 0xf7a1eec4231962 0x143a402c2f508d6)) (q (w 0x1e645914a538846 0x2d5639189a30ea2 0x8425dac2630d75 0x97c2c6858516a6) (w 0xb545aa851296a7 0x29c5a9851909d6 0x1f025a9c51904be 0x17c628c84310be2)))))))) (q (q (q (q (q (q (q (w 0xf9a5aac4570f7d 0x1f0a5ddc2f508f6 0x108c12544018802 0x2f8601383e28497) (w 0x2f72610c04911fd 0x25ec4804c258342 0x26c5504c27849a 0x25c48d8c289543)) (q (w 0x62413a8a630972 0x171c21e855d0afe 0x33da04bc4a10b6e 0x2b8a21ec2e917e2) (w 0x47c143803308de 0x1f843de85b30942 0x19c468688d50826 0xb412f8b5314da))) (q (q (w 0x8cc43480a70c7e 0x22dc1d9881507da 0x20cc27c81fb0412 0x31fc6e7491b8ade) (w 0x231c571c83311fa 0x258c41a4bf19236 0x1de43bf869113b6 0x1ef241ac2bf0f02)) (q (w 0xa446f24c299a1a 0x1bd434882b3018e 0x266c3c0825104b6 0x15e61c382bf0af2) (w 0x1a3c0e78c1b06dd 0x26cc366833b0492 0x58c0b581b705d2 0xbc099814502d2)))) (q (q (q (w 0xecc2508bbf0972 0xbe41980a709f2 0x13ac4ae88350af5 0x150c01788d50f12) (w 0x29c2b7838711de 0x2fc42d8891b118e 0x93c3f7897282d3 0x168c4ae84130c1e)) (q (w 0x2f143f388d50f12 0x29c1c384f902d2 0x21a448d88c70b62 0x5a64198bf10466) (w 0x13ac4ae88350af9 0x150c5e288d50f12 0x29c0b485170af2 0x231c1c3823310d2))) (q (q (w 0x5a641988ef1236 0x20d43a98a470df1 0x1274275895d095a 0x2f143f388d50f12) (w 0x13e447782bf0986 0x5ae05383871066 0x13ac4ae88350ae9 0x15b20e7c38705aa)) (q (w 0xd4422e83db157e 0x1a3c4b18dd9091a 0x10943f088ef057e 0x5ec6d582e886df) (w 0x4cc0e484b10be6 0x1b346bf81b706a2 0x108420a836f0de6 0x13e41d982bf0b8e))))) (q (q (q (q (w 0x7540e8856f1066 0xe1c0b481db0f7a 0x128463f88fd0b62 0x5ac2a181cf11aa) (w 0x12c20bdc8ef014e 0x1d2416686cf1bd6 0x5ec51683db92ba 0x5ac2a181cf11aa)) (q (w 0x5ae053838711de 0x5ee1668bbf0f11 0x28cc2bcc80b14b9 0x1b3410882510a56) (w 0x7ec47782bf06de 0x25742108c7f0ade 0x31da1b7c387014e 0xa143f7839d0e0a))) (q (q (w 0x168c307824f04f2 0xdbc5e287e711aa 0x25743f984130fc2 0x16c40b5851702f6) (w 0x13e40538c7f11fa 0x1ef40ec81d51066 0x5ae1c3816903b6 0xbc29f846f18c1)) (q (w 0x16cc2e2811f14ea 0x2d4c33888d50fc2 0x231c1f6863f005a 0x22dc0ed87bd02d6) (w 0x5a40e8856f03f6 0x3382016c8331b9e 0x31fc546402f82b2 0x20cc016823310d2)))) (q (q (q (w 0x5a432488c682d3 0xb654a802d11ee 0x88a0b4c2310109 0x5b20b5c203016a) (w 0x1140e888b717c2 0x1a3c37680c7056a 0x97c5ed86cd1332 0x13e4118808500ce)) (q (w 0x33c20bdc02d0b8e 0x199c6b98cb5194a 0x1bd43678d5304f3 0x123447f8749008e) (w 0xe1c45b8ab508ba 0x8c4042817b151a 0x26c1e483c31066 0xb445288ef057e))) (q (q (w 0x22da1b7c8c710d2 0xb4452836f0f7e 0x22946f388b686df 0xdbe6ae836f005a) (w 0xe7621f836916b1 0xf0e17a847b1699 0xe7432a844316b2 0xf041e585b51aba)) (q (w 0xb4452836f078a 0x241c48a8a80873b 0x99433046718a32 0x198647e88690caa) (w 0x30a21cec39d116d 0x59c4348661010e 0x26cc1b888330466 0x66c5c482490ada)))))) (q (q (q (q (q (w 0x182c3c5853f02ee 0x128427885c50972 0x22942da8067073a 0x23dc1b78343005a) (w 0x21a40bd883282cf 0x192432588c7151a 0xf041e281670ade 0x59e01688a506de)) (q (w 0x12842e2857f0971 0xb445285b500ce 0x177c629417b89ea 0xafc65785ff0a46) (w 0xa44249424984be 0x93415a8cc5186a 0x1e6437a86cf12c6 0x6841a882490f36))) (q (q (w 0x27c0fd825f0fc2 0x5c4198231010a 0x21a40bd88d5169e 0x192432588c7151a) (w 0x104c2da88ef0ade 0xdbc1e583c1078a 0x5ee0b3802d114a 0x1134124c09f0fc1)) (q (w 0x9221a1c5f50caa 0xdbc1a188fd08ae 0x5ec0b3802d114a 0xf320b3cd5d152a) (w 0x5ee2da83a507d6 0xb445283eb0e8d 0x1d24367859e8493 0x2b84229848911fa)))) (q (q (q (w 0x2145fb87e103f6 0x92438d839f0166 0x11742018491118e 0x19c25885c7156a) (w 0x23c0bd8413074a 0xb445283eb02ce 0x122413589968493 0x2b84463845311fa)) (q (w 0x2ad422e84030922 0x104c1f583a517ee 0x2f404280b90fc2 0x5ec047809b0492) (w 0x171c01688a502ce 0x30945a7402d916e 0x240d0895882cf 0xd0e12f8bda8493))) (q (q (w 0x1a3c48a86f31611 0x1aca1b7c2630d12 0x1ba21b8c0cd0bc2 0x2fbc5aa8d370172) (w 0x124623e89c6873b 0x54c4938ae709b5 0x177450a89c10f22 0x17164918a028927)) (q (w 0x32b2330c2930559 0x249c64e46e984b6 0x17ac10287ea8df3 0x1ea45e883b68bd7) (w 0x1e2e00282e88f13 0x1b4c36d89550f11 0xed468247899422 0x13ac28c86710cd6))))) (q (q (q (q (w 0x19ae6b482ae876b 0x1b7c4ea83fd0d65 0x1624287467186ba 0x12b63cb874f095a) (w 0x83c10881d510c1 0x1bd436782af11b2 0x143e12f81fb057e 0x59a359c17714dd)) (q (w 0x16ac2d68ba50ac2 0x1d3e318802c82cf 0x12c2075c0c901d5 0x27d45d342fd85fa) (w 0x256616a881e9237 0x42e03782a50215 0x42c06b827515a5 0x3132058c0b101a2))) (q (q (w 0x24194410b84ca 0x25ce65b88308653 0xdac41185d50fcd 0x1fd42d483a51446) (w 0x265e44782311b92 0x1fd42d485d516f5 0x27064cb82310b8e 0xb2c39484f516f5)) (q (w 0x8c42e389971382 0x10044164997911e 0x208c40c8831104a 0x265c3a38aac8803) (w 0xf3c11084b0932f 0xf441108a6a9383 0x356c3b983a702ee 0x12844e782f90082)))) (q (q (q (w 0x16dc324812d111e 0xbe6278863f1382 0x17743e7810b10ad 0x150c24d81150217) (w 0x7246d6815d06ca 0x8bc5a3802d05f2 0x273c55e863f0c66 0x223c2e384a109e2)) (q (w 0x265c324812d0902 0x1bd4335882c82bb 0x206464e82930f52 0x21c0a78223049e) (w 0x33642a18aed02ee 0x72401f804109b6 0x16dc2e385d50072 0xd1c001802d045e))) (q (q (w 0x16a4175831d0676 0x2ec5a783cf0b5a 0x17740ae85b70c92 0x8c431f8b47005a) (w 0xe600189970902 0x209448a89ad1059 0x177413282b10dda 0x18fc5a3802d0526)) (q (w 0x20643e186490902 0x8c4117815d0072 0x2ab201cc085132e 0xe439487f5074a) (w 0x2144cb8649111e 0xe431989968073 0x146451f4039810a 0x20946ca882d007f))))))) (q (q (q (q (q (q (w 0x25cc40c40419032 0x8c4020c041029f 0xb42ee844d0c92 0x12042258b470c66) (w 0x1fac0c0840682bb 0x1ca461b82031562 0xbe627884a10b8e 0xda417c8c7918cd)) (q (w 0x27c44f483c11ab6 0x12640ae84a109e2 0x192411885c70c66 0x112c224843f0b6e) (w 0xb42ee804082bb 0x3c2c04041968e 0x576117815c85f3 0x114c41083c305f1))) (q (q (w 0x5741cf84010886 0x2f5a1b2c231045e 0x2efc25c83c10432 0x16dc2e386070c16) (w 0x20821e0c4f10942 0xf0432a89f10922 0x8bc0ae812d06ca 0x86420243658462)) (q (w 0x32045de8d810312 0x13d42db855d0afe 0x19ba1e0c4ef0942 0xb440c8831029e) (w 0x104c1b2863d0c62 0x2141188039045e 0x36422e8b4c86cb 0x20c465585dd05ea)))) (q (q (q (w 0x8c440c82931042 0x6fa200c631005a 0x2ac41b081770a82 0x2eaa0dfc55b09b2) (w 0x16a41118b4f006a 0x19bc12781bf0b56 0x100442c8b4718a2 0x8c4117815d0826)) (q (w 0x18c401685c709ea 0x156c1e041bf8b6e 0x8c40df8823178a 0x11fc6ad41bf82ba) (w 0x128427889e90caa 0x88c1c682748783 0x16a45a78bab006a 0x59c2b08ba50b46))) (q (q (w 0x2ec2db85c70caa 0xe7c17c85d5025a 0x11540df85b70782 0x8bc22b80bb088a) (w 0x21401c836502ba 0x20c41ee882c806b 0x20ea01cc81f104a 0x241c3ec877b032a)) (q (w 0x1d0c6d288070dea 0x28b41c387490e7e 0x206440f882d12b2 0xbe20aec2bf1046) (w 0x59e2278c710882 0x343a0cac01305f1 0x33944fe41bf8726 0x146425687b285f3))))) (q (q (q (q (w 0xe7e31f8b4686cb 0x1c141bc83530619 0x108c34c43538eee 0x52417284b08783) (w 0x11fc4be89c70803 0x12840968ba50c4a 0x18841038ab0880b 0x316c10183ad0fd6)) (q (w 0x4b424b84010e52 0x2af42e38231100a 0x101432a83fb0942 0x81e2db82310b8e) (w 0x171c11880390081 0x3dc02c839a8083 0xda1cdc0031a92 0xd0402880ff043a))) (q (q (w 0x126c1cd81bf0676 0x1040b38d67022a 0x8c4319880508de 0x209201bc003040e) (w 0x146416804189d6 0x201413f803715c9 0xe4594812d0caa 0x8c401a85c7040e)) (q (w 0xde55780850baa 0x1c4c01cc54b14e5 0x37744ee416796c2 0xafc52e85d1002e) (w 0x108420a838702ce 0x207c4168d9512b2 0x57441188291032 0x209409682bf00a2)))) (q (q (q (w 0x18fc5578231006a 0xdc314802d010a 0xc6c1bb8a7280a3 0x224415f8ddb1bae) (w 0xbd460e880882bb 0x29cc22e89c707be 0x208c1c38bc50a86 0x4b42e38293105a)) (q (w 0xb402884a1155e 0x8c401b863f0c52 0x2141188819010a 0x2d8201bc085045e) (w 0x135406c845d0a7a 0x20c46ca84230bba 0x1f944148819103e 0xafc41088251046))) (q (q (w 0x8bc31e8649006a 0xdc318802d0462 0x5244e34051810a 0x2f142bf8bbd0256) (w 0x1924411845d0b6e 0x1924411412b8462 0x2f8c41841498462 0x5245e28543103e)) (q (w 0xb4118863d0256 0x88404b412b8c62 0x150c2bf810b177a 0x18c4016822f178a) (w 0x13d42e38c390b6e 0x214028812b116a 0x208c01b863d006a 0x21411880370c92)))))) (q (q (q (q (q (w 0x13c425082fc806b 0xd62eb8034806f 0x215a028c6330059 0xd9204bc85907da) (w 0x108c085c2d509d6 0x52615f83c08257 0x12220dfc00f0651 0x1cfc2e8850b16c2)) (q (w 0x25541bf830b0ea2 0x29343b5895d0e46 0x17c2103c2d5057e 0x10944fd421d89d6) (w 0x8c60e98a328443 0x33aa13fc25d13b1 0x1aac17ec1ab036a 0xccc5ca430b84a2))) (q (q (w 0x58c54c8aa48653 0x8241b585651366 0x17a45eb4333806a 0x14d459c4341874e) (w 0x71e0e383411b02 0x21521a0c3a90bd5 0x2664493814d193a 0xd960fd86890d0e)) (q (w 0xdae22384590329 0xca21d3c2090469 0x12342698d990e02 0x1bac3d486bb145a) (w 0x96c0ea870912c6 0x1b6448886db04a2 0x284424586770dae 0xa4c1c381fb057e)))) (q (q (q (w 0x1a2c4af880a8653 0x59c52e85d10753 0x10841c381fb057e 0xf060538207082a) (w 0x15d21d4c0470751 0x152c28e8135158e 0xea452e87131466 0x10541e082970532)) (q (w 0x7ec15f82070842 0xa5e2758387014e 0x218a1e0cd5912d9 0x217c42d8a21052e) (w 0xddc2a98a7287f7 0x2d843898a330803 0x326c484850a880b 0x297420288e309d6))) (q (q (w 0xafc10383a90842 0x28a412d82511122 0x111e0fd80a70526 0x23fc34786f309a5) (w 0x101452e85d10d16 0x11261c38293057e 0x112421082cf12b9 0x111c46588cf070e)) (q (w 0x28a4448825104b6 0xfec05381fb0526 0x111e09b83c087f7 0x20b44128959052d) (w 0xfee1fd82331052 0x1bc44aa877b10e9 0x5bc67981d50dda 0x94452e86671466))))) (q (q (q (q (w 0x29c0fd82bf1452 0x297222cc29304fe 0x4d422c448b857e 0x7ec05383c1026e) (w 0x281222cc2d509d6 0x1fbc3698499988a 0x12b615f8251051a 0x31121d4c0a30751)) (q (w 0xa4c17ec32905fa 0x8cc3148855005a 0x226c15f84c3103e 0xea431e889f09d6) (w 0xb12285c03503f6 0xe940bd8bdd17de 0x175c31e812d0b62 0x22c427583288a7b))) (q (q (w 0x18a4016853d115a 0x34dc31e80350986 0xe72194c4570bae 0xca442b8863074a) (w 0x28a2194c5d70c7a 0x355c14984eb0616 0xc2e45688b110ae 0x130c1e7817b0136)) (q (w 0xd42eb863d03f6 0x28a229ec629005a 0x1d1c185454184a2 0x2fcc2d289950136) (w 0x130c394853d1722 0x34dc01a863d03f6 0x18a401684570bae 0xc2e25286410652)))) (q (q (q (w 0x16a41d28cd71041 0x14f62eb800317be 0xa4c51480a31889 0x215a2adc1fb057e) (w 0x281c0d4855b0e8e 0x14f4394830b049e 0x18f409680350986 0xb422b85d71a6e)) (q (w 0x190419481530c52 0x114c0ca430b8a16 0xa4c13f43298886 0xbf2285c8570f9e) (w 0x7ec15f84eb0752 0x9fc3eb87db0526 0x18a401684c30526 0xbf601a863d0616))) (q (q (w 0x1ca44e582ef1571 0x5ec5ee845d059a 0x2fbc1e18329156a 0x142c1d282fd10c6) (w 0x171c3208629005a 0xd42eb863d0b62 0x142e6b082fd8616 0x9fc31482930059)) (q (w 0xbf43e6850b10aa 0x357c17ec0350616 0x9fc1ce87d08617 0x230401683a50526) (w 0x18fc4968629166e 0x17d401a82fd0616 0x356a17ec5d70c7a 0x5ec39c830b82a2))))))))) (q (q (q (q (q (q (q (q (w 0x8d419489eb09e6 0xe9425084f1033a 0x82431f8b371172 0x175c31e812d006a) (w 0x9fc01a450b8c82 0xe743e9453d8526 0x175c31e88cf0a7a 0xb442d88a9074a)) (q (w 0x71a1cec6410c52 0x15b451181810016 0x1cba005c4a10392 0x33640c4815b0682) (w 0x8242e3800b0aca 0x128431e812d006a 0x2e2798cdd09e2 0xca4394830b02f5))) (q (q (w 0x2c1d2819d13d6 0x13c45e2823509e6 0x1904314839d0942 0x4b401a82090a16) (w 0x29ca005c5d70c7a 0x9c6d583871bba 0x16c42e381c915da 0x18f444f8893025a)) (q (w 0xd410482350942 0xb432088550526 0x22545e285430c52 0x225c2eb84f10c7e) (w 0x2f140cf82fd0016 0x224c44b863f112a 0x2e2eb82fd0016 0x375a0c0c5d7033d)))) (q (q (q (w 0x249c64e861510be 0x16141d186c506ca 0xdc099896d036e 0xafc166878b0656) (w 0x150c05383b303f6 0x2bb46d58729005a 0x6040e480270b62 0x171c314800b178a)) (q (w 0x8d44f584a109e2 0x18f401a82090c82 0x14d41618194804f 0x171c0c08027177e) (w 0x9e2eb8bc50c7a 0x6a448886ab1421 0xccc0db856d0d8a 0x2c31e84c30266))) (q (q (w 0x8d466e8629005a 0x71e01a82090c82 0x54c35581a919b1 0x108422442fd8986) (w 0x12c416682fd0f12 0x22446258251038e 0x22c442b82931aae 0x150c0168027115a)) (q (w 0x13c45e286290c82 0x18f40fd85c70942 0x9e0058035014e 0xecc31e83fb0069) (w 0x18a401680270016 0x71e31f8823004f 0x136c362845d135d 0x5140b181b7138e))))) (q (q (q (q (w 0x36b20b1c4a10266 0xdc62882f50302 0x18f409685c702c6 0x9fc3e88b3710f2) (w 0x2c314802d0526 0x9c01a85f5125a 0x16c40e384f90c7e 0x116445c41638bae)) (q (w 0x24b445e88c102c6 0x17d4314802d0c7e 0x9c01a800b0c7a 0x9e10283ae8017) (w 0x31420b1cc7f1125 0x2c418418188ea 0x9fe30f802c838f 0x26da17ec4270c01))) (q (q (w 0x6400086970482 0x1a8406389b101d2 0x9ac21586cd0d1e 0x27c0fd82bf0b3e) (w 0x258c555430b806a 0x1b52199c68f1346 0x1b345f688670016 0xc2c45184250666)) (q (w 0xd404f800b03f6 0xccc4988b468667 0xd0601a81fb0016 0x33c0b9823f0931) (w 0xafc52e80e90d2a 0x1b14488826b013e 0x7ec2cf86cd0d42 0x25941df83a3003a)))) (q (q (q (w 0x268c04f84c30862 0xd40fd859f0d9a 0x21545518050873b 0xe7444a881f0466) (w 0x2c1998b470682 0x171c5184333806a 0x152c5c9434188de 0x19345518856873b)) (q (w 0x14419980350682 0xb34209817a8747 0x146427586031646 0x1e6c365875104d6) (w 0x2c5a3859f0d9e 0x12421d7c03503f6 0x23041d788b913e2 0xfee3ff800b0c62))) (q (q (w 0x145c4e384751b01 0x17f425084f113e2 0x9ac2b783af1172 0x17743ff86cf0f36) (w 0x167c1fd802d0786 0xd40fd800b168e 0x192c5518858875f 0xfec01683af1182)) (q (w 0xccc01a83a3114e 0x229a1d1c00b168e 0xccc1d183ef07d6 0x2c18588b48747) (w 0x189455a43af8746 0x2c5c55a43fb978a 0x2a72224c00b0616 0x2c18584490a7a)))))) (q (q (q (q (q (w 0xc2e19983a3075e 0x1c642bf81511b01 0x13cc5e283d313d6 0x8d400588110942) (w 0x13d401a82090c96 0xf0c612433387d6 0xe8e1d283eb0b6a 0x2d3c0598bef0e31)) (q (w 0xe941f585b50016 0x8cc35943af8746 0x6741fd86550ada 0x12842788bc50666) (w 0xfac1d283a3075e 0x120400580350412 0x29940a580368667 0xd41048235087a))) (q (q (w 0x13c425085b30016 0x158c01786548297 0xd94149815c805f 0x187c09985db005a) (w 0x81419580370fd6 0x16cc01a85c7004e 0x9e5e285430942 0x2b4409f803719ed)) (q (w 0x1c6401780270312 0x52c1198c5f10ce 0x204424085c7033a 0x16cc00588a311d6) (w 0x9e5e284f10942 0xb244f5819f0295 0x2c4088027075a 0x15841724027978a)))) (q (q (q (w 0x2b2432a84d7173a 0x12e4014857f0a7e 0x8cc0a284b1006e 0x13c45e28027038e) (w 0x2c24085b30942 0x7542568782804f 0x257428e8835189e 0x23d41c384eb039e)) (q (w 0x29c47582bf0986 0x52e43380170a86 0x1084128825b0809 0x122c1038c4b1122) (w 0x15bc546815d8526 0x7ec15f88670296 0x2c01a80a711d6 0xa5c47a414b802e))) (q (q (w 0x52c154864b129e 0x52e01a800b11d6 0xea405382bf02b9 0x1244016415d83f6) (w 0x2c475881102ba 0x2b340a58de9006a 0x52e00588d31062 0x5740168b1707ad)) (q (w 0x1f9c2d4823310ce 0x234c41884f90296 0x2c45188eb004e 0x1f7c19985d7006a) (w 0xf6c57740278016 0xd421180a7070e 0xfe41678b928297 0x185c42783bf090a))))) (q (q (q (q (w 0x249c4d1896307fe 0x4cc10986c50d9a 0x30ec01685dd14aa 0x4a4134814b10c6) (w 0x12842788bc50a86 0x29c0fd82bf0b66 0xd463f885f0846 0x117c14c8c548297)) (q (w 0x12141ff86170bf6 0x30ec2a1802d0bba 0x1e7a0aec2bf0fce 0x12142fd858f0a46) (w 0x255439f82bf0bba 0x7ec40589a30f32 0x29c52687270d9e 0x12743a781c78846))) (q (q (w 0x1c74493885f02ba 0x268c3cc89550e7e 0x243412c81b7026a 0x31fc52687270d9e) (w 0x13e401a8423014e 0x218c5478a52839f 0x29344d18799039e 0x31fc0a5885b1032)) (q (w 0x9c01a80a70846 0x2cc5f787168297 0xe8c1d285b5169e 0x115456e41cf87d6) (w 0x27ac38b81511832 0x1284278819d046a 0xfac1d283a3039e 0x21543e387ed0b6a)))) (q (q (q (w 0x73e0a580350412 0x54460c84550025 0x81c16383e2840f 0x15fc6404207874a) (w 0xd240bd4297825a 0x5446ad8cc31b02 0x67414b8207002a 0x171c1f583a509e6)) (q (w 0x27ac27884a10b66 0x187c102817c802b 0x15fc67b86550a72 0x81413f41518942) (w 0x4fc36381890526 0xeb40a884b90266 0x16cc01a81fb0e2a 0x13c401787f713d6))) (q (q (w 0xbe2e3800b0942 0x135c23f8b9d05c9 0xa42bf8bcf0caa 0x51425880370972) (w 0x16cc00585c7005e 0x542eb84f10942 0x73c12f814b0902 0x8d45e28027006a)) (q (w 0x5618580350412 0x1b3c3a8879b1235 0xbe12f820f0d96 0x146401781350f05) (w 0xb4318889f09d6 0xafc14682930522 0xd444d81fb0752 0x22fc5bb8ae8805f))))))) (q (q (q (q (q (q (w 0x146448b804f091a 0x1bb448a825f070e 0x1bcc4b186f10ef6 0x17743a7404f849a) (w 0x105c5c58c5282a3 0x28fc17e85ff0956 0xafc0278abb02a2 0x4d41d4889b0016)) (q (w 0x24540fd825f1b9a 0x258c37789db0dda 0x13e01a824d0de6 0x12a455d8151147d) (w 0x7ec6e6804f09d6 0xbc01a825f0016 0xe8c248402f912e 0xa4c0c1802c809f))) (q (q (w 0x146431887da82a3 0x19bc30187d3005a 0x1efc5a784130746 0x28a4376809b122a) (w 0xfac1d28151049a 0x97c00a802f0b6a 0x9c0fd814b039e 0x1f0a00ac0350616)) (q (w 0x2d3c5f787290166 0xbe1d283eb0b6a 0x192c01783a30f85 0x1acc532402f8466) (w 0x8245e289f1033e 0x8cc325800b006a 0x20b2017c02f07d6 0x209440f83dd0c96)))) (q (q (q (w 0x8cc01780270b8e 0x20b409588248297 0x12740ae412b903e 0x71c493873f0f32) (w 0x20a438e89551346 0x9a421180a7149a 0x209401a812904b2 0x8cc2ec812b103e)) (q (w 0x52c0178027005a 0x29ec25c412b8c6a 0x12842d980350412 0x301c3cd414b89e2) (w 0x145c52a85fb0266 0x7ec016814b0bba 0x2f1427884a10b66 0x8cc2118035014e))) (q (q (w 0x4ac01780270c6a 0xc2c00a802f1ac2 0x8cc3268822802b 0x14943388c9c804f) (w 0xbe4bb842d19a6 0x1a24216841b1b95 0x14641da810b06a6 0x21544318a2109d6)) (q (w 0x4ae15f885f10b6 0x227a0a5c2931455 0xa4c0a58897007e 0x1774324812b04be) (w 0x9c01a800b168e 0x97c330403f80a2 0xfe1a0803e8257 0x2f6a0a5c00b0ca9))))) (q (q (q (q (w 0x117404d89750f3a 0xe941d18ab5169e 0xd412f85b507d6 0x1e6c01741518bba) (w 0x1b3c52d86ed0f42 0x29c48687ef0d8a 0x52c2b78151112a 0x130c01685dd0526)) (q (w 0x22e445e81fb057e 0x2d1c01a885904be 0x18c4460402f8016 0x2d1c01a88b916a6) (w 0xfac027414b8016 0x2164017814b112a 0x9c01f87ff0fa2 0xe8c5f78206805f))) (q (q (w 0x16cc2e383eb074a 0xa1c0a28032807f 0x16cc00580350412 0x187a027c4f10942) (w 0x13c39480930122 0x44441189eb050e 0x343452d87b70826 0x230401f8895014e)) (q (w 0x82423f8c3b174a 0xbc27884a10b66 0x216412f87d10ffe 0x2c5a38035004e) (w 0x1bb43cd8dd2807f 0x106c4cc86cf0ae2 0x97c15f890d085a 0xb12027c2930bba)))) (q (q (q (w 0x5ec60c823513d6 0x13c44a83eb0746 0xfc01684930826 0x22f43e8885904be) (w 0x7ec10485c70ffe 0x9c01a800b168e 0x13c425085b3094a 0x3064394403f805e)) (q (w 0x2fd4394409189e6 0xfb42508abd0c92 0x30ac3cd409389e2 0x145c5e785fd02a6) (w 0x12c401b84b90052 0x171c12f8093028a 0x128401a800b03f6 0x13c4319802d0bba))) (q (q (w 0x11bc20740938b66 0x82411a8649025a 0x18cc01685dd006a 0x1134048414b90aa) (w 0x8d404987c70296 0xfc1f68649157a 0xbc2d984a109e2 0x82400a8b47004e)) (q (w 0x56185800b006a 0x13c0284027944a 0x2c45a88ad14da 0x215c44984a5006a) (w 0x22c2017c015004e 0xbc4548b530c92 0xd401388571126 0xbe0058015116a)))))) (q (q (q (q (q (w 0xfe2ee8293147d 0x97c28c8633005a 0x22d432488b1006a 0x5401388570016) (w 0x150c62e8616809f 0xb463385dd0526 0x13c40af86330e5e 0x306402788a90942)) (q (w 0xbc2da844d07de 0x171c013885704be 0xc2c3e781fb057e 0xd40058015116a) (w 0x32744bd824c804f 0x3162017c5dd0526 0x1a3c088808d1542 0x7440ed86cd0f6a))) (q (q (w 0x145c099899b041e 0x360401b834d08aa 0x7ec1048a971672 0x97c154830b0f9e) (w 0x11fc6c48c7f1126 0xe1c25084f10b66 0xbc01682731162 0x2c45a8bc50a86)) (q (w 0x5401388a7006a 0x13e00a8820806f 0xdc028c23310ad 0x156a01bc04f002a) (w 0x97c0178a43036a 0xb4027ca3d005f 0x22d401a84c30c62 0x13a048c0150016)))) (q (q (q (w 0x22d401680350986 0x2f6a016c0150016 0x3342027c5fd136a 0x24e14c854d1792) (w 0x15d42be81af0d71 0x24543bd8bad117e 0x146436986d71332 0x263c5d6829a8297)) (q (w 0x1bd4367891517b6 0x277c3a4873f018a 0x155c1ae835b091a 0x1db427583870372) (w 0x146416c82bf14ba 0x1bd44c78a3c818b 0x281406285750f02 0xafc26186670296))) (q (q (w 0x184428c82d9115a 0x13ac00588b5005a 0x22c41c380371152 0x5401388a70122) (w 0x143c028402d806a 0xb445681b11042 0x1ddc48a88bf0f02 0x22a404888b10a32)) (q (w 0x5445a8035006e 0x2eb445f86ab0016 0x1e043bb86cf122a 0x22d428c88ad0986) (w 0x22c401b88a90016 0xb401a80150122 0x2dfc15f8c4480a3 0xe1c261802d00a2))))) (q (q (q (q (w 0x22d428c82d909d6 0x22c401b88a90016 0x9c45380350122 0x9ac027400b802a) (w 0x8cc4164015813e 0x65c2fe402790c6 0x24a4578402d84d2 0xa4c5144035919a)) (q (w 0x4d451a403783f6 0x2842028c1d90a3a 0x3494411409196b6 0x52e1468816818b) (w 0x32320a8c46f1041 0x27ba0aec7a90ec2 0x356c1e6415f8856 0x65e50588cc82fb))) (q (q (w 0x20c20cec9390f01 0x147c6be419f8c82 0x1aa466a41b98a32 0x73e36781c78cce) (w 0x2bbc12587491b4a 0x8bc0428423070e 0x20b432688231036 0x11540bd42078c96)) (q (w 0x8be36d8a04841f 0x208455a845d1b39 0x20cc2ee800b104e 0x20b432686351046) (w 0x81e103881f0c96 0x4de16e81371241 0x67a11ac5851701 0x7dc356419f840e)))) (q (q (q (w 0x11f454f41f7823a 0x32aa139c1130542 0x20ba13fc47308f2 0x164c61f4287833e) (w 0xa6e0aa8a48852f 0xb1e28e8ce9095d 0x2614041803b1b89 0x2d5a164c36d00be)) (q (w 0xb6642982e31916 0x2c72171c0a718c9 0x4440d0805905b2 0xb66005882e8343) (w 0x53c5f242fd904e 0xc2e2fa88190f86 0x212199c7f10109 0x53c12f83418176))) (q (q (w 0x32aa1a4c8190bea 0x97c01b434d9666 0x206441886311066 0xe945fd809b033e) (w 0x206454583eb0b6a 0x1be21adc831033e 0x98c12a8687141a 0x118418d866f1bb6)) (q (w 0x207c21180cb08be 0x2c41388291036 0xd960cf88190bba 0x1f0c2158d9501b1) (w 0x2ad45fd845d0176 0x17741958365074a 0x2142db86311066 0x27ea1b2c19f1032)))))))) (q (q (q (q (q (q (w 0x241c4b184e70f76 0x1e843d3859712aa 0x98c12a8a0d0c2e 0x365421185dd139a) (w 0x32c22f846116be 0xfac40f84230747 0x18c4419835b06ca 0x20c4414881b0ade)) (q (w 0x67c40c800b104e 0x20a40a4435b8656 0xd96416819f1032 0xd6c1b243ad903e) (w 0x4921d7c81f1062 0x1b3c15a897903aa 0x23fc3a480470dea 0x2ad41c3845d091a))) (q (q (w 0x67c40c88291036 0xe945fd83490136 0x4960cf83eb0b6a 0x2064158847d1b29) (w 0x1f0c2158675033e 0x49404280bb156a 0xfac1d28bfb0692 0xd6c41683af0b6a)) (q (w 0x2ee410819f1062 0x4965fb84751955 0xd921a4c19f0615 0x2f0c1a4435b8c62) (w 0x32ac23d83df05ee 0x2141ad88330586 0x206405d883118fe 0x2ad217bc5c9033e)))) (q (q (q (w 0x2ec1d285c9024a 0xd32092c2f7103e 0x1ac08380d501e2 0x29da078cbc30222) (w 0xfac0cf881f0616 0xbde4188821024a 0x3c403581ef0381 0xbdc3f28bc30222)) (q (w 0x108c04087ad14fe 0xfac04d819f103e 0x20c405d8821024a 0x11f4065883281e3) (w 0x20a440d80f108ba 0x207c211800b104e 0xfac1d6819f1032 0x32e4188821024a))) (q (q (w 0x32c167837f12b9 0x4941f5881f0846 0x32e418809b1042 0x206c2e88b9b15e5) (w 0x108c40c800b104e 0x9fc41940f1833e 0xc3c177873707ce 0xd3c2c683a101e2)) (q (w 0x1b6c4aa891513b6 0x1d2439f87410dea 0x135416788f106fe 0x2c41388291036) (w 0x108c2e4819f1032 0x20b2078c8310176 0x207c41481490c62 0x20ca092c19f1032))))) (q (q (q (q (w 0x209c211881b0746 0x206441481490016 0x3c44188125033e 0xe1c54440f1903e) (w 0x9fe23d8caa824b 0x1efc05d8ab50806 0x21205dc0cb01e2 0x105c4f640cb8406)) (q (w 0x2ec41040f18bbe 0xb0c43f8caa8407 0x164c56542f788de 0xd262df840a8617) (w 0xd362a68af90af5 0x37821adc09f1aa5 0x24bc0f689850206 0x3b400c86668207))) (q (q (w 0x1a443518d73018e 0x1e6c52b41ed8dea 0x9940f643658e4e 0xd9435180ec83db) (w 0x88c04243a18862 0x30e10480c28447 0x21205bc0b70109 0x87c04240b5816a)) (q (w 0x2f605e8084843f 0x2121d1c5b70109 0x170404243ad8b86 0x5060a08084875f) (w 0x21210cc2190109 0x50c04242018402 0x51e0a380848287 0x212141c2830109)))) (q (q (q (w 0x16f404242818502 0x9d613a80848787 0x21204ac2090129 0x264042427784ee) (w 0xf6e37380848133 0x2121eecb070109 0x7bc04243ef8fea 0xfee1048cb883df)) (q (w 0x212201c2091385 0xa2404240d781ae 0x10161048cc68513 0x2fa0d1c1a30109) (w 0x146c04240bf8412 0x5ae0b580848413 0x212205c4ef0109 0x6c54940858162))) (q (q (w 0x2c44c40b1803a 0xd7449e440f9142 0x177430b8901087b 0x11660248d8e8893) (w 0x11fe22284550329 0x26da249c9830f95 0x75433b44998bba 0x18fc45944a982aa)) (q (w 0xa7445a88a70957 0xb4c24944ad90ae 0x1e0c4c580a3008e 0x1184274892715aa) (w 0x15141c38a7308be 0x15d463e87f885a7 0x1cf43ba82b1145a 0x76423082d30dd6)))))) (q (q (q (w 0x13a42548ceb14e6 0x7ec1c382930a8a 0x172c3f4862685a7 0x17bc10085ae8927) (w 0xe942df817c8963 0x173459e44d787d2 0x13c612a8bb489df 0xef658c89b90779)) (q (w 0x632279c433181d 0xbc4208418d8326 0x26644aa8d9e89eb 0x142e5af876e89f3) (w 0x249c48f8b311a55 0x7540ec83790702 0x33fc5f58c110e96 0x1514273849f05aa))) (q (w 0x1c0c3ae8c908a1f 0xa4c50885450dae 0x13a428c81308a37 0x14760a58c488263) (w 0x33aa29cc2931965 0x53d83b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26911195140),(4,119860593524869),(5,2040039),(7,119860593524871),(9,119860593524883),(10,563017030878797853),(18,129659803073003585993244677),(19,136905304703040),(21,8117414157133615939717),(22,114859316620756203868667949),(23,572025878998425653),(25,73753035317191154599231637),(26,38388006967746293205286972),(27,571992890830921748),(28,38387564173825980926386238),(30,113260906021007),(31,572025879401078844),(32,125355600781417),(33,891803995416363143),(39,4612235516959581970452),(40,34156213151735781605679149),(41,131956429430928),(46,4169401060404111065105),(50,71334740861516989099909253),(51,139649050722388),(57,837764099563708551),(59,8191282198221545406598),(64,53332488126481),(66,631416521395998294261552521268),(68,7674638256168252833927),(71,1121514519011033236),(72,314470019275912685749587583014),(73,38387896287284599928258607),(74,12013756469),(75,1121515617112555584),(76,118208037281844),(85,13023838211936069525533),(88,102770058244427991660699653),(90,117107988783156),(91,86321663090740),(93,1135044009724805217),(94,117107988668468),(95,85771907293237),(96,594278926303732231058777817224),(97,954845044417790005),(98,136900472979552),(101,12013690932),(107,9408623198495906701364),(108,4686022487209388245054),(110,1139516821147631763),(111,8449613208337075839173),(114,1950091625946628101),(117,10478448742390829391884),(119,436899746758688776),(120,563003286044237884),(121,58337681410423267861340301),(124,76472675441733133644497041),(129,544756488549490770724594622609),(133,4686036006804833140821),(141,136350247157824),(146,13023910279977951084612),(147,1139534415213011092),(148,563003285440004149),(149,4686036006802416902164),(150,1966243),(151,959356339216719933),(152,4612194981816908349525),(155,257522057164249040121491521541),(156,1315079681447600132),(157,1315106070263595045),(158,1315106069726666756),(160,92919806599220),(161,125905424130100),(163,125905692565556),(164,4612194983465907298369),(165,1751958533525987372),(166,1387155418031472676),(167,1135012670489198653),(168,15101321384),(171,161635054764071),(174,130568674500338612504674366),(175,4612235510913610252317),(176,126455515504774),(177,7896161295394677465141),(178,154485746286640),(179,65799361937179488462671738836804452414),(180,16711491636),(181,9002970478055991173172),(183,122113314269304002955452469),(186,1806001728584532012),(188,279806487847978713394897584132),(189,1121517267924459716),(190,604183958291987807583545737422),(191,1441214007528095761),(192,8265145765950108827744),(193,140204444410069),(195,38388006967746293205090369),(196,102266259734690),(198,13134550210374361554989),(202,131956026753228),(203,314474553079777631738687881296),(206,224874891747394),(207,16711688360),(208,604179726793310663714016469125),(209,70126147164345635039248436),(210,130302598029444),(217,170427658133519),(219,169330495365156),(220,6653432572926306143540192748372038),(222,129359121261711106125381646),(223,981900731069595794),(224,9371945894126724317326),(226,3137893),(227,11363644756101494644740),(228,628947897750361596845895565510),(229,1441221707330756625),(230,42207857213995476752897974104795234439),(231,15975330774528882548740),(235,1441220604597739537),(242,66498041319243261519470732),(243,8892267488468502978696),(246,8782592877547060166862239162408980),(247,77077913128302342915104820),(251,72845455400660107969831048),(256,12550823988),(257,138555176583265),(259,136902151045245),(260,9335020892328060756020),(262,1387141674136010772),(263,9187446939738988642461),(266,37782326446705681499455508),(268,12013838388),(269,170436315299878),(270,563012082606972957),(271,12684795956),(272,871612550262739617529641279508),(273,9002857882567748780084),(274,63477898215842393308977721029321072691),(275,1860053722890649639),(277,279807395833728110513388732462),(278,12953395252),(279,238048428597286),(280,119687567144357779625836561),(282,4685968444013859799123),(283,16644571189),(285,307041168638461097597651427356),(286,170428396429350),(288,18925707291),(289,1878070867628875802),(290,9298023808193461977243),(291,4685936917165254262831),(292,65894427121817113412665477),(293,563012082607071317),(294,1441220604597878837),(310,34156213174255431157792848),(312,869298643609600157),(313,1148536115432759443),(314,851275997957562420),(315,1139514621251829812),(316,792315781208054506149141381124),(319,1004422578101125288),(320,139100905906228),(321,139100905775156),(323,1581224),(324,4645216558143371612435585889779764),(331,1130524467044843668),(333,262474421304599456974683562005),(334,4686036006804967137333),(335,869299744127860893),(337,140200551743650),(339,27448066052),(342,314474553079606475709112295444),(351,67),(353,135254628827351),(354,887298196832829572),(355,911231467481445198121057140781),(356,69520577224711166858862737),(357,124804368744580),(361,314470926044064370817350770741),(364,1892520),(367,11953940565911115702276),(369,841883855432555732500256227381),(370,1031444175261311109),(372,116561924366468),(373,125358017388676),(374,125358554259588),(377,179227241070663),(379,609134509375722245164830531729),(380,38387564232380474274095152),(382,1376358),(383,126457663250566),(389,1130533264211607716),(394,1477237857751433221),(397,15053020595190753755202),(399,923326993851793540),(401,1099005867796832419),(402,932334193106534532),(403,986377388634980484),(404,1139542661952872654),(407,2515281262251981731508037960089628),(409,1013428127953821748),(410,13429734148748914237484),(412,841832173853807739499683414020),(416,117108525670452),(417,1387177409069359124),(420,72846304058987637320040653),(421,1126023616599310493),(422,945897415875457571913156132911),(423,1531277205324841037),(425,15348200035464847679556),(427,487338849928804001879045717734102707765252),(429,11807303351597028188189),(431,128452427041132916653998094),(433,7637807827212716613768),(434,15938549880221713530900),(435,7637744768020833730696),(436,8523409190731657134287),(437,1139542661952815261),(438,15436669071),(439,1265580220942393389),(440,8377333402272549395711853521682460),(441,68010194893611054184792209),(449,1585329197751574557),(454,1148555360443424943),(459,72846082459336082153635976),(461,4868323061667661521313334088073349),(462,2576145827664243249198766473338924),(463,136904298168416),(464,4612068857383009550348),(465,16712114228),(467,12886278197),(468,55528894382085),(470,16443416628),(471,16443547700),(472,108313439338637),(474,126035128889805807785902133),(478,20771378191899166632398626289141383188),(480,257522056684557133011378012180),(481,16442687540),(487,990910679573102740),(489,1085494519158989007),(491,1148539965267435730),(492,77078245444445487419154622),(493,564567156693471044645457993780),(494,1139542110049198132),(495,122060287959238),(498,314474553079800153585719410768),(503,8117540287063797047348),(507,1585320401255923739),(509,1008859098793811989),(511,1720444885033402462),(512,4685909895568429662255),(513,85767611654165),(514,14020390255875379257397),(515,1144052860663341242),(517,1085494519158644788),(518,1139534415213011077),(519,14227914836),(520,12544263402266236141588),(539,12839492374438441811996),(540,462804624196584106184806590227570263031828),(542,33551602636447383093346370),(547,257522056684557133011377881093),(548,7748194943147759593633509854953534),(556,153935184896017),(557,4612122911576070422557),(562,1576329145188327502),(564,1052357243690982083009507115055),(568,4612194980717128024093),(571,140204377366732),(575,1080985420899664029),(578,1585336894333091919),(581,3252228),(584,9408879927867479441540),(585,5172628539734992374234409397125310),(587,1108009218089877719),(588,4686035998005518549021),(593,15436906723),(596,4685981958109330292783),(597,16980386006),(598,64684615471126247310622773),(600,77078097897519442973646900),(605,1062977070777794724),(608,450396249573859332),(615,13208337187766832341039),(617,53171695977222787670108087562583679029),(618,563005485268770893),(619,69219305198682468769243342),(622,123314344747336099095494722),(623,8449613206687674122437),(624,222669895647261),(631,1148539965200310470),(632,15089999660526313381934),(633,309517049897767611647270600733),(634,102762605840908451133841428),(636,15384998935372755279892),(642,292766964349304840),(645,551315923019910383822771350907974771392556),(647,21103786612797840941451959652892287038),(648,74357239914028594649202823),(649,1531279404348096532),(650,1531279404348096565),(653,38387564205356125113458726),(654,32040223861371028388487172),(658,14020088513049668362285),(659,13429734148748914294828),(660,13429788193594314162220),(661,37480722248663321169739820),(668,2576145826152975325750032507355201),(669,76473782561661419192287405),(670,34156213156237182209867793),(671,1135039063399170220),(672,2398355985198288879636),(676,13208377720715449483311),(682,13503521126143398363182),(692,139103657795686),(693,1080995317645164718),(700,119997251246001200478699540),(712,1103503968993730758),(714,1139535514053419196),(716,9335178530961013309619),(719,1387177408264028189),(738,4237311749177297981555786200275051154778791982),(744,26642759689),(745,881501563393400308432514744324),(761,9335097462319832735908),(770,93695514453195912259158020),(774,4169401060405453291540),(780,210015244501051),(785,1148555359436914863),(802,16980516928),(808,1144050660901650557),(813,26105888772),(814,8560320698775009263749),(815,33852358140129020014100489),(817,1148553160883421371),(818,1751958533056086060),(819,27179630596),(820,12101573076292473503812),(822,8080633274370245238932),(823,572025878327337020),(825,1769972931565568044),(828,14093884496543895789647),(831,3318029),(833,3481873),(839,3514649),(840,3547417),(841,3186971),(845,3350811),(848,3514653),(849,3547421),(851,3252517),(856,8620969961438410949266135018946574),(858,999887088206897294),(859,14352044320389790793794),(860,1819512527466643500),(861,1842030525603495980),(862,14499618272979467206722),(863,14794766178158820032578),(868,12101573076290661130248),(871,3547445),(872,38386863053418398359134228),(877,3547447),(878,14942340130748496445506),(879,33854018585804027250196524),(881,1711436585125814331),(884,172882219992887137873398128228162129575989),(890,3547457),(891,3252549),(893,1463728157374275628),(895,3318109),(897,38387896273771601955635238),(899,12138466567739165966416),(900,3481929),(901,1616849446199934984),(903,3318111),(904,14021056788619625930829),(905,14610298737421724516418),(906,954843394345042004),(907,864771401797632064),(908,1134987379439861884),(909,1143994578694602878),(911,136355616923772),(912,563012082002829357),(914,14093884496544566927454),(916,131951194325124),(917,2150173130585465956269840052797468),(919,117657543164036),(922,1580821747216007212),(924,1008886589873487968),(925,192969995468821),(930,3837386691425694507076),(934,126034501659974905484714052),(936,3481957),(939,3383655),(941,3449191),(949,414377899525832712),(957,3481969),(958,136354073264332),(961,3911007013090755969028),(962,4612194980716322758673),(963,555403963680349886941672969790262272868396),(966,9335178527112722612397),(967,7047444454062500708488),(969,14056927951404959334448),(970,4612194980717128286244),(981,88514981232656),(983,59157542524971855709911636795445379092),(985,14020097521898996146268),(991,1121517267924459668),(992,1531279404817883165),(994,1585335794821365789),(1004,15385052987366524493860),(1009,175926223011899),(1015,1878056575655444533),(1017,436895898468384797),(1021,436895897662758920),(1022,13208440776058035019846),(1024,9076834030941080559750),(1025,14056914439506230026321),(1027,3837359667078345818120),(1029,11363649242107861958661),(1031,71334445664062866655125668),(1033,193520556818511),(1038,73752777022235678772707524),(1045,8302025743299115614368),(1051,1108007568552910919),(1052,15384967400829514850324),(1054,61146779990770191806619569453269368848),(1055,9298113844446847803421),(1056,4462608014786254092587878518456456),(1057,148380726276937133354443399985792811409452),(1058,4169401060404111065148),(1059,1531292598890307652),(1060,63473212944555885574409613688323981356),(1061,1148554259388358860),(1062,945894393560867997995703713862),(1063,12544348973407935283220),(1065,8449599695888791535749),(1072,32038969451239472898547733),(1078,1720444883154198590),(1080,123314603042287727034376258),(1083,72845344589573134576918664),(1084,139102919516317),(1086,3023129),(1088,277331515939669825596911108140),(1090,500916249433740747871160036878566971506754),(1092,136349240836228),(1094,4686035998008270356542),(1096,572010485097603134),(1102,1720444884026400827),(1111,14020088513050138288205),(1119,1711436585125765173),(1126,14093884498193834369118),(1132,11806479219254303899693),(1138,111225344864159681416142893),(1140,13577312602189103489072),(1142,13577312605488242360365),(1144,193520556744781),(1151,436900846270316552),(1152,1720444885033271358),(1153,114860497212369227316109380),(1154,1080981019094589574),(1155,3416421),(1157,1387155418501259314),(1158,169330495422517),(1159,9408812373322977894598),(1160,3383607),(1161,2547993),(1162,3416445),(1163,563012082338471996),(1164,4612235516962065334364),(1166,131401304367238),(1167,14093884496544566927422),(1169,14020088513050473570349),(1170,68010194893611054185111712),(1171,3383679),(1172,3137917),(1173,139104931807296),(1174,136897519943744),(1175,106115691282594),(1177,2531613),(1178,227799103071384261606796066828),(1179,1860053722890649650),(1180,238071715635266),(1181,38387305919409498479935492),(1182,32040076422541273222185026),(1183,3137889),(1184,210562987049040),(1185,3449141),(1186,38085074455495893286748226),(1187,140202229817554),(1188,314474553079800153585719427120),(1189,1441220604597764125),(1190,4169401061503622692881),(1191,8456732736),(1192,1860056471401144358),(1193,93090977841985094202859570),(1194,3416405),(1195,139104865886334),(1196,116559507660869),(1197,21103766337811040899765554716277588012),(1198,3579082728199984545812),(1199,2531609),(1200,128462463042712374295805999),(1201,3514721),(1203,314474553079809160784370073648),(1204,3449173),(1205,227806659927749087301724176396),(1207,8117526762517664342163),(1208,1720444885033402430),(1210,1720444884831944769),(1211,1720444885033271361),(1212,1387137825576951828),(1214,140202431152343),(1215,3137905),(1216,13134644792563942072388),(1219,16980549716),(1220,1531277205727518788),(1221,262470492037476332793191841836),(1222,15385147558008749203476),(1224,13134550210371207331845),(1225,14093884491596093440062),(1226,9335025395928627650708),(1228,3416373),(1230,1139534415213011140),(1231,2924885),(1232,4685968442362645954608),(1233,3514709),(1234,1585336894333083677),(1235,9335052421375286984858),(1236,1711436584052219964),(1237,1585336894333083733),(1244,3121509),(1245,1391681012522254396),(1246,38085258972478975867715650),(1247,1445688469291941908),(1250,1396185707835703334),(1251,8523395679932774629508),(1252,16980549732),(1256,841892317581220102634742194196),(1257,2941257),(1259,9003042556540749717573),(1261,3449161),(1262,3837359668177857445896),(1264,572024229797994543),(1265,1531305793096949828),(1266,38386973864503724162400276),(1267,136904499298368),(1270,4612235510914550038588),(1271,4612235510914415722556),(1273,169328817643556),(1275,1481734860644581396),(1276,15385147558008749203492),(1278,175930383802416),(1279,9335097462319832473764),(1280,4686035991410395021341),(1282,170428463489062),(1283,1139514621251829917),(1284,9002984002601855197205),(1286,314470321470415540720478142508),(1287,307041168527758110209454997532),(1288,1396185707835727910),(1289,12544222866021097578525),(1290,1711437685778513980),(1291,38387896273771601955954735),(1292,193521630584926),(1293,4612172460519632535612),(1294,194068164886588),(1295,3579091739246523301948),(1296,1026926273861558336),(1299,4612235510912603635741),(1300,2398355985748044693524),(1302,193521630584924),(1303,228706002673756),(1304,1108009218291196117),(1305,1783483730447679532),(1307,562985691710398502),(1308,8449599695888791928980),(1309,18790645765),(1310,16711860288),(1312,954848891298914397),(1314,13577312605488242237457),(1315,3514697),(1317,172884213875458018691234231915361341915180),(1318,1531279404817883156),(1319,1035944469373296661),(1320,139104932397168),(1324,9371959419221404950654),(1326,26642759684),(1327,1711498158918287452),(1328,8191340761509778399374),(1329,9187541525778134745284),(1331,1148539963320828061),(1332,74357940935341591244529842),(1334,563000536660975669),(1336,3099350270547792666628),(1337,4685968444013859700798),(1340,626464157218722869561577939092),(1342,1387155418836852789),(1345,8855473099851636269140),(1346,15385147560759206117436),(1347,8191223658023996358810),(1350,136897654390896),(1352,84628718380037133455179820),(1353,102770058244436240212721684),(1355,140202431127709),(1357,1932101420115869764),(1358,138555176222784),(1361,572025876515299357),(1363,3449113),(1364,292768064666238984),(1365,106398017173118718021640212),(1369,1002765588071216758497387053122),(1370,136904097587413),(1371,1477242807164370961),(1373,76171182027701718755057717),(1376,14020088513048594620445),(1377,1126035163149123747),(1378,4259943270605241460843237250735485208987566159),(1382,1135032458745126981),(1383,1603343596529541197),(1384,9003096601389706879145),(1386,210015244632123),(1387,13209264929842041069615),(1388,136354408882380),(1389,4612194980717128286268),(1391,1720545490481061935),(1393,76776087826007685165916213),(1397,3137817),(1399,1585335794821406800),(1401,119697677108564913964982318),(1402,1711436584052031547),(1403,9408965508355497582782),(1404,1720444884831576111),(1405,9408884439714182652111),(1406,1720444882952527919),(1407,106696706583009124745256968),(1408,479138676634410564464328488649847200038956),(1409,13429788193594314162225),(1410,484580867950477526198262923972349360717860),(1413,14020088501504192159789),(1414,1711436584052072507),(1415,1004420927289540672),(1416,13208337187768912715823),(1417,841831266974935055394060533764),(1418,13208337187768711766095),(1420,13134568226422474448964),(1421,980554901272097694701622673437),(1422,9003002018100078477460),(1423,175934544551998),(1424,1441221708136063035),(1426,108312969494662),(1427,1477237858892283921),(1429,3911092595229719101444),(1430,118761684983879),(1431,14093884496543492988990),(1432,1720444884026376251),(1434,1085494518219399313),(1437,1711471770773463132),(1439,4949452701895914736453497207259144),(1440,71335183677954199131553924),(1441,626471413061253001856599474333),(1442,1117011469273759942),(1443,138555176222816),(1444,1445725307562344510),(1445,136354073264205),(1447,73752887684684622807072900),(1448,1010196854899879905402200621122),(1450,9335174015816043831444),(1452,604183655986736918782690312340),(1454,197366498344998),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,4685909895568832315421),(1458,76473782561670216627486877),(1459,71939646596776409689276550),(1460,1004420928095387712),(1461,1080987069898653895),(1462,1585320400853245969),(1463,1585335794821480477),(1464,8191210138978240045198),(1465,578500629091714717540809447373010123718722),(1466,1148541614467727558),(1467,1711436585126076507),(1468,124826276857169123924820030),(1470,3579091739247865643028),(1471,13577312602188096593959),(1473,66498484090639526938181777),(1474,2555893127110045134517148351823938),(1475,6493974569610130817159),(1477,12987985065750416711748),(1478,13134644787616005505101),(1479,1477237858758156356),(1480,130307430326404),(1481,314468809833471633322033012780),(1483,108211847831768195333365839),(1484,14093884491595489370191),(1485,1396172513696170031),(1487,1477288986652958799),(1488,102762605831901251879157780),(1489,136903627808863),(1492,193520556818449),(1493,9187451443338951557268),(1494,114859316620751259287593005),(1495,1612350795918622799),(1496,34156213156237184021954608),(1497,62870636653085369849487496),(1499,15237506058024617820198),(1500,15638257893),(1501,1108012516356276431),(1502,9003096605238333579428),(1504,1108004270019092678),(1507,999917878961823879),(1508,14130714927699797540944),(1509,314473646385435442613838397520),(1510,9003002018649834405957),(1513,14020966716625669070893),(1514,6896281737547621379734303440125972),(1515,75566940564456010818404530),(1516,999917878961578119),(1517,169328817643540),(1518,9003002018649834406021),(1519,9187469459386929922181),(1522,4686035991409254170653),(1523,1531277205324726301),(1524,8302034753247350751377),(1525,38387564223370526038982704),(1529,9335178530960543547549),(1531,1108004270019068111),(1532,38386973823958132034338845),(1534,9335133486711153532949),(1535,1914087020935282696),(1536,572019281995890755),(1537,14130701413602044952646),(1538,238048629997616),(1540,1080994217999245484),(1541,9335137996365948010660),(1542,999917878962151559),(1544,279807698323500494243930701892),(1545,9076798001593970188423),(1546,1130538761300148439),(1547,138003609223383),(1548,9003002018649833971859),(1549,18790645777),(1550,1108007568822436055),(1551,1135039063399170237),(1552,436900846270316561),(1553,131957436235919),(1555,4686035996357056512053),(1558,309519165997544756919495245870),(1559,1108003719926767687),(1560,14094316844858177626215),(1562,193520556802065),(1566,131957302001805),(1569,193520556818509),(1570,459403448962834436),(1571,2515281262251981731506388558430236),(1573,3136239260595290284082),(1574,572024230267854908),(1575,13577312605488242499632),(1577,3911115110478942584836),(1579,116558701961237),(1581,67103352950438942177542276),(1583,8560329705974398263431),(1585,477431044229414981),(1586,841883855432555732500256227348),(1587,9076870068535266394247),(1588,9076838537839242788999),(1589,1878056576125411410),(1590,1108020213407473862),(1591,14093884498193834369086),(1593,14905541226988472623148),(1594,116561924366485),(1597,1315079681447600149),(1598,15089914069593136472110),(1599,563003285440045109),(1601,1711436585126027349),(1602,9076770979996205637767),(1603,126457663250599),(1604,279808000370424893023302664236),(1605,8080633258976881049740),(1607,66498188942734347585355909),(1608,13208422760010325221414),(1609,111225344837124888237309997),(1610,1787975785739886613),(1611,7748506940007999354957400151801950),(1612,58488587660618966729344448706101477442),(1613,1657456611449176161),(1614,1720444884832075841),(1615,119688268305299409180672066),(1616,7261711771709979369254528056352851),(1617,11806335077677747380245),(1618,1819512527936544812),(1620,1035947774888738918),(1621,119860593524904),(1623,14020088505352482988085),(1626,14905446628856040955950),(1630,9335137996365947764900),(1631,13134550211474074664996),(1632,6494042131851214160008),(1636,9371648620262064889941),(1639,6896281735733863701920086604939330),(1642,11364509455477562056708),(1644,628947897750361596845895303334),(1645,136349911523349),(1647,16644177929),(1648,74357830281905344559308966),(1649,1117016417277452433),(1653,34156213156237182209867824),(1654,14093884496541143916583),(1655,136355616923774),(1659,5111771407403501709985383521550468),(1660,468418346409426952),(1662,16643530805),(1663,13134568226422474448981),(1664,631424986976148929156377723040),(1665,1112516666678870180),(1667,1950115267862741039),(1668,1661864000788856880),(1669,2924897),(1672,13245334264205454065726),(1673,1441214007528112145),(1674,837766848812695697),(1676,1080990367291875392),(1677,136355549839465),(1678,122113314206249757130080309),(1679,140202833797333),(1681,14316060564865128243204),(1682,136904298528894),(1683,140204713115744),(1684,9335151509363719110844),(1685,2576170584952838601561957374214188),(1686,92369446412309),(1687,15089945617330784911409),(1688,16980517032),(1689,122113314269300151913250860),(1690,1139532216055480488),(1692,117658213589013),(1694,1441187619047596049),(1695,66498779238544706290983045),(1696,9335083949870810767524),(1697,1139547059999383758),(1698,508963937195294737),(1699,1387141674538803220),(1700,8855365009064546492550),(1701,14905446628856040898589),(1702,14905446626656480772125),(1703,125358352932996),(1704,1139547609955811424),(1705,11807303351597028188180),(1706,139104932053099),(1707,4685981937217804017684),(1709,1031444175731146949),(1711,1139547609150259284),(1713,136903425425472),(1714,1139547609150505044),(1717,131956831748201),(1718,999908531435208839),(1719,238070910173204),(1720,193520556679197),(1721,14906410425567597305916),(1723,14906410425567597305885),(1724,6490650879657268016648745269075997),(1725,792366254119457978484775043101),(1728,71335183677961896652873934),(1729,224854557499413),(1730,107598382910851810972704773),(1731,9003056068993060839629),(1735,153935184896008),(1736,33853833920188962826453008),(1737,16980385960),(1738,139649251549247),(1739,1711436584253612092),(1744,1035947775090065607),(1745,8302016732800855900305),(1746,194069977014277),(1747,1842126184927215624),(1748,5132063721736688662495436910100668),(1754,500914421643819640010504582637496452988972),(1755,193522435891277),(1756,19663437828),(1757,62569032400989367489888392),(1758,37783101264017565485015076),(1759,68010268698602297154076817),(1760,12101532543344930578500),(1763,218271849136148),(1765,84628718488138369597014082),(1766,4611978786491584626724),(1768,139654687866944),(1769,114859759342613973703311405),(1770,1117016417478811854),(1773,224868919058498),(1775,66497856833787026402918545),(1777,500916249433740747871159991840370332123180),(1778,3911007013090755969033),(1779,136904298914005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32fa2abc4230261 0x2cac28a455b8ea2 0x9ac215898c8a2b 0x14c40a384ba8abb) (w 0x1586101882e828f 0x15963d6837517d1 0x9fa2b6c37f091d 0x11545c1427f88ea)) (q (w 0x15f65cf83d48ae3 0x20bc2e483eb1781 0x1eb40e880868b03 0x1d5c3ba8a45189e) (w 0x67c40c85450ffa 0x2944005882709ce 0xd1c6ad833b104a 0x34d417f83cd0076))) (q (q (w 0x11ec13f88231066 0x16d4237847d08ea 0xdb417783eb074a 0xf84417800b0b02) (w 0x20bc2e483eb074a 0xf361c38a7284ff 0x208c2378ab5105d 0x2084417827f0176)) (q (w 0x1606314820284ff 0x47c17bc37305ed 0x20bc3d683ed0b92 0x130c6b58a451042) (w 0x1e943bd85450ade 0x10c43e184231046 0x23343d08915142a 0xbda2c7c27f103e)))) (q (q (q (w 0x291441087ad0b92 0x53c3d2877b0a8a 0x17d410188230b1e 0xbde4668819105e) (w 0xbda2c9c3ed1041 0x53c08a85931ad6 0x20bc101858f1046 0x17d42b784c31032)) (q (w 0xbdc103882e85ef 0x15146ca861a840f 0x66415742f78c22 0xf322bbc1d90aee) (w 0x364c418458f8a8a 0x163c4114207840e 0x20643088d95040e 0x2ec4114207850e))) (q (q (w 0x18f441080bb8c92 0x81c416882f0b1f 0x93c4858282840f 0x164e30a8c970b0e) (w 0x20ba143c2871031 0x81c2c0c8330b02 0x20cc319882e8b2f 0x81e2cb8823040e)) (q (w 0xd2a2cbc0a71835 0x3fa2d4c5ed0756 0xbf205bc059016e 0x36c4d34207840e) (w 0xde42ba40db8756 0xb340998a9285fb 0x12de05384b70972 0x20a435d84dd0a71))))) (q (q (q (q (w 0x206413f881f1036 0x34246274539833e 0x13a429c81d90332 0x6660cf88190a8a) (w 0xd3c4c581d90565 0x25544938c9d0b0a 0x1e043bb87750dea 0x20646ca81990aea)) (q (w 0x206c414882f033e 0x13a4308827f103e 0x6661c388270a8a 0x125a29cc45f08c2) (w 0x2de22dbc5c907da 0x36fa2dec6111b2a 0x1dd452287ad0232 0xd642db8cab0b7a))) (q (q (w 0x1514274845d06a2 0x67c40c83ed104e 0x126c1b98da28b7b 0x1174231811907e6) (w 0x64c33987331046 0x29142bd85750f5a 0x206441183ed1052 0x18fc4184373833e)) (q (w 0x36543ba892718de 0x17060cf88190c22 0x1704522856506e5 0x67c1f688190b7a) (w 0x117429c8823105e 0x209c2a284e9040e 0x53c158437385b2 0x206424d811f0c7e)))) (q (q (q (w 0x16dc6554539833e 0x1eb429c8393071e 0x67c1f68819148a 0x1e9437a877b105e) (w 0x15142748b310f52 0xa3c1434539904e 0x23c444245398a72 0x1e943d3877b12c6)) (q (w 0x80c40c85f5113a 0x117c230882f033e 0x206c29c8823070e 0x13a422e827f103e) (w 0x33aa29cc8270a8a 0x67c40c829503aa 0x32422dec54509d2 0x16f441745c396fe))) (q (q (w 0x15942bd45c7904e 0x20642e081d5148a 0x1174417819f07da 0x208c413854509d2) (w 0x129429c83730b8e 0x15ea103c20705b2 0x18f405d42d983aa 0x2ee103882d105e)) (q (w 0x81e1aa88e511d1 0x20ba1aac5c907c1 0x2ec2c043738c52 0x208c05d8d248a73) (w 0x2ee410882f0a72 0x328229cc87d1489 0x2b0450087910eae 0x18fc418814f0bba)))))) (q (q (q (q (q (w 0x172431988330a8a 0x206441387c307da 0x20b413f881f033e 0xd922b2c00b1ad6) (w 0x159441041ed83da 0x97401b45658c92 0x20bc0a885648b03 0x1044586829a82a3)) (q (w 0x255448a88d90acb 0x1c0c3d487a10dea 0x36542ee854518de 0x207c40d88291066) (w 0x2c413863304fe 0x2c3248d6b105a 0x11444188413105e 0x113c2208cab06a2))) (q (q (w 0x54614380bb02a2 0x54441185f50ac1 0xa1c1b98830850f 0x22742de819886e7) (w 0x206417b854508be 0x20bc005819f104e 0x10420ccc73d124e 0xa4c1584441992a)) (q (w 0x249c23082f6889f 0x28b40ccc73d0332 0x20cc05d8413105a 0x2064005882706e6) (w 0x544411882f033e 0xa1c418882f0c7a 0xefc1968c648177 0x1a444aa8c6482a3)))) (q (q (q (w 0xbde4f18222850f 0x15142c28c311941 0x120c16c898a865b 0x2ec02042d988c2) (w 0x175c1aa4041905a 0x104c22e860f0b4a 0x145c0cc8a2d091a 0x18a441985451822)) (q (w 0x25641c382030506 0x127c0cf881909d6 0x2c1d18825104e 0x66613f882f0176) (w 0x20c46ca85190a1d 0x208c31f8633018a 0x207c40d88290332 0x2c413882504fe))) (q (q (w 0x20bc0cf88190176 0x316417819f074e 0x3144168d310ac1 0x314324882c8333) (w 0x31641781991046 0x20820ccc5f9077d 0x34b440f40c5818a 0x1832101c0c504fe)) (q (w 0x14641de4355884a 0x18fc418814f0862 0x256410183551046 0x2ec412882d0082) (w 0x3143e1827f103e 0x163c0cf800b104e 0x2ee05087ae8083 0x8cc020c041105d))))) (q (q (q (q (w 0x1df40058ca8818b 0x67e66f8d8e829f 0x102101c4670ef9 0x10bc1ab422d845a) (w 0x31c3e08513008e 0x1a443ab8a471346 0x139c3aa874b0ea6 0x9fe05082d5093e)) (q (w 0xb54273855b0e45 0x317c0204357949a 0x33b4502437389c6 0xe9e14c8911124e) (w 0x104026804b1111 0x20e0e88083077b 0x1020d0c0b90341 0x2b44020413f827e))) (q (q (w 0x102289c4a10b7e 0x28242ff44fd89fa 0x15862738cfe8ab7 0x1f7a0a5c14b0d49) (w 0x218a2c7ca41107e 0x73c3a445bd9576 0x240a0e7c2bf091e 0x2c6a2e0c955122a)) (q (w 0x35c402385c794ba 0x17563478963018e 0x24ea2ecc1690081 0x2df22f4c2db05ba) (w 0x2f2430b4235846a 0x21bc45682d28bd7 0x18f4458800b1156 0x28f42ec8629116e)))) (q (q (q (w 0x229c32384ac8bdb 0x22c431488b70bda 0x176400588ab0c7a 0x13de27b8040895b) (w 0x1020a0c1410081 0x56c02044ff89fe 0x50e0a1804082b7 0x17b616a838912b9)) (q (w 0x26f20acc1590081 0x1744a684150842 0x2ecc06b405d8a7a 0x2f6a0f3c1e703de) (w 0x7be4cc89150ab6 0x60229ec55d0e7d 0xcf4004418188f6 0x3d46dd808d0812))) (q (q (w 0x16415c82bb01fe 0x147c21383e481eb 0x102627488dc867b 0x118a28fc9270891) (w 0x11e40ca455b862e 0xc2c307447388e6 0x11e668a80408617 0x3c20b6c16d0081)) (q (w 0x26c01b40f19b2e 0x1fb412f83d10bdf 0x192c0b4871b080e 0xfac0c287290c62) (w 0x17241d285b51586 0xbb402085f5058a 0x5a6162872f101a 0x20420c2c5010081))))))) (q (q (q (q (q (q (w 0x203439481690c7a 0x18c440a4169858a 0x16cc25c8517007e 0xb1411987ed025e) (w 0x5a427d8c0b0e32 0x10439482cb164a 0x13ec2d9832305d2 0x22240b482c50e52)) (q (w 0x4be19c8560807f 0x1c64394863d1019 0xc9c31e877c82d3 0x1ca40b4831f064a) (w 0x91c65a41698e32 0xb1606287168467 0x3720dfc013037d 0xeb40b540dd840a))) (q (q (w 0x81623d8c0c82d7 0x10120c0c46f0301 0x2e412442cb8a1a 0xbb618e83488493) (w 0x22020fbc39503ed 0x154450b431f8a0e 0x3ce14f80f28647 0x4da042c0110109)) (q (w 0x2c24940ad815a 0xab612f82ac826f 0x732193c1171081 0x64c421407580ea) (w 0x2c605280b08327 0x1020e6c2c11091 0x7ac02041e983d2 0x7c60f8804083d7)))) (q (q (q (w 0x1020f9c1f30081 0x78c02041f583ea 0x7860f0804083c7 0x102026c04d0081) (w 0x514020404b8096 0x51605082208083 0x12f2110c47d09dd 0x5b2160c3af0286)) (q (w 0x13f4160416182c2 0x15840cc87ee8673 0x241c4aa80a705aa 0x5a463f82c48333) (w 0xb143248738858b 0x19ba162c8890e52 0x192c38b834984be 0x104c0b486310e36))) (q (q (w 0xb1438a803f02f6 0x5a6444803f8e52 0x12fa162c1d71a65 0x5a439744058b7e) (w 0x36420b4c8890bb2 0x47c1cb440795f2 0x4ba1cbc05903ea 0x134046412f85e2)) (q (w 0x88a02dc05b03d2 0x9940f64493875a 0xa942b1813683db 0xa440b28da6826f) (w 0x33c18383f682cb 0x152000c0010d2e 0x2d840b8848706fa 0x284c19b8b2b0002))))) (q (q (q (q (w 0x19ec36689a317ce 0x31c32d8a5d121a 0x29c05584f90d12 0x3b4499890c8003) (w 0x25aa000c0a70002 0x7400c89350b1a 0x250c4e840198036 0x4074869f12d2)) (q (w 0x13e434480c70032 0x118430e4001814e 0x281466a81b51742 0x244449389691286) (w 0xa64053869d0d3e 0x25a43e084c08033 0x154c30e40ab84ce 0x2f9c19b82e316c2))) (q (q (w 0x5b427b88dc81db 0x28140f9815302aa 0x1e8c07687270db6 0x31c02281330156) (w 0x353414c8a5d014e 0x2ae12e88650cce 0x1b3449389a301d9 0xcdc0b341718d8a)) (q (w 0x2ac47988710fe6 0xa640b88213054e 0x29c52e86671a9a 0x25543d480ec8157) (w 0x2172076c6d30db6 0x2aa0b8c00b018a 0x28140aa81711122 0xa640fd825d01da)))) (q (q (q (w 0x2ae12b82671466 0x249c50281b50c39 0xb8c393871d0db6 0x33c18c831707fa) (w 0x29c00c80ab01ce 0x99c51982990d2a 0x1f4243401984ae 0x15633e8b6100aa)) (q (w 0x39c02a8331091d 0x1c9c4aa86a30e7e 0x642c282410772 0x1a5413380a7018e) (w 0x6d45b0861c8033 0x281426082db0b0a 0x249c1098be71426 0x1a1c4cc89551222))) (q (q (w 0x1a9414c80190d12 0x7ec52e865b1466 0x41338257014e 0x660378b708003) (w 0x123c246846109b9 0x120c1a6898a80ab 0x1f62ee842708c2 0x2ae0f581e30311)) (q (w 0x33e3d3875f1099 0x80a073c9bf1ae5 0xb8425d40ed88d6 0xe9440e41e38a5e) (w 0x1ee466f86c88407 0x7960f280888483 0x24da133c54705f9 0xd6461681fb07f2)))))) (q (q (q (q (q (w 0x1c9426684cb0362 0x249c3ab854518de 0x2a1a0d8c5f704b2 0x2ee425c42a588de) (w 0x2d0a17ec5bf0942 0x16e429a85f3027e 0xc5e0c188c2860f 0x197218cc1d102d9)) (q (w 0xcc65dc84a10082 0x1d5c493832d126d 0x264c5968b78865b 0x9945f24337924e) (w 0x117468887fc869b 0x17245e08ab505de 0xfe60fa887687ef 0x5a21fec03b1781))) (q (q (w 0x43406880d300e6 0x18f446240738212 0x9646a344878686 0x13060258b86897f) (w 0xa5614a855112e1 0xbfc27783f107bd 0x132e01d816c85ff 0x133627b815919c1)) (q (w 0x24007801302d1 0x13f40a184ba8013 0x17c0f481a6801f 0x4fc25c4013827e) (w 0x347227dc5b90a6e 0x34bc18d45018cce 0x17ce63e831a8be3 0x14722fbc18f1925)))) (q (q (q (w 0xafc28045fd803e 0x340416482a28a03 0x11f42e6812d07be 0xb2e16588ea825b) (w 0x2bda2ffcd530f05 0x51c2d182a30afe 0x13f423e82c1001e 0x1840368194828f)) (q (w 0x652036c0890116 0x1b60368393071e 0x4342d2836d16e9 0x15fe2e6846d1a02) (w 0x222d2c589175d 0x3054096460180e2 0x16a40ca412d8b9a 0x4e29b80128c0f))) (q (q (w 0x12e416685ab05ed 0x213a17bc3af0976 0x108c4aa89151352 0x69c19f83988c1b) (w 0xcfe02f808d06ce 0x319a1dac2d50769 0x7a404645638ac6 0x170230ac11100be)) (q (w 0x12e41608517059a 0x168c31145c1875e 0x10a30bc5cb099a 0x56e17d815b0096) (w 0x378a30ec33f0311 0x804534461f9912 0x2a1419a86028c43 0x2bd2312c423122a))))) (q (q (q (q (w 0xc7c2fd464184b2 0x197615f86668c9b 0x17fe0fd8b9b0bfd 0x1ca232fc0490cbd) (w 0x22330c04b009a 0x18426044438886 0x6860d0800902d2 0xf9a173c2e7028d)) (q (w 0x13f40b6466b990e 0x340b446718286 0x432003c011000e 0x14d46c0400d86da) (w 0x2f5c04a89a7032a 0x4625085e70652 0x16e02d8101010d 0x1f1c3d887ab07f1))) (q (q (w 0x40605c8852812b 0x28e21fcc20b018d 0x332445246759ab6 0x21dc300808a8cef) (w 0xe4400446018222 0xe460fa88770c02 0x142628685091939 0x84a300cd291815)) (q (w 0x150211dc2110476 0x152c1e6454183fa 0x300443d43cd88c2 0xe623080388cf7) (w 0x1d6c0638305099d 0x1ea43d1898b0d22 0x29cc4d0861b06ee 0x1504368825b141a)))) (q (q (q (w 0x26841bd85f0860b 0x150436886e914e6 0xbc42e88cf8899f 0x33ac0ea85f11466) (w 0x18a447788e11912 0xe1c514854104b6 0x329233ec00b03f6 0x1bd4367865d1aa6)) (q (w 0x123447f8749008e 0x8a45db468b814e 0x1972114c90d0d8a 0x3ec06880c3002e) (w 0x8a41278cb501fe 0x21e4088819500c2 0xd746a288e10f7a 0x25141ac862906a2))) (q (q (w 0x2c1c383b30d16 0x3554053867d0522 0x140637a85008453 0x123447f8749008e) (w 0x187233ec0a7070e 0x1984041803100de 0x130406880d302d2 0x1840e880ff01f6)) (q (w 0xd441ae877d19d6 0x21e4088867d128a 0x28a4127805d0f72 0x239c05381fb0902) (w 0x105421082bf0452 0x316a02ec0070826 0x13045198a5d002e 0xa3414881d103b2)))))))) (q (q (q (q (q (q (q (w 0x11c32e4083800e 0x1a4415a80c7196a 0x20c62787810dea 0x1df43dc80610222) (w 0x21e41a8835d1a8a 0x1a2c22e894506b2 0x239c1f8805d0522 0x120420980a70452)) (q (w 0xafc21084150766 0xa8c039405d870e 0x20e003805900be 0x17c44c5854d19d5) (w 0x326c4bf850881ff 0x15046ab80fe8453 0x29c14982bf079a 0x108420a805d0452))) (q (q (w 0x376c4898b9a80bb 0x2d7c26e8cb501ff 0x29c182803708c2 0xa4c0fd8421082a) (w 0x236c31488f70453 0x17447188f30016 0x2554058405d857e 0x5943768a5d1332)) (q (w 0x1c4c2f8898b1a3a 0x108420a84dd0dba 0x312c12d80a70a82 0x2c452e416583f6) (w 0x1a443678955018e 0x28cc2bd87810eee 0xa44053825b0556 0xf0429540b1851a)))) (q (q (q (w 0x15d4063801d0036 0x1dec347866711da 0x243407386cb0d9a 0xa4405381fb0162) (w 0x249c2c9401b851a 0x1d2439e85170d9e 0x11841bd848d04da 0x1184267401d8a8a)) (q (w 0x29c210841502ca 0xdf46c840b18526 0x118453982471342 0x1b3c6a941658526) (w 0x4441c842ab8dea 0x23fa1bec04506f7 0x28cc5af83770ba2 0xe4612d8cb51316))) (q (q (w 0x174434682f317fd 0x1c4c6318ddb0dfa 0x108420a84dd0d7a 0xbcc230840085e7) (w 0x108420a82290722 0x29c2a081fb1896 0xb7422342298526 0x1ea40d5822e85bb)) (q (w 0x11842a9861b1342 0x239c114422f8526 0x255c02e863d110e 0x1ee202ec05d0c7a) (w 0x8a660d80c706fa 0xb3409984fd1979 0x1fbc41c821711a2 0x152179c999014e))))) (q (q (q (q (w 0x354c4c586bb06ee 0x1a444cc86f30e92 0x21e411486890d1e 0x29c44388e7051e) (w 0xac417986ec80ab 0x1d240ef8c048453 0x1b0c47f848d0092 0x262c3398b5f06ee)) (q (w 0x1504114825b196a 0x221c473856f00aa 0x153c5394055814e 0x1662114c46106ee) (w 0x14b45a1428f8b4e 0x176c46889c90f1a 0x6a450389e109ce 0xea427642f3800e))) (q (q (w 0x137436e82a70ec6 0x23ec02a822f05e6 0x108420a81fb0c56 0x1742b7888711ce) (w 0x29c01b40558826 0x188c183877c854f 0x2bec2f3847d10f2 0x104c47d80070942)) (q (w 0x1742048d1b09c6 0xa9a179c05511e6 0x239c01c84dd18fa 0xa4c4798387110e) (w 0x65201cc05505e6 0x195c4258afb01b6 0x128427d83070312 0x6a401c40db800e)))) (q (q (q (w 0x104c68d840901b6 0x17427184810552 0x15e201cc05511e6 0x15605381fb0d9e) (w 0x238206dc62911ed 0x36c314819589d2 0x3fc4c540db8016 0x28340b280ff89ba)) (q (w 0x108420a88e311b6 0x235c05841658016 0x9440b2800b09d2 0x7ec06d82a704b6) (w 0x17401c863d057e 0x123463e8a1c8073 0x11841bb822f0e62 0x1761498c470876))) (q (q (w 0x2ea412d82511b21 0x1bd44b182b10566 0x117c43687a90f4e 0x337c1c48b3e81b7) (w 0x6bc36f41658f72 0x1cf42628950835f 0x8be1498c4314e6 0x1284008cafb0021)) (q (w 0x18f467e42f39772 0x21ac44d82d2860f 0xc1c6b2889f081e 0x2a321bec03919fa) (w 0x154460143918bea 0xa4c18280db10da 0x233c1f1849f05de 0xfac22e832b05c2)))))) (q (q (q (q (q (w 0x238c44183a50b92 0x37a182c00b11b6 0xe4418282eb10f2 0x2ad41f583a517be) (w 0x37e3df809b02f6 0x1d0417789db0cd1 0x17241c3848d07c6 0x17fa182c2cd08ba)) (q (w 0xc140bd43cd851a 0xc161f583a5156a 0x4961c381250919 0xc1c1be830501bd) (w 0x227a182c41319fa 0x1721bec40f09d2 0x8a406d832f045e 0xe440fd82470526))) (q (q (w 0x3842fa88e311b6 0xafc55a845d0016 0x11c149850080bb 0x123447f88d70e92) (w 0x65422e838709d2 0x1efc314809b00ba 0xc1c182837d156a 0x104c01c8cfd0016)) (q (w 0x113c2ea86f28073 0x221c473809f00bb 0x1f7431588fb04ba 0x17442f88504832b) (w 0x199a0fec71303fa 0x9740fd80e70752 0x221c47388d1013e 0xac2117c7dd11e6)))) (q (q (q (w 0x1bd436d86cf079a 0x123447f8749008e 0x832182c09f04ba 0xaac07282b10a3a) (w 0x32438686f50d9e 0x19d416689a70cd2 0xd4417f80bf163a 0x2374182894506b2)) (q (w 0x27c44388e70902 0x12941c3847d04ba 0x23ec3ee88f3045e 0x11f417983a5032a) (w 0x65447d85cd045e 0x13840b740e5874a 0x12343a486f50d22 0x7f44df416f870e))) (q (q (w 0x27c0b7846109a6 0x39412e888711ce 0x261c3ee819511e6 0x11f400840e59142) (w 0x4625085cf074a 0x346c008805d11f5 0x221c473809f0812 0x23cc27187dd04ba)) (q (w 0x106445080e5032a 0x104c3ee84250852 0x2c43ed40118072 0x19dc21287c90fae) (w 0xb62058c63d0c52 0x249c3bd889d11da 0x5bc26986eb0de2 0x13a420c8429070e))))) (q (q (q (q (w 0x103c44d886b113e 0x19dc0588a830f9a 0x2c01c863d0c52 0x2fc40040b18022) (w 0x2c4072c3eb0f7e 0xe4008800b0b92 0x28c49d40118826 0x97c1498037184e)) (q (w 0x120423e86548073 0x2182058cab50552 0x27cc1a1828d03b2 0x1b3c12682b51736) (w 0x7ec12f86f50db6 0x225c27f8a6282df 0x127424f82cd0a2e 0x251458a8b8b04ce))) (q (q (w 0x1d243b08781091a 0xe1c435889b0e1a 0x105c213816f09d2 0x227c435889b081e) (w 0x4467e80b10846 0x108c44f840f053a 0x6560088cfd0162 0x29c0fd866701cd)) (q (w 0x6c0bc8cea83b3 0x4d40ec82511912 0x234c56683a90782 0x13a41c388eb1116) (w 0x6a0bcc1fb014e 0xe1c62580e71566 0x39e05381fb09d2 0x187c5198d6f0f01)))) (q (q (q (w 0x322400d8ceb03aa 0x1294073825b04a2 0x23ac44580a702f2 0x2c46f84e9070e) (w 0x228c210841511ea 0x4467e80b1032a 0x321418c82b48037 0x266401f86ed07fa)) (q (w 0x1f8403383430166 0x1efc5ef86310136 0x6142e483a507d6 0xea452e406784be) (w 0x1e0c34a83708163 0x1bac00f815514ba 0x9346e68a371452 0x229200fc25f03f6))) (q (q (w 0x104c21580670c62 0x19e67e801b0846 0x39e4ba81ef0f41 0x5e612f85ef0f7d) (w 0x21ac44d84270071 0x104c03381790846 0x203c25d406799fa 0x5e60f58531027e)) (q (w 0x220cac56f1519 0x311c23d84750656 0xa4c123822901b6 0x117404d81fb0b02) (w 0x104c1d98ab50f7e 0x2c46f88eb1116 0x150412d80fe81b7 0x7ec14982a70452))))))) (q (q (q (q (q (q (w 0x228c20a8421014e 0x23ac445856f01b6 0x19c0ca800b11be 0x460088cfd0036) (w 0x6e1e982ed0ef9 0x5a2033c47b09bd 0x11f409b40db81a2 0x172400580e481ff)) (q (w 0x4de2b488ba81cb 0xfda0cac63f1171 0x23042a2805118e6 0x18fc0ca88c7117a) (w 0x5ec1f5862900ce 0x357c0058137156a 0x17d421b86ff0c7a 0x14607080110826))) (q (q (w 0x39a0ecc0671171 0x117432488c70bba 0x2ad41f585b50c62 0x2252073c25f074a) (w 0x762073c0e70c92 0x230418b88c7006a 0x2d1c12f800b1176 0x2ad40bd846f08ba)) (q (w 0xa7431988a4806b 0xd4207889f112a 0x104c0288b4701ce 0x14e42cb40358022) (w 0x12dc1278d2880a3 0x1e843678955121a 0x6044c985350f52 0xa4c19b40e788ba)))) (q (q (q (w 0x4e142801283b3 0x344082828b01cd 0x78403780c10cc2 0x60423d85351686) (w 0x1443db80130222 0x1c46084e90a8a 0xd84021803e81cf 0x1e3c060808b00b2)) (q (w 0x41c08680d10cc2 0x10e03781e10222 0x1c402c86b50185 0x14d4069800901f6) (w 0x281c53c8b430312 0x54c43c81110086 0x1edc00980e70a36 0x22e427f84e900a2))) (q (q (w 0x23042a285b10766 0x2c09b84130c7a 0x4bc3fe408b800e 0x1e8c4aa89070eb6) (w 0xa4c05689930f42 0xfec45e845d03f6 0x2c09b84e5093e 0xcfa056c63d1182)) (q (w 0x34433081690062 0x44407c80fb0982 0x17c0f4828502ee 0x10c5a14031800e) (w 0x146c28781530a2e 0x1edc05680310526 0x151404584e500a2 0x22f400581370b62))))) (q (q (q (q (w 0x104c31e88c110e6 0x4401a8d51000e 0x147c36240438c7e 0x22f41a1829300a3) (w 0x106c5a383fb10e6 0x231a045cb47085a 0x22e460808b0c62 0x25244b383791859)) (q (w 0xa745a340ad8a8a 0x4b2061c00b1176 0x44423e8a6708f2 0x175c2b7800b000e) (w 0x2664376817f0f6e 0xfec06188c70686 0x10c0458b4704be 0xac2045c011006a))) (q (q (w 0xe4c00440c39692 0x14448640d3871e 0xafc12f88e30526 0x4aa028c649053a) (w 0x2c02888db014e 0x16dc52c40518c92 0x2664376817f0f7a 0x45447b849b121a)) (q (w 0xfb412f863308de 0x10b404580510c92 0xd40218b470836 0x160201ac0110826) (w 0x39445287cd18ae 0x2292021cb470c52 0x22543e686331546 0x231a021c0e50086)))) (q (q (q (w 0x9745a38629006e 0xde20187d10862 0xa743ed4051873e 0x10c43ea87e10c92) (w 0x10c01b863300a2 0xd400580110826 0x1b402c81688023 0xd6330811f06ce)) (q (w 0xd404680610011 0xd6330811f19c6 0xd2a008c01119f9 0xde1d584970b36) (w 0x254021c3891841 0xff422e885916d2 0x26c01f864b0b92 0x2f7c2da80e51832))) (q (q (w 0x358c20983a50f7e 0x163c44a403f8022 0x104c01f80e101ca 0x108c433403f8c7a) (w 0xfc062805190b2 0x191201fc0110c7a 0x14442a408b8022 0x23604580c500a3)) (q (w 0xfe008803f07d6 0x25606381990d11 0x4401f8ab50119 0xbbc54d80ce807f) (w 0xb3422e83871782 0x19c42d84e510b2 0x1724005886310ba 0xfac209817b156a)))))) (q (q (q (q (q (w 0x23601f8011018a 0x7426e819d1109 0x108420a85f50826 0x7627483870a8a) (w 0x214442f85b1094a 0x1f1c005885d10c6 0x1452067c859084a 0xbc4023873f12aa)) (q (w 0xe1c09289dd091a 0x1c9c28a40e789d2 0x2d840fd805505ba 0x214442f80e708c2) (w 0x217427480a70842 0x33c510885b0016 0x33e42a885910c6 0x33a073c1e11981))) (q (q (w 0x4401f808d018a 0x33e2a285ea811b 0x23406286110ca9 0x1b3c11d403f807e) (w 0x123453987490532 0x9a44c5408d83f6 0x1f207ccbdb097e 0x249c3bd8ad511da)) (q (w 0x360c07c86c50d96 0x2784241854509d2 0x117c213831b0bba 0x1ec189407d88c2) (w 0xde4178835f03ba 0x2b4332898b0d82 0x1e8c4ed87a50a8a 0x1e4a03dc4e9119a)))) (q (q (q (w 0x2b6290892312f2 0x1b3c05684bf00f5 0x17742a288cd0f52 0x1ee2ee89e109d2) (w 0x44062862910d1 0x3ee5878ab4815b 0x4405680c500a2 0x31442c403f807e)) (q (w 0x2b62a2808c80a3 0x416482885302d1 0x11846098b4b188d 0x221c473845d08be) (w 0x237208fc3a50766 0x23fc0568cdf02b6 0x682056c38711ce 0x1984092c92f06c6))) (q (q (w 0x44c2dd801303e2 0x31a2095c00710f2 0x26c2048a3900ce 0x104c08f88ff02ca) (w 0x4b666f8387074a 0x14d44978ad900e5 0x4b42cd860f0f1a 0x25bc08280030256)) (q (w 0x17d4209811310f2 0x23cc13e80e10b76 0x443228865000e 0xc4092412b9186) (w 0x21e42dd81f10cc2 0x1c089827d12de 0xcac03a877c8063 0x118408f8c470b9e))))) (q (q (q (q (w 0x221c473845d08be 0x14c0b286110766 0x17d446184130062 0x21e408980e10b76) (w 0x5a46478b1c80a7 0x346c0294075920a 0x9f4089896f00ea 0x191443284130b76)) (q (w 0xb7a029c12b0022 0x55c50240238046 0x221435785450c26 0x221208fc46116be) (w 0x47e230811f0a9a 0x1c4c14c854b1079 0x11c0248a5d02ce 0xe1c08f88ff0c32))) (q (q (w 0x85c011830e823f 0x6a43468d4d0e12 0x3742e88189018e 0xf9c37b816905de) (w 0x11745af8b6118d2 0x173c04f83a50766 0x3740c44023800e 0xd8c060816900de)) (q (w 0x337c08b81f102b6 0x24bc01188ff008a 0x102419884a109f6 0x1e9c366811f09c6) (w 0x21942ea86d90efe 0x27c2fa888711ce 0x230c4798387094a 0x1f7420c8429000e)))) (q (q (q (w 0x4432288c300a6 0x6cc5bf81bc8047 0x262c5c9854d15be 0x47e3d3877f0db2) (w 0x95c08f84611589 0x84c1088135049e 0x17543bf87a70d9a 0x221c4738d1b070e)) (q (w 0x7ec47988d1013e 0x106421484130b76 0x230c01180530fba 0x444a7808b007e) (w 0x257c66a40238bea 0x137435480171bb6 0x11742308b5f138e 0x1372029c0070842))) (q (q (w 0x12342a587491272 0x7446e8053011a 0x17d444388e70022 0x129421287dd014e) (w 0xfc447983870b72 0xfc46180231142 0x239c1d48514803b 0x2d8402a872711a2)) (q (w 0x108444388e708c2 0x1c4a029c1fb11a2 0x12342a5874900aa 0x14c1c380a7011a) (w 0x10542fa888711ce 0x23cc00884250842 0x7445088d11186 0x44322803f0046))))))))) (q (q (q (q (q (q (q (q (w 0x8e31788fa803b 0xfc0088865003a 0x25bc14f8108803b 0x44c082805381a2) (w 0x1c1d285cf18d2 0x15405888d080ab 0x104c0fd807d11ba 0x2d84479801110ca)) (q (w 0x22844738887084e 0x117421587dd0846 0xffc1ce890080ab 0x1cf448a89271246) (w 0x105c50c85dd0e7e 0x23cc4738887084e 0x14a02ac8f900aa 0x152029c0070226))) (q (q (w 0x15601f88c3003a 0x173c634833102d1 0x1a3c6e3407d874a 0x22e6c180f90d9a) (w 0x177403e88dd13c2 0x3e647388870636 0x2344058c1fb0161 0x11845b0805301f2)) (q (w 0x44432841308ba 0x105c213888711ce 0x10ac3ee84231142 0xddc4a0867880a7) (w 0xc6c045871281f3 0x22e2ee89e101f2 0xcc4497847500e5 0x1c08985130036)))) (q (q (q (w 0x6c04588dc8037 0x1c4a00dc88711ce 0x18643c140738162 0x245449383a7005a) (w 0x1d2439f873d0d9e 0xea40398377091a 0xc9a016c1fb0bba 0x44c69f8059009a)) (q (w 0x3cc07b408b800e 0x44c05980d112de 0xb446840b3800e 0x6e44388e70036) (w 0xb613d811d1bbd 0x23e4461801b1141 0x109c008886500a6 0x108c21587dd082e))) (q (q (w 0x31a200dc8c311f2 0x1840f240538b9e 0x1860038113072a 0xfc00e801b00a9) (w 0x346c38382408037 0x22c4a2835d06b2 0x404479888711ce 0xb3414b862680ab)) (q (w 0x337c13689dd0a86 0x11f4150808b00aa 0xe1c05c88fb0b9a 0x21940808d1b11e6) (w 0x6c20b84270022 0x40447988d10a32 0x108c450842b0fba 0xfc461801d11f2))))) (q (q (q (q (w 0x35b427740558826 0xa84139811302d2 0x23ec02a80f388fa 0x228421587dd0036) (w 0x230c00e88f90846 0x7601f801110ca 0x15602281f719bd 0x6c47d86390039)) (q (w 0x6e01f801110ca 0xf7c62d811b1249 0x104c5ee83d1017e 0x22841f483a50902) (w 0x191c47c87dd0862 0x1c00d801110ca 0x234428c8014803b 0x22842ee801d0b7e))) (q (q (w 0x191c47c87dd0862 0x5600d801110ca 0x76233846b09ad 0x23cc00d846f0029) (w 0x2d141a58da0802b 0xb841f08c170b9e 0xfa41d285bf0406 0x2eb445f8174807f)) (q (w 0x1e043bb86cf122a 0x10d42a5872d0aea 0x271a05fc5190e56 0x2f2c46e83690492) (w 0xfa41d283f307ea 0x24942c840f7800e 0xe9405c8bdd0736 0x368207cc3e90936)))) (q (q (q (w 0x3e44e38b45006e 0x24c07b80bf0656 0x177444388e70902 0x126c1ba83b301c2) (w 0x1464090841307d2 0x44432864711f2 0x234468d800711e6 0x484209849b007e)) (q (w 0x11bc1f4801110ca 0x1b2c3848240806f 0xa7c4868019017f 0x1c015824f04e2) (w 0x3de3538cd48033 0x9a43c08a330d9e 0x1774027857504b2 0x338c05f4101814e))) (q (q (w 0x145c2fc8065121a 0x3546a482e50202 0x24f41a882f10032 0x104c2a289e100f6) (w 0x177444388e70902 0x106c053812111e6 0x219432388f9085a 0x19600b8003094a)) (q (w 0x2fe1a88a5d193d 0x9641348a4b0201 0x12ec28b804f0126 0xbbc00c80d505ca) (w 0x12845dc80bf0392 0x10403288dd0b9e 0x221c4738413002e 0x191c47c88f30bba)))))) (q (q (q (q (q (w 0x29c00888650242 0x23ec01b84a51142 0xb5c4ed8b8e8033 0x1062ba81010ef2) (w 0x2b5412080791079 0x1b2c49387090ef6 0x1042fc890d0d8a 0x278403d893d05e2)) (q (w 0x177444388e70a8a 0x13e216841b014e 0xc7417a8c6d19ed 0x1da032c4a10b9e) (w 0x5a406882a5005a 0xb603281c905f6 0x23742e784a11772 0x12042098019009e))) (q (q (w 0x484479864711f2 0x1294450801110ca 0x6600388fb006e 0x2974084801701b5) (w 0x40c03d88dd02b6 0xde43dc8c9f127a 0x104c00c83750716 0x23cc44388e70902)) (q (w 0x10b420d80a70242 0x23e447d80371142 0x1c00888650c8e 0x247401e8b668033) (w 0xac08680d5006a 0x48415c82b70576 0x239c05f8003000a 0xdc45088f9110e)))) (q (q (q (w 0x102425084e311f6 0x104c00888650c8e 0xb400b801911e6 0x104c20485cf0942) (w 0x219409088f30c8e 0x6427180370022 0x1c00d88fb002a 0xed41a98072800b)) (q (w 0x221c4738d1b05aa 0x23cc46885191142 0x23e4450842d0836 0x1400888650c8e) (w 0x6c47d8015006e 0xc52002c01b08de 0x18ec002401585ae 0x1600d801110ca))) (q (q (w 0x126a00cc2f108c5 0x6a015c3e9007e 0x1400888650c9e 0x24b2016c0c5000b) (w 0x3943e388550862 0x24b201bc4130902 0x4400d80050902 0x127419686c4807b)) (q (w 0x242fc8d870422 0x126c1a883790082 0x1ec4f08115127a 0x12942d984ff03f6) (w 0x217c1f685c90902 0x2c42e854510a2 0x106c31988690bba 0x2ad442a80a7085a))))) (q (q (q (q (w 0x200c2e2403f8826 0xd4c60887591622 0x127c28c83b517d6 0x346401f885b1442) (w 0x1514428885f0b6e 0x1774005885d10c6 0x10b420d863310d2 0xf42378ab510aa)) (q (w 0x14008802d006e 0x6c00286490036 0x1d24348819e800b 0x460028117145a) (w 0x23ca000cda50001 0x302008c7dd0022 0x3741b1818900de 0xcc427d8169125e))) (q (q (w 0x1c0f88bb90942 0x6cc5bf86b08037 0x8446a6854d0532 0x199c0ad801b1a36) (w 0x31c3dc8045008e 0x1e9c366869108b2 0x1d243a186d90efe 0x22841c38a2d0baa)) (q (w 0x27c44388e7000a 0x8c00888f303f6 0x28b2008c8c30fba 0x1401180110002) (w 0x1f74479888711ce 0x157451740019186 0x23cc002800111f2 0x63ee809f1186)))) (q (q (q (w 0x1a4456a84591079 0x1dfc3d3875f15ae 0x17545d887490db2 0x142a28387145a) (w 0x253c04f888711ce 0x237447982a90812 0x43ee88c30bea 0x32242e1898a8023)) (q (w 0x14843ab877b175e 0x1d0c2c185df0bc2 0x245c4f78a1b0e7a 0x221c4738387145a) (w 0x237400284090037 0x4447c88f304d6 0x63ee88c30002 0x337c5168aff100d))) (q (q (w 0x1420483870062 0x230c22b85bb11e6 0x26c33a8d1a8023 0x117423d80ad02ca) (w 0x25bc03a8c6902b6 0x23cc154811310f2 0xe9413e85f501c2 0x18bc47d84570b76)) (q (w 0x4646180110b9e 0xb608980710219 0x1b3c4aa8b131a45 0x1cfc6d284610cb6) (w 0x29c247808d0e92 0x152c16782868063 0xc44ae87490e7e 0x221c018c0a7145a))))))) (q (q (q (q (q (q (w 0x4445088f3070e 0xaa400080e10bea 0x8c00288e71186 0x31bc49486408023) (w 0x36940e740239316 0x1a441d38a90806f 0x1d2439e825904d2 0x17741c38a2d13de)) (q (w 0x22c0598168807b 0x2b6417a83e6807f 0x56c01f845508fe 0x1061d285cf0f72) (w 0x1444388e70079 0x230c479801111f2 0x90417784ee807b 0x198407a404f80f2))) (q (q (w 0x1d044ed804f0f72 0x44c07980b9145a 0x14479847d04e6 0x1965bb8db4809f) (w 0x13e4798409009d 0xe1c01bc0371459 0x237402788a10aae 0x23e4000800511e6)) (q (w 0xf447d88c30022 0x1e5434883f8809f 0x28b4468874915b6 0x9cc020807d0092) (w 0x106479800508fa 0x22841c3824b006d 0x23ec47980050082 0x23e4000803d009e)))) (q (q (q (w 0x1fea000c8c30022 0x1912008c2d7008e 0x45c66f40378552 0x11f415080c90212) (w 0x1a3c35080c701d2 0x12642cf88fb0d9a 0x1401b88f904d6 0x230c0fd87dd013e)) (q (w 0xdc000403d8002 0x1064dd8bda806f 0x2d7c52e8da51b6d 0x9a435c8a3313ca) (w 0x13e2ee804104b2 0x1ee466f838901dd 0x1114035803e80e3 0x2b64016800914c2))) (q (q (w 0x18401f402d8226 0xf1401f406188aa 0x13f4298813f0976 0x17c46884c107be) (w 0xb449780b10592 0x14038806115b2 0x1c08981f3110e 0x24222803e805b)) (q (w 0x2b6400683de807f 0xcd448c405f8226 0x1545af876b012a 0x13c145805f0656) (w 0x1d9435c856f110e 0x28cc01688a10cca 0x96446e89e104d2 0x239c00285dd0082))))) (q (q (q (q (w 0xb41f8863911f6 0x23744f082691466 0x23ec2ee804104b2 0x230c000803d0c72) (w 0x239c01b88f9000a 0x2b6460e8008805b 0xe9c326404f8b9e 0x1a2434382d5122a)) (q (w 0xcac02a80c70ed6 0x15bc45083f1009e 0x1774020826904b2 0x18e447d8071166a) (w 0x230c01b88f9007a 0x13e0168001000a 0x13c01fc061007d 0x140388b3502b6))) (q (q (w 0xb44618001007a 0x9641348a32805b 0x1561bf8b60809f 0x297402789ed13de) (w 0x13a02fc5dd13c2 0x1cf41d3806194ba 0x17741c489ef091e 0x2cd40ad803e80e3)) (q (w 0x17c46e80710f72 0x23ec44388e7000a 0x29c05188a10c72 0x23e400088c3005a) (w 0x9e2000c03d006e 0x1bd415580c7008e 0xb651687490d22 0x3792000c001046d)))) (q (q (q (w 0xad406381ad047e 0x27c158835b01d2 0xdfc2f9403784ba 0x27f424784850356) (w 0x1d24508886d0562 0x1a4448889270de6 0xf614986870d1e 0x1bcc5b089630ad9)) (q (w 0xa4c1588a1f14ba 0x23ec2ee8040807f 0x23e4135809f000a 0x1f7431d80010c8e) (w 0x7401540718002 0xe9c40580608057 0x221c47381fb0082 0x1e6c36787910bba))) (q (q (w 0x113401588d10f66 0x18600288f30002 0xf3c6a7833b01f1 0x18404d846f1056) (w 0x48432388f90056 0x1c4000844d07d2 0xac31d88fa8057 0xb5c07b402b8002)) (q (w 0x25541d383bf009e 0x10434486871332 0x52030c5dd014e 0x199a038c2d713ee) (w 0x268c35c83bf05ae 0x29c36286cd074e 0x1cc51d81c680e7 0x42c0308075814e)))))) (q (q (q (q (q (w 0x29c020825904d2 0x219432388f90bba 0x1447388870002 0x16240d840619142) (w 0x255448a83b90bf6 0xd942ee86890d0e 0x18447d40778d22 0x18ec432802b11e6)) (q (w 0x622015c00110ca 0x1c13a4061800e 0x1f6003827680f7 0x35a045c0070649) (w 0x1c144408d800e 0x25600389c68127 0x1242056c0070545 0x1c0f340b1800e))) (q (q (w 0x2ae00380aa8167 0xb9a05cc007028d 0x193c0004007800e 0x667e88650056) (w 0x2fdc161832902f9 0x2c0458c402b874a 0x1d143a8873f06fe 0x4d4391895512ba)) (q (w 0xd5c52682d509ce 0x3261bb8dc0817f 0x34633c893f0909 0xa4c11480a70821) (w 0x118422f8b7281af 0x8d416a82cf0e86 0xe1c2a287f3091e 0x346442e88630f8e)))) (q (q (q (w 0x214404b885510d2 0xfac0058c57018a 0xe1c01840db8bea 0x217c42880e10bea) (w 0xfac062885510c6 0x37441f6805101b6 0x31942698b988063 0x255449385090772)) (q (w 0x1cfc39e86f50d22 0x257424782cf0e92 0x227a06dc3870cf6 0x2264435889b05a6) (w 0x37600083eb0016 0x2c06dc0a701b5 0x1cfc4aa80d681cb 0x224418d40d7891e))) (q (q (w 0x3a6149803d1bb6 0x3ce06b837f06ee 0x39446d888311c6 0x4005800501ba) (w 0x1b3c53e878281bb 0x1c9c27a815c81eb 0x146c6ab815501ea 0x29c45e88730526)) (q (w 0x22ec27483eb112a 0x34aa07ac3ed0016 0x32740fd8d5712c2 0x1b6c367892714fa) (w 0xde4393871d0e46 0xb5c03883bf0702 0x29c45e887301ea 0x2c45d854509d2))))) (q (q (q (q (w 0x23041f683eb112a 0x41f6800501ba 0xee42d282e281bb 0x1a444aa8757059e) (w 0x1d2439f873d12ba 0x229451680a7070e 0x238446388ef11ee 0x2c002803101ba)) (q (w 0xc600083ed07d6 0x8a06ec26b02bd 0x148422f8b9313c2 0xcf41f2819701a2) (w 0x228c27483870bba 0x2264435889b113e 0x3d60398cd48047 0x1aa409e821504b2))) (q (q (w 0xf94283852116be 0x4c42ee8197067a 0x5c42748071153a 0xe1c33d8387014e) (w 0x9c00583eb0046 0x27ba011c001000a 0x228c1c3825f0bba 0x140118abb01ca)) (q (w 0x8e018800107d6 0x3d44f086a7009d 0x142013c2590bba 0x8c44a88c514da) (w 0x41f683eb000a 0x2b8c45240238062 0xfac0188023118e 0x2152011c00107da)))) (q (q (q (w 0x226c43580c5005a 0x532028c89f0063 0x17dc2c686a9027a 0x13e43bd83b90cce) (w 0x1d0c18486cf12aa 0xb5416b87490e7e 0x257451680ef057a 0x1460288071870e)) (q (w 0x8c072c6290001 0x41f5805081eb 0x3142de40f7800a 0x41f580f501ee) (w 0x1e541058ada81eb 0x2ebc0c982b481ef 0x245c4f780f10b06 0x31442a825f195e))) (q (q (w 0x24543ab864101ee 0x1d2439f873d0dea 0x21ac0058899145a 0x3de1c380a71136) (w 0x227c31480f99146 0xfac00280f5014e 0x260207ac0230002 0x40616a83bf133e)) (q (w 0x23140628a6d012d 0x1407a88950c52 0x8c00083ed07d6 0x3d606280008047) (w 0xe944ca809b0059 0x21ec37a80370faa 0x1d2436786a30d22 0x2c46b88db145a)))))))) (q (q (q (q (q (w 0x238406d88990caa 0x1204005885d11b6 0xca45e68668806f 0x276c5e08bf705de) (w 0x36e1d28a2d0e82 0xafc3e382d30fc1 0x229416988548207 0x40e15f810316aa)) (q (w 0x23bc42f8293019d 0x36a082c5070a1a 0xc427485b10b92 0x40a06dc001000a) (w 0x41406d809b013e 0x8c01b838709d2 0x27e07a80050002 0x27c038c0a700e1))) (q (q (w 0x1724015409f800a 0x115c06f40db8b62 0x97402e40df8002 0x233c27380df0fb6) (w 0x238c441800101b6 0x26c5fe87be81bf 0x227a06fc00101be 0x238c43180df01e6)) (q (w 0xdc04f88f71106 0x14000802301ea 0xde07a84810caa 0x14746de409f81ca) (w 0x97c39080a3108a 0x217446b88df005a 0xafc01640df857e 0x19a4177890e805b)))) (q (q (q (w 0x2eac1668d5b01cb 0x276c165802d0136 0x28b439f8741122a 0x13a430883a501f6) (w 0x2c25280c501be 0x228c07b803081bf 0x25f400280df00e2 0x27c0008023006e)) (q (w 0xdc31a80008063 0x1dec5c6806480e3 0x9641348907122a 0x28b456d873f0e86) (w 0x216c28c849f070e 0x214442e88671a32 0x13ac46440658016 0xb3407240df89d2))) (q (q (w 0xb404d8bab16b2 0x1d0448a89db0596 0x16d40328a2d0e7e 0x2c06f897d074a) (w 0x14405380f8805b 0x140188071005a 0x27c01b80230002 0x3140c185bc805b)) (q (w 0x1cfc5d184888063 0xb40184051931a 0xb60008037013e 0x26344fc85fd0561) (w 0x123c3a4873f0dea 0x22a018c25f0e42 0xa4c1fb4037840a 0x22e445d8859118e))))) (q (q (q (q (w 0x31400580db0c7e 0x196314863f1182 0x1b1438e8953077d 0x7ec27483fb03b2) (w 0x24ac45d88c7112a 0x1c600584a50c7e 0x2932045c00b026d 0x65431f889507f6)) (q (w 0x2c06f81d90e3a 0x27c31f88c6813f 0x194038808b1256 0x4011802d000a) (w 0x19631f88c08047 0x403286290045 0x379c32a4023805a 0x200c1f24065818a))) (q (q (w 0x1c62a285190f66 0x37c42d886910ba 0x431983168117 0x4016802300ca) (w 0x2324085889880cb 0x29c080409f91c2 0x226206dc8a511aa 0x1d206fc85d14da)) (q (w 0x1dc020825904d2 0xa7442a885f014e 0x21a2020c4e90bba 0x37c02088a514da) (w 0x10600584a5057e 0x22c04f829d01b5 0x2d1c00580c50082 0x40168023000a)))) (q (q (q (w 0x29b4431404180ca 0x14020889f018a 0x40168023168e 0x29b444a404180ca) (w 0x104062863310b2 0x140118b4700ca 0x237a011c02d0002 0x2292016c8e1005e)) (q (w 0xab2017c8fd18fe 0x106149829d149e 0x17ec19585171681 0x268c09987990f0e) (w 0x5c0398441036e 0x9a402780270d76 0x129442a812904b2 0x3444f0885f10a2))) (q (w 0x19c55a40278bba 0x83c5b4404f811e 0x1f1c0138ab500ce 0x7ec31e88670932) (w 0x31442e81850ade 0x216406288690016 0x13c649018a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644759605),(2,14429167669),(3,77077913362518664354504756),(4,14631420108),(5,2040039),(6,1035949973442117792),(7,1085497267937902644),(8,53332018438149),(9,1139536611417235601),(10,1477237858087075845),(12,12913184775141239504967),(13,614056042586844165162639523900),(14,8449622218285445210325),(15,20771337624600148950179575305024667676),(17,16107888693),(18,129659803073003585993244677),(19,628948804481606276361226813493),(21,626472017819400816582610051285),(22,9372081023001232416821),(23,76776087659374498953044021),(24,2535581006945561304437695411920949),(25,73753035317191154599231637),(26,614090803336742208756073513105),(27,972895730904744068),(28,314474552821496181562238574645),(30,695760689384303122341849210933),(31,314468810091789095251124649988),(32,69521056619354310132113461),(33,53332622344209),(37,9731907719),(38,9731907717),(39,1121522215726784660),(40,5050852369906070666478248551424020),(41,1040453574143393927),(42,119688342092277903713247298),(45,515036255462052825211459403909),(46,314468810091672001110721404948),(47,2576175536713918174876628811161604),(48,12483674284),(51,1031446924644491461),(54,4868335443787030466444542472159367),(56,38388006967746843095375964),(61,103915527053364),(62,139100905914420),(64,53332488126481),(65,9408839364680615075981),(66,77077212075463598836686900),(68,7674638256168252833927),(70,1148513574035103796),(72,314470019275912685749587583014),(73,567043036882735792533640626228),(74,1040453574210543748),(75,1121515617112555584),(76,118208037281844),(85,16174760113),(86,17114325164),(88,1148544913069760644),(89,631422265490741918531276832820),(90,117107988783156),(91,66497856775238581174181940),(92,9408924971010579005492),(93,59157542524971855709911636795445379101),(94,117107988668468),(95,172884047701656327421460213401079666614292),(96,594278926303732231058777817224),(97,4686022485558174400572),(98,2040001),(100,12101532543346071429188),(101,12013690932),(103,314473646385435442613838282814),(105,123709689569425),(107,2576128494085509582264480760864821),(108,4686022487209388245054),(110,4612235510913610194973),(115,788217905451991176),(116,21103644608691702610925600379465375797),(117,10478448742390829391884),(118,1117016417613045964),(119,436899746758688776),(120,1711436584387829820),(121,2576128494085509582264479821340725),(127,77077876478042664127168687),(147,1139534415213011092),(156,1315079681447600132),(157,1315106070263595045),(160,11074052148),(161,15369281588),(162,106398016389494582217973789),(164,4612194983465907298369),(165,1319612969298419756),(167,119860593524838),(168,841883855432555732500457570324),(172,15503581351),(176,70126183832651601462493318),(177,7896161295394677465141),(178,5030641762943638668815261254819934),(180,9798992004),(181,959370085729984564),(182,1044931881714614408),(183,1072093857122443874072489631797),(184,16710942784),(188,8892375604549863833773),(195,38388006967746293205090369),(198,13134550210374361554989),(209,70126147164345635039248436),(210,130302598029444),(215,33854018585804027250221100),(220,6653432572926306143540192748372038),(223,119860929085644),(224,9371945894126724317326),(226,3137893),(229,1441221707330756625),(230,7748194939520982125782423545937964),(235,1441220604597739537),(241,8892375604549931081892),(246,2535581006945266102475025872560148),(250,16174686353),(256,12550823988),(257,9003024538847128756420),(258,118761685901447),(259,111225344864159682423021613),(260,9335020892328060756020),(268,12013838388),(269,170436315299878),(270,563012082606972957),(271,12684795956),(272,140202162692294),(273,9002857882567748780084),(274,63477898215842393308977721029321072691),(275,1860053722890649639),(276,572013784035090494),(277,279807395833728110513388732462),(278,1581108),(280,119687567144357779625836561),(281,8194407948685588010305474389254194),(286,170428396429350),(288,12102181084233475096646),(289,1878070867628875802),(290,9298023808193461977243),(293,563012082607071317),(307,13577312604388730921039),(319,13171452706820748648477),(320,139100905906228),(321,139100905775156),(327,1139540462862303411),(330,14093884498193162969135),(333,262474421304599456974683562005),(334,4686036006804967137333),(351,67),(352,1044961022799544372),(354,1000352270494192435406595129361),(355,911231467481445198121057140781),(372,116561924366468),(373,125358017388676),(379,6896603643066257636832965005320244),(380,38387564232380474274095152),(382,1062976521022120100),(383,631424381922871249490530648198),(389,626471413061293559543624073380),(397,15053020595190753755202),(399,33853944789819433645621292),(401,4686022491058282995759),(406,562187348295793554798136455917598445158450),(408,127008962683013),(409,1013428127953821748),(411,1022603762376655268019281125438),(412,1085493419445878836),(416,117108525670452),(420,572025878327337013),(422,572025877857574941),(423,1531277205324841037),(425,15348200035464847679556),(426,4169401056556021424148),(436,8523409190731657134287),(437,1139542661952815261),(438,15436669071),(439,1265580220942393389),(441,1040455773166035049),(445,1085487367500996744),(449,1585329197751574557),(454,1148555360443424943),(459,8892344039765556920453),(464,4612068857383009550348),(465,16712114228),(468,55528894382085),(470,16443416628),(471,16443547700),(472,108313439338637),(478,136349240926345),(481,16442687540),(489,1085494519158989007),(491,1148539965267435730),(492,77078245444445487419154622),(493,564567156693471044645457993780),(494,1139542110049198132),(495,122060287959238),(503,8117540287063797047348),(509,1008859098793811989),(514,8707894651364685938852),(515,7748194942241286634869824764084240),(516,136354877808745),(517,1085494519158644788),(518,1139534415213011077),(519,14227914836),(520,12544263402266236141588),(540,462804624196584106184806590227570263031828),(542,33551602636447383093346370),(545,1139532216055480524),(548,7748194943147759593633509854953534),(557,4612122911576070422557),(562,1576329145188327502),(564,1052357243690982083009507115055),(568,4612194980717128024093),(569,1148549861341847756),(571,140204377366732),(579,762646328724404762629441495060),(581,3252228),(585,7859159749997756579892),(593,15436906723),(596,4685981958109330292783),(597,16980386006),(598,16980582614),(600,77078097897519442973646900),(613,8560185563295243337863),(614,1108018014988288175),(618,563005485268770893),(622,123314344747336099095494722),(624,222669895647261),(632,15089999660526313381934),(633,309517049897767611647270600733),(635,16175145191),(636,15384998935372755279892),(637,1139538264443338925),(638,16175145189),(645,551315923019910383822771350907974771392556),(647,21103786612797840941451959652892287038),(648,74357239914028594649202823),(655,8376949640860961376775874644820030),(658,14020088513049668362285),(659,13429734148748914294828),(660,13429788193594314162220),(669,76473782561661419192287405),(670,13023964319322235707412),(671,1135039063399170220),(676,13208377720715449483311),(682,13503521126143398363182),(685,1576312652513787981),(688,1603340847884836949),(689,77078097843478997297913991),(690,4237604392511168497802850775393502306463219751),(693,1080995317645164718),(696,64382863906313925882445969),(699,911220587149068666456068571181),(702,6653234531235698502246146660622415),(703,77077876473539614255595680),(714,1139535514053419196),(724,1148541614736203933),(736,8458339278120316823151458489376820),(739,871548174962827112581431533572),(744,26642759689),(745,881501563393400308432514744324),(746,129661980104098592457990164),(748,2039860),(756,314468810239385581783198769218),(758,3726679202636423659537),(763,13577312602188096708653),(768,5132053817309532422778026429218980),(770,93695514453195912259158020),(771,77077876451016117956739229),(774,15385147560759206051860),(778,936843840786145416),(779,1148550411634589871),(784,74357940935341591244529716),(786,8458666062854410707669097753575468),(808,1144050660901650557),(815,4132367937027468263433),(816,131951194415241),(817,1148553160883421371),(818,1751958533056086060),(819,27179630596),(821,74357424408490929508958375),(822,8080633274370245238932),(823,572025878327337020),(824,8892362064610836152372),(826,69219120722232883017269396),(831,3318029),(833,3481873),(839,3514649),(840,3547417),(841,3186971),(845,3350811),(849,3547421),(851,3252517),(859,14352044320389790793794),(860,1819512527466643500),(861,1842030525603495980),(862,14499618272979467206722),(863,14794766178158820032578),(877,3547447),(878,14942340130748496445506),(881,1711436585125814331),(890,3547457),(893,1463728157374275628),(897,38387896273771601955635238),(900,3481929),(901,1616849446199934984),(903,3318111),(904,14021056788619625930829),(905,14610298737421724516418),(911,136355616923772),(922,1580821747216007212),(925,192969995468821),(934,126034501659974905484714052),(939,3383655),(941,3449191),(949,414377899525832712),(957,3481969),(958,136354073264332),(961,3911007013090755969028),(962,4612194980716322758673),(966,9335178527112722612397),(992,1531279404817883165),(994,1585335794821365789),(1004,15385052987366524493860),(1009,175926223011899),(1024,9076834030941080559750),(1027,3837359667078345818120),(1033,193520556818511),(1051,1108007568552910919),(1059,1531292598890307652),(1061,1148554259388358860),(1065,8449599695888791535749),(1078,1720444883154198590),(1084,139102919516317),(1092,136349240836228),(1094,4686035998008270356542),(1096,572010485097603134),(1102,1720444884026400827),(1111,14020088513050138288205),(1126,14093884498193834369118),(1144,193520556744781),(1155,3416421),(1158,169330495422517),(1160,3383607),(1162,3416445),(1163,563012082338471996),(1167,14093884496544566927422),(1171,3383679),(1181,38387305919409498479935492),(1182,32040076422541273222185026),(1186,38085074455495893286748226),(1187,140202229817554),(1189,1441220604597764125),(1192,1860056471401144358),(1194,3416405),(1197,21103766337811040899765554716277588012),(1198,3579082728199984545812),(1201,3514721),(1204,3449173),(1208,1720444885033402430),(1210,1720444884831944769),(1211,1720444885033271361),(1214,140202431152343),(1216,13134644792563942072388),(1220,1531277205727518788),(1221,262470492037476332793191841836),(1224,13134550210371207331845),(1225,14093884491596093440062),(1230,1139534415213011140),(1233,3514709),(1234,1585336894333083677),(1235,9335052421375286984858),(1237,1585336894333083733),(1244,3121509),(1250,1396185707835703334),(1257,2941257),(1259,9003042556540749717573),(1261,3449161),(1262,3837359668177857445896),(1266,38386973864503724162400276),(1267,136904499298368),(1278,175930383802416),(1279,9335097462319832473764),(1287,307041168527758110209454997532),(1299,4612235510912603635741),(1302,193521630584924),(1304,1108009218291196117),(1305,1783483730447679532),(1308,8449599695888791928980),(1310,16711860288),(1314,13577312605488242237457),(1318,1531279404817883156),(1326,26642759684),(1327,1711498158918287452),(1336,3099350270547792666628),(1355,140202431127709),(1358,138555176222784),(1363,3449113),(1364,292768064666238984),(1365,106398017173118718021640212),(1370,136904097587413),(1371,1477242807164370961),(1383,1603343596529541197),(1386,210015244632123),(1389,4612194980717128286268),(1391,1720545490481061935),(1397,3137817),(1399,1585335794821406800),(1401,119697677108564913964982318),(1403,9408965508355497582782),(1404,1720444884831576111),(1405,9408884439714182652111),(1406,1720444882952527919),(1409,13429788193594314162225),(1410,484580867950477526198262923972349360717860),(1413,14020088501504192159789),(1418,13208337187768711766095),(1423,175934544551998),(1424,1441221708136063035),(1426,108312969494662),(1427,1477237858892283921),(1429,3911092595229719101444),(1431,14093884496543492988990),(1437,1711471770773463132),(1443,138555176222816),(1447,73752887684684622807072900),(1448,1010196854899879905402200621122),(1452,604183655986736918782690312340),(1454,197366498344998),(1455,122408425186410819356295234),(1456,119688342092277903713206338),(1457,4685909895568832315421),(1458,76473782561670216627486877),(1461,1080987069898653895),(1462,1585320400853245969),(1463,1585335794821480477),(1468,124826276857169123924820030),(1474,2555893127110045134517148351823938),(1478,13134644787616005505101),(1479,1477237858758156356),(1480,130307430326404),(1483,108211847831768195333365839),(1485,1396172513696170031),(1492,193520556818449),(1495,1612350795918622799),(1500,15638257893),(1501,1108012516356276431),(1502,9003096605238333579428),(1507,999917878961823879),(1513,14020966716625669070893),(1514,6896281737547621379734303440125972),(1515,75566940564456010818404530),(1516,999917878961578119),(1529,9335178530960543547549),(1532,38386973823958132034338845),(1540,1080994217999245484),(1541,9335137996365948010660),(1545,9076798001593970188423),(1547,138003609223383),(1549,18790645777),(1551,1135039063399170237),(1553,131957436235919),(1559,1108003719926767687),(1562,193520556802065),(1566,131957302001805),(1570,459403448962834436),(1571,2515281262251981731506388558430236),(1574,572024230267854908),(1577,3911115110478942584836),(1585,477431044229414981),(1587,9076870068535266394247),(1589,1878056576125411410),(1591,14093884498193834369086),(1594,116561924366485),(1597,1315079681447600149),(1601,1711436585126027349),(1605,8080633258976881049740),(1608,13208422760010325221414),(1612,58488587660618966729344448706101477442),(1614,1720444884832075841),(1617,11806335077677747380245),(1618,1819512527936544812),(1626,14905446628856040955950),(1639,6896281735733863701920086604939330),(1644,628947897750361596845895303334),(1645,136349911523349),(1647,16644177929),(1655,136355616923774),(1664,631424986976148929156377723040),(1665,1112516666678870180),(1667,1950115267862741039),(1669,2924897),(1673,1441214007528112145),(1676,1080990367291875392),(1677,136355549839465),(1679,140202833797333),(1683,140204713115744),(1692,117658213589013),(1694,1441187619047596049),(1696,9335083949870810767524),(1697,1139547059999383758),(1700,8855365009064546492550),(1701,14905446628856040898589),(1703,125358352932996),(1709,1031444175731146949),(1720,193520556679197),(1721,14906410425567597305916),(1723,14906410425567597305885),(1724,6490650879657268016648745269075997),(1725,792366254119457978484775043101),(1730,107598382910851810972704773),(1736,33853833920188962826453008),(1746,194069977014277),(1748,5132063721736688662495436910100668),(1755,193522435891277),(1756,19663437828),(1765,84628718488138369597014082),(1769,114859759342613973703311405),(1770,1117016417478811854),(1773,224868919058498)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17a032c63d1539 0x21a415f81fb0752 0x5c400280c510be 0x9c03289e70002) (w 0x9e0008023000a 0x9c062864910b1 0x431880010046 0xd2446f40278046)) (q (w 0x1174119405f91c2 0x11c55a803f0cce 0x23f4475803d018e 0x97c028403d83f6) (w 0x26c027403d807a 0x2c02f82bf007a 0x231c1a48b46809f 0x192431e804f00a3))) (q (q (w 0xd2431e88de809f 0x2aa2032c00b11c2 0x2294149803f008e 0x2aaa039c2bf1136) (w 0x1b34344873f1346 0x1ce039890d09f2 0x28c44d803f1149 0xfe15f8073014e)) (q (w 0x228c47e88eb01e5 0x18f412f8073857e 0x1960278065007e 0x10442c2854f1939) (w 0x1b3449389a30772 0x22ec45e84870d8a 0x22541fd800b0c92 0x19240278065118e)))) (q (q (q (w 0x15440aa8090809f 0x2002032c667196a 0xf404d8b4f0006 0x16d431e82bf00be) (w 0x172400583a507d6 0x122c02a89e4807b 0xb541d480a712ba 0xa4c0fd88c91132)) (q (w 0x139c1d4806480ab 0x3a202fc1fb112e 0x8a402f80d706fe 0x1561498055007e) (w 0x226c46580a7017d 0x15bc005805511ae 0x13c01e82bf0bea 0x1c9c6838a3280ab))) (q (q (w 0x9441d48a4d14ba 0xfc0fd80a704b6 0x238447788a511aa 0xf400582bf00aa) (w 0x1cc016403f809e 0xfc017800b0692 0x142016c04f007a 0x14016863d0c92)) (q (w 0x18c401380230002 0x6a000c0010046 0x1ee2002c4e90856 0x23cc0e881db006a) (w 0x8e00088b28037 0x9e022837b19bd 0x2192016c3bd06f5 0x12b2017c8f90c8e))))) (q (q (q (q (w 0x37201ac0230002 0x177445887cf070e 0x401a88b7116a 0x8a01ac001114e) (w 0x1f1201ac0350c52 0x34e445a83870a7a 0xd601a80011162 0xc201ec0010f9d)) (q (w 0xf2018c38715b6 0x44534035806a 0x28f201ac035007b 0x22da01fc0230002) (w 0x14614e804f8c66 0x425688ab168e 0xd424080230016 0xd600088b1007e))) (q (q (w 0x8c02ac4ad1169 0x22ac14e805f8002 0x19600080230016 0x81c0dc86fb003d) (w 0x2514178854704ce 0xc43868781082e 0x13a4456886f02de 0x19412f8917070e)) (q (w 0xecc01f800b1156 0x401a80e100be 0x5bc3a4401f8046 0x22ac1c3801f091a) (w 0x8c005886f115a 0xf4000803f00be 0xc600088b0803f 0x144455401f803e)))) (q (q (q (w 0x7c011800b0002 0x7e018803f00be 0x7c01f8163114d 0x13a01ac00100be) (w 0xd4011800b0082 0x400f805f007e 0x109c1a4401f8062 0x322c1bd40318072)) (q (w 0xfa01ac04d00b2 0x21bc45680550062 0x229a018c0230002 0x8c00f80310c92) (w 0x18c445b40318002 0x8c000801f0062 0x7e01a81688003 0x62011c2bf0ba9))) (q (q (w 0xa4c64e8b790bc6 0x311200cc545124e 0x204c36e403195be 0xd66b889a516be) (w 0x5a201cc4530885 0x356c42980671826 0x109c5a8403d874a 0x10b420d8448807f)) (q (w 0x6fa027c7a90083 0xd745ea405185ea 0x19b42b8800880ab 0x41418bf280bf) (w 0x1ce000862080cb 0xce46ad807580c2 0x128420583d3099a 0x1de00083af0b9e)))))) (q (q (q (q (q (w 0x124a045c0010459 0x18245eb408f8796 0x183a048c0cb02d6 0x242047c001011e) (w 0x168401e40918002 0x115c1a082090926 0xf6000816b10f2 0xf82043c0870245)) (q (w 0x19e1d283c900ce 0x5a401c83c70409 0xe600080b5017a 0x23e404fc0010bb1) (w 0x21b46b88c528147 0x1bcc04e892712c6 0x93c158805d0dd6 0x8a4032808f0fba))) (q (q (w 0x302c46e85a30b56 0x14b427e8077001e 0x239c43288f30526 0x415f8143075e) (w 0x27c479862b11f6 0x41d7802a814f 0x120430886568057 0x28c053856f017f)) (q (w 0x50c01e40cb813e 0x132c110403d8002 0x12d4444866b0386 0x28e4429838d0c4e) (w 0x14dc3058061015a 0x173404f8143074a 0x36a2068c0010bce 0xac0688405078a)))) (q (q (q (w 0x16ac1008d4108e6 0x15bc24083af0926 0x29c0a1816b0b9a 0x21a068c001013e) (w 0x2dac006856b0386 0x2b41ec836d0076 0x1e341108535034a 0x19c01c8c130616)) (q (w 0x2f4444847d0056 0xebc0b5803d01a2 0x15bc2408143074a 0x32c47d85e70b9a) (w 0x404f80a3014e 0xbfc01d8086801b 0xec41cc82211a02 0x27c33a8a390642))) (q (q (w 0x173405686271846 0x350c0e1821f08fa 0x11f4056838d0c4e 0x34141828100fa) (w 0x1734053856f0902 0x27c06588fb0bce 0x2222006c0010146 0x27fc04880610ac6)) (q (w 0x2ee417e83310962 0x23ec2e6800d0942 0x28c1d283af0196 0x8b4000809f0286) (w 0x74417c400d8002 0x50c28b84b502da 0xcdc375402b8002 0xac047824f0562))))) (q (q (q (q (w 0x173c46e84090a8a 0x144460b82930b42 0xb84479886511f6 0x222400e8bd9178e) (w 0x190c3238d1f016a 0x103422583e9133a 0x27c00688c3024e 0x28c1d283af0286)) (q (w 0x173c5dd400d8002 0x27c00688b2803b 0xae0458856801b 0x18442fa82a90ca5) (w 0x8b44324039801a 0xe600080390077 0x2a5c4448c130ef9 0xe943ee8099000e))) (q (q (w 0x13f40f1884b0b9a 0x3aa003c0010286 0xa2c652810f0322 0x1bd435182b11296) (w 0x43a01ec2650856 0x16ac0568493048a 0x145c29384b90316 0x1d243cd8db70c06)) (q (w 0x2e43b38067007a 0x12941f384e106da 0x239c15f85f5075e 0x212c2e68077074a) (w 0xaa40a184fd03c6 0x1c132842b01c2 0xf6000800d11e6 0x11466f81f50ce1)))) (q (q (q (w 0xa4418f40678002 0x180c1588db7051a 0xdbc48a86f30e92 0xf4344868f0d22) (w 0x1294003842b04ca 0x23ec01d88f3001a 0x1e00088c30072 0x342fa82a90cb1)) (q (w 0x401d80070ade 0x145c2798602800f 0xebc518859d0972 0x424082bf001a) (w 0x30c2a786ed122a 0x17741498c4d0562 0x13f40f180ed11ce 0x22c43282650286))) (q (q (w 0x1c19987dd001a 0x22cc479807711ba 0x1c4798cef0002 0x375404940399166) (w 0x173c1b48c6709b2 0x151446e84a11772 0xe942ee8c4d0a86 0x1f74006826507d2)) (q (w 0x23ea006c0010666 0x22cc003800d1a3e 0x1e000803b0072 0x1a006c56f0cb1) (w 0x165463a4007813e 0x26ac6e540398446 0x14b41418600807b 0xebc209842311f2))))))) (q (q (q (q (q (q (w 0x13f40a180071142 0x297c17b40778002 0x21e0008955122a 0x2b7c203838512b5) (w 0x1e844fe8aef193a 0x21c37686d30e7e 0x98c446889108c2 0x19bc149824f04aa)) (q (w 0xec00085dd0286 0x13f447380071142 0x23e00088f300ee 0x24600081110165) (w 0x24408880850779 0xdd422e8c350f72 0x1c4508aef0912 0x23c47d88f300ee))) (q (q (w 0x157c31340858002 0x11dc04680ad1a06 0x161429783b7059a 0x21c0bc82f70bb6) (w 0x376c3b48625049e 0x1a444aa891517a6 0x2143a4873f0dea 0x1dc27e8143094a)) (q (w 0x23ec00388a111e6 0xe203bc001011e 0xa0c605800f0b56 0x219403b88f90a5a) (w 0xebc0a184fd0116 0xafc00088f3000e 0x27f456f87828073 0x1b643d3826104a6)))) (q (q (q (w 0x442ea805d0de6 0x17600388a111ce 0x197a03bc62b11f1 0x252c06382910322) (w 0xe8437686890562 0x23ec03b82650c1a 0x23cc00388a100ba 0x1de045886480bb)) (q (w 0x1c4508cdb00ba 0xe615f80390fba 0x234004856715ed 0x42f38879015a) (w 0x21600085c080bb 0x14dc29a847d00b9 0x104c05f8da911f6 0xa0c4598481075e))) (q (q (w 0xda02ec00111f2 0x1bc07380c100b2 0xacc11c81d100c2 0x35cc2fb8ca504de) (w 0x199c00981110dc2 0x1ee4022830914ba 0x239c04080ef077e 0xe1c24083f10ade)) (q (w 0x22cc04c80e111f2 0x1bd400388a11b4a 0x1dec39f89550e92 0x4e0008a2d0e86) (w 0x88c2d689470cad 0xa0c02e80130136 0xfc42b782bf075e 0x22cc47c84810072))))) (q (q (q (q (w 0x44328143000e 0x199c37a8d768027 0x10940088a2d0e92 0xafc43280130fba) (w 0xe447380071142 0xea008c001045a 0x1c45088e70292 0x27c01c80110002)) (q (w 0x88c369821a8023 0xcc00083af010a 0x4e0008007075e 0x2a9c4b188f10079) (w 0x88a01bc6ef0de6 0x41a040398002 0xf600080b48077 0x2ba022c0010179))) (q (q (w 0x413740598002 0x1be000813880bb 0xeb2042c0010745 0x41d7408f8002) (w 0x24e00082188123 0x4ea051c0010401 0x414140a78002 0x2be00083c2815b)) (q (w 0x1f203dc00100f5 0x404c407d8002 0x2ce00083da8133 0x29c205ac001141d) (w 0x41ee40b98002 0x2fe00083ee817b 0xcca046c0010119 0x42e940c18002)))) (q (q (q (w 0x34600081a28197 0x102a06bc0010411 0x405b40db8002 0x37600082c0816f) (w 0x50206fc0010285 0x405d40e58002 0x3e000800e8177 0x124a074c00118f5)) (q (w 0x27c46140018002 0x192438f40eb8022 0x374a077c0eb01db 0x11240ef87a1122a) (w 0x1b0c27882c5055e 0x153c35e86dd0636 0x3ce2ee82930aa2 0x149c06686930ec9))) (q (q (w 0x245412a86e30486 0x15c053802481eb 0x19fc60d86a705ae 0x1ae414d8a330f06) (w 0x54c033815501ea 0x1c45088e7094a 0xbc41818cce804b 0x1c0c2c5858d09a2)) (q (w 0x1d6c6e98025138a 0x1b6c3488955122a 0x1ea43d087a30f4e 0x10b420d80f312e2) (w 0x239c2ee8011057e 0xa4c00388a101c2 0x96075864901de 0x177448a8b3b010d)))))) (q (q (q (q (q (w 0x320c113879080af 0x318c0078b2b0a2e 0xc4416682d7059e 0x131426484c700ce) (w 0x1c45088e702a6 0xc7c387855a801f 0x19e6e985fb0d72 0x104404d8b1f0071)) (q (w 0x7fc033879712d2 0x153c00789c503f2 0x12944bb829512e2 0x239c2ee80110122) (w 0x228402b86d30e0a 0x3bc0758649000e 0x1e8414980df09fa 0x3bc450802500ae))) (q (q (w 0x192400380df09fa 0x10402b400f81d6 0x3c37586ed124e 0x22841498011057e) (w 0x13f407788e7000e 0x3e075864901be 0x3c012c34d0fb9 0x3ac32480071142)) (q (w 0x3ac3248cef01de 0x14bc039814e801f 0x173c2668bbd00c2 0x237425080db07a6) (w 0x192400780df0122 0x27c459400f81d6 0x2192007c00f0083 0x3e007808b013e)))) (q (q (q (w 0x25d464e809b00a9 0x2d9414785db0072 0xafc048832b0a6a 0x15605684510022) (w 0x3c02bc09f11e5 0x1360268396801f 0xd44231873b0871 0x1f7443c80550efa)) (q (w 0x16144c988e701be 0x2194149891f0bc6 0x228446e88f90c8e 0xafc008800f000e) (w 0x35ea02ac0eb013e 0xbc45bc86eb0d0e 0xee4254842f127a 0x264c47380550142))) (q (q (w 0x247c2f185850b0e 0x23e432388650526 0x1c45088dd0812 0x4400780eb013e) (w 0x15dc39a4055857e 0x1d5c00c877b08d2 0x1c7439186f50db6 0x264c2c380550e4e)) (q (w 0x239c0088ad5123e 0x3c20488dd0a8a 0x23e432388650526 0x70200cc0eb013e) (w 0x19840b4806d00d6 0x2b443c8099016e 0x11bc323805588a2 0x13846bb40678232))))) (q (q (q (q (w 0x72c3dc80670fba 0x643d486f50d22 0xafc47c864710ca 0x3c47386110ade) (w 0x33200cc0eb013e 0xc6c12a82430d36 0x12744eb40679316 0xbc45d78267061a)) (q (w 0x1d6c4ed809106f2 0x1b63d2877b0f46 0x1b4033841b0ac9 0x24543bd85770e22) (w 0x1e940aa86f512aa 0x1c0c07087a90f42 0xafc1498025123e 0x3c2ee854511ce))) (q (q (w 0x6403b80071142 0x37c00788dd0812 0x28c01c4019813e 0x1d40a7402580c2) (w 0x136426d82f502b2 0x92036c5cf0986 0x5b2012c0bd02b2 0x1b40128cd90386)) (q (w 0x173c04f88f909f6 0xd1417480290066 0x1c04880df0972 0x374007856f0c22) (w 0x9600c84a11772 0x271400986db009d 0x228447388650526 0x34466c81f902a6)))) (q (q (q (w 0x17d429f8c1f02ee 0x12e406e8345004a 0x173c5dc80330116 0x37c04f80190942) (w 0x4415f80070122 0x4e308800f0ade 0x324200ccb4711f1 0x96381858716ba)) (q (w 0xce42a80c51141 0x13e42e80c511b9 0x29418888370775 0x4c459406d85ae) (w 0x39c0464013813e 0x198406980830c2a 0x1a040344073822a 0x291452e82f10376))) (q (q (w 0x1dec036824100fe 0x1bc44aa89db0d06 0xe2c15986ed0dde 0x17340398cdf0f72) (w 0x2642d4801b08da 0x11b4039401b8ade 0x2372034c5a90132 0x15fa00dc4090036)) (q (w 0x15bc08a801b0516 0x2bec1a286068037 0x12845dc84b9097a 0x15bc15f80910036) (w 0x22cc45080df001e 0x4c46188fb000e 0x7b2036c0770022 0xafc31680190862)))))))) (q (q (q (q (q (q (q (w 0x23ec473800f0022 0x4c4508cdb0fba 0x230c0368077000e 0x152003c09f0022) (w 0x123a007c11908de 0x1a1c38e873d02a2 0x41c06a837a8023 0x4e088806b0096)) (q (w 0x14c2d58b250071 0xbbc22e854309b2 0x1ea41878ba9193a 0xe94047870d0e92) (w 0xe62e78389059a 0x201a025cb2f035d 0x2d7c1c4804905a2 0xfc36080d903be))) (q (q (w 0xc8c35d86650d72 0x25c202ac5dd0452 0x1ae2025c5dd0096 0x17a035cdb70a16) (w 0x74c3dc801d0222 0x12c3d3896300d6 0x93c02a88dd0097 0x27f41588b21031e)) (q (w 0x1f7401d88e7074a 0x177414988d1144e 0x264402c4055800e 0x6d406389c501d2) (w 0x19c34286a50ba2 0x36dc35f86b70e26 0x21b44b88b2f0a4a 0x241c48a8aa712c6)))) (q (q (q (w 0x1bbc3798911124e 0x239c02a86eb0dda 0x177414988d1144e 0x93c0254055800e) (w 0x27f41588b21031e 0x1f7401d88e7074a 0x23742ee8293144e 0x5a400b80588097)) (q (w 0x1a142e88053018e 0x36dc35f871308ba 0x258c4368977165e 0x1bbc3798927154e) (w 0x139c46e804b0dd6 0x289c3ee809900aa 0x234447383a50bba 0x2e2025c0070526))) (q (q (w 0xcac06382eb002e 0x201c3868c470d22 0xe24593845f08c2 0xb3408887b902ca) (w 0x21e406b80b3004e 0xe9404780e108ae 0x15600388f911ce 0x1a4456f84e11a95)) (q (w 0xa4c15889fd0db6 0x8c07484ae80b3 0x2be456f85830db2 0x1aa43b38d4b0a52) (w 0x1d243aa80351ae2 0xac44fe818f00b2 0x24ec244405f8526 0x8c6b8809d1946))))) (q (q (q (q (w 0x17c033c7a712c6 0x234447380550fba 0xac4127804b11e6 0xdca02fc0070526) (w 0x5c00481690b2a 0x1b6c11e8c45003a 0x74c05a85e50072 0x2cc01381110f72)) (q (w 0x26422b887901ae 0x239c1d280e10076 0x138c127818f11f2 0x1c46884e711ba) (w 0xa4c03380588073 0x8c04e8a5c80b3 0x2b7c57e86d916c2 0x1ea401a8d711a96))) (q (q (w 0xe43ee80590e92 0x239c4fe82b100be 0xd6025829311e6 0xe647c80ad00a9) (w 0x8c6b8809d0b8d 0x30bc187402392c6 0x1ee42e783891752 0xb34273811111ba)) (q (w 0x35c01c80b3004e 0x1f7422b80ad10f2 0x1bcc4ed89630046 0x12c47c80350dde) (w 0xe9447388d111e6 0x22cc4508007057e 0x4c00f402390ca 0x230a00fc0990076)))) (q (q (q (w 0x1140b440238046 0x15bc32b4035807a 0x8e01186110073 0x31aa01ec6a90195) (w 0x364244873f0b0a 0x199c253803c808b 0x2a448387d90e9a 0x109461a85ed0e7e)) (q (w 0xc4159403d85aa 0x1bd436d892712a2 0x1d2439e80a509ce 0xe245d4804313ba) (w 0x1ee2018c2d50526 0x9c018802d805a 0x1c468809910f2 0x2b542b085548063))) (q (q (w 0x174483892702e6 0x2c0c0c786890d0e 0x1dc415982b11bb6 0xdc26e86e50ece) (w 0x23e4018846116be 0x234447384230842 0x1c47980e10526 0x376c5758af88063)) (q (w 0x1354590831b1316 0xac4159818f0bba 0x1812021c293006e 0x1d2405a84e70db6) (w 0xe2461a81d3100e 0x1dac052802d031e 0x10c47c8879004e 0x26401b82b30562)))))) (q (q (q (q (q (w 0x23cc018804508c2 0xa4c44888e7057e 0x1c46882d501c2 0xc646186110072) (w 0x262c3338da516d9 0xde21282531a96 0xa4c5b185e917f1 0xde13080368073)) (q (w 0x1bcc4aa89630289 0xd540ef40438dda 0x199401b82db0d82 0x10c1598adf1316) (w 0x249c01c825304c2 0x2d8c23080111222 0xc43ee8cdb084a 0x234446182931122))) (q (q (w 0x1c15f802311ce 0x4604588b310ca 0xbac6a783470111 0xd3a011c0070006) (w 0x342c6db4031959e 0x27c0084037971a 0x1c04f88d08023 0x13400981688073)) (q (w 0x2fc21f8b588027 0x14c04a8369006a 0xfa41d2808f08de 0x3b40084045800e) (w 0x10b428f86868097 0x12043b580c70836 0x13614982bf0022 0x4e04c846f0025)))) (q (q (q (w 0x336c21882d50ed5 0x8c202ac7dd1142 0x2c844fe81d714ba 0x148c45740598dea) (w 0x1e6c3d488470892 0x13405280590e4e 0x4c3dc8cdf0526 0x2284045886505aa)) (q (w 0x177400884810182 0x221c47380390096 0x10cc20f843c8027 0xa4c3378c4d0186) (w 0x1774008848104ca 0x21943ee888711ce 0x192402580130116 0x4e02b80410022))) (q (q (w 0xe61db80e30775 0x1e8418089071301 0x1060c38c6f019e 0x305a025c0450021) (w 0x2e44011860f092a 0x10344ce83e9006a 0x8e00381270896 0x32c34687090029)) (q (w 0x143c13f8d7b0ae6 0x8c35288a105aa 0x27f4127866503a2 0x1f74158826104a6) (w 0x18440e587b9001e 0x239c15f82a90ade 0x442408019015e 0x940aa88d1093e))))) (q (q (q (q (w 0x1c00982930a8a 0x8ac6c28782802b 0x22742f182c7160a 0x241c3bd8baf123e) (w 0x1bb43788757124e 0x940aa80150dd6 0xafc0098545093e 0x1c14988e711a2)) (q (w 0x24f43848b8e802b 0x10bc20e868d039a 0x12043e080bb0072 0xb5413080130022) (w 0x1a1c4aa8907124e 0x27f40ea8d7b0d12 0x1143ee88a10562 0x18440e587b9001e))) (q (q (w 0xafc00982a90ade 0x120400c88e711a2 0x5446e82930022 0x3c3ee4023800e) (w 0xb5455b80bb0f72 0x276c553804b1142 0x1bb43778955120e 0x184400a88dd0046)) (q (w 0xafc00982a90ade 0x44240801911a2 0x234400984eb000e 0x15bc328400f800e) (w 0x3c00986110552 0x560e28980801f 0x22d2007c09f001d 0x6600780110956)))) (q (q (q (w 0x102011c00f1165 0x8c00588ab09ca 0x4c00c85dd0a32 0x1c149800f1152) (w 0x27c008802f001f 0x1c4f388d08033 0xb3400a88cc8047 0x4455a820308ba)) (q (w 0xcb200ac0850026 0x1d2c3ab8927044a 0x104c00a80330ac2 0x34642a2849f00e2) (w 0x2c04b85c9009e 0x17742b7848110ca 0x4400780230a32 0x2e00c808b0026))) (q (q (w 0x2e005800f0055 0x582007c00711a1 0xc01481770336 0x1940498b911812) (w 0x1232008c00701ae 0x1a443a48a2d08ca 0xe1c2a48baf1af6 0x4e0058d770e1e)) (q (w 0x1b6c3488b9b1af5 0x2512009c0130ec2 0x28b424683830832 0x1bcc3ab8963175e) (w 0x443ee80130dd6 0x230c0fc84e5070e 0x347c2d788f30a06 0x130c25183a50c56))))))) (q (q (q (q (q (q (w 0x239c007849f057e 0x173447c85e7015e 0x1c00588fb1166 0x28b44788c988023) (w 0xc6a009c00b070e 0x241c6ed80311312 0x1d2439f869112aa 0x322009c2d50026)) (q (w 0x127c0098baf13a6 0x23cc69382d509ce 0xafc00888a10c56 0x23e447d88e7001e) (w 0x2e5c5c240118016 0x560058c351752 0x34f200cc2550fc5 0x1c2c58a40238522))) (q (q (w 0x104c01f816505e2 0x2972012c08f11ce 0x9404088070042 0x75c01186bb1466) (w 0x6447380790712 0x1ee4088801e8043 0x11f40138021003f 0x4424f82bf152e)) (q (w 0x3c27388b311f6 0x7a011c00b11e6 0x1d5c4b1801508fa 0xafc01186eb0de6) (w 0xdc45988fb11ce 0x4400784e7093e 0xb200ac00b11e6 0x26401388070712)))) (q (q (q (w 0xfc416a842312fa 0x23ec47980151142 0x120400784e71166 0x8200ac00b0022) (w 0x3400a401f8092 0x120400885f50552 0x6344dc8b0a801b 0x6400f82911b22)) (q (w 0x127c15f82b11296 0x1427388b311ce 0x1f74215800f04ca 0x251200ac011001a) (w 0x258c0788b6f172e 0x1bb43798757122a 0x7e00582650dd6 0xf413f818d1b21))) (q (q (w 0x6400a82911142 0x1400f82b11296 0xdc00687dd04ca 0x239c008849f057e) (w 0x230a002c00f09ce 0x23ec45980051a3e 0x18dc479400d8016 0x228426188b30036)) (q (w 0x230c47d82bf001a 0x32a002c00b000a 0x15413f80471b72 0x228416a80050fba) (w 0xafc47384e7001a 0x160078011093e 0x16ac2998afb0011 0x3940318001034e))))) (q (q (q (q (w 0x5a4046807b0156 0x26402986170cc6 0x172c01d847d152e 0x1446e855909ee) (w 0x2c45983a511f6 0x245452e8af28003 0x1d2439f81d30dea 0x20461a845b013a)) (q (w 0x3642006c42b0712 0xac400c82b50522 0xddc4a2400f84ca 0x3c45b78d71091e) (w 0x1bb4379891512c6 0x1840c5800d001e 0x99423e86170cc6 0xafc00087dd0856))) (q (q (w 0x18ac47c856f11ce 0x18dc46185cb0ab2 0x1446e88fb1166 0x25f402840018016) (w 0x69c29983df07ae 0x1ec04680ab00c6 0x2c430b866301ca 0x18dc00083f108fa)) (q (w 0x1446e85cb0ab2 0x4600588fb1166 0xe8415a8191001d 0x336c1328043001a) (w 0x420780110fba 0x18dc461862b11f2 0x234447382bf0ade 0x1c00588fb000a)))) (q (q (q (w 0xc00e8d488003 0x30f45c8834501fa 0x115c06b8065015a 0xe9400288dd0bce) (w 0x447d88b30076 0x30432c800b000e 0xe00088b30552 0x234004836b0a75)) (q (w 0x4c07f887906a2 0x23e405785e7015a 0xafc15484810496 0x237447d88d111ce) (w 0x103c00088f31166 0x2c00380050006 0x1e1403487b8801b 0x34461862d11f2))) (q (q (w 0x23ec4688003081e 0x447988b3000a 0x344a001c00b000e 0x12cc3dc806f0296) (w 0xe6448389a700b6 0x66c00b80290012 0xd141a883530316 0x30f41668c091722)) (q (w 0x183c1ea8d790a2e 0x234420984290832 0x3fc03e85e7015e 0xe9402980350552) (w 0x346c68f88c308fa 0x23cc00187dd11f2 0x23ec15f88e70002 0x1c459800511ba)))))) (q (q (q (w 0x1a4427040098016 0x35dc0048a2d0e92 0xc3ee88e7057e 0x22cc47d8d1f1186) (w 0x26005800111e6 0x104c20c857d1289 0x258c6b88a2d091a 0x2437786f313b6)) (q (w 0xe1c23e8053006a 0xafc1d28d1f1186 0x23cc00288dd11ce 0x346c05780030fba) (w 0x2c47d88b30002 0xd546934009800e 0x242078cdb05aa 0x23ec00288d111f2))) (q (q (w 0xc3ee800111e6 0x2342004c0070016 0x1c3ee826508e2 0x347c10e840e801b) (w 0x1f74004800d1186 0x22cc00088f30006 0x2c00288fb11a2 0x27c03b809f000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h128 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4002,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u121 Z1268 121),Z2299,(R Z3183 u58 58)⟩,⟨⟨Z389,Z4092,Z389,Z389⟩,Z1544,Z2435,Z3385⟩,⟨(R u79 Z752 79),(R u36 Z1819 36),Z2691,Z3651⟩,⟨(R u85 Z1066 85),(R u36 Z2023 36),Z2908,Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u20 20) u43 43),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1328 92),Z2340,(R u128 Z3240 128)⟩,⟨⟨(R u12 Z472 12),(R Z4121 u60 60),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u79 Z1589 79),(R u121 Z2516 121),Z3456⟩,⟨Z819,(R u101 Z1891 101),Z2768,Z3710⟩,⟨(R u85 Z1109 85),Z2064,(R u121 Z2938 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1467 21),Z2359,(R u128 Z3303 128)⟩,⟨⟨(R Z508 u76 76),Z4137,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2593,Z3545⟩,⟨Z923,(R u101 Z1935 101),Z2804,Z3760⟩,⟨(R u85 Z1157 85),Z2148,(R u121 Z2981 121),Z3942⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,Z1514,Z2390,Z3321⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1755,Z2645,Z3601⟩,⟨(R Z988 u91 91),(R u101 Z1985 101),Z2849,Z3792⟩,⟨Z1214,(R Z2219 u75 75),(R u57 Z3112 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1288,(R u101 Z2311 101),Z3193⟩,⟨⟨Z403,(R Z4098 u60 60),Z403,Z403⟩,Z1550,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3433⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z1834 36),(R u37 (R u21 Z2716 21) 37),Z3656⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),(R u57 Z2926 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 (R u11 Z1358 11) 27),Z2344,(R u128 Z3291 128)⟩,⟨⟨Z477,(R Z4125 u43 43),Z477,Z477⟩,Z1606,Z2554,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z2777,Z3735⟩,⟨Z1129,(R u121 Z2100 121),(R u121 Z2942 121),Z3886⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4046,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1490 85),Z2366,(R u128 Z3307 128)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R u101 (R u65 Z1703 65) 101),Z2613,Z3566⟩,⟨Z929,(R u101 Z1939 101),Z2813,Z3764⟩,⟨(R u85 Z1168 85),Z2158,(R u121 Z3028 121),Z3947⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z4078,(R (R (R Z326 u3 3) u5 5) u15 15),(R (R (R Z326 u3 3) u5 5) u15 15)⟩,Z1518,(R u79 Z2412 79),Z3327⟩,⟨⟨(R Z694 u16 16),(R Z4157 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1760 u100 100),(R u36 Z2653 36),Z3613⟩,⟨(R u92 Z1026 92),(R u101 Z1995 101),Z2854,Z3817⟩,⟨Z1220,Z2250,(R u121 Z3137 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1311 u28 28) u58 58),Z2325,Z3211⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1558 27),(R u128 Z2464 128),Z3439⟩,⟨(R u79 Z805 79),(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3663⟩,⟨(R u21 Z1079 21),Z2047,(R u121 Z2930 121),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4032 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1435 92),Z2348,(R u128 Z3295 128)⟩,⟨⟨Z491,(R Z4129 u43 43),Z491,Z491⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2565 u58 58),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1909 37),Z2792,Z3749⟩,⟨(R u21 Z1140 21),Z2112,(R u121 Z2973 121),Z3903⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4065,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1501,Z2371,(R u128 Z3312 128)⟩,⟨⟨(R u79 Z645 79),(R Z4145 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u36 Z1724 36),(R Z2620 u59 59),Z3572⟩,⟨Z934,Z1958,Z2824,Z3780⟩,⟨Z1182,Z2166,(R u128 (R u92 Z3085 92) 128),Z3952⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4084 u43 43),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1529,(R u79 Z2417 79),Z3335⟩,⟨⟨Z702,Z4161,Z702,Z702⟩,(R u36 Z1771 36),Z2675,Z3617⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z2863,Z3824⟩,⟨Z1225,(R (R Z2275 u76 76) u100 100),(R u121 Z3150 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4019 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1316 92),Z2333,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z455 u75 75),Z4117,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u27 Z1571 27),(R u128 Z2477 128),Z3447⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2764,Z3670⟩,⟨(R u21 Z1085 21),(R Z2058 u100 100),(R u121 Z2934 121),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1447,Z2353,(R u128 Z3299 128)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R u128 (R u92 Z1645 92) 128),Z2589,Z3524⟩,⟨(R Z904 u20 20),(R u37 Z1913 37),Z2798,Z3756⟩,⟨(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2977 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z284,Z4070,Z284,Z284⟩,Z1507,Z2375,(R u128 Z3316 128)⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,(R u36 Z1728 36),Z2641,Z3578⟩,⟨Z969,(R u37 Z1969 37),Z2837,Z3786⟩,⟨Z1197,Z2201,(R u92 Z3098 92),Z3956⟩⟩,⟨⟨⟨Z353,Z4088,Z353,Z353⟩,Z1536,Z2425,Z3341⟩,⟨⟨Z720,(R Z4165 u60 60),Z720,Z720⟩,Z1810,Z2682,Z3635⟩,⟨(R u85 Z1061 85),(R u36 Z2017 36),(R Z2883 u64 64),Z3828⟩,⟨Z1235,(R u37 Z2287 37),Z3178,(R Z3997 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z400,Z4095,Z400,Z400⟩,Z1545,Z2437,Z3395⟩,⟨(R u79 Z764 79),(R u36 Z1821 36),(R Z2694 u100 100),Z3652⟩,⟨(R u85 Z1068 85),Z2025,(R u57 Z2923 57),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4025 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1339,Z2341,(R u128 Z3242 128)⟩,⟨⟨(R u12 Z473 12),Z4122,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u79 Z1595 79),Z2537,Z3458⟩,⟨(R Z829 u76 76),(R u101 Z1892 101),Z2770,Z3712⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z2939 121),Z3883⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4043,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1470,Z2361,(R u128 Z3304 128)⟩,⟨⟨(R Z509 u76 76),(R Z4138 u60 60),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3546⟩,⟨Z924,(R u101 Z1936 101),Z2806,Z3761⟩,⟨(R u85 Z1159 85),Z2152,(R u121 Z2982 121),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z290,Z4075,Z290,Z290⟩,Z1515,(R (R Z2404 u15 15) u43 43),Z3322⟩,⟨⟨Z690,Z4154,Z690,Z690⟩,Z1756,Z2647,Z3602⟩,⟨(R u92 Z1017 92),(R u101 Z1986 101),Z2850,Z3799⟩,⟨Z1215,(R Z2220 u75 75),(R u57 Z3117 57),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1305,(R u101 Z2316 101),(R u128 Z3198 128)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,Z1553,(R (R Z2459 u16 16) u64 64),Z3434⟩,⟨(R u79 Z774 79),(R u36 Z1837 36),(R u37 (R u21 Z2719 21) 37),Z3658⟩,⟨Z1076,(R u36 Z2030 36),(R u57 Z2927 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4029 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2345,(R u128 Z3292 128)⟩,⟨⟨Z478,(R Z4126 u43 43),Z478,Z478⟩,Z1608,Z2560,Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z2778,Z3742⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z2943 121),Z3896⟩⟩,⟨⟨⟨Z173,(R Z4047 u60 60),Z173,Z173⟩,(R u85 Z1493 85),Z2367,(R u128 Z3308 128)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u15 15),Z4142,(R (R (R Z639 u5 5) u9 9) u15 15),(R (R (R Z639 u5 5) u9 9) u15 15)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2615 u59 59),Z3568⟩,⟨Z930,(R u101 Z1940 101),Z2814,Z3775⟩,⟨(R u85 Z1169 85),Z2161,(R u121 Z3036 121),Z3948⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4081,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1519,Z2413,Z3328⟩,⟨⟨(R Z695 u16 16),Z4158,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1761 u100 100),(R u36 Z2659 36),Z3614⟩,⟨(R u92 Z1029 92),(R u101 Z1996 101),Z2855,Z3820⟩,⟨Z1221,Z2252,(R u121 Z3138 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1312 u28 28) u58 58),Z2329,Z3231⟩,⟨⟨(R u65 Z441 65),(R Z4114 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1560 27),(R u128 Z2469 128),Z3441⟩,⟨(R u79 Z806 79),(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3665⟩,⟨(R u21 Z1080 21),Z2052,(R u121 Z2931 121),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4033 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1438 92),Z2349,(R u128 Z3296 128)⟩,⟨⟨Z492,(R (R Z4130 u43 43) u60 60),Z492,Z492⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2567 u58 58),Z3519⟩,⟨Z883,(R u37 Z1910 37),Z2795,Z3752⟩,⟨(R u21 Z1141 21),Z2117,(R u121 Z2974 121),Z3907⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4066,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1503,Z2372,(R u128 Z3313 128)⟩,⟨⟨(R u79 Z647 79),Z4146,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u36 Z1725 36),Z2630,Z3574⟩,⟨Z936,(R u37 Z1959 37),Z2826,Z3782⟩,⟨Z1190,Z2167,(R u128 (R u92 Z3091 92) 128),Z3953⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4085,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1530,Z2420,Z3336⟩,⟨⟨Z705,(R Z4162 u60 60),Z705,Z705⟩,(R (R Z1791 u3 3) u43 43),Z2677,Z3618⟩,⟨(R u21 Z1050 21),Z2009,Z2875,Z3825⟩,⟨Z1226,Z2276,Z3155,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4020 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1317 92),Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,(R Z1577 u15 15),Z2483,Z3449⟩,⟨(R u79 Z813 79),(R u37 (R Z1888 u5 5) 37),Z2765,Z3684⟩,⟨(R u85 Z1106 85),(R Z2060 u100 100),(R u121 Z2935 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1449 21),Z2354,(R u128 Z3300 128)⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,(R u128 (R u92 Z1650 92) 128),Z2590,Z3525⟩,⟨(R Z905 u20 20),(R u101 Z1932 101),Z2799,Z3757⟩,⟨(R u21 Z1145 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2978 121),Z3916⟩⟩,⟨⟨⟨Z285,Z4071,Z285,Z285⟩,Z1511,Z2379,Z3317⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,Z1729,Z2642,Z3579⟩,⟨Z972,(R u37 Z1970 37),Z2838,Z3787⟩,⟨Z1202,Z2204,Z3105,Z3957⟩⟩,⟨⟨⟨Z359,Z4089,Z359,Z359⟩,Z1540,(R u79 Z2426 79),Z3372⟩,⟨⟨Z721,(R Z4166 u60 60),Z721,Z721⟩,Z1811,Z2684,Z3639⟩,⟨(R u85 Z1062 85),Z2019,(R Z2884 u64 64),Z3829⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u37 Z2290 37),(R (R Z3179 u58 58) u64 64),(R Z3998 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R u128 Z3186 128)⟩,⟨⟨Z401,Z4096,Z401,Z401⟩,Z1546,(R (R Z2456 u44 44) u64 64),Z3417⟩,⟨(R u79 (R Z771 u75 75) 79),(R u36 Z1825 36),Z2700,Z3653⟩,⟨(R u85 Z1069 85),Z2026,(R u57 Z2924 57),Z3835⟩⟩,⟨⟨⟨Z61,(R Z4026 u20 20),Z61,Z61⟩,(R u27 Z1352 27),Z2342,(R u128 Z3245 128)⟩,⟨⟨(R u12 Z474 12),Z4123,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u79 Z1599 79),Z2541,Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2771,Z3713⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R u121 Z2940 121),Z3884⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u85 Z1481 85),Z2362,(R u128 Z3305 128)⟩,⟨⟨(R u12 (R u11 Z567 11) 12),Z4139,(R u12 (R u11 Z567 11) 12),(R u12 (R u11 Z567 11) 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2601,Z3563⟩,⟨Z925,(R u101 Z1937 101),Z2811,Z3762⟩,⟨(R u85 Z1166 85),Z2154,(R u121 Z3026 121),Z3944⟩⟩,⟨⟨⟨Z291,(R Z4076 u60 60),Z291,Z291⟩,Z1516,(R (R Z2408 u15 15) u43 43),Z3323⟩,⟨⟨(R Z692 u16 16),Z4155,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1757,Z2648,Z3603⟩,⟨(R u92 Z1020 92),(R u101 Z1987 101),Z2851,Z3810⟩,⟨Z1216,(R Z2221 u75 75),(R u57 Z3118 57),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1309 u28 28),(R u101 Z2320 101),(R u128 Z3199 128)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,(R u27 Z1554 27),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3436⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R u36 Z1839 36) u44 44),(R u37 (R u21 Z2720 21) 37),Z3660⟩,⟨(R u21 Z1077 21),Z2031,(R u57 Z2928 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1431 92),Z2346,(R u128 Z3293 128)⟩,⟨⟨Z479,(R Z4127 u43 43),Z479,Z479⟩,(R (R Z1627 u16 16) u28 28),(R Z2562 u58 58),Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z2790,Z3746⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),(R u121 Z2944 121),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z179,Z4048,Z179,Z179⟩,Z1496,Z2368,(R u128 Z3309 128)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u15 15),Z4143,(R (R (R Z640 u5 5) u9 9) u15 15),(R (R (R Z640 u5 5) u9 9) u15 15)⟩,Z1712,(R Z2616 u59 59),Z3569⟩,⟨Z931,(R u101 Z1941 101),Z2815,Z3776⟩,⟨(R u85 Z1170 85),Z2164,(R u121 Z3037 121),Z3950⟩⟩,⟨⟨⟨Z333,Z4082,Z333,Z333⟩,Z1524,Z2414,Z3331⟩,⟨⟨(R Z697 u16 16),Z4159,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1762 u100 100),(R (R Z2669 u20 20) u60 60),Z3615⟩,⟨Z1038,(R u101 Z1997 101),Z2856,Z3821⟩,⟨Z1222,Z2255,(R u121 Z3143 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1313 u58 58),Z2330,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1562,(R u128 Z2471 128),Z3445⟩,⟨(R u79 Z807 79),(R (R u36 Z1844 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3666⟩,⟨(R u21 Z1081 21),Z2053,(R u121 Z2932 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2351,(R u128 Z3297 128)⟩,⟨⟨Z495,(R Z4131 u43 43),Z495,Z495⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2579,Z3521⟩,⟨Z901,(R u37 Z1911 37),Z2796,Z3754⟩,⟨(R u21 Z1142 21),Z2124,(R u121 Z2975 121),(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4068,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1504,Z2373,(R u128 Z3314 128)⟩,⟨⟨(R u79 Z648 79),Z4147,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u36 Z1726 36),Z2636,Z3575⟩,⟨(R u27 Z954 27),(R u37 Z1960 37),Z2829,Z3783⟩,⟨Z1191,Z2168,(R u128 (R u92 Z3096 92) 128),Z3954⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4086,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1532,(R u79 Z2421 79),Z3337⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,Z1808,Z2678,Z3619⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R Z2880 u64 64),Z3826⟩,⟨Z1227,(R u37 Z2278 37),Z3158,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4021 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1325 92),Z2336,(R Z3237 u59 59)⟩,⟨⟨(R u12 Z470 12),Z4119,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u79 Z1582 79),Z2488,Z3451⟩,⟨Z817,(R u101 Z1889 101),Z2766,Z3707⟩,⟨(R u85 Z1107 85),(R Z2062 u100 100),(R u121 Z2936 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4040 u43 43),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1452 21),Z2355,(R u128 Z3301 128)⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,(R u37 (R u1 Z1666 1) 37),Z2591,Z3540⟩,⟨(R Z906 u20 20),(R u101 Z1933 101),Z2802,Z3758⟩,⟨Z1154,(R Z2142 u58 58),(R u121 Z2979 121),Z3917⟩⟩,⟨⟨⟨Z286,Z4072,Z286,Z286⟩,Z1512,Z2382,Z3318⟩,⟨⟨(R u79 Z656 79),(R Z4151 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1732,Z2643,Z3589⟩,⟨Z981,(R u37 Z1972 37),Z2839,Z3789⟩,⟨(R Z1203 u20 20),Z2217,(R u57 Z3106 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z366,Z4090,Z366,Z366⟩,Z1542,(R u79 Z2427 79),Z3375⟩,⟨⟨Z722,Z4167,Z722,Z722⟩,(R Z1813 u100 100),Z2686,Z3644⟩,⟨(R u85 Z1064 85),Z2020,(R Z2885 u64 64),Z3830⟩,⟨(R u57 Z1242 57),(R u37 Z2291 37),(R (R Z3180 u58 58) u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1282 u91 91),(R u101 Z2310 101),(R u128 Z3187 128)⟩,⟨⟨Z402,(R Z4097 u60 60),Z402,Z402⟩,Z1548,(R (R Z2457 u16 16) u44 44),Z3432⟩,⟨(R u79 (R Z772 u75 75) 79),(R u36 Z1831 36),(R u37 (R u21 Z2710 21) 37),Z3654⟩,⟨(R u85 Z1073 85),(R u36 Z2028 36),(R u57 Z2925 57),Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 (R u11 Z1355 11) 27),Z2343,Z3263⟩,⟨⟨(R u12 Z475 12),(R Z4124 u43 43),(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1601 u91 91),Z2548,Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),Z2776,Z3715⟩,⟨Z1128,(R u121 Z2096 121),(R u121 Z2941 121),Z3885⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4045,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1487 85),Z2365,(R u128 Z3306 128)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4140,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u101 (R u65 Z1698 65) 101),Z2607,Z3564⟩,⟨Z927,(R u101 Z1938 101),Z2812,Z3763⟩,⟨(R u85 Z1167 85),Z2156,(R u121 Z3027 121),Z3946⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4077,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1517,Z2409,Z3325⟩,⟨⟨(R Z693 u16 16),(R Z4156 u60 60),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1758,(R u36 Z2650 36),Z3610⟩,⟨(R u92 Z1023 92),(R u101 Z1988 101),Z2852,Z3816⟩,⟨Z1218,(R Z2222 u75 75),(R u121 Z3132 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2322 101),Z3209⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1557,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3437⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2736 85) 101),Z3661⟩,⟨(R u21 Z1078 21),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4031 u20 20) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1433 92),Z2347,(R u128 Z3294 128)⟩,⟨⟨(R Z484 u9 9),(R Z4128 u43 43),(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R Z1628 u28 28) u64 64),(R Z2563 u58 58),Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),Z2791,Z3747⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R u121 Z2945 121),Z3901⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4049,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1500,Z2370,(R u128 Z3310 128)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z4144,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,(R u36 Z1723 36),(R Z2619 u59 59),Z3570⟩,⟨Z932,Z1957,Z2823,Z3778⟩,⟨(R u85 Z1171 85),Z2165,(R u121 Z3039 121),(R Z3951 u43 43)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4083 u43 43),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1525,(R u79 Z2415 79),Z3333⟩,⟨⟨Z698,Z4160,Z698,Z698⟩,Z1765,Z2674,Z3616⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2859,Z3823⟩,⟨Z1224,Z2261,(R u121 Z3144 121),Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4017 u20 20),Z35,Z35⟩,(R (R Z1314 u28 28) u58 58),Z2332,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1566 27),(R u128 Z2475 128),Z3446⟩,⟨(R u79 Z811 79),(R u37 Z1875 37),Z2753,Z3668⟩,⟨(R u21 Z1083 21),Z2057,(R u121 Z2933 121),Z3876⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2352,(R u128 Z3298 128)⟩,⟨⟨Z502,(R Z4132 u43 43),Z502,Z502⟩,(R u128 (R u92 Z1639 92) 128),Z2588,Z3522⟩,⟨Z903,(R u37 Z1912 37),Z2797,Z3755⟩,⟨(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2976 121),Z3909⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4069 u43 43),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1506,Z2374,(R u128 Z3315 128)⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,(R u36 Z1727 36),Z2639,Z3577⟩,⟨(R (R Z959 u3 3) u20 20),(R u37 Z1961 37),Z2832,Z3784⟩,⟨Z1196,Z2169,(R u128 (R u92 Z3097 92) 128),Z3955⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1533,(R u79 Z2424 79),Z3339⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,Z1809,Z2680,Z3620⟩,⟨(R u85 Z1060 85),(R u36 Z2016 36),(R Z2881 u64 64),Z3827⟩,⟨Z1228,(R u37 Z2285 37),Z3167,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4023 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1326 92),Z2339,(R u128 Z3239 128)⟩,⟨⟨(R u12 Z471 12),Z4120,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u79 Z1587 79),(R u57 Z2490 57),Z3454⟩,⟨Z818,(R u101 Z1890 101),Z2767,Z3708⟩,⟨(R u85 Z1108 85),(R Z2063 u100 100),(R u121 Z2937 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1461 21),Z2356,(R u128 Z3302 128)⟩,⟨⟨(R Z506 u76 76),Z4136,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2592,Z3542⟩,⟨Z922,(R u101 Z1934 101),Z2803,Z3759⟩,⟨(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),(R u121 Z2980 121),Z3941⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,Z1513,Z2385,Z3319⟩,⟨⟨(R u79 Z657 79),Z4152,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1737,Z2644,Z3591⟩,⟨(R Z983 u91 91),Z1983,Z2841,Z3791⟩,⟨(R Z1205 u20 20),(R Z2218 u75 75),(R u57 Z3111 57),Z3959⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4091,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1543,(R u79 Z2428 79),Z3378⟩,⟨Z723,(R Z1814 u100 100),Z2688,Z3645⟩,⟨(R u85 Z1065 85),(R u36 Z2022 36),(R u128 Z2887 128),Z3831⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u37 Z2296 37),(R (R Z3181 u58 58) u64 64),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

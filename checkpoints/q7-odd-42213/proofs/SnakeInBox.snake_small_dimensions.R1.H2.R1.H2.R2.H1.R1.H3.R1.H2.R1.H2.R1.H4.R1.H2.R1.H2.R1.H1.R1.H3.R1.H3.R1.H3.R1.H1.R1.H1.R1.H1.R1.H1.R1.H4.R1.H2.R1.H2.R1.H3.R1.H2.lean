import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2720617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 15906218125) (lf 1540282755446358038) (lf 3424537)) (node (lf 13758472325) (lf 136901614280857) (lf 17114587355) (lf 3244369)) (node (lf 10268893319) (lf 141300197728433) (lf 68726792429613) (lf 3506557)) (node (lf 12953329809) (lf 7315529805) (lf 68726792364093) (lf 14228455508))) (node (node (node (lf 4630683653) (lf 17046683755) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 14967087323) (lf 3260715)) (node (lf 82209907429036952849055752) (lf 68723839311931) (lf 9445746397716005126304) (lf 3211615)) (node (lf 828746454143238280) (lf 55531042021381) (lf 17114718439) (lf 123154966773776)) (node (lf 95119098552453) (lf 6376005711) (lf 1153061708313116862) (lf 125356405981236))) (node (node (lf 4765048839) (lf 11879686289) (lf 16980353243) (lf 3424567)) (node (lf 29138736029715) (lf 12685058221) (lf 13134550210374361710628) (lf 3408231)) (node (lf 990895282853200012) (lf 15503843527) (lf 130857723101360) (lf 15771828248)) (node (lf 101716705222823) (lf 53331750395921) (lf 141304224555201) (lf 16644571200))) (node (node (lf 10268778631) (lf 11363464594523139899412) (lf 69825364451415) (lf 3547567)) (node (lf 99516071190661) (lf 17114341567) (lf 15973802182) (lf 3359091)) (node (lf 35736342700049) (lf 647245) (lf 2072789) (lf 14362001443)) (node (lf 1925307) (lf 5839167571) (lf 3514795) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 14899929286) (lf 3195163)) (node (lf 1216014783430647814) (lf 136901614182553) (lf 17114587343) (lf 3424597)) (node (lf 14429642887) (lf 9445602264933595480224) (lf 15906676909) (lf 3408255)) (node (lf 303139) (lf 7315628109) (lf 14020088513050138345532) (lf 15436415078))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 1810525) (lf 3178801)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 155037179535378) (lf 15369609413) (lf 17114718383) (lf 10939990040)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 141304359002337) (lf 16644472884))) (node (node (lf 10134610055) (lf 434227) (lf 139103322218701) (lf 3359035)) (node (lf 46730922074117) (lf 4362592315) (lf 1892455) (lf 3539303)) (node (lf 12819112091) (lf 15503777927) (lf 1007715) (lf 1376291)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 17248821441) (lf 14228676692))) (node (node (lf 9731907717) (lf 846777897163456660) (lf 12913288357382577635406) (lf 3293509)) (node (lf 14295670933) (lf 1581121) (lf 130857387475110) (lf 3539315)) (node (lf 1319065) (lf 1695949) (lf 1745077) (lf 1925155)) (node (lf 4094042157) (lf 5839151123) (lf 3227913) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 122060220711062) (lf 3178789)) (node (lf 11745222791) (lf 4228358203) (lf 53332690051105) (lf 3359063)) (node (lf 1261025489527685140) (lf 565315) (lf 9298226494919463764140) (lf 3539327)) (node (lf 1351843) (lf 14832738501) (lf 1720444884832075870) (lf 16912810108))) (node (node (lf 13221666949) (lf 106114751783081) (lf 53332555767885) (lf 3326257)) (node (lf 1543675923) (lf 12953559227) (lf 59930162520133) (lf 3195235)) (node (lf 1794203) (lf 8412670172895966150788) (lf 17248936173) (lf 10201096216)) (node (lf 6912532487) (lf 14966972615) (lf 141304358969537) (lf 13087801408))) (node (node (lf 13356032135) (lf 417811) (lf 16980353229) (lf 3277119)) (node (lf 10182981044251920580612) (lf 69823350956079) (lf 57731273252903) (lf 3342697)) (node (lf 14966546575) (lf 8486466157489704943750) (lf 811059) (lf 12885426211)) (node (lf 828759099802173576) (lf 1712333) (lf 3227907) (lf 15033983072))) (node (node (lf 92919001391241) (lf 170427658059798) (lf 123710025162959) (lf 3162443)) (node (lf 1677910023) (lf 1441187619047702560) (lf 893035) (lf 3219847)) (node (lf 10805780625) (lf 1794255) (lf 8389615707) (lf 16912449571)) (node (lf 7315234853) (lf 1531274456545771540) (lf 3457297) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 2031723) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 8255152219) (lf 3309863)) (node (lf 1187857) (lf 12819325083) (lf 1585320401323032608) (lf 3490135)) (node (lf 84122774184073) (lf 1614019) (lf 69826438094895) (lf 98965710602256)) (node (lf 55528894275589) (lf 14832738445) (lf 14093884496544365527102) (lf 13087703092))) (node (node (lf 2617319431) (lf 11879702673) (lf 12839492374438441861196) (lf 3506485)) (node (lf 10403094675) (lf 12953559221) (lf 57731139018789) (lf 3457381)) (node (lf 12684845197) (lf 56630687883271) (lf 16040730801) (lf 123155503644696)) (node (lf 127004935774343) (lf 14966972559) (lf 141304224751841) (lf 125357211287616))) (node (node (lf 1188959098322862084) (lf 33538661720085) (lf 69825498701915) (lf 3440961)) (node (lf 14295408787) (lf 12953575611) (lf 13208364209916567371814) (lf 3285391)) (node (lf 999903581619568790) (lf 114362498449544) (lf 2040037) (lf 1335363)) (node (lf 10994736881380318609442) (lf 1843409) (lf 3326211) (lf 2031811))) (node (node (lf 9731940485) (lf 106115288703129) (lf 15101321423) (lf 3293515)) (node (lf 5838659591) (lf 106115691389105) (lf 1941739) (lf 3375485)) (node (lf 15101075617) (lf 1053962173398220994) (lf 8255135803) (lf 12080971828)) (node (lf 15906250925) (lf 120960574849172) (lf 3178773) (lf 16644751446))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1540278906820018198) (lf 3490073)) (node (lf 13758734477) (lf 106115288604825) (lf 140202699579599) (lf 3342673)) (node (lf 14429659287) (lf 7121298999747529801888) (lf 13429720636300764741676) (lf 3539325)) (node (lf 15101075617) (lf 6241755205) (lf 1711436586065690716) (lf 14362673238))) (node (node (node (lf 4630814725) (lf 17047576702) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 14832853147) (lf 3309867)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 1153045214564843680) (lf 3318163)) (node (lf 828750302635278472) (lf 11953868503918561476612) (lf 16040911055) (lf 16644177936)) (node (lf 125905692598437) (lf 7449747535) (lf 140203706269886) (lf 126455917625396))) (node (node (lf 10134560903) (lf 106114751733905) (lf 123709890928845) (lf 3473719)) (node (lf 46730922074131) (lf 16980091053) (lf 13134568224772871192612) (lf 3424615)) (node (lf 990895282450497676) (lf 13893165191) (lf 1153052362329948336) (lf 16644243480)) (node (lf 97318121824393) (lf 1513254010252525584) (lf 17249018081) (lf 138551351017536))) (node (node (lf 11342520455) (lf 1387141674136010772) (lf 69825364418639) (lf 3178821)) (node (lf 117108257235077) (lf 17114325179) (lf 15973802150) (lf 3391859)) (node (lf 53328528744465) (lf 745549) (lf 2072757) (lf 14362632278)) (node (lf 1053944579064430754) (lf 6107603027) (lf 3547567) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 122060220711062) (lf 3244315)) (node (lf 9731956871) (lf 864792845361676440) (lf 9371954918371161194702) (lf 3473749)) (node (lf 963853893275631750) (lf 9445602264933327044768) (lf 16980484301) (lf 3441023)) (node (lf 319523) (lf 14027432133) (lf 1711436585126035516) (lf 1376363))) (node (node (lf 10000375941) (lf 35737416622097) (lf 53332555817045) (lf 3211569)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 1876069) (lf 3490145)) (node (lf 155037179789339) (lf 13758931077) (lf 16040714415) (lf 11275534360)) (node (lf 1368103) (lf 14027448519) (lf 141304359002305) (lf 138550545711156))) (node (node (lf 11208351879) (lf 3959857203) (lf 15101305037) (lf 3391803)) (node (lf 46732801155093) (lf 69823350956091) (lf 57731273482279) (lf 3211625)) (node (lf 10805764239) (lf 127008023109831) (lf 1007699) (lf 1376419)) (node (lf 828759099802173604) (lf 15101206735) (lf 3162371) (lf 14362001475))) (node (node (lf 92919001325701) (lf 4228276263) (lf 123710025195735) (lf 3211591)) (node (lf 1237015) (lf 35738356260913) (lf 197919140266084) (lf 3252619)) (node (lf 1319057) (lf 1679555) (lf 17249018041) (lf 1925283)) (node (lf 7315267629) (lf 1744981) (lf 3326217) (lf 15772319828)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 91277957943850287122137102) (lf 122060220711062) (lf 3227941)) (node (lf 13892706439) (lf 8254890043) (lf 1585320401457348688) (lf 3408215)) (node (lf 1261021641035644936) (lf 581699) (lf 1957999) (lf 83572547584016)) (node (lf 1368227) (lf 15906480325) (lf 1720444884832075838) (lf 17047027838))) (node (node (lf 13221798021) (lf 97318524493969) (lf 68725987057749) (lf 3375413)) (node (lf 1812111379) (lf 139101174472891) (lf 59930162520101) (lf 3309923)) (node (lf 14698111123) (lf 1630279) (lf 16040960209) (lf 13087473688)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 17249067233) (lf 116561118134336))) (node (node (lf 1122313) (lf 1482805) (lf 9298167940976811344076) (lf 3350935)) (node (lf 10268876947) (lf 8523341883) (lf 56631493189671) (lf 3309933)) (node (lf 14966841499) (lf 14027366537) (lf 679987) (lf 12886237248)) (node (lf 828759099802157192) (lf 14027432081) (lf 3252619) (lf 876611))) (node (node (lf 10268844169) (lf 170428463366166) (lf 140202833862871) (lf 3195211)) (node (lf 47830433718279) (lf 11806208975238779502624) (lf 909419) (lf 3277179)) (node (lf 12953329817) (lf 1925327) (lf 8389615675) (lf 16912769148)) (node (lf 7315365933) (lf 1531270608053633044) (lf 3522833) (lf 123159664394326)))) (node (node (node (node (lf 2483101701) (lf 2031851) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 6376087635) (lf 3162411)) (node (lf 44532435656713) (lf 104466222637210) (lf 1153045214564942032) (lf 3539287)) (node (lf 6789122479188201341064) (lf 1630403) (lf 13503584176538450182222) (lf 105562780467216)) (node (lf 10773132750418740527108) (lf 15906480269) (lf 140754603065566) (lf 116560312827956))) (node (node (lf 4764803079) (lf 106114751766697) (lf 123709890978005) (lf 3522869)) (node (lf 10403111059) (lf 12953559213) (lf 59930162274341) (lf 3506533)) (node (lf 846764701211852940) (lf 12027664488512300269574) (lf 17248690353) (lf 125354526933016)) (node (lf 783718705347707014) (lf 16040714383) (lf 141304224751809) (lf 126456722931776))) (node (node (lf 84122371432583) (lf 1387141674136125476) (lf 53332690001999) (lf 3473729)) (node (lf 10268876933) (lf 140200686117051) (lf 13208337187768711561254) (lf 3309935)) (node (lf 999903581619568782) (lf 13289160840) (lf 2040021) (lf 1597603)) (node (lf 1433773) (lf 15101206673) (lf 3350935) (lf 16912449603))) (node (node (lf 11611021453) (lf 136902151184565) (lf 17114603743) (lf 3342667)) (node (lf 10256777027746147745798) (lf 141300197744817) (lf 1958123) (lf 3391869)) (node (lf 10805780625) (lf 1679437) (lf 114248139091603012690067514) (lf 12886278208)) (node (lf 12684992677) (lf 1761367) (lf 3277079) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 16644833376) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 1540282755446259734) (lf 3522841)) (node (lf 918828891648401540) (lf 136902151184553) (lf 14967038159) (lf 3375445)) (node (lf 118207768879239) (lf 9445602264933595545776) (lf 13429788191944845393964) (lf 3359103)) (node (lf 123708011454617) (lf 7315497029) (lf 1711436586065690684) (lf 15033761888))) (node (node (node (lf 10000343173) (lf 16913465468) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 14967070875) (lf 3326251)) (node (lf 7674566190327676371080) (lf 35738221977645) (lf 1153045214430625952) (lf 3375457)) (node (lf 828750302635262088) (lf 11953940561512599404548) (lf 16040911023) (lf 138548129792016)) (node (lf 99517145063557) (lf 6375989319) (lf 141304359002361) (lf 12080472116))) (node (node (lf 11208302727) (lf 12953460905) (lf 139103322218709) (lf 3506487)) (node (lf 46732801122323) (lf 9298023808194401697964) (lf 13134568226422339960868) (lf 3457383)) (node (lf 990895282853150860) (lf 15503909063) (lf 140753461969072) (lf 138548666662936)) (node (lf 101716168335497) (lf 15101206735) (lf 17249018049) (lf 139650862661696))) (node (node (lf 84122371432581) (lf 12685058213) (lf 12913153249393756520526) (lf 3227973)) (node (lf 12147925125) (lf 17114325167) (lf 130857387475110) (lf 3424627)) (node (lf 53330676293657) (lf 745551) (lf 1876181) (lf 15033172003)) (node (lf 1417261) (lf 5704933395) (lf 3383707) (lf 123159530176596)))) (node (node (node (node (lf 1335431) (lf 16644866148) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 14899929238) (lf 3277083)) (node (lf 11745239183) (lf 1116998273120764072) (lf 1843297) (lf 3490133)) (node (lf 1253401) (lf 9445602263833815416992) (lf 16980484269) (lf 3473791)) (node (lf 417827) (lf 14832771277) (lf 1153060608667254972) (lf 1925288))) (node (node (lf 13221601413) (lf 35737416605713) (lf 68725987057755) (lf 3244337)) (node (lf 7674638256168252833928) (lf 11658630518499585720364) (lf 59930430972003) (lf 3514795)) (node (lf 1269907) (lf 14295801989) (lf 140203773452463) (lf 98966247473176)) (node (lf 3154436103) (lf 14966989007) (lf 17249067257) (lf 139650057355316))) (node (node (lf 11208417415) (lf 3557187603) (lf 16980386013) (lf 3178813)) (node (lf 46732801122309) (lf 4362592303) (lf 61029942616135) (lf 3228009)) (node (lf 12819062935) (lf 118211393151111) (lf 1007667) (lf 12080021539)) (node (lf 792726454291169416) (lf 14027448465) (lf 3187075) (lf 14362894422))) (node (node (lf 10268778629) (lf 170428463464486) (lf 140202833862875) (lf 3227975)) (node (lf 1677910035) (lf 35738356260897) (lf 24160051302) (lf 3449251)) (node (lf 1581217) (lf 1794253) (lf 17181909176) (lf 2031651)) (node (lf 4094009381) (lf 51132995510293) (lf 3293455) (lf 16644735060)))) (node (node (node (node (lf 873787397950718084) (lf 16644882534) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 1794139) (lf 3326245)) (node (lf 13892968591) (lf 94905178124558541550665754) (lf 1585320401457348640) (lf 3424599)) (node (lf 1261025489527685128) (lf 680003) (lf 69826438291535) (lf 10939924496)) (node (lf 1351717) (lf 13758931085) (lf 1720444884831944766) (lf 105565196386356))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 68725987057741) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 12685107381) (lf 55531981545509) (lf 3375461)) (node (lf 12550627475) (lf 56630687948871) (lf 17248936145) (lf 116558433779736)) (node (lf 96218610196615) (lf 13893165199) (lf 17249067201) (lf 117660629778496))) (node (node (lf 13745036271623) (lf 33538661834773) (lf 1826911) (lf 3375425)) (node (lf 99516071190675) (lf 8523341871) (lf 61029808136231) (lf 3342701)) (node (lf 855771900466610318) (lf 13960265924) (lf 1666398938913718322) (lf 548899)) (node (lf 385069) (lf 15101206733) (lf 3260675) (lf 1925187))) (node (node (lf 11342585993) (lf 1396149972701069334) (lf 15101321431) (lf 3244363)) (node (lf 5838675991) (lf 1441187619047604256) (lf 876643) (lf 3309947)) (node (lf 15100813465) (lf 1794243) (lf 8523833435) (lf 17046683683)) (node (lf 11879686309) (lf 12544200348022960848916) (lf 3391763) (lf 14362173526)))) (node (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 6376087579) (lf 3195179)) (node (lf 44533509398537) (lf 1548349) (lf 1013431976714698912) (lf 3391835)) (node (lf 720660063086346376) (lf 1613893) (lf 13503516619794991923246) (lf 13087408144)) (node (lf 10773348923200854310916) (lf 1695823) (lf 140754603065534) (lf 117659824472116))) (node (node (lf 2617434119) (lf 11879686313) (lf 15101305051) (lf 3359031)) (node (lf 84672462880915) (lf 139101174472877) (lf 13134568226422340206660) (lf 3539301)) (node (lf 990879889287708812) (lf 12027736546106338197510) (lf 140753462198480) (lf 126454038577176)) (node (lf 1035923583015338118) (lf 1712209) (lf 17249050849) (lf 12885778496))) (node (node (lf 9731907719) (lf 1387141674136125460) (lf 69825498701911) (lf 3506497)) (node (lf 12147957909) (lf 12953575599) (lf 13208364209366475784230) (lf 3342703)) (node (lf 999903581619536014) (lf 13960265864) (lf 2039989) (lf 14227767331)) (node (lf 1532077) (lf 1712273) (lf 3416479) (lf 16913031292))) (node (node (lf 13758505101) (lf 101716973658265) (lf 140202699612375) (lf 3178833)) (node (lf 10268893331) (lf 106115557171377) (lf 1941613) (lf 3416479)) (node (lf 12953329817) (lf 5436448837) (lf 2072701) (lf 1376323)) (node (lf 11611185293) (lf 52232641372183) (lf 3375385) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 12617996332616565440534) (lf 3162395)) (node (lf 25839664226311) (lf 136902151184537) (lf 17114587351) (lf 3391829)) (node (lf 14429642899) (lf 9445602264933595545760) (lf 15906676941) (lf 3383707)) (node (lf 1335331) (lf 5167947789) (lf 1711436586065559612) (lf 15302197348))) (node (node (node (lf 11074084997) (lf 17047683198) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 122060556427418) (lf 3359023)) (node (lf 7674638247921714299016) (lf 68723839311925) (lf 6913040483) (lf 3408225)) (node (lf 155035032051730) (lf 14295867589) (lf 17114718415) (lf 10200834072)) (node (lf 99517413499013) (lf 7449731143) (lf 17249067261) (lf 15772057652))) (node (node (lf 13355786375) (lf 11879653521) (lf 15101305045) (lf 3522871)) (node (lf 29138736029701) (lf 1564735) (lf 129757741613220) (lf 3506535)) (node (lf 10805797015) (lf 14430036103) (lf 140753327751344) (lf 139648178307096)) (node (lf 101716705222793) (lf 1712335) (lf 141303956119745) (lf 14227767363))) (node (node (lf 92918464454789) (lf 12148056213) (lf 12913288357932669026382) (lf 3260741)) (node (lf 14295408773) (lf 1144019871287689390) (lf 15503769766) (lf 3506547)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 1876149) (lf 15033720928)) (node (lf 3288703013) (lf 6107619411) (lf 3178761) (lf 126458065109076)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 14430027926) (lf 3293467)) (node (lf 13892722831) (lf 1116998273120764056) (lf 53332690051153) (lf 3539285)) (node (lf 18143619768341) (lf 1597507) (lf 15906480301) (lf 3506559)) (node (lf 811043) (lf 15906513101) (lf 2089087) (lf 2031784))) (node (node (lf 11074183301) (lf 1369121227842879504) (lf 68725718605909) (lf 3309873)) (node (lf 1204243) (lf 11658900736126696767532) (lf 57731139264549) (lf 3539297)) (node (lf 1532059) (lf 15369543813) (lf 9372022478413690945710) (lf 105563317338136)) (node (lf 6912598055) (lf 16040730831) (lf 141304358969569) (lf 12885450816))) (node (node (lf 13355901063) (lf 483379) (lf 14832804045) (lf 3277117)) (node (lf 10182836929063844724740) (lf 8523358271) (lf 61029942616103) (lf 3309929)) (node (lf 14966546583) (lf 127008023044231) (lf 811091) (lf 12080930868)) (node (lf 828755251310133384) (lf 15101206733) (lf 3195139) (lf 15033172035))) (node (node (lf 11342520453) (lf 170428463464470) (lf 15101321435) (lf 3342663)) (node (lf 47830433718291) (lf 1441187619047702576) (lf 24160051300) (lf 3187075)) (node (lf 1843361) (lf 1925325) (lf 8523849851) (lf 2031779)) (node (lf 3020201997) (lf 1531274456545771588) (lf 3326223) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 6376104027) (lf 3211559)) (node (lf 927837190414786694) (lf 12819341499) (lf 1585320401457250336) (lf 3473751)) (node (lf 1261025489527668744) (lf 811075) (lf 69826438291503) (lf 11275468816)) (node (lf 55528894341157) (lf 15906611405) (lf 1720444884026638398) (lf 12080144436))) (node (node (lf 1543577607) (lf 12953460911) (lf 68725718556749) (lf 3424565)) (node (lf 10134659219) (lf 16980091067) (lf 59930430971973) (lf 3391845)) (node (lf 14698111123) (lf 56630151012359) (lf 17248936113) (lf 117657945423896)) (node (lf 127005338443943) (lf 16040845519) (lf 17249050873) (lf 123158187999296))) (node (node (lf 13745036271621) (lf 29140480991253) (lf 53332690034775) (lf 3408193)) (node (lf 12147925139) (lf 11732696719620923932718) (lf 13208364209916567371846) (lf 3211631)) (node (lf 999887088542466190) (lf 114362498449544) (lf 2072825) (lf 1597475)) (node (lf 876591) (lf 14027432081) (lf 3293443) (lf 2031683))) (node (node (lf 11342651529) (lf 106115288703145) (lf 140202833862863) (lf 3260747)) (node (lf 5838659603) (lf 1441187618913386528) (lf 1007723) (lf 3342715)) (node (lf 15100813457) (lf 1925339) (lf 8523833403) (lf 17046986878)) (node (lf 12685025453) (lf 1531274456545656852) (lf 3522835) (lf 15772336214)))) (node (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 104576584825608357357961242) (lf 3244331)) (node (lf 82209907429036952849072140) (lf 35738222026805) (lf 1153045214564941984) (lf 3277149)) (node (lf 828750302635278484) (lf 55531042086981) (lf 13503584176538449985582) (lf 116557896908816)) (node (lf 99517413531813) (lf 5436465223) (lf 140754602934462) (lf 123157382692916))) (node (node (lf 4764917767) (lf 12953460909) (lf 14832853205) (lf 3408183)) (node (lf 1220629) (lf 16980123837) (lf 13134568226422340206628) (lf 3359079)) (node (lf 990895282853200020) (lf 14430101703) (lf 140753462198448) (lf 10201423896)) (node (lf 92919941079177) (lf 53331750412305) (lf 17249050817) (lf 15772155968))) (node (node (lf 92919001325703) (lf 1387137825643986964) (lf 69825498701903) (lf 3522881)) (node (lf 14295441557) (lf 140200686117039) (lf 131407143297191) (lf 3482023)) (node (lf 1318945) (lf 13960249480) (lf 2072805) (lf 14228414548)) (node (lf 1925293) (lf 15101206673) (lf 3449251) (lf 17046683715))) (node (node (lf 112711552868493) (lf 136901614280873) (lf 14967070935) (lf 3211601)) (node (lf 118207768879251) (lf 141300197728441) (lf 68726792429645) (lf 3441021)) (node (lf 15100813465) (lf 6241787981) (lf 68727732019293) (lf 1597608)) (node (lf 12684992653) (lf 1540282755446358086) (lf 3408153) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa2bdc4f70af5 0x1aa2415c33508b6 0x1254354c6010dda 0x20b606584330222) (w 0x3940d382c104d1 0x3940d28268834f 0x20c62b78594905f 0xfba419c3e10801)) (q (w 0x78a41ac5830a96 0x165216dc2db05be 0x1bf435b42df8a96 0x17943488404906f) (w 0x97241cc1150bfa 0x102241dc2490196 0x1c1c348483d8906 0x2106383863c907f))) (q (q (w 0x44413788438bfa 0x211e06588458492 0x1a9c424c6fd0df5 0x10d424a85831097) (w 0x18440ce484d89fe 0x213e00185cb0b9a 0x442428c225012d 0x20fc2fe485381ea)) (q (w 0x215e2a6826e90ab 0x1c2c32288598b2a 0x1a5434c85df0bc2 0x21762a9840090b7) (w 0xfc242fc24904dd 0x40c206486187c2 0x2196383870490c7 0x40400a48678df2)))) (q (q (q (w 0x86c0de486981fa 0x1f04144877a90d7 0x21be2b1882490db 0x5d409148718aba) (w 0xb6416e81e290e7 0x21d60b9812285b3 0x1a1243bc4a709ad 0x21ee34888798e0e)) (q (w 0x21f640281790f81 0x21fe2f286e10aa9 0x21b2440c6fd0cad 0x16943e14883850e) (w 0x16ec3e248858b62 0x15b2442c8851052 0xa142b648879106 0x222e37886729113))) (q (q (w 0x21b444182830f1d 0x220e38386a490db 0x223e24b888d8e0a 0x1e3a448c87b07e5) (w 0x78a449c27d0502 0x1bb431b489585ca 0x226613f856c912f 0x209441385ab0f81)) (q (w 0x1b7c34b4885910a 0x2104319489b8d8a 0x227e37e8686913b 0x18d412f48a18d4e) (w 0x220c34848a38bba 0x229631e826c9107 0x165a453c88307fd 0x22a635285e50e0a))))) (q (q (q (q (w 0x1aaa455c34509cd 0x22be32e88ad8d5a 0x103a458c8810c69 0xa143a148b3868a) (w 0x22d6436872b0e5e 0x1a2245bc56f0b21 0x18e412f48b98dda 0x103245dc68d0bc2)) (q (w 0x152c2c848bd88ea 0x22962f288a4917f 0x1ea2460c56f0b25 0x224e44987790512) (w 0x1aac2f0865d05e9 0xd1c20846ab8932 0x1652461c4870823 0x231e2b788c5859e))) (q (q (w 0x1822464c7070ca9 0x195417a46098de2 0x233638285e51197 0x5a409148cf8b26) (w 0x234e420865491a3 0x78a46ac16902a9 0xc9c1fc48d78476 0x236e122830c91b3)) (q (w 0x129246ec16902ad 0x92412f48df87b2 0x238e2ab87aa91c3 0x15843f648e58aba) (w 0x91429f48e78aae 0x188c351867891d3 0x1de2475c1d906ce 0xd1c00a48ed8aba)))) (q (q (q (w 0x23c60cf826891df 0x23ce0b982e10615 0x18960ec85db0c49 0x218a47ac2df07fd) (w 0x5a408e48f7890e 0x23ee07588d091f3 0x23f61ad838b06b9 0x5247fc6fd0c69)) (q (w 0x16323ecc76f0fb2 0x18e2480c4510a16 0x241634689038d5a 0x92445dc8bb07e5) (w 0x1ae436f868a920f 0x1ae626083f30d17 0xfe2484c347081d 0x242e193844f01b2))) (q (q (w 0x165a464c8c90e09 0x1ab434648cd919a 0x23be18d88ee921b 0x243e0c88193039d) (w 0x1afa488c0df0f01 0xa2446846bf8e0e 0x245614487929227 0x5248bc5750b29)) (q (w 0x154c1f9491981a6 0x188e31181d89237 0x24760ba847b0945 0x14ba48fc1b903a1) (w 0xe4c29e49218766 0x10841c883789247 0x249625184a50762 0x151a099c133084d)))))) (q (q (q (q (q (w 0x24a62868927847a 0x52495c2df0801 0x21a2496c10501fe 0x24be08187630f9a) (w 0x24c63e4875f10d1 0x9c2499c8d305e1 0x1bfa49ac5e50c7a 0x24de2c38897912e)) (q (w 0x47249cc44f11b1 0x57c17b493b80e6 0x210437c493d8452 0x15bc167858704da) (w 0x2506167826c927f 0x1eca4a1c65505e1 0x25162c384330b8a 0x251e10d82150605))) (q (q (w 0x9b248cc0db1231 0x1bea499c2cf1266 0x252617888819102 0x251a4a5c2a7127d) (w 0x4924a3c29d02fa 0x1094245494d81b6 0x253e0ae81550762 0x14741b3888b0dad)) (q (w 0x1c2c34c88f492a3 0x190432285df0bc2 0x23d6167845d04da 0x1c2c4a9c6ed0d29) (w 0x154c46283ff12ab 0x23d622e88f50a9a 0x190638586ed0c81 0x17424abc59504da)))) (q (q (q (w 0xc30f89598dd6 0xc4ac867492b7 0x1bec2c3495986ce 0x212c2c3495d8bba) (w 0x2586124825a92bf 0xffa4b1c6eb0ce9 0x1104213496588ba 0xb3c17a49678262)) (q (w 0x25ae124826c92d3 0xade15b82c303c5 0xb9a4b6c88d0b29 0xa660ae81570532) (w 0x12f2173c5db0bb1 0x1a1c35b83ef0a9e 0x22b424945d98bba 0x1be235bc70f0bb7))) (q (q (w 0x1ab434c496f907e 0x20c24b9c64512e3 0x1c2c24a858705da 0x17942ef86a50df2) (w 0x1a561ff86910d2a 0x1d1422e856f0866 0x16b42db872f0e8e 0xd1439b83e10b8a)) (q (w 0x25d62ad87350666 0x10cc2b783e10d29 0x2ce05981268d2b 0x25aa093c3450e6d) (w 0x12c42aa4977859e 0x160c1f883ef04aa 0x1cec219856f0b0e 0x1a142ab85590e8a))))) (q (q (q (q (w 0x1b8c34885e50df2 0x11741ff86930bba 0x156c39a83e10666 0x9542ae872c84ab) (w 0x25e62b7858684ab 0x49a425c84b0931 0x166a093c74704aa 0x1be42c34255890e)) (q (w 0x25f612a873692f7 0x19144b5497f87c2 0xb1c1ff86990bc2 0x25fc0d5833312fa) (w 0x1574396855b0e6a 0x49c2cd859d08aa 0xbc2093c4df12ea 0x12524bac495115e))) (q (q (w 0x191413948a7914e 0x3d41ff86990bc2 0x1154199879d07c2 0x6ac2ae8487058e) (w 0x18f4163896a92fb 0x1ed24bfc6850bca 0x18cc41d82a71112 0xf84136863d0bca)) (q (w 0x10cc4bf83f10aa6 0x25f424380cb058e 0x6ac0c9821b0376 0xf841ff497d80a2) (w 0x137c4be859c92ff 0x25242c3497d824e 0x22c645882f09303 0x18f44b5498384ba)))) (q (q (q (w 0x261e37c89858bca 0x14fc1d5850f06f1 0x166a4c4c31b0a8a 0x12524bec4df12fa) (w 0x7e429e495f92be 0x220c24a41f98a8a 0xbc44c286549317 0x7e42884985854e)) (q (w 0x26240f1498d8a7a 0x15b24c4c55b0fd6 0x166c24089890382 0x64c10d81bb05c6) (w 0x25f426f859d00a2 0x594153893292fb 0x1e743da89898492 0x64c0dd827f050a))) (q (q (w 0x25cc138498f8356 0x3d412484051323 0x1eca4cac45d1327 0x9fc142879b1312) (w 0x178c30249978356 0x1fc44cb87808c0b 0x265e4be81270ab6 0xb624ccc1ab1311)) (q (w 0x5b4186830b0576 0xb6415883069337 0x5b44cd823b03c6 0x1fac0c981b7133b) (w 0x1e6c4cc87b30f02 0x156c3f8855b0aba 0x265e4be8127132e 0x1e5447a8345131d))))))) (q (q (q (q (q (q (w 0x6ac199856d050a 0x1eb42ae81b700a2 0x22e437f49998aba 0x161c2a583f0933f) (w 0x177c2f086ff0d1a 0x20ec4d0c6370c72 0x1fd24d1c7c5054e 0x174c30f81d9068a)) (q (w 0xb5407880030ba2 0x624011898704e2 0x97412f82ab0546 0xc442a983e107ca) (w 0x18dc34483f707e2 0x1bfc2f285df0c7a 0xc1a3fac0cb0df2 0xd144c787b502da))) (q (q (w 0x179431e826d058e 0x14425d825f0c66 0xfdc0d58249036e 0x10cc06583f107c2) (w 0x202c142899c931f 0x1744001480b8f72 0x187c18a85d18ba6 0x12cc0cc81d90aaa)) (q (w 0xb5407680f10312 0x18e4136827104be 0x17942f0863d0dc2 0x202c4c786850d1a) (w 0x32c0db81930492 0xa8c155829d1312 0x1fd42c184f10b0e 0x174e2b784330356)))) (q (q (q (w 0x20ea2f0c4fd11d1 0x18dc182868d853a 0x1bfc4c385df058e 0x1a1416388a48c6f) (w 0x152c14e83f1060a 0x10cc31b85830b16 0x9142f082490196 0x266426f81ab050a)) (q (w 0x32c2ac85d31346 0xfc22e9c4331332 0x1bfc2a985df0d12 0x177e4d0858704ba) (w 0x49c4be85d30f25 0x21ec4b245e1932e 0x1e0a31bc3e107e2 0x32c2f08637068a))) (q (q (w 0x265c2e984330666 0x14422f0c12712fa 0xe3e29f8545071e 0x265c2e985e111d9) (w 0x177a2e9c12712fa 0x160a2f0c0cb054e 0x178c3234637870a 0x1a262e287948c8f)) (q (w 0x18ea370c0cb11c1 0x256c0ec45e38bc6 0x1fd64d0825c8c77 0xa9c065880b8a9a) (w 0x1dec3bc85e18bc2 0x187e30f81d8914b 0x160c470c99f07e1 0xfc42a5858291d3))))) (q (q (q (q (w 0x12f2476c6850df2 0x19d41b3495b8a92 0xb0415a81e28ceb 0xb06440858a856b) (w 0x1bec1f7854b0b0d 0x20a2343c5dd0d0e 0x109a440c5ad0b6e 0x261e240897d8262)) (q (w 0x262631a86fd0bfd 0x23124c7c0cb04bd 0x1c144a089978a9a 0xa6a2f2c5e50c7a) (w 0x15342ca4941825e 0x268e44f85fe9333 0xa4d2c43107dd 0x18ca2e5c5cd0b96))) (q (q (w 0x215420145cd907e 0x21561f080f510a6 0x9244d3c9910805 0xf8447289a981ea) (w 0x49c0d583330ff6 0x117434a49ab868a 0x17842e287b48d2b 0x26b62ae84330f3a)) (q (w 0x1eb24d7c3e11351 0x1a2447a89b18b5a 0xccc2ae89ad135e 0x268c08849ad8356) (w 0x6344c749af87e2 0x12042d149b38312 0x26ac4d685d2936b 0x18024d5c127068a)))) (q (q (q (w 0x26b632c86018dda 0x262e22e898b12c9 0x9ca4dbc3e112c9 0x155c4d549b9858e) (w 0x26ee1a287e29357 0x26f6201855304e1 0x26f24dfc5530805 0x452348c63d0d22)) (q (w 0x270617b89bd935a 0x26062b782cf1301 0x26564ca85ad0fe1 0x26524e1c0c7022d) (w 0x1e6c09381ab0666 0x26ac3f785d30aba 0x49e4d589bb0aae 0x9c416380eb129d))) (q (q (w 0x4b409f45d384da 0x49e2ad8126929f 0x265612e854d0b0d 0x17762ee86350df6) (w 0x181a4d5c65705e1 0x240c12e46078dde 0x125a481c1110c06 0x1e4a441c4051106)) (q (w 0x168a4ddc78308ba 0x18e44ca49c585c6 0x22bc24c49958e02 0x271e03280a4915f) (w 0x15b24e4c131027d 0x49c3c889cb8512 0x5f43e149cd8aae 0x1a64356864512ee)))))) (q (q (q (q (q (w 0x1ac43449cf936e 0x246408f81250f22 0x1fec2d68829139e 0x1fbc4e6856b068a) (w 0x6ac47285570ab6 0x14418d83330326 0x5a408f4869824e 0x3ac4e7c919139b)) (q (w 0x64c0d589a713a3 0x924028831b0666 0x1e0a4e9c56b07c2 0x273c092892f00d6) (w 0x64c4e9891902d2 0x15ac09380510636 0x21d403b81ba925f 0x1a442e980eb043a))) (q (q (w 0x1be437e87070c7e 0xccc0c981ab0df6 0x4922e9c17300a2 0xc0c0dd89190386) (w 0x174c4a2829d128e 0x255c3d982c702e6 0xccc0c981ab11ea 0x15ac24680510636)) (q (w 0x1fc422e856f0492 0x49c497855b0fc6 0x96a0e1c34510d2 0x9244a545d39162) (w 0xd9c44586a08d23 0x271a234c4690df7 0x87404b488b80f2 0x23d603b8124812f)))) (q (q (q (w 0x24be0b489198512 0x9d44a2c9730805 0x70e2d681c284eb 0x21a419986951361) (w 0xd143ce855b0f36 0x15740e186890386 0x1a264e581ba8387 0x70c09380510326)) (q (w 0x252e2ad8780928f 0x157444386910ef1 0x6dc4a584330356 0x21a409381c3128e) (w 0x86c0db859d0f26 0x49e26f81c3128e 0x1a220e1c9150ad9 0x64c0e1859d0436))) (q (q (w 0x227412e41c380a2 0xbd446982728d13 0x21a623d859a8d23 0x264c3cf491589be) (w 0x115448a87390fe6 0x157419981ab0b36 0x137c12a84df024e 0xf844d487ac84ab)) (q (w 0x1ff42ad87f10aba 0x6ac3a38333068a 0x70e26f81c304aa 0x1fc212ac4750939) (w 0x18cc41d89158ab6 0x3d4138863d0e0e 0xa9c0d583450ffa 0x16e441485c70f8a))))) (q (q (q (q (w 0x9240e181271012 0x26a64e88270928f 0x6ac31a86fd0c7e 0x924028831b0326) (w 0x1ff41f089a6938f 0x47c03580eb125a 0x97405f817f024a 0x1fc43c98249138e)) (q (w 0x251c3a3855b0ad6 0xccc0c981ab054e 0x20a42e387c50636 0x70c09388090b72) (w 0x24b42ae87ac925b 0x97405f892e925b 0x18f44d449478c66 0x64c0d589470e0e))) (q (q (w 0x1e14028831b0492 0x15743cf82a70ad6 0x16bc40385b10f6e 0x49c0e1892d0b4a) (w 0x168c24387f28ad7 0x25ac13882c701ea 0x20ec31a86fd0c7e 0xa9c124856b0e72)) (q (w 0x156c2ae87e50f3e 0x16bc2d888070f6e 0x6ac0e1892d0b4a 0x16620e1c12709be) (w 0x2aa2b5c4d70a92 0x1bb43854599811a 0x18f623584088c6b 0x21ee419887b07e1)))) (q (q (q (w 0xac615882bb03c5 0x161a496c47b0b3d 0x226c20148e191c2 0x145428b88ea928f) (w 0x271e2a784da9353 0x154435686c709b5 0x1a6620182750d32 0x11244e7c3cf0949)) (q (w 0xfd44cf858893a3 0x12f22c4c31f09fe 0x18d4361468b8d16 0x1b0e43c87048c6b) (w 0xc1c186823f05b1 0x1b1636f86c48e0b 0x128a43cc4750945 0x12924e9c3cb08e2))) (q (q (w 0x1b44a649d58896 0x48c012811e93af 0x27662e1856c804b 0x136a4e3c9c70805) (w 0x11c27349db8666 0x277e1ec854493bb 0x2aa173c2e70005 0xf642a349e18116)) (q (w 0x279625384d893c7 0x197a4f3c4730819 0xf641ae465f8cc2 0x21ee1f0887a93d3) (w 0x27ae13782c70b3d 0x258c33249ed8a9a 0x167a4b1c32506ce 0xb8c2cf4895912a)))))))) (q (q (q (q (q (q (q (w 0xeec42849ef83c6 0x12e02580968777 0xd4204bc4fb0a5d 0xc6419843518636) (w 0x6ee0c981ba8663 0x14420dec1930379 0x6440d4451189f2 0x14be0c9886a8353)) (q (w 0x1412428c4fb1241 0x13c4281450589e2 0x6ce0c581b28a07 0xcea192c3110649) (w 0xc4c19e433b8626 0x66e0c4819a867b 0xc8a28fc4f30a3d 0x13cc28d43238622))) (q (q (w 0x1476279851c8a37 0x672254c4f50951 0x424461419d8312 0x230e031891e90d7) (w 0x24920bdc17b1115 0x10dc2c4488b8632 0x247e27989a88b13 0xa427c189109d)) (q (w 0x173c00145d78bae 0xe2ea80028b9f 0x2d22eac5f50169 0x186c0ec40b58bee) (w 0x17de30e81d88beb 0x84a0ecc62103b1 0x192414a42138c4e 0xa5632582948c37)))) (q (q (q (w 0xd9a30ec67106cd 0x19dc1b346218ce6 0x192633c83668c4f 0x107a1b3c67b06cd) (w 0x1ac4254441f8d3a 0x12a635984a88c97 0x1552338c6e30aa9 0x1ba42aa46738dca)) (q (w 0x155637385548cef 0x15ea33cc6f30af5 0x1bd42bd467b8dee 0x84e38382128af7) (w 0x175230dc7070c35 0x1bf414a45d58dfa 0x107e37e841e852b 0x17c2338c6fd0ce1))) (q (q (w 0x1bb433945f18dbe 0x180e35686028ce7 0x2d22f9c6610be5 0x1bbc2fa40b58cc2) (w 0x1876377861c8beb 0x17da2e7c6f10b9d 0x1bc431045f78de2 0x192e378864a8c43)) (q (w 0x184a2f4c6eb0bd1 0x1bac33246138dd6 0x1996375866c8cc3 0x199a336c6eb0d99) (w 0x1b6400146678db2 0x76636c81d88007 0x17b2313c6d90c4d 0x1a8c30745ed8d46))))) (q (q (q (q (w 0x19a635186688c1f 0x19222ebc6a30bad 0x194c2f746498d46 0x185632986148bdf) (w 0x18c22f5c6530bd5 0xc6400a46318ca6 0x194e3ab80148633 0x52187c30f0029)) (q (w 0xdac00a431b8636 0xdd61ba801486d7 0x5234ec77f0029 0x1ec400a46a38f92) (w 0x1ac63ee80148d5b 0x52359c7e10029 0x1ccc00a46cd8f9a 0x1b7e3e880148db3))) (q (q (w 0x52371c7990029 0x4c1bc40158e3a 0x1b963ad83788027 0xde2005c00b06f1) (w 0x1dac372400f801e 0x194e0c3865286f3 0x12a2187c759061d 0x63c32544a9831e)) (q (w 0x192e3a5869c831f 0x1ab234ec75f0d45 0x1dcc35846a38ea6 0x1ac63bb86b28d5b) (w 0x1b62359c7630d99 0x1d9c36f46cd8e52 0x1b7e3a786e28db3 0x1f6200ac7150029)))) (q (q (q (w 0x206c005800f0026 0x1b96323826e8dc7 0x7d40d446e78e22 0x1ba60dc88c3039e) (w 0x160a375c85b1065 0x20dc42484bf0a92 0xf941f189588ddb 0x1bc64d183f68ddf)) (q (w 0x23fc44f891b04b9 0x177e40585de8de7 0xc0a37ac0ed0ba1 0x116448b46f7858e) (w 0x18ee127863a8dfb 0x2f2383c47f12cd 0x35c0968715820e 0x1cce44684948e3b))) (q (q (w 0x1d5e21584590dfa 0x3b43adc25104dd 0x1dae21583ee8ebf 0x1dce21584590929) (w 0xfc23bbc4b50ce1 0x1a9444f886505be 0x1f6216fc4950d4e 0xb842cf477f81ae)) (q (w 0x1ec62d584870f33 0x20f23e4c16b0e35 0x11fc37147cd867e 0x4c35147d1890a) (w 0x9b23eec00b001e 0x3c35847e18a9a 0x2b2405c8230016 0x278241ec07900d2)))))) (q (q (q (q (q (w 0xb84184405d80ba 0x246e1e480ac922f 0x104237ac0f10de9 0x219442c44118212) (w 0x216635786a50c8e 0xab2490c4330931 0x76432842ad8c9a 0x160a16bc29105ae)) (q (w 0x424484464d89ee 0x2426242840a8ca3 0x1f62492c5730b0d 0x1f624b3c83d00ba) (w 0x164a4d4c1070212 0xfba4f0c2070412 0x27824f8c3150622 0x1f8610382050fc2))) (q (q (w 0x18a248bc5b5122d 0x187433e49f38bea 0xd14204461d8786 0x27d62d3859a8cfb) (w 0x9ca318c63106cd 0x19324fbc207040a 0x7a42c5464d89e2 0x13fc18f85d893f3)) (q (w 0x249615089248bb3 0x136a4fdc16d122d 0x8144f249fd807e 0x32408b49ff8412) (w 0xfdc18f86ee9403 0x135a501c9f107e2 0x27f2502c3a50752 0x174431649fd807a)))) (q (q (q (w 0x281e2a8826e8c5b 0xd8e1b283630785 0xd9627b84f30b21 0x1382504c3890979) (w 0x28362908a0b868a 0x1642507c3dd06b1 0x284622f84970746 0x15fe2bf84b310fd)) (q (w 0xc624adc95b0b09 0x7ac4fc4a138066 0x284e0c88a1293f3 0x164a3eec7bf0fb9) (w 0x20f41984a158aee 0x2866009831a942f 0x140a3ccc5b50f31 0x147250dc6490da6))) (q (q (w 0x3c3594a1d8dba 0x1fde3fb80130016 0xd5a4b3c16b12cd 0x10c37183d1064e) (w 0x1f34204840f08fa 0xf8c1f74a1f868e 0x26b64d681169443 0x288e22884410dc5)) (q (w 0x28964d487d10815 0x2104432899704dd 0x2b40a580a6932f 0x289e1a2835c814f) (w 0x28a61e383d10dc5 0x20c24a4c94912f1 0xe8424a47338e66 0x28b62b7895e9457))))) (q (q (q (q (w 0x16b4517c5210b35 0x117c22c86489463 0x45442182729467 0x117c22c86749087) (w 0x148c1a084e888b3 0x1dae1f1876a946b 0x202e41180131015 0x165a51bc4870fe1)) (q (w 0x121c3ef4a398e22 0x11fc24287dc9477 0x28fe2198494947b 0x78a520c3c10931) (w 0x2862521c23f046e 0x9ba1a3c33f068e 0xd7a50cc6551082 0x12142044a458656))) (q (q (w 0xcc41ad4a47867e 0xb3c4cb4a4991fa 0x138410f81ba932f 0x216424b41bb89ce) (w 0xa41aa421f81d6 0xcc41aa402986ba 0xb3c4cb88ca9497 0x293642082729197)) (q (w 0x228624a88a107e1 0xd5a527c8ad0929 0x1a6034832b07a6 0x1642195c89f1349) (w 0x26321abc495111a 0xb942ce488d8a4e 0x12dc1f749a58a52 0xb344ff82f494a3)))) (q (q (q (w 0x294e4f887c693ff 0x271411e823503c5 0x281424b4a558a82 0x29562908a54940b) (w 0x140c19286690da5 0x1aec48683ee8a07 0x13fc18f88348cd3 0x126235dc849113e)) (q (w 0x27cc11748359456 0x280602b8a0093e7 0x28ae16681af04d9 0x175c37a81b104e1) (w 0xcea52bc6230c3e 0x135a19dc4d70362 0x281426bc3a3073e 0x296611682f6940b))) (q (q (w 0xcde19b81b109b5 0x138252dc47d0811 0x3241fb4a5d8a42 0x70c2714a5f8642) (w 0x16120e1c58f09c2 0x17142b64a61854e 0x29961e284a294c7 0x19c43844a6788f2)) (q (w 0x29ae1d8835094d3 0x29b603680e10249 0x29be07e81010c95 0x29c64b8870f0b25) (w 0x10024eec04513b9 0x1002539c6a5107e 0x29cc24a4a758a96 0x15bc4ae870894e7))))))) (q (q (q (q (q (q (w 0x29e6046815494ef 0x15b253dc83f1065 0x4040914a7d8b5a 0x2a0607e864a94ff) (w 0x2a0e08f80430249 0x2a164af854b14e5 0xc92543c5b511e5 0x162a331c5cb0cc6)) (q (w 0x36c325484b9096 0x49c2714a8981a6 0x35c3254a8b89c2 0x13f41de8542951b) (w 0x25b64b68494951f 0x167a44dc89b09b5 0x29ec2fe4a918b62 0x18d631a859294f7))) (q (q (w 0x20ca549c68b07e5 0x3945464a9588aa 0x115c1f38a72951b 0x27e417b4a97885a) (w 0x6bc31d49f98552 0x18ee139826f0ebe 0xfc254cc3d90945 0x9b220dc4170836)) (q (w 0x100a54dc18b031a 0x9dc46d4a9d81ea 0x2a7e144877c91b7 0x19c2550c24904b9) (w 0x171c24f4aa38ade 0x2a9e142877c954b 0x9fc3be4aa98f5e 0x1bc637881109557)))) (q (q (q (w 0x2532556c1851549 0x10cc4f84aaf80d6 0x2ac60b2811093e3 0x216a559c1830f5d) (w 0x127a55ac45d059e 0xc4c54e4ab782ea 0x241412e4ab9862a 0x1684112815c9577)) (q (w 0x2af641f8964844b 0x126a55fc0e1061d 0xcb41fc4ac187b2 0xf7c25040e781ce) (w 0xb3c43f894287bf 0x57c2d987df0ade 0xc5c18a849d0936 0x25ea4a1c2a70492))) (q (q (w 0xc5412482a710fe 0x1dc3be497b862e 0xc5418984029587 0x2a8e1248aa2958b) (w 0x2b1e009800b061d 0x16cc48e4ac98796 0x2b360b9811e9597 0x2b22567c0770241)) (q (w 0x2e455f4ac987aa 0x2b4623d85a0957f 0x2b4e29384890b41 0x672525c0291495) (w 0xf6424e4ad58c26 0x1a6a56bc47502de 0x117442d4ad98dca 0xc5418980f512ca))))) (q (q (q (q (w 0x2b762ab87d695b7 0x1df256fc5e30d79 0x5cc1834ae19112 0x10341d8840e95c7) (w 0xa1c0c2811e95cb 0x2ba60b8893a95cf 0x21fa575c55b0fad 0x15743cb4aed8492)) (q (w 0xbc2578c24915df 0x2bd61538af39432 0x21fa57bca470f95 0xc5c18a856f15e2) (w 0x2252578c6850fb6 0x249a3acc7d50eb2 0x1d64287877d07a2 0xc3c005812f0b5a))) (q (q (w 0x2bc43ef840d0176 0x1f3c4f887cb0faa 0x28ea3acc7c70fb6 0x1f3c4f8875915e2) (w 0x1d663e587db0f8e 0x1d6244ac34511f9 0x2bac3eb813115ee 0x2b0c398475995ba)) (q (w 0x27c4342883f1572 0x16b454f856c924f 0x249c489877c9587 0x2b140758ab90e62) (w 0x1f6c4f88685107e 0x1f3c57587c70eb2 0x2b223accadd0fae 0x299c00549138faa)))) (q (q (q (w 0xe343ea812d061e 0x16bc0ba891d093e 0x94187491d88f6 0x1ebc57382870172) (w 0xffc4b8870f118e 0x11d40ba814f0f96 0x9618a831308aa 0x25ec21489131285)) (q (w 0x15bc14087970173 0x2e62b780b8829f 0x47c05d8a6d061d 0x2e43cb8abf02ea) (w 0x1a120a7c025029e 0x1574529879715da 0x1ebc556855b0852 0x1f7c2b78025029e))) (q (q (w 0x1f6c18b8315123a 0x53e2e3856c804b 0x29a4463430f850e 0x11ec3ef89138ade) (w 0x92418b831508aa 0x1f5c0988024923b 0x101a012c75915ba 0x2474577440781ea)) (q (w 0x15b42e387af124f 0x2ab44938aa8955b 0xc541898406924f 0x2ab623a87ca880f) (w 0x9242aa8971080e 0x11542b78317062a 0xc541248554957f 0x1f5a2aac56f062e)))))) (q (q (q (q (q (w 0x171c5704ac58aba 0x2b143cb80b90f5e 0x1f6c3eb8131124e 0x167a05cc75915ba) (w 0x5364f38473029a 0x5343e588911571 0xc542ad87c70196 0x16bc01287310622)) (q (w 0x1f5c3ac80b90fbe 0x963eb855d0f2e 0x1e5a05cc1770945 0xa9c41d414d84f6) (w 0xa9c2d887ae82ef 0x178c2aa883b0fbe 0x32c1f9868f121a 0x1cc213dc311062a))) (q (q (w 0x244c51d4759953e 0x115418b83150492 0x103a448c41115de 0xa1c0b98123008e) (w 0x9ec3cb4913820a 0x15b42ad855d0f8e 0x1ebc4898731154e 0x91c0e6427b9122)) (q (w 0x9ec2ab87da9123 0x134207427b804a 0x249e08484129227 0x156c2ac89dd1491) (w 0xfca51dc0050692 0x2a9e18883150196 0x250a44cc8990ef9 0x24744bd842907b2)))) (q (q (q (w 0x250e2b788990f2e 0x250e4a18ae10f5d 0x9bc32289711571 0x1df4144873101ea) (w 0x22643cb8249059e 0x1f2c3e785c30ada 0x108c552489984f6 0x299c4e8800f084a)) (q (w 0x22643d7442382f2 0x1f544a187db0846 0x9601287cf0b86 0x11ec49681491531) (w 0x1f3c2e180250fbe 0x2ae45618730804b 0x1f1c4f88685107e 0x5343d741498ab6))) (q (q (w 0x2b6c4b882cf0aaa 0x1d6418a8313153a 0x5340a487de829b 0x1f2c2ab87db0ada) (w 0x231a0a4c02504f6 0x1f7c3d7814d88ba 0x25944aa85ad0b8a 0x16b42db87df0fb6)) (q (w 0x940a483150626 0xc0a012c27b0f96 0xf1c1af414985b2 0x943eb427b8662) (w 0x108e049815c804b 0x10422aac2490ce1 0xae409f475988ea 0x10a405f87970306))))) (q (q (q (q (w 0xc5452983f3154e 0x2b1a44cc7c70622 0x150a4a1c7d5001e 0x11e424e4543842e) (w 0x27c655d83f292ab 0x294e23c846f1285 0xd724bdc56f12f5 0xd142744aa580ee)) (q (w 0x2ae60ba849c954f 0x170c55dc1750949 0x3d456c4ac38896 0xb3c5568249080e) (w 0x1154398847b0fbe 0x112424d84a51566 0x11263eb85c31586 0x1a4c44f855b1131))) (q (q (w 0x1f7c23987cb080e 0x1f5c0128455157e 0x126c48e87af0fb6 0x170c22487db0896) (w 0x101e3eb8ac30e62 0x1272224c16f0949 0x2bba3e5c44b02de 0x9ba203c7d7080e)) (q (w 0x24761248899859e 0x11ec05c4aad81ea 0x1f7e4bd87de8173 0x9742ab82a70fb5) (w 0x32c1fa868f0bc6 0xa143d7855b0f8e 0xc4418a87310efa 0x1e5c12484290fae)))) (q (q (q (w 0x126c2518aab02fe 0x15b43eb840714a6 0xc463eb85c30fae 0x941fac43d084d) (w 0xf144a1402588de 0xc441e78311004a 0xc46153825a804b 0x101e0ca88ff04b5)) (q (w 0x139a4a1c6471471 0x25ee1a281bb1226 0x1eba447c88f0b2d 0x1f7e2e285ad0fbe) (w 0x15b454f85e10e61 0x943e784330fbe 0x15743cb85570fb6 0x10cc3ef856d1552))) (q (q (w 0x943e785570fb6 0x1f1a012c55d0f2e 0x2b2012c0250ab6 0x44a398c3d700fa) (w 0xf1c2a247df9346 0x2692529c52b1473 0x1d544f94a9f8b4e 0x943eb47558fa6)) (q (w 0x1f4e23f840c804b 0xd7a4f9c3d906bd 0x48a554c3d900ee 0xa9c1784aab80ee) (w 0xa41c983309567 0x32c4294abf86aa 0xda41e5888c9587 0x2174138488d8b66))))))))) (q (q (q (q (q (q (q (q (w 0x2c009869c958b 0x2502563c7eb001e 0x36c34e4ac985c6 0x12444ab4adb81a6) (w 0xb3c2b78933127e 0x235e11888d68923 0xd7c1d9804706a1 0x105c1b34add86aa)) (q (w 0x148427443898712 0x74c10a81ce89d3 0x10cc2b7835695c3 0xafc2df858c86af) (w 0x31406682e695cf 0x2bb6219868695d7 0x2c00780130d99 0x21741374aef8e82))) (q (q (w 0x2bc641f884101ea 0x23e257bc29703c5 0x2b5430f4af98202 0x96c0f8858a95ab) (w 0x2bee42488ff0556 0x24aa57ec39f0679 0xc4257fc2cf08ba 0x1d22188c189031a)) (q (w 0xc341838217133a 0x61e3b48187053a 0x1d223b4c6490af5 0x10c07e865300d6) (w 0x2b340b981250ca7 0x22c4188499d850e 0x1d22458c74d054e 0x1dc3a44acd8512)))) (q (q (q (w 0x2c0605f8acd0242 0x1d3414081690249 0x1dd42d287710622 0x23fc4ce875115fe) (w 0x1c4432289710c7e 0x6340c582710c8e 0xc44140874c9607 0x16e40ba8771024a)) (q (w 0x18fc47f8b030eca 0x62c081876104e2 0x3ac4ce8751031a 0x293c31c42818ca6) (w 0x2c022dcc3110866 0x21ea140c0bf0502 0x251c26d46538852 0x22fe45f840089b7))) (q (q (w 0x9c246dc17911b5 0x2644200494781ea 0x2676290859c9323 0xb3c527c6410b25) (w 0x6340c589469603 0x15bc22e8590928f 0x218621988609607 0x1db20a4c1730291)) (q (w 0xc443a64b058aba 0xa145314b07960a 0x1d443a4876d1613 0x28e2583c8ff160e) (w 0x18fc4a34a398a4e 0x2b343b64b07960e 0x156c3b64acd8e4e 0xef456e4b0b8eba))))) (q (q (q (q (w 0xc7429084550926 0x22b41f7859d0b3e 0x1dd431c8281121a 0xa9c4bb83110fea) (w 0xa1c54d8751058e 0x1d341fd818d0316 0x2c2c21983e1160a 0x70e29081c28feb)) (q (w 0x16b43a889770ee9 0x2c143a6818b0b8a 0x2a6c3fa856c9537 0x2c2e163892c8feb) (w 0x1d444bb896b0eea 0x2a6c3fa8765061e 0x1db4582874d0316 0xa1c0be8186861f))) (q (q (w 0x96c18882810ea2 0x1d340c4818d04be 0xc3c31f88ff160a 0x22744a341878eda) (w 0x2c143a681890dc2 0x61c5838726861f 0x16f40bf88de830f 0x46a4a3c44d0feb)) (q (w 0xc3c5664a9b80ee 0x1c9a187c76d0ada 0x6344d9825f0502 0x626582874d0312) (w 0x636319884112ed 0x2c143a6818b0312 0x16ec2d287510eea 0x61c3b8876d061e)))) (q (q (q (w 0x6242b0875c8313 0x2b8a0c3c1870ee2 0x1dc08e41898506 0xc3e1d684a48503) (w 0x28441cf854b12c9 0x169658288b08a97 0x115423985b90ec9 0x1d842d282c70b3e)) (q (w 0x1d342ad875d030e 0x16962ab8771160a 0x279c2cf80eb1371 0x61c3b0818b08e6) (w 0x59447b87268b73 0x21042dc87650b4a 0x2c143a683110c66 0x155c3b881870ec2))) (q (q (w 0x24f425241878b5a 0x63418845a593c6 0x1dd4582874d0316 0x61e2ab8771030e) (w 0x61e0c38b090ea1 0x1d220c5c33306b5 0x10cc2ef4187830e 0xc4608189cc831b)) (q (w 0x22ca0c3c1870ed9 0xebc04b45b981fe 0x1c9e29f85470b77 0x12a23a4c2bf1201) (w 0xc5c0c744a9862e 0xc5e2d3899c831f 0xe223a4c5bf0e91 0x10dc35d438989e2)))))) (q (q (q (q (q (w 0xdce1b9888c8d77 0x1ba603180050dd1 0x29222ecc4370bb1 0x1c8a3a6c35b0062) (w 0x1f623a8c78f00ea 0x5023aec78f00c6 0xd9a1cac391072a 0x97a3b0c42b0862)) (q (w 0x61c33147658332 0x1db648282628cc7 0x15b23b8c0f510f5 0x20fc56247758b6e) (w 0x2b7c260488d9082 0xf6425048b184be 0x24f653d8110920b 0x61c11787550c59))) (q (q (w 0x3bc19a89588c5b 0x1d560c3883307fe 0x119e31086a108cd 0x227c21b863707dd) (w 0x17e406746379092 0x168a067c1870b96 0xa9c248452d8a5a 0xc3c24f44918492)) (q (w 0x3dc07c80ce861f 0x112c25046a181ea 0xaa42c3495987aa 0x26ce0b08a58933b) (w 0xb3c1248a1905dd 0x8840ff8af69373 0x56446e813d027e 0x9b401e80fa83ff)))) (q (q (q (w 0x41c20640fb84de 0x18f246ec4750443 0x19bc19e463d868a 0x118423188ea939b) (w 0xdfc24a49e7830e 0x61c48f437f892e 0x172e0c385ca923f 0x173a001c1870005)) (q (w 0x61c37745cf830e 0xb9e0c382e68ddf 0x175a2e8c1870ba1 0x61c31145d7830e) (w 0x18960c386248c47 0x17d230fc1870c3d 0x61c2fb45f5830e 0x7660c381d88bef))) (q (q (w 0x23aa501c1871405 0x61c16b48eb830e 0x1bd60c386f485af 0x18ea508c18714ad) (w 0x61c575463b830e 0x61e0c38ad49433 0x1f6252bc0d30fb1 0x6ca52cc0d301b6)) (q (w 0x133c53dc5d70c32 0x2b362eb8622958b 0x2b5630e822d11d5 0x179a56fc0cb1305) (w 0x1da22f3c0590b96 0x227c3388a030832 0x115c21588a08ed3 0x2bae07a893c95c7))))) (q (q (q (q (w 0x4c005800f0db1 0xf4429e4af79006 0xb9c1b34b058a16 0x2c401f839f160f) (w 0x20cc2498021063e 0x22b41f883ef07fe 0x1c2c387889f12a6 0x2c3622e83e10e12)) (q (w 0x145c16a8a4f12d5 0x9c0e54a4f835e 0x7c427402783a2 0x1312427c25b04ba) (w 0xd3c273425984b2 0x2c40674b0f8372 0x116c22b8674819f 0x2c4e104851c9623))) (q (q (w 0x2c5612480f504dd 0xcf258bc2450f19 0x249a58cc6750cca 0x8340d9434f869e) (w 0x2c6e069811e924f 0x2c7609180b70249 0x223258fc91f0b25 0x3d42024b2181ea)) (q (w 0x273617389cc9647 0x2c9613885531539 0x46a593c3e90ce1 0x843504b2981b6) (w 0x3d44654b2b87de 0x1012465c45d02ca 0x206a596c45d156a 0x2cbe27d88031516)))) (q (q (q (w 0x206c27181c113b1 0x2cbe597878d09f6 0x9f403b80dd0235 0x2cc600f819a84fb) (w 0x2cce0f681f3097d 0x2fc0af8153027d 0x114c21985df092a 0x12341bb836f0fd6)) (q (w 0x156c22a881f054e 0xa9c177865d115a 0x166c3d382c5058e 0x13ec0ef855d0b3a) (w 0x2c5c3df822903c2 0x206c2d68557103e 0x200c2d7886882a7 0x54e40d84fb02a6))) (q (q (w 0x77e14f82a50c49 0x28420f0c5c31005 0xa243ba42c58eca 0x145450c838886df) (w 0x9742c289790362 0x21244b58593118a 0x195c420886511fe 0xb3c12482ef0caa)) (q (w 0x207c3d382a70ade 0x8a43ea85570aba 0x2cbc4098b170f7e 0x208c40d855b0fd6) (w 0x10cc2f0415382a6 0xce407c89c686ef 0x200e0b282f48fab 0x25a2409c0511225))))))) (q (q (q (q (q (q (w 0x782411c65f0452 0x14fa434c7eb06ee 0x54e27c84fb02a6 0x16dc0a944f98b8a) (w 0x2174373859689f7 0x117407a82cf156a 0x2fc497878c918b 0x13e43df82a70bbe)) (q (w 0x1fac3d384fb103e 0x156c3f584330ab6 0x78427d881f0aba 0x6ac4bb41e182a6) (w 0x217426a89568f1b 0x231422e8ab5165a 0x1e9a3f5c0f5059e 0x54c2ae855b10d2))) (q (q (w 0x13ec40f84f90f7e 0x1b9a0a9c1e10e82 0x231c0f0c85b10ba 0x2c8a27cc2cf01ea) (w 0x111c12a44fb88ba 0x1d062178a208dcf 0x18923d3c46306cd 0x10dc2c147bf841a)) (q (w 0x15c420b8582903f 0x3bc07982e690d3 0x244e21888ea81df 0x1dc24e3c1651565) (w 0x1a7c21c4a218196 0xe941c18b178c4e 0xec01c8b249647 0x66c2624b2581ea)))) (q (q (q (w 0x6cc2fb8616898b 0xb441658622965b 0x2cbe1f086368597 0x136257cc05b15f1) (w 0x1ac5944b358a92 0x290621a8a409653 0x1f5259bc0f90ba1 0xc2fd47d58362)) (q (w 0x3342e8400381f6 0x54e0a9881a81f7 0x3bc17383390805 0xc7c50483ee8bf7) (w 0x1660b080589037 0x2ac1da808b06a1 0x2bf41ff43b586b2 0x2ce628085849413))) (q (q (w 0x1f7259dc0251399 0x164a59ec43d0896 0xe0c3314b3f859e 0xe9400e89628cc7) (w 0x20cc20d84030226 0xf841f883f30706 0x7660ec864e8837 0x2cbc1b3464f855e)) (q (w 0x2d0623084630ade 0x2d0e152819704c5 0x2ce202cc03b00b1 0x16cc4824b398552) (w 0x13dc27a887e968b 0x2d262ba8366968f 0xe9e2cb8595074e 0x2d2e2bb82910b29))))) (q (q (q (q (w 0x10e434f86670649 0x10bc33a43258706 0x15e443f4439886e 0x198c1f945798c3e) (w 0xa4c33d466387e2 0x83c04442938832 0x83e13c82688113 0xb6a20cc0f70eb5)) (q (w 0x54c0f142db82a6 0x199e0a9888a83c7 0x266a16cc15305b1 0x54c1c7467b82a6) (w 0xade0a982b6871f 0xac215ac1530569 0x54c4c642b182a6 0x1c160a987048d3f))) (q (q (w 0x2a3adc15313dd 0x54c007400b82a6 0x4e0a98012801f 0x290a445c15314a9) (w 0x54c1a3498d82a6 0x235e0a988d6868f 0x5220ffc15303fd 0x93c43f414982a6)) (q (w 0x944b141538ae6 0x258e00586de90ff 0xab24cdc2cd0c45 0xf1440542ad8bea) (w 0x5b43e4480b879e 0xae42e487048f93 0x236e15c88da93df 0x290e0e982350569)))) (q (q (q (w 0x16844fd85290561 0x27ee17085b5048a 0x258e009800f12c5 0xc1c186823b05b5) (w 0x2d3657d884e94ab 0x131e0d18509098d 0x2d3e16c88d70605 0x2d4600580130c95)) (q (w 0xacc16d88d70615 0xace2d58a55057a 0xa0c0a481a303a5 0xaf64d2875a8347) (w 0x162a16dc2e503c5 0xa9c2c3430b854e 0xbba2d5c7450e5a 0x213e12d884f03ce))) (q (q (w 0x9c416684d30365 0x188a269c3fd04de 0x1e7a52ac29f054a 0x27a25a9c7390196) (w 0xb941124b5580ee 0x2d5e0b784a0844b 0x62e075818b0805 0x1632296c2e50a59)) (q (w 0x5bc5a2458d856e 0x23d606e88f496b3 0x119a5adc24703a1 0x2d7620b8433086e) (w 0x1b625afc0550229 0x78a5b0c0d301b6 0x7345b1c235047a 0x2d9e09781e296cb)))))) (q (q (q (q (q (w 0x23d2159c1730565 0x1dc46848f582fe 0xec41d9859a91a3 0x14a42c64b6986a2) (w 0x2d8c51c45338a66 0x9f60b4827c8b1b 0xada5b5c3dd0e31 0x1f405681450466)) (q (w 0xcc41da4b6d87a6 0x4b40ff4b6f907a 0x107e2b8841e83ff 0x96a5b8c3210ba1) (w 0x2d425b9c2a5032e 0x2a0c5404b51801e 0xd9a536c11f14da 0x1dcc1bf80ef073e))) (q (q (w 0x117408780c9092e 0x1240ac410f8626 0x4bc5a7404982b6 0xe7c16c8048873f) (w 0x2a061cf813e8093 0xc0c1cc82430109 0xe7c16c8a810276 0x236e2e488da9503)) (q (w 0xb620ffc0fd03fd 0x6260c4830d0476 0xc3606180c905cd 0x21ca0ffc01103fd) (w 0x129c40d487380ee 0x6a25a7c837113e 0x7f641e80ad03fa 0xbba0f8c1f104b5)))) (q (q (q (w 0xbba589c5931626 0x249c2cb4b7593c2 0xb541d3492792d6 0x7b417385d10c3e) (w 0x9741c18b4b0046 0x9412483f304be 0x2de611882b096ef 0x22b4419810f07fd)) (q (w 0xab2087c3e112e2 0xa4410881f383e6 0x20c445b85870b06 0x42a156c56f0866) (w 0x9a40e780b70086 0xad411a81ca916f 0x742132c76f04ca 0x2ec5bdcb630eba))) (q (q (w 0x2d6a5bec76f025e 0xe640428b7f80ea 0x2df65be813b027e 0x20bc45b819f04ce) (w 0x99647a816f04ca 0x6f410e821b02b5 0x164c199851309c2 0x2ec4b887110806)) (q (w 0x9cc08586450c8e 0x115413281ab009a 0x23d40b7874309f2 0x3ac2b783fb07c2) (w 0x4043ec40bb859e 0x99c540426581fa 0x22de15c882f033e 0x235c16c839f0535))))) (q (q (q (q (w 0x1d7402681c90476 0x20bc13480b70216 0x1dbc15c88f5116e 0x123405d87c110fa) (w 0x231c15640bb87f6 0x1a4c4b888490e1e 0xbc20e4c45d1066 0x14c3a88161137a)) (q (w 0xa7415a823503a2 0xe54198429b8ede 0x20bc4788a80855b 0x2ec40243958572) (w 0x138a05dc0eb0392 0x10f437148b78a4a 0x87410d815c91af 0x86e3b782b50536))) (q (q (w 0x1dbc097812d16f5 0x73c06b875c91e3 0x1b8a4dec82f04d2 0x1f641cc843d0126) (w 0x99c05e813b027e 0x23c40ab809382de 0x86c4de882f02de 0x1d0c07a84f908aa)) (q (w 0x55e167816f11ea 0xc341288b7107e5 0xf8425383390ce2 0x24c1344267913e) (w 0xa643ec80d7025a 0x99c40a81b70372 0x2d044b886750806 0x9cc31f86450bb2)))) (q (q (q (w 0x86c41781570356 0x13e422a846108c6 0x5bc47a874301ea 0x15bc2c7802507c2) (w 0x2b3a049c2cf05d2 0x72407a874301ba 0x24e05d8093100a 0x3d40e488db1009)) (q (w 0x5b41ca80dd0e86 0x24e04987c10ede 0x2d144ac837311ad 0x2b240f140bb8b66) (w 0x5bc23d80ba82af 0x209c2be84ab0437 0x268c42942678126 0xd6a14cc3e107e6))) (q (q (w 0xa643ae8051063a 0x26f405f80d7037a 0xe56417874304d2 0x20ba1ccc2430e45) (w 0x1dc13281a51486 0x27e447548db8ede 0xb2442485d90cba 0x210c478c5ff0c06)) (q (w 0x72c02981ab022a 0x210e11a820315c2 0x6ac199889b1539 0xa6a47ac1d11492) (w 0x14c0df811511e2 0x8d442181a511ea 0x80c25583e107d6 0x2054253876f056a)))))))) (q (q (q (q (q (q (q (w 0x2a5c3b782b50a5a 0x594539845b08aa 0x1d7214dc43307c2 0x8f413481d3016e) (w 0x52c5be48f1833e 0x1d740df80b7044e 0x210c40a84a711ea 0xb942968529046a)) (q (w 0xf841f588f102ae 0x20bc07584ab0ede 0x2a5c22a845b0536 0x236c3a1816514e6) (w 0x3ac402843307c2 0x8ec11881568297 0xae4170816d0606 0x940a581bf8f82))) (q (q (w 0x230c3bf414b8ede 0x67c11e8269072a 0x8c6417876f02ae 0x35c05ec12d0179) (w 0x8d40da81d0872b 0xe543ec875d0462 0x3d40b2829b105e 0x2014012827d0e86)) (q (w 0x1dbc13381bf0296 0xbca049c093104e 0x54c47582cd0456 0x1c8c35786a50cbe) (w 0x52e1de83dd0932 0x1b8a0dfc31f162d 0x2ad441942318902 0x24c437426788ba)))) (q (q (q (w 0x180c4b8841a8127 0x9f631f8645113e 0x24e04985671019 0x231a14dc55f1019) (w 0xad40ab42f390ce 0xd9c3ea82e6872b 0x17c356477f9056 0xad4134482f80d6)) (q (w 0x1744588484381ba 0x9ee1b4827a90cf 0x1302049c55d0125 0x19cc37f46698cd2) (w 0x230e585826e8ce7 0x1b9634785510dc9 0x2a7446dc0411399 0x1ad4323883f04e6))) (q (q (w 0x9ba35ec0f50d7a 0x16454e48f18c7e 0x180c4b881110226 0x6c434c405981ea) (w 0x29a450a46998672 0x1d7a47ac577049e 0x268e17380590c8a 0x26f641f86bf0efd)) (q (w 0x17ec19c81b11135 0x273619a88829137 0x2baa50ac433135d 0x112c0094a4382ca) (w 0x36c36f4a69887a 0x21cc48c8b1d0202 0x722540c07702ea 0x1a2c1f748fb91f6))))) (q (q (q (q (w 0x2b264d8856c8d17 0x2a043cf88fb0f52 0x24c3d587a900ee 0x24c4ec87a891f7) (w 0x1f54163863a9503 0x1c043d1859f13f2 0x197c323883f0d7e 0x1a1448681c30b5a)) (q (w 0x1eb401283ef0d1e 0x29cc22a87a90392 0x59450a80c90866 0x2a043cf87ab01ea) (w 0x24c47d872d07c2 0x226e253889a959f 0x174444d81c30f45 0x2b3c18f8b1106ce))) (q (q (w 0x285422d80c30192 0xf840b28a9714e6 0x1eb421987a9004a 0x3d4540879f0392) (w 0x24c3d588fb0e5a 0x2a461708a90959f 0x2de41834b0b88aa 0x16c4170867b02da)) (q (w 0x15643d043078e9e 0xc1c3ca8acf0b63 0x2a043cf81c90f5a 0x1eac47d872d01ea) (w 0x1ea20e4c0930f52 0x24e04981c90eea 0x1ae41f9801b0fbd 0x17a418689a30642)))) (q (q (q (w 0x129c21b843906ce 0x7261f080f50d32 0x13fc4328153163d 0xfbc34586850a02) (w 0x268a0a9c56f094e 0xc841b385eb061a 0x118c0e48153063e 0x3d434c86eb08c2)) (q (w 0x21c41f08743059e 0x224c13b87c1004a 0x13120a9c09304fe 0x2932183c2a90b02) (w 0x2c4c28e8655035a 0x2a72262c2cf0b26 0x191c4a982730082 0x13142c0c7110e16))) (q (q (w 0x32418686bd060e 0x1bac23183e10186 0xc1e2b780f5059e 0x44c54e8b250679) (w 0x1a143238605107e 0xf8418383f30d1e 0x3d416786eb08c6 0x164c106851c860f)) (q (w 0x164322870f04e6 0x1b6c183832107da 0x19242f486130cca 0x15bc21b843906ce) (w 0x1bac230846307c2 0x21c402cc0f5059e 0x9dc3e081530e86 0x94049889304fe)))))) (q (q (q (q (q (w 0x83427f89e6860f 0x164c2c18925133a 0x191c432870104e6 0xb3c3478685121a) (w 0x704272433d8ade 0x13f454e85410666 0x18fc32286ed12e2 0xaa40d6819b04e6)) (q (w 0x164c26285130a3a 0x16042b782cf01ea 0x192430a830d0db6 0xfc452f831f06ce) (w 0x941f0833d07de 0xb3c375846108c6 0x1d0c07a82770f82 0x24c13f88151126))) (q (q (w 0x54c1ec830710e2 0x706592811282a7 0x9fc40281531019 0x140431d41538126) (w 0x20dc1f984bd0192 0x1a6c3498647113e 0x1a640e48335153a 0x129c21780f507c2)) (q (w 0x20142be821a860f 0x54c438827f104e 0x1b9426041538126 0x6b4109421b87de) (w 0x1a9447580870456 0xf7424c82a10e46 0x12c444583bd0296 0x281a043c76f09fa)))) (q (q (q (w 0x21c37684bf0c7e 0x55c0f2819b0436 0x205435e852d056a 0x174436d889b0a36) (w 0x2c441b386490c26 0x209c406876f004a 0x3240618a9704ce 0x29cc22d8455142a)) (q (w 0x59407a83e10866 0x224c3a182770f82 0x21e0a9809304fe 0xc7c31f8a070d15) (w 0xf8404385d909fe 0x2034449874301ea 0x54c219809304fe 0x1c0c32f89b2810f))) (q (q (w 0x1404425858b0c3a 0x116c54b88eb0552 0x3d41f0843314e6 0x1c042c1414b82ca) (w 0x1a2c486854902af 0x66e27f831f07de 0x21c16482cd0295 0x66c13b87c1004a)) (q (w 0x1d0c40681530866 0xf84049889304fe 0x21e049827f10de 0x52e39187511121) (w 0xfca0a9c4e51029 0x1b8a0d6c113003a 0x25642d0843d0a4e 0x21a109c5b3168a))))) (q (q (q (q (w 0x13e43d640878ace 0xf6c24e845508f6 0x86e0af81610e32 0x11543cf84291581) (w 0x21c3d4879f0b86 0x27dc01c8a7a861b 0x191c17a811504e6 0x2bc434d86550bfa)) (q (w 0xc1c10d830d1066 0x9406180c907da 0x1e54449872d01ea 0x1e7c04987a9050a) (w 0x119a183c429010e 0x2bac1d281c900b2 0x10bc183821b10aa 0x1cb40128429086e))) (q (q (w 0x1ea414287951126 0x21c3d0879f0126 0x7262e18a9880b3 0x11543d4821b82de) (w 0x2da2183c0870f3e 0xd541af80470386 0x16bc1f783d9063a 0x13e457887ad0d0a)) (q (w 0x1cb41fd83e1060e 0x1ea414287951126 0x164043879f0126 0x16604387a911ca) (w 0xb3c3d685af1259 0xa143ca8059058e 0x21c3cf80930f52 0xc1e2e1849e80b3)))) (q (q (q (w 0x162186c44d1581 0x16604387a90ab2 0x16419ec43311c9 0x1e8a258c0870f52) (w 0xd9c2e8889b1462 0x1eb43d4819b1622 0x115c22d845504ce 0x285406480c314e6)) (q (w 0x12fe1f0816501ea 0x1c044f6899d0c75 0x1316347890d0c8e 0xfbc18e84c70579) (w 0x28c43d18699098a 0x32425f87a10b5a 0x1eb43a78025142a 0x12c4539845504ce))) (q (q (w 0x1e540b280f507c2 0x224c39687a9050a 0x238c02c80870126 0x167a258c0870f52) (w 0x29cc22a84bf8b5a 0x1eb425882c7067a 0x1e5402c826702ca 0x1ea4396828501ea)) (q (w 0xf840498893010e 0x1b14387856a80b3 0x14541ff869712e2 0x235a043c33508c6) (w 0xb8c2c640938896 0x5bc5a282130126 0x1b8a109c76f08f6 0x8c219ec46d08ee))))))) (q (q (q (q (q (q (w 0xb8c5b142318912 0x131605f887a8963 0xac415d8529071d 0xfcc12b84c0898f) (w 0x95e44f88370ce2 0xe22260c199120d 0x20cc12684630bf6 0x1a4c34281990afe)) (q (w 0x95c1f986b91526 0x32c253856f07c2 0xd6c037875c8713 0x100c2fd8333015e) (w 0x2982057c7430fae 0x212428dc2630976 0xa9c34d86930bc6 0x20cc05787a68a5b))) (q (q (w 0xe2418e83210a5a 0x32c2f08589085e 0xa9c3eb83e10e86 0x992057c56f00b2) (w 0x2aa443981250062 0x2bc1c4c07702ea 0x15fe3d387548ad7 0x1ae4217819901de)) (q (w 0x1d0c06585e10b12 0x1a4c36089fd10e6 0xa9c3eb83e104ae 0x129c413856f00b2) (w 0x10bc2bf425781d6 0x178407980ef0a5a 0xc7c55487430196 0x15ac12b831d0642)))) (q (q (q (w 0x15bc3eb805907c2 0xc418d4257904e 0x2d545548125163a 0x2c62296c07702ea) (w 0x20cc20184630076 0xf842ff86930226 0x212428d86f28ad7 0x1624217856b11fe)) (q (w 0x1d0c28dc0cb0bc2 0x1dbc3eb83e10a5a 0x1d0a296c56f054e 0x14b4075887301ea) (w 0x94c12b88150dd2 0x16cc413880d00b2 0xb461688b7484af 0xb3c199894504dd))) (q (q (w 0x146a296cb550492 0xf842968743015e 0x15bc02c82a70fae 0xc7405f89f0815f) (w 0x2aa40bf82810492 0x2bc075828f0a37 0xa9c174825307c2 0x95c02c85b3104e)) (q (w 0x1c0418540af901a 0x2bc4124257921a 0x20ec44e8b14815f 0xeac1a8428f859e) (w 0x1392296c35b06be 0x170c057456b8a26 0x3d413e8b14815f 0x15fe0bf891884fb))))) (q (q (q (q (w 0x2d322c0c04f0d59 0xb340c3458991fe 0x2bec137825b124a 0x1a4c32385e31092) (w 0x61e12482a70d36 0x163632f85e3109d 0x1a6c34985e31699 0x12a43ea8a188bb3)) (q (w 0x1b144b8864904ba 0x23fc5a08671165e 0x190c322846308c2 0xb3c13786eb0c7e) (w 0x92415383e10ade 0x17a62d988268953 0x1f5c25580eb0952 0x17ae057882500b2))) (q (q (w 0x12a407a851b0e85 0xa9c3eb84ab07c2 0x17ac057882500b2 0x180c486841a815f) (w 0x20ec3198639107e 0x2be05785e88837 0x106e06580f50835 0xc2a057c5c3015d)) (q (w 0x2124576825b0976 0x92421982a711fe 0x20cc02088668977 0x18fc34982710806) (w 0x177c06280cd0976 0x1f5c1f080eb0492 0xf0a28dc433054e 0x124c34185e982ce)))) (q (q (q (w 0x20ac22b8a19092a 0x3141f0877f0faa 0xe9446d45eb819a 0xf84201883304e2) (w 0x25fc57e84928bf7 0x174433786159622 0x17ac2fd80f91432 0x1a9c36080c5019a)) (q (w 0x12ec2ef863f0d26 0xf84406819b0492 0x209421982a70fae 0x18ee057880500b2) (w 0x1ac0c5c32f0315 0x177c0668265030e 0x10cc15383e101d6 0x199625583770e86))) (q (q (w 0xdf41c0825707dd 0x2fc03b88f884af 0x1d0c31d86650bbe 0x20141bb82a70866) (w 0x18ee0578059104a 0x19964bc896f1065 0x8a431f840703a5 0xb3c03589b904de)) (q (w 0x101e40486d90492 0x10cc332c45d0cc9 0x17ac06285fa8d73 0x1a4c35386c10bbe) (w 0x12ec00b82490c7e 0x1ae440886b10336 0x101c21982a707c2 0xa9c2d6810101fa)))))) (q (q (q (q (q (w 0x3ac012828900b2 0x17ee12485fa880f 0x101e31d80af080d 0x161235cc28911a1) (w 0x2124338825b0966 0xbcc4bc44b391fe 0x1ae431d42f388ba 0x18d44f24407880e)) (q (w 0x1af61d28b5c8c6b 0x2c544198a9d059e 0x20ec3198841107e 0x1f3c39c85e101ea) (w 0x16415380af07c2 0x16b43a346db880e 0xddc25d8709029a 0x1b6c1bb873b00b2))) (q (q (w 0x101e31d8059080e 0x2dc3a680db0b01 0x23441f58077125e 0x160631d8289080e) (w 0xb3447f8b4311d5 0xe0c1d286db8592 0x2bac42389af0bfe 0x3d4561829910aa)) (q (w 0x32c571880f0fb6 0x1d140b2805907c2 0x2bc20388070b02 0x2bc2ac863a815f) (w 0x85610a81bc815f 0x1c421c1c1d3039e 0xb3c0a6803d0b1a 0x314124849104ce)))) (q (q (q (w 0x101e21982a70bbe 0x12611d83010091 0x8ec180839f0281 0x2bc2e487c08603) (w 0x17143db45818b86 0x16060578581100a 0x12d637084b507e5 0x161c418829d0ded)) (q (w 0x212438788b50b1b 0x57c34989710196 0x29cc419887b048a 0x1f041f0856f08ba) (w 0x209a31dc8250866 0x1f04075863b0b6a 0x1b9602c8581015e 0x163216bc20b05ad))) (q (q (w 0x1a1448688650e02 0xf8454d80bf07e2 0x1174122817d0ade 0x16d44128433104e) (w 0x160437288b50e86 0x18ea2c6c0af0f82 0x16342da882701ea 0x2bc3e080590b02)) (q (w 0x2fc0af89188b1b 0x10cc1f0887b14e6 0x2344397463b88ba 0x1cbc31d88b501d6) (w 0x1f1422e8a210f8a 0x1f0c219858d00b2 0x16342d68581015e 0x18fa057c58d0b8a))))) (q (q (q (q (w 0xf84254826f0966 0xb3c124856f054e 0x2d543338aa88953 0x20140bf80af07b2) (w 0x66c28d44b38e86 0x146e219805907c2 0x146c40681870315 0x3ac132801700ee)) (q (w 0x209402c843307c2 0x174433586148317 0x17ac2fd80f90b9e 0x18fc34986a70d82) (w 0x3141f084bb0336 0xa9c21985df019a 0x177c05f88f88337 0x20942198059054e))) (q (q (w 0x124a0c5c18b00ee 0x62c259451b9412 0x13e20c5c7c10e86 0x10a40b7890508aa) (w 0x12ce02c88270bc2 0x201425982131009 0x1f040c58825015e 0x1643e0818b06ee)) (q (w 0x1dbc33d418b904a 0x2bc12282e9116a 0x144c54744b38316 0x117458185830926) (w 0x1a3448b45818ade 0x12d4406458d848a 0x141c2f1889f0ce2 0x20cc371869b0d26)))) (q (q (q (w 0xf8422a846f08f2 0x12d607a82490196 0x12d4482842911d1 0x209c2b781830196) (w 0x278c10983e109fa 0xf442a34213848a 0x178c0b6858c896b 0x1c042c088270d1e)) (q (w 0x219444f86a7121a 0xf8406583f10d0a 0x209410988050866 0x12cc0c580af048a) (w 0x26b4178418b80b2 0x12ce14489d88427 0x1294237844b15dd 0xf6453385078946))) (q (w 0x12a607a84a88b03 0x128c25284550ca5 0x160406583d901ea 0x62c25980af00b2) (w 0x20cc35e83f08b03 0x18e441f890d153a 0x58d8c66 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338561930628631150596),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(18,67),(19,828759099802173573),(20,13960265861),(36,5213128971853382003251535236300935),(37,113260906021007),(44,6235476935654773530676),(46,936845490254913671),(52,112713230590085),(67,38387232159450403762200638),(68,1216014784571498502),(73,136354543149262),(75,1144045712428351662),(83,7674638251220450508936),(87,77682781830419692210806869),(89,155035032051733),(90,130869245464505973024653331),(92,1153061707440586897),(93,77078319276463826516295840),(94,10067542163),(103,19949194593124084025966596),(115,14765695109),(119,15089828501747556081668),(125,119989023840511190087385094),(135,8701468188776658409987367395074069),(147,1121523314164293729),(153,122060556427411),(164,58337607600936672474448025),(165,1116985627461845008),(166,14093884498192760496193),(167,136904298733752),(169,1117023562760503398),(171,1927609368179474524),(187,11363757346092111798297),(189,936832844864536709),(195,6957176011102568283451950415134724),(196,633883637721715633571864248473),(197,76171476981948816066011221),(198,4612122914324513988628),(199,216060880781411),(205,20771337627079354718551500492104015925),(206,1315106069726666756),(209,567034875600269069930292519048),(211,101167217877125),(212,1026919682631049348),(214,841883854657747412419073966085),(217,1324114368627269638),(221,127006881939590),(222,126455515504774),(223,20605184120177088693891282883716882498),(224,846844688952788749982342742023),(225,17114800359),(228,136904298971296),(236,1427699359885410348),(239,15089914069593136472110),(240,14130777969297078075414),(241,102266259734690),(248,11363685274753373192237),(249,32947139582506186584784942),(252,140753461969069),(254,564563528698373956861389054088),(255,8191345248616261517459),(263,7121289988698641997972),(265,19647332235236435579535368),(266,126455716831366),(269,16711950558),(271,45641635600347819841929248),(272,14899929235),(274,9445881505701805949078),(280,140204377366732),(298,1013430876867526816),(299,309512818251512037431256293429),(300,881445952805698018997334089749),(306,136349710737540),(307,4685909891720541642774),(314,26297162157932335048474646),(317,1026937277165666436),(318,2150183032292206961375767458684948),(320,761196308224721044),(327,38386604889075008240263193),(329,15053110685878018875453),(330,126035017979635242799349786),(332,3210116312179331506196),(333,16980574308),(342,68916594024833607231815812),(344,106115557081250),(345,77078355922229801415622809),(346,103915996954786),(347,139100905914530),(350,1153061707238965410),(352,1445724207111176252),(354,231997674965759239698600960165566782870690562478080018),(357,14905541226988472623148),(360,115464222261428487545389103),(363,38085074315869460290175015),(364,106115691282594),(365,1148522920823586978),(367,314466089898014508338383159316),(371,1842008532686258180),(377,38388006895682650913644604),(384,5213124020093224861730435639804044),(387,1121520017173348512),(389,14020088505352482988085),(390,140754468741342),(391,1153045214430617760),(392,118209849270420),(395,140204712976574),(396,887298196832829572),(397,896305396087570564),(401,1459212463857246212),(402,37480390189264943884836868),(405,15385021453372368724036),(408,1026937276964839556),(411,13208337187768711634951),(413,7261909808262209505806627541467175),(414,1148554259522642124),(419,8043748802220791185540),(423,127008492937351),(424,1035945575865442438),(427,38388006954232195318456352),(433,184724061036560),(434,210015244607582),(435,15053020595190753755202),(437,923326993851793540),(439,139104932405401),(441,1148556458747240655),(442,986377388634980484),(443,4612122914324849532953),(444,119860593524899),(447,1585320401457225760),(449,8486331029157569429638),(452,1117016414995423385),(455,9445868003702573760684),(458,1148517422460141730),(460,1116998822339616784),(463,477901681466855204862901354651),(467,8276168942867201469388755357417534),(474,569517103277352646072343863432),(477,131401304367238),(495,9445746397716004733073),(506,123709958086810),(515,2576175534900308039485955970179125),(520,14899929223),(524,170430141284371),(525,262473514684107295089681145881),(527,126035128804232467466305562),(529,8191286718314249896071),(540,119688268305299409180672066),(548,140752589652176),(556,119688342092277903713206338),(563,311992929976338370547801489474),(564,311992929939422362203222278210),(584,4686035998006323879974),(596,21104029996760719551077840207552618521),(600,1148522920219582626),(601,136904298537113),(602,140753327726768),(605,126035128835760413234176053),(607,140204444467390),(608,30528513261094473681764357),(610,5497553122913793253398),(611,633902378433301073338450706594),(617,6288274915799536943713570078998534),(619,13208337187768711651407),(621,257522661627167870579594543126),(628,140203236311206),(636,4686035996358532931609),(637,12618144956902162350105),(641,4021840609817492029444),(642,1639378441399271468),(643,77379554427031419408810008),(648,1135037413527748780),(653,58492969205788484080612352138458841094),(654,1648378493358686254),(655,1648386740299874350),(662,1035945575193837702),(663,126456656355462),(665,77380661434355971182436514),(673,9445804952206936891567),(677,7748752081750438496603893685411872),(682,1878068121400131637),(693,127006881923183),(700,8377615646859404097766704512614444),(701,14905536733288342437946),(703,1121520013616029844),(704,623989788112905112575539863637),(708,69288544829105011920081590722083569670),(710,420609943390777223307789445800720129507348),(716,7674638264415596716168),(722,792359005102975345869925654588),(725,940910598825037211316523638808),(728,136901278072884),(732,127008022667411),(733,1144045712428376238),(741,1751936540138848260),(742,2810165),(743,1769950938648330244),(744,1787965337157812228),(745,19647332235247982129479712),(746,126033542186047456325828627),(747,1823994134176776196),(748,56993185868094540095721375414490382342),(749,1932097572764876880),(750,15385147558008749203476),(751,4612100396326377136148),(752,4612100396326712680473),(753,3547445),(754,1860056471401144358),(755,2435051291319650533380),(756,101553347880813606199631905),(757,2194797043431818748834835700582469314052848523615517712405),(758,3318031),(759,3350799),(760,3481873),(761,3547409),(762,1751958533056086060),(763,1769972931565568044),(765,56830784619348350871507128983419502596),(768,3449113),(769,3514649),(770,3547417),(771,3186971),(772,3219739),(775,3318043),(777,3252517),(781,124826092160020613624643610),(782,32039854998555396720312336),(783,1783483730447679532),(784,14499618272979467206722),(785,1819512527466643500),(786,1842030525603495980),(787,14794766178158820032578),(790,143615855595693014157250052100),(792,11252991316006586122306),(794,314473646274736963223181312038),(795,15385147574503101579341),(798,127008694296791),(800,3137847),(803,3547447),(804,14942340130748496445506),(805,92368775725188),(806,208915598762076),(807,37480611406061045989883948),(808,1761415),(815,3547457),(816,3252549),(817,6896266878942124250284575321800708),(818,314474552489432276285918773270),(819,9445746390018014355616),(820,257522057164280582913217036324),(822,3252585),(824,1878068121400131634),(825,1715938534814793778),(826,14610298737421724516418),(827,1945622115810689074),(828,14757962780698666025018),(829,1153027619828400290),(830,15503966423),(835,15385147558010427047996),(836,1400652473018236948),(837,267426484283635825972804730948),(840,2398355979149968146454),(842,38388006895679902000398401),(844,31435871731117794428895239),(846,954843394345042004),(847,9445868003702574022860),(848,3210030734989714432004),(849,864771401797632064),(852,2892057),(853,29319845686888028522807328),(854,1134987379439861884),(856,1143994578694602878),(857,963850593599782998),(859,1724931989905834064),(860,136900540309654),(861,1878069770868924493),(863,3383655),(865,3137877),(866,3481959),(870,684627416702812184),(876,1008886589873487968),(877,567608602343815729944972586765678834786324),(879,810728206269186100),(880,1387155418031357977),(881,136354073264332),(883,1013428127954239648),(884,8523422683936004055175),(885,4685896380921659506710),(886,126035128867289459990429732),(887,262468981064678267941168398340),(888,27808430103891370167156756),(889,15384967400829514850324),(890,1787965337627713540),(893,12950091770787864870978),(894,1720444883154198590),(898,9445602263833815302304),(899,16980336855),(906,118207835963539),(910,14429888659),(915,9445877009802451091630),(920,923334691372802184),(921,38388006895683750760792096),(928,1531292598890307652),(932,16980222145),(934,1026937276561793160),(936,16644120592),(939,4685909893919564873760),(940,15101255815),(941,9445881505701738938530),(942,136349240860804),(943,170428463259667),(944,123314344747336099095494722),(946,11363649242107861958661),(948,20941183859800062961673525163811383460534279850194700551110660),(949,1531277205727518788),(950,1535760461839237140),(952,3468402264857574055956),(953,12987079838376621940768),(955,126035018155287723565793317),(966,1396207702229131317),(972,17114579137),(984,140204712845505),(991,15089936610131060293671),(996,10805051408),(997,123709957996749),(998,17114521807),(1000,136354408882380),(1001,14698602646),(1002,13209409045030117236743),(1004,136349240836228),(1006,981897982156210240),(1008,1720545490481061935),(1013,38387896242242555199627289),(1018,139103322210457),(1019,981902380337037398),(1025,11806353092076257017881),(1029,1144038015041675390),(1033,14429773959),(1037,881516070503235683983752314957),(1039,14020088513050138288205),(1041,1950155953953841184),(1045,12618036870511105556559),(1046,309514329740841444447195701270),(1047,9297920205609078169724),(1048,1720444885033271358),(1049,1540282755446382614),(1050,1585320401323024416),(1051,3416421),(1052,28412966809682178847457288),(1053,1387155418501259289),(1054,936845490254913669),(1055,3383639),(1056,3383607),(1057,6789217066326187851929),(1058,2287634973514098982932),(1059,3136225744846726570006),(1060,3416445),(1061,37782916796576829731733536),(1062,37783433323428041827393568),(1064,1144045712428294318),(1065,1261055726567235604),(1066,3210116313278843133972),(1067,170432557203478),(1068,1589840493758890006),(1069,1544804497485185046),(1070,1540282755446104086),(1071,170428463489046),(1072,12544348973408069525524),(1073,14899929241),(1074,3383679),(1076,1711436585126060123),(1077,17114521735),(1078,12416393280),(1079,16644481148),(1080,1482876),(1081,1013411082570768534),(1082,869295893421146248),(1083,13208364209916567396422),(1084,1153045214095081632),(1085,3468402264857574031380),(1086,136350247157824),(1087,32040223973969267557703684),(1088,141303955308668),(1089,29319919505397767626555414),(1090,141295700901952),(1091,140754199715904),(1092,140754200043689),(1094,1860038328989302806),(1095,38387453493361538668937248),(1097,12416393268),(1098,127008023093384),(1099,3121461),(1100,1396185707835703318),(1103,3416405),(1104,29319919527918515347783700),(1105,1878030185027371028),(1106,58035080926042198874169369),(1107,29319919527919614859722784),(1108,1589840494832894014),(1109,15503909030),(1110,3514721),(1111,1445708812874547232),(1112,257522057164172478927826354196),(1113,15503909014),(1114,12415664152),(1115,15503581350),(1116,3449173),(1117,25692699239112873404039188),(1118,15101255830),(1119,115465033918161135642271766),(1120,1720444885033402430),(1121,11438134387407361294358),(1122,4685968444013389815833),(1123,1720444885033271361),(1124,3137857),(1125,4685909891719199326233),(1126,38387453479834795660148768),(1127,38387896273750158727315488),(1129,2629943),(1130,855768601864618126),(1132,120960574922900),(1134,15101255827),(1135,140752589652128),(1136,37783433282889047305846804),(1137,136901278269492),(1138,16711122996),(1139,2072660),(1140,37783433354950489835978772),(1141,262470492037476332793191841836),(1142,15200680126069894455316),(1143,968383332164452484),(1144,228702579736598),(1145,9445881489759491457177),(1146,4685968444562810060859),(1147,17114521753),(1150,13758939272),(1151,3416373),(1152,140754468577468),(1153,18135842874288826065534996),(1154,1153045214564941984),(1155,3136315825087020564500),(1156,118211393142934),(1157,14295867539),(1158,3514709),(1159,101166412488840),(1160,92369245610068),(1161,17614238568165740802326436309092384812),(1162,139654687866964),(1163,1148524020469465248),(1165,7637744768020833730696),(1166,1396185707835727894),(1167,314470321470415540720478142508),(1168,12987070831176964505632),(1169,1153052360450875589),(1170,1711436584052072507),(1171,7748648080280028711807097214771206),(1172,1153060606787821737),(1173,115465033918152339079282710),(1175,136900540309652),(1176,954847243776589908),(1177,4685765761686709780512),(1178,227052506890262),(1179,1391681012522254396),(1180,14295867540),(1181,720660063086346385),(1182,28412966877236173258014740),(1183,38388006873149807557754918),(1184,12752224443),(1185,1400689310483333182),(1186,1400667318371532822),(1187,16980385945),(1188,38388006873149807692054560),(1189,16711483476),(1190,828750302635163781),(1191,990895282853150867),(1192,274854729019115366590001463342),(1194,1013430876397756576),(1195,4686022485557972975654),(1196,1153045214564819104),(1197,940942028867007175288410374204),(1198,1878069772278267964),(1199,37783433305411993916112928),(1200,169328817643556),(1201,981897982156111924),(1202,12618144956902162448454),(1203,1117007068609527953),(1204,1441221704109391904),(1205,170428463489062),(1206,38387896215219308503482400),(1208,3514711),(1209,2810167),(1210,29319919527907518889558048),(1211,1396185707835727910),(1212,1711437685778513980),(1213,15503909032),(1214,14899970267),(1215,1540282755446382662),(1216,4686035995257544867872),(1217,19647332235247982129446932),(1218,4611978786491584528416),(1219,17114562779),(1220,2531609),(1221,38386973855493775927328800),(1222,106115355779234),(1223,11363577184513824161817),(1224,3468379744108309430294),(1225,3468379737511440990233),(1226,15790975927630359339028),(1227,1860056471401144342),(1228,1720444882952634419),(1229,14905446628856175214636),(1230,14020088513049064382509),(1231,3121493),(1232,11400650838089163833364),(1234,17181958319),(1235,3210102802481169088534),(1236,136353871487108),(1237,1873533183275270176),(1239,27808430166941764950343700),(1240,1157562005512503348),(1241,11806208974138261053457),(1242,140203706245310),(1243,12618144956902162473030),(1244,4685765761686911189014),(1245,1144031964371361887),(1246,4605248180502201430216288426346504338872090628),(1247,1540278906014556182),(1248,19647258394216945212899336),(1249,10330415389651463372805),(1250,140203706269883),(1251,96718677692073663508422681),(1252,990912327162527892),(1253,140754199847065),(1254,255044968012293734397450125334),(1255,1153045214430601376),(1256,1153060607928934560),(1257,1153045214095073440),(1258,1153045213625295008),(1259,101165808427141),(1260,16711950520),(1261,13208765030283403345958),(1262,15503270023),(1263,140753462108336),(1264,1720444884831576111),(1265,140753327890608),(1267,2576128491667288936085707345477676),(1268,15101116552),(1269,11438134387407159967766),(1270,11438134387407160565782),(1271,8301904129064598519968),(1273,15101100168),(1274,140204713033950),(1275,170427591024662),(1276,114859759342597481028755488),(1277,1148539963723554978),(1279,886461786031288140784654999584),(1280,10330559504839539302405),(1281,6896281739058667973788143892611076),(1282,886471457437845056170932953120),(1285,15973802199),(1286,17114652887),(1287,108864805675144),(1288,421967749342159459622477478531062644752388),(1289,108312969494662),(1290,309514329408786528776199782420),(1291,564564738657337358001124933777),(1292,15089819494550180372486),(1293,269902968788186869195566759980),(1294,1837529677708247086),(1295,1148554258851471495),(1297,139104865722574),(1298,1117010918779699332),(1299,127008023117960),(1300,16644784337),(1301,1396172513696170031),(1302,38388006895683750760775712),(1303,140754603008222),(1305,122408425186410819356295234),(1306,15503843494),(1307,1004420928631717972),(1308,140754602811568),(1309,16711999623),(1310,1004420928095387712),(1311,12987070831177568526368),(1312,12987070831176427241489),(1313,29319919505400516070023188),(1314,114362967720069),(1315,1761487),(1316,1026937276561686660),(1317,1026937277233332422),(1319,572024229797994543),(1320,102762716530385040918093906),(1321,140751381332143),(1322,14905446628856040955950),(1323,1116976830227726468),(1324,136349710721158),(1325,140202431144134),(1326,17114652870),(1327,12544240884268098854917),(1328,14020088513050138124341),(1329,16711688376),(1330,1153045214564835488),(1331,140752589545632),(1332,123709890871443),(1333,1035950524204638342),(1334,6789217063027384459412),(1335,92369245626500),(1336,1544804499364626494),(1337,29319919527919614859411478),(1338,1540298698834763798),(1339,1724948484660625468),(1340,7010550965915685666961),(1341,30830043577577798159613956),(1342,17114800312),(1343,828750302635163783),(1345,828750302635262087),(1346,309514329740872988338164072470),(1347,1148524020201029785),(1348,92369245610118),(1349,136905171460193),(1350,99517077823622),(1352,140204444467393),(1354,1540353673946374166),(1355,4612122917624860639254),(1356,140752589668512),(1357,6789163015433339715732),(1358,1540278906820018201),(1359,17114833071),(1360,169328817643540),(1361,15385156583352496177205),(1362,114362498228377),(1363,130857387614374),(1365,828755250907390102),(1366,11437553330685716373529),(1367,828755250907390085),(1368,10330613566177009647636),(1369,11806479192865823432736),(1370,12655038445049581412374),(1371,1153045214564941977),(1372,1013431976714698905),(1373,1153045214430625945),(1374,15237582615368918777926),(1375,1067478470241157318),(1376,140752589668572),(1377,10330568541177731350553),(1378,274854425459296709797646221316),(1379,981901280825409620),(1380,1121497474365636660),(1381,140202833739929),(1382,262463237744553761983627837444),(1384,1153061708313141438),(1385,140754602811582),(1386,17614096561584327188230061121174118446),(1387,15101296855),(1388,188570405322774),(1389,954847243642388564),(1390,1076486769141743812),(1391,210469454010749894714980565017),(1392,828758550046343304),(1394,14430101654),(1395,139104060408001),(1396,84122707067025),(1397,3468379745756368805908),(1398,15385147560759206117436),(1400,1860038328989499417),(1401,2398355985747843219478),(1402,37781330218939061262090262),(1403,1008926177124515936),(1404,84122572824711),(1405,15385147558008279416877),(1407,115465033918153988346748950),(1408,1400689311288770625),(1409,14093884498193632993367),(1410,140754468847821),(1411,262470492037476332790507159556),(1412,16711688361),(1413,140204444229727),(1414,63639366426696328461942222926344003650),(1415,127008022798471),(1416,119687567288493311217205314),(1418,1396163717401845785),(1420,262474119257666047147430658054),(1421,828750302635278483),(1422,828750302635253896),(1424,1860038328989302809),(1425,2515281263158860604197090915557442),(1427,15385134050510213890067),(1428,6789163015433339715717),(1429,6896247072506069346554818867683349),(1430,32040297616812779986280454),(1431,15385147574503235821645),(1432,1315079681447600149),(1433,13134550210374361653293),(1434,13208422760010325221414),(1435,14647106643978392584196),(1436,14020088513049668362285),(1437,3763487110841554223108),(1438,1013431426019229760),(1439,1720444884832075841),(1441,11363649248705133256724),(1443,227056332455986),(1444,123315119627687931564097602),(1445,1720444882952626235),(1447,126034354081518715711144013),(1448,119860593524904),(1449,8264952076524132671509),(1451,1153045214564942032),(1452,140202833854684),(1453,828755251309977736),(1455,10330320810210796642311),(1456,1008890439170834528),(1457,102266461036706),(1458,6862949995027451101320),(1459,95669055668379),(1461,114911045124112),(1462,5131994385304842168997379719700616),(1463,38219929798108381484187811714356617352),(1465,11363649248705133297709),(1467,285877396580008239671250844096035306747626001069654022),(1471,101166412513425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720617,get4 s2720617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278a2c0c16f0b01 0x5bc54c4615957e 0x11ec560463b88f6 0x3d41f0858c8ca7) (w 0x272c0cd87388b1b 0x164012818b015e 0x1a364e587388337 0x134c4f686730b55)) (q (w 0x173c2c486170c7e 0x100c419833908aa 0x92412983e1030e 0xa9c2ef80cd018a) (w 0x91c2848546830f 0x894389875b07ba 0x124c0af816708aa 0x1b042f582570932))) (q (q (w 0x3e42ec85890d4e 0x1cf43a3818701d6 0x3144e587290e76 0x10cc12484070bbe) (w 0x62c05783e10d1a 0x66c02c82a7004a 0x272c0e18746830f 0x66c0c3868d080e)) (q (w 0x164012818b015e 0x12a42c6883a830f 0x16415381870196 0x15b20c3c0250b02) (w 0x61c0c580af116a 0x9c415582d68337 0x11743238995162a 0xfc443d868f121a)))) (q (q (q (w 0x10cc0cd80cb01ea 0xf840c387b70492 0x1d120c3c58100b2 0x61c0c580af1396) (w 0xe9422b86da8337 0x2bac42385ff063e 0x3d4561829910aa 0x59402c80cb0fb6)) (q (w 0x61c40387c30336 0xb3448942258b02 0xe9422b82a5053e 0x2bac20d8847135e) (w 0x59411280f510aa 0x1f6c3e1819b0196 0xf842c08187100e 0x2bc444418780b2))) (q (q (w 0x2c1a057c18b030e 0x15aa0c3c339066a 0x4bc156418b8666 0x14ec5b1805106b2) (w 0x2b840e981cf056e 0x744420878c8337 0x6a412f823d0c66 0x34c3ec819b032a)) (q (w 0x5a454d8b29017e 0xfac124826701d6 0x1dbc057805904a6 0xe2440284ab00ee) (w 0x8962df87c08337 0x1f020cdc0af0336 0x16fc075880504ce 0x8c1f942578712))))) (q (q (q (q (w 0x23fc44f825f0cc6 0x144c26a8152855b 0x26dc2cb81ab0666 0x1a4c384826d02a7) (w 0x2a6c05f82ad0c7e 0x99c07c80f702d2 0xf843e08249059e 0xe24402845d0fae)) (q (w 0x2a6c5948a56880f 0x21418044a982fa 0xee4245836d0882 0xbec024839f11aa) (w 0xafc0d1823b0486 0xfec254817d1652 0x95c203858f0ede 0x1640cd880d0712))) (q (q (w 0x972024c077015e 0xb2414f86991432 0x19c41b386270cf2 0x15f41f088ff169e) (w 0x129c02c8249015e 0x66e02c824911e2 0x1240d1c5a7104d 0x6bc13a4049815e)) (q (w 0x189419a80f7059a 0xa7c149876905ce 0x2dcc12e876507e2 0x23fc44f8671169e) (w 0x924057857d07c2 0x184211dc4a700b2 0x674215812b0c0e 0x3dc2ea82a5053e)))) (q (q (q (w 0x97412f83f10002 0x92447f889f055a 0x1243a1400187c2 0xfcc0df83f08093) (w 0x8c19241bf913e 0x227c12f83f307e2 0xf84137863f11fe 0x16f440242578492)) (q (w 0xc842604275815e 0xbee50c82e7055b 0x9d4057845d0345 0x1a1426a8abc8347) (w 0x2c341f78597124e 0x964177430187c2 0x81432f88370a0a 0x29ec388870903aa))) (q (q (w 0x10c43b08087124e 0x15f41f089770602 0x286436a82cf015e 0x99c07c85cf0c2e) (w 0x75602c80c5019a 0xfbc4db8431074d 0x191c44f89710e22 0x9661f0863f0c8a)) (q (w 0x75437e86c30ed5 0x3e450c82cf04b2 0x25920eac05904ce 0x21c1d3892712e6) (w 0x1641f08367161a 0x52c12381fc84b3 0x255c0b381ab0e46 0x10542ba87571452)))))) (q (q (q (q (q (w 0x75418f83ed04b2 0x3e450c85cf0c2e 0x169c4138267059e 0x1dc3eb80af04a6) (w 0x1d0c13a824902d2 0x3140d18049116a 0x7f62558059019a 0x15e2180cad91065)) (q (w 0x2dcc28d84a7035e 0x178c41f86a704da 0x1a3c342889f0c8e 0x135449343258492) (w 0x20fc43289b70b2e 0x2bc0fe829a8713 0x25dc30b838883fb 0x1a140cc86470b9e))) (q (q (w 0xf841f989070d1e 0x99c07b80f9059e 0x6540b3814a873f 0x1464102825f119a) (w 0x6ac1c48a7b0c66 0x185c167824912ee 0x26da0a5c7d70b9e 0x227c4b8871116ee)) (q (w 0x18fc322864711fe 0xd9c12c80870296 0xb9c18f82cf07c2 0xe7c19085cf0c2e) (w 0x3dc3eb80f900b2 0xc941f8408784ce 0x19bc043842b0297 0xe7c19082e70ba2)))) (q (q (q (w 0xb3c3eb805907c2 0x21e13380f701f2 0x1a4c384815312ed 0x3e404380010c7e) (w 0x169c4138267059e 0x16413a87d7015e 0x7f40d18049116a 0x170422e88048003)) (q (w 0x1262be87c1110a 0x68c02c80cb1485 0x2bc112800104ea 0x32c0b2893c8003) (w 0xabc16a81d882a7 0x216c3708b4b03da 0x25c42f1870f0836 0x54c44288330d36))) (q (q (w 0x2ada0a9c7d70afa 0x1d0c00080af089a 0x23c20d1c80508aa 0x118c23082cf037e) (w 0x269a0dfc24907c2 0x20520ecc1b10672 0x9d60ec81fd945e 0x1f5c1f087611432)) (q (w 0xb3456642af8492 0x2dcc2fd87d50592 0x178c41f86bf04de 0xfbc34786850c8e) (w 0x412487d7055e 0x16406680c507c2 0x2c4413a85d0855f 0x31406682af063e))))) (q (q (q (q (w 0x209c124845b0fae 0x16422a800108ba 0x191c4f5427587c2 0x9241f083f30d1e) (w 0x422e882708aa 0x2d433b42af80b2 0xb242e8857b0256 0xf84253819b03b2)) (q (w 0x16412480af0afa 0x1924313860d03fa 0xabc18f83211622 0x115c22d87d704ea) (w 0x1154000845d104e 0x1f0445a82b2816b 0x147a095c7430ede 0x28bc40a88771456))) (q (q (w 0x1a1432386bf104e 0xd9c18f83ef0d1e 0x9243eb86dd0ec2 0xff407c80f705f6) (w 0x115c413812b016a 0x11540d1845d08b6 0x1f5c057805907c2 0x274440240b58002)) (q (w 0x299c23786e28257 0x1d0c0ba812b061a 0x4057812b900a 0x1a6c323891c8337) (w 0x68e02c88271066 0x175c0ec83171029 0x1f5c1f080c5019a 0xa4c3bb41fd8492)))) (q (q (q (w 0x21ec12e825f07e6 0x2dcc311862503fa 0xb2416685e3113e 0xc0434d8693058e) (w 0x68c2c782491066 0x2bc2be805907c2 0x5f415f81888347 0x1f0445a876f0313)) (q (w 0x1d0c00080af0346 0xd8c2ed41a3816a 0x1d5c37e81670e1e 0x75418f83ed04b2) (w 0x186450c8683059e 0x16406280cd0bae 0x7f62288b6c83ab 0x209c3eb80f903a9))) (q (q (w 0x754043882683ab 0x2dcc28284bc810f 0x129c4de86330d6a 0x2c1411841d58492) (w 0x9d6517852104b3 0x10c421583ed03a9 0x314057857d07c2 0x124a0eac059019a)) (q (w 0x65c35385050702 0xfbc3458669113e 0x124c36284d6832f 0x26f441586a50d2e) (w 0xd8c249429386ce 0x229c41f81670d4a 0x28a41ac833312fe 0xc7418f8293082a))))))) (q (q (q (q (q (q (w 0x205425381d5032e 0x2bc2be83e104ea 0x33406280010fae 0x75636a868300b2) (w 0x752149c2c91335 0x3e450c808700ee 0xf0a0eac0590fae 0x65c2498167063e)) (q (w 0x1a9c4158761092a 0x2054253823b0d26 0x1f5c057857d04ea 0xf8402c858f0002) (w 0x174417386d30d02 0x3e407b82ad0bae 0x21c3eb805907c2 0x22d40c4408783aa))) (q (q (w 0x66c0d180870f82 0x43b780af016a 0xb3c12b40878e86 0x21c14d40b588c2) (w 0x10545914087815e 0x1b8c14c8855135e 0x1c8c1e783c502c2 0xf8422a83df0942)) (q (w 0x5bc07a87d70afa 0x178c41d4197900a 0x20cc18082ed0d36 0x3d412480cb15d6) (w 0x201422681968337 0x20ea0cbc19b0196 0xb3447f8625054a 0x26bc2ff87610592)))) (q (q (q (w 0x2ac40d1c45b108e 0x66c0cb81d582ca 0x1f5c05783e101ea 0x16404380cb0002) (w 0xf144be86e28477 0x5e422a84a1079e 0x95e402844d100a 0x82c14881ed0c9d)) (q (w 0x178c138883b0dc2 0x20cc180869b0c8e 0x15f412480f504ae 0x1640438001015e) (w 0x209a0f6c23b0f82 0x1dbc22a845d13f6 0xb1c1cc83088533 0x2bac180815f02c6))) (q (q (w 0x92407a82bf0532 0x32c11d87c103da 0x2bc02c8001010e 0x21e0df80b48003) (w 0x2be05785570001 0x19ac3b0814b06cd 0x173c17385d1063e 0x11741f082ad073e)) (q (w 0x99c07b80f9059e 0x941f081d4816b 0x52e07a819b0196 0x5620dfc0f903b1) (w 0x144c54541d585b2 0x7b64a081e283b3 0x227c37084b907e5 0x1a6c34985e3055f))))) (q (q (q (q (w 0x32c1f080f51066 0x9143a7867a8567 0xc064ec879e85f7 0x263218bc5230a89) (w 0x78a192c3091282 0x6243c740918122 0x22d42ab876f0e86 0x1dc48741898b7e)) (q (w 0xa6412b43638e96 0x42af880d0566 0x155c40c81890f1e 0x155c2be886e84af) (w 0x155c12b87a90533 0x2014159815284af 0x3d440c80010b82 0x21bc3d441538f1e))) (q (q (w 0x155c024818902a6 0x1f02024c2570afa 0xc5a024c0490aae 0xe9c4b24153878e) (w 0x8e611c85988313 0x51409880830dc5 0x622041ca23027e 0xb9c319883f10ca)) (q (w 0x9241f082ad04be 0x117416786eb01ee 0x6264648998828b 0x1e3a0c5c1ab0315) (w 0xb8c16d42578aae 0xace2378b50855b 0x23aa16dc48116a1 0x65c09543178496)))) (q (q (q (w 0x20142d488190092 0x6260c489828257 0x1b9a0cbc0df15b5 0xa24555438982de) (w 0xc5618a86ee8733 0x18ea067c025019d 0x11d443143df8b86 0xff61898b1887db)) (q (w 0x61a203c5a70a65 0xb4c47a41878626 0x7f603a81fc8837 0x131a189c313074d) (w 0x34c0ff43a78b6a 0xc4e1b2831283ff 0x25fa1b2c2bf074d 0x20fc43282e70626))) (q (q (w 0x1bac32a80f901ee 0x19da189c2cf05de 0x21c32384f709ea 0xf84124819b162a) (w 0x3d41338025059e 0x12e41b08144810f 0x117401280b5073e 0x52a05ac26701f2)) (q (w 0x20142ab80491032 0x209a0a2c5570e86 0x1d0c024857d010e 0x123409585570f52) (w 0x21e2ab87a9028a 0x1682095c5a704e9 0x5162938a390962 0x166c51184071251)))))) (q (q (q (q (q (w 0x24041188145057a 0x209c2d38a9f056e 0x95c11d876f016a 0x1ea402488051032) (w 0x2d62ab829b0aae 0x2d422687f5010d 0xf1400540878532 0x24d42fe40b5879e)) (q (w 0x66e23b8a648297 0x4720c4c18905e1 0x1904139423b80ca 0x195c18f832a84eb) (w 0x11741f082ef0626 0x250c5154313859e 0xa52195c2cf0a2e 0x187c09486570aee))) (q (q (w 0x59c116875705e2 0x7f45b743618c16 0x7f61ee816b00ea 0x209c2e780f904cd) (w 0x2054276812b0d96 0x31440c80010fae 0x21c12b8049019a 0x9642d0412b8aae)) (q (w 0x9662d3852905ca 0x8c40a280830579 0x169c12c82b71202 0x7f439140838ede) (w 0x2034189822906c2 0x3143b787d707d6 0x209c16783fb019a 0x206412481690106)))) (q (q (q (w 0x1d0c12b8049017e 0x5162ab80870196 0x29540a284ab09dd 0x20c413845d0656) (w 0x28642e885d70da2 0xf8409584c9037e 0x206400087d7017e 0x9240b480cd018a)) (q (w 0x32c3a182570092 0x1ea44028557010e 0x1d0c4a385630aae 0x1ea42ab80870196) (w 0x2552000c2990aae 0x5944294049878a 0x3ac43940838c0a 0x4ae16582f0810f))) (q (q (w 0x125a0a2c6a90221 0x23c0ae41fd8a96 0xee01d8b3a8463 0x200a10bc21703c5) (w 0xfa453d42578456 0x22340c588be84b3 0x3644a7429989f6 0xd8606c87d88627)) (q (w 0x223420082d504b1 0x3d4012883f15e2 0x98c0f382f684b3 0x219414c41e7854a) (w 0xa6622e80f5107e 0x10121cfc00111cd 0x3d457f43a78082 0x22341d3825887d3))))) (q (q (q (q (w 0x24aa12cc83f01ea 0x247455a83a78c82 0xea203c45d059e 0x454200840308b6) (w 0x100201dc605107e 0x3421f3c46107ce 0x34601285cb0bf2 0x3a045c08b0149)) (q (w 0x2872052c38b075e 0x2624550438b8c4a 0xf1c1ae44418222 0x11de07a844088a3) (w 0xb6a245c6891629 0x192414942db8912 0x20f402e864a8913 0x20fc0fe405d82d6))) (q (q (w 0x84428e41fd90ca 0xf245a844a98b22 0x3dc59b43c987a6 0x12e601c85d08963) (w 0x12f606380c105cd 0x2562958095044d 0x20fc44684d10809 0x13060bc88de844f)) (q (w 0x131e1e383d10015 0x3ce07983390809 0x892058c0b101a1 0x17d431440d18b6e) (w 0x2ad453a4225845e 0x134e22e80f50fd6 0x96a26bc2cf0f25 0x185c0cc85f7053e)))) (q (q (q (w 0x3e45b981b314f6 0x178c4b5841904de 0x13820d9c2490c8e 0x32c08844198a46) (w 0x13d627e8a6089df 0x18d227bc5c3100d 0x1022282c2d5035e 0x43c14509867e)) (q (w 0x142623885088a37 0x50409f802b0109 0x21628d87808057 0x5062e084750619) (w 0x32408b801d07ed 0x1a9c44f86af0c0a 0x146e21f8986861b 0x6608a80190221))) (q (q (w 0x147615482a113cd 0x1a9408a809d092d 0x14ae07a8af10bfa 0x9cc00c84b90229) (w 0x1abc32386050ebe 0x14ac22d83671482 0xa84115861f0c4a 0x2a5c17882f50552)) (q (w 0xe458344b981ea 0x116c00c81151482 0x1804456875f04e6 0x196432e884115e2) (w 0x3d454b84b90caa 0x90612080ac8033 0xdc50144b987ba 0xde52f8111022e)))))))) (q (q (q (q (q (q (q (w 0x1872295c42d06cd 0xe456645338456 0x157e18d84088a97 0x122a2b5c2890c95) (w 0x64c273448b8492 0xde22bac763068a 0x274c24f8579887a 0x15ac1b1457b92b2)) (q (w 0x44004800d0ede 0x112c2bc43638e52 0x119637d84648ad7 0x92406280cd0005) (w 0x47c140828c8007 0x3ee06280fa8503 0x273a146c3e507e1 0xa1c53145798886))) (q (q (w 0xcee19d84d8850f 0x2a7226cc5c71111 0x5e443c45818b9a 0x163621d849e8b13) (w 0x175a2c8c24915e9 0xd6a2ccc0c30192 0x2a422d0c31b0632 0x1ec09d45a9890e)) (q (w 0x16fe2d98a2e8b57 0x66a2e0c5af0ca5 0x10f43f88ac70b5e 0x20ea0cdc44b088e) (w 0x23822c0c3e10b02 0x2684130854d0aa6 0x10661a5841884c3 0x174a0c0c1811235)))) (q (q (q (w 0x10fc00545c7854e 0xe941fe45cb889e 0x7fe0b481fe874b 0x126a2e6c46b0819) (w 0x12722e7c3cb0b86 0x155c14d449d888e 0x5d441781248537 0x143c25a45d381fa)) (q (w 0x176622e8a2c8bab 0xd1e1a3833f0015 0x10841d6838d12c5 0x176e449856c875b) (w 0x4722f5c51315a1 0x170c2ed45f981b6 0x17ee2ad879a8bb7 0xf2e1e583d512c5))) (q (q (w 0x181e24f84a508d6 0x183629e8237012d 0x228230bc45d10f5 0xc2230cc43307c2) (w 0x121c3cc461d8562 0x183630685468c4f 0x1ea42e2828505f5 0xaec292838e85f7)) (q (w 0x78441846298562 0x18d6098815a83c3 0x5b438282370561 0xbec3bc42378cf6) (w 0x117407a81e085f7 0x5160a2849883c3 0x33a1a9c35307f1 0xffc4198021007e))))) (q (q (q (q (w 0x227c41f83f107de 0x117424986a70d4a 0xf144b140cf87c2 0xf1421e879e878b) (w 0x29421e2c79f071a 0x9bc2c188770aa6 0x227c42486bf13da 0x1abc35386a50c8e)) (q (w 0x1c643d081670932 0x156c1ee879b0ab2 0x10a41de83450f46 0xbec3ca88e3078a) (w 0x166c289859f058e 0x1ea41d6840d01d6 0x1ea21fcca5b0666 0x8ac31243ff8386))) (q (q (w 0xd9c17a892513f2 0x18ee32f88490d76 0x229c35786a708b6 0x2dac0b383e10932) (w 0x10a41de87a50f2e 0xf1417d879511c6 0x1ea42cf82c7082a 0x193e1fc879d075a)) (q (w 0x1264357863b0d4d 0xcd41ee871902ce 0x1e5c32783ff0f46 0xf1421483bd0f4a) (w 0xb1c20a82fb0f2a 0xfe43ce83ad0b3e 0x1ea42fd87a911c6 0xfe63d485590f42)))) (q (q (q (w 0x152a00cc1650031 0x9cc08a85930412 0x181443282f50ebe 0x1abc352865f0c8e) (w 0xa8421f879b1242 0xb3c4c080170552 0x1034075810706ea 0x1d3c3d287970822)) (q (w 0x15bc1d68429077a 0x1ea447183f90f5a 0xbec3ca83c502ca 0xffe22e84f886eb) (w 0x1e541e283750f3a 0x238c1fc87ad05f6 0x33c3ce43758f52 0x1cb421f879b10c6))) (q (q (w 0xef41fc87ad06ea 0x33e1e283ad0852 0x1234067855b08a5 0x238c2be838d078a) (w 0x20ac47540cf8f52 0x117435b814c86eb 0xbec3ca89b10852 0x33c3d483bd11c6)) (q (w 0xeac20443f9878a 0x594431872c8757 0x247c2a986368a97 0x15bc1678b3f04de) (w 0x27e449289b10bf7 0x2124432855b0f36 0x1a9c352865f0c8e 0xef43cb84990d5e)))))) (q (q (q (q (q (w 0x3ac20a80cf0852 0x103420483450f46 0x258c17d87950a96 0xf141fc879d0756) (w 0xe341d687a911c6 0x11fc2428962819f 0xeb608386de8757 0x2e21e2c857167d)) (q (w 0x284c1ad40b987b6 0x143416c81ec87b7 0x27d20f6c2b715ce 0x16521fcc5270906) (w 0x16c04544a98952 0x151c2da809680b7 0x4241d6408b8a82 0x18de2ad87a8875b))) (q (q (w 0x258a2bcc5c90af1 0x256a31dc46b08e2 0x2922327c8371092 0x1d12329c077068a) (w 0xf6a331c7910512 0x21d21edc5b9068a 0x11740fe46698206 0xa5c0fb821683fb)) (q (w 0x1c41448b5a842f 0xc8e00e83228cdf 0xd22a7c54f1161 0x439b467381ca) (w 0x43fc46798e6a 0x10bc20f467b8fda 0xf441af441f87c6 0x23aa344c3270d07)))) (q (q (q (w 0xbc42c582070702 0x1a2e4fc892505ee 0x16120f9c29103e5 0x7ae15482ef03d6) (w 0x9ca148c76d07e5 0x1a361f080f5128a 0x7ca34cc47f10c5 0x13cc1c541f389e2)) (q (w 0x2b540eb85328717 0xe012800283af 0x1eaa279c64d0d15 0x2d5a299c7450196) (w 0x26ca326c43d08de 0x11ec2df468b8552 0x1aa6491869e8b7f 0x1b741b384610951))) (q (q (w 0x105c2c344a99692 0x3d453944178ae2 0xa4c4ba46b782ca 0x175c153824915f6) (w 0x227c1f780210d42 0x29cc35380f901ee 0x10cc1f08a3f1142 0x3fc08286d88043)) (q (w 0x2a741d2840081ef 0x29c454e410581ea 0x16321d2c4d1099e 0x11d43fd440188de) (w 0x7141ae44d1955a 0x25c422a83a68b1b 0x134407a82cf0c8a 0x13463a287ab074f))))) (q (q (q (q (w 0x174a10dc4750435 0x2fc06585330cc6 0x156c3f788e510e2 0x13dc2b645d38f22) (w 0xe9c41444f7891a 0x23940b783df0392 0xe9e3fd84d90f86 0x86c1d3857f0e89)) (q (w 0xbc1c1457f8f22 0x2dc3a6804f0d5a 0x15643a286630232 0x15fc26487910ab6) (w 0x2dc10d83a6816f 0x1c08540b78f22 0xbb4323885e800f 0x2a7442a85810d36))) (q (q (w 0x1f0c2ac8a490666 0x1fbc1f088e509b2 0x14003410b8ab6 0x1e3fd810d0216) (w 0x44c2ff88ff055d 0xf84057800700a6 0x1564407881d0ff6 0x86c472855b0fde)) (q (w 0x1ba458e86ac800f 0x21c40bf8aaf00ee 0x1c3a286630ab2 0x1e442e980b7102e) (w 0x13444144007917a 0x1f0c0b783df0392 0x21c43c88289050a 0x1e00387fb09ee)))) (q (q (q (w 0x198c07a88bd0ff5 0x22f205bc00701d6 0x3d43a2410b81d6 0x2dc08587fb010e) (w 0xf12003c791000e 0x1b2436286470e1a 0x40c0914087859e 0x42e2238ac0816f)) (q (w 0x292a08cc06d0bf1 0x27ca10dc3550722 0x16bc05c42af8cce 0xbb609883f48173) (w 0x7f21d3c4d5117d 0x7f62fe86050d5e 0x136a1e2c0071049 0x2a2a1fac33901f2))) (q (q (w 0x12042cf44d18a42 0x101c075839889b7 0x1e4441283c5100e 0x1d142e288810f86) (w 0x2094331856d104a 0x20921ccc74502d2 0x68c57544f79616 0x32c1f080f510a6)) (q (w 0x201c3ed881d02ca 0x20a20d1c399078a 0xf14403845d09ee 0x1c9227bc1a30f86) (w 0x26440b181ab16fe 0x92407a84f715d6 0x32c0d187c3050a 0xf1440383e10732))))))) (q (q (q (q (q (q (w 0x20944728791104a 0x74c29c8a0a8347 0xe0a1ccc3830052 0x231a1c1c399068a) (w 0xb24178439988aa 0x2494381865f078b 0x13de17d87950542 0x144229cc3d91595)) (q (w 0x2482100c2010736 0x15bc59f439b82ca 0x13a427287ad0a26 0x1a4c38484030666) (w 0x13a617d879511c6 0xffc3d682c7097d 0x238c0b2802108aa 0x1e5c3d282fb0f2a))) (q (q (w 0xa841278af2897f 0x20fc4df826e8aff 0x1c4459f45d39082 0x9cc3468647099a) (w 0xb3c07a83e1074a 0x192436784ec874b 0x17e62b7863f165e 0x1042748b2f07f9)) (q (w 0x1e5c2fc82730356 0x118c16780f507c2 0xe943d184f908c2 0x1e9402c88e30ade) (w 0x1efa1fec2fb0f2a 0x9bc2548b3f049e 0x191c597870f03d6 0x1a4c4b886550df2)))) (q (q (q (w 0x100c2e9868d0d36 0xb3c23183a507fa 0x238c3cb856f09f2 0x156c3cd805907c2) (w 0x3d417d87950f4a 0x1eb21d2c5db0e5a 0x6b21fec3a50b7e 0x187c31185d10b32)) (q (w 0x944127826b03d6 0x6c40d784cb0ce2 0x13720d6c849113e 0x9c416385510bd6) (w 0x153446141eb84e6 0xff43d181eb035a 0x197c32386050d8a 0x2a7434d86930d2e))) (q (q (w 0xf842e188e30f2e 0x1e942ad879b00b2 0x1cb407a82fb0f2a 0x1661d287ad0bb6) (w 0x2afc0d6c1c713c5 0xc042ac83d913d2 0xccc2ad85c3091a 0x5bc4ea405980b2)) (q (w 0x16602c877883d7 0x10242ac83b30d3d 0x15f421e89630b86 0x170c31d849b11c6) (w 0x27ca128c0590f3a 0x6b61c88397035a 0x170c0d684750935 0x1643ce89d904a2))))) (q (q (q (q (w 0x51c21342518ef2 0xf2c31d86070b9a 0x170c12883d5019e 0x188a02cc0590f3a) (w 0xeb420640cf8b32 0xcbc037835e828f 0x9ae0378a4484a3 0x1ae43968165147d)) (q (w 0x11542ca870f115a 0xb3c1d6879b081a 0x1e7c3d6856f0c6e 0xbec3ca88e300b2) (w 0xc0424381468603 0x23f41d58408828f 0x15bc22a896c8603 0x10cc17d8795059e))) (q (q (w 0x1e7c47186370f36 0xe96431839180b2 0x1a9432388650bf5 0x13721d5c6af0d4e) (w 0x247c4758087035e 0x4ec0b587190782 0xb401884a70262 0x9ac1af87a1068e)) (q (w 0xeac1cd83bd04a2 0x1d5c14e82a908be 0x1cb44a484f712da 0x1d3c20680eb074a) (w 0xb3c2b787970f4a 0x1e6c21982fb0f2a 0x1643cf88e30c6e 0xe441a287a30666)))) (q (q (q (w 0xc60a3806f0602 0x21e00584c704d5 0x21c018847f0a95 0xbec3ca8301067e) (w 0x51c03780590f3e 0xab40d08b648063 0x11f42cf82e30a5e 0x16b40e187cd010e)) (q (w 0x1403780310f5a 0x2282018c74f028e 0x183c1f1841f0166 0xa8415482cb123e) (w 0x257c4b683570d4e 0x114a043c56f092a 0x1de2059c36906e2 0x5ac1da40318062))) (q (q (w 0x70c03a824707ba 0xffc00c87ad0e32 0x1e942ad879b097e 0xbec3ca88e30f2e) (w 0xc43ce80590f3e 0x179a0a3c779063a 0x642e981150672 0x1a3c34284bf0c0a)) (q (w 0x285406183ef0192 0x1e8c3cd843307c2 0xffc3d681c30ab6 0x5943cb87a501ea) (w 0x1643cf82fb0f2a 0x238c0a380310f3a 0xccc3a6892e828f 0x1cb417d87950d2a)))))) (q (q (q (q (q (w 0x1e743cd88e3028e 0xc602c879f0062 0x73c0fa802f0351 0x24bc3a6812703a2) (w 0x12ac0188ac8805f 0x16c40a3872d0512 0x1cb43bc80770ab6 0x17242604031828e)) (q (w 0x36e06d823a80b3 0x2d62093c16f0939 0xb342fa4147888e 0xc601887a88477) (w 0x49a128c3451549 0xde41a3412788f6 0xb8e0b382f084d7 0x2ad422e885d15e5))) (q (q (w 0x10fc4e442fb82ca 0xde607a84068603 0x5ac09c8a790561 0xe4616e82b08273) (w 0x1fba030c06114fd 0xc21d2c7fb0346 0xd140dd43ab8aba 0x6321d6c4d91476)) (q (w 0x2d1c16b418d8196 0x2c54155861704e2 0x10cc1248aa101ea 0x1a3c2f1864707c2) (w 0x9c606588610d0a 0xb5e584878305d2 0x2c2416b80850749 0xeac2ad8b090f02)))) (q (q (q (w 0x151c11185ba85af 0xb12111c2f90a7e 0x1c0c1f288410bc6 0x9242c188e911da) (w 0xc9411184fd0196 0x63414e82ab0546 0x16a43c9856f149e 0x1e1c3c487910866)) (q (w 0x25ec3a5878b0f02 0xb5c2ab855b0ab2 0xeac5848a63004a 0xbf431442238b8a) (w 0xb5e37a8458858b 0xa1c1118b090e55 0x1ce426c872a8447 0x29ac02389f285f3))) (q (q (w 0x1e4a023c3d90cce 0x86c0e480470386 0x11e1ec84a50ab2 0x72402384730f25) (w 0x156c58485c50f0a 0x32c43d40478446 0xbf45338ac685fb 0x1294210842908aa)) (q (w 0x3d40e485c507b2 0xf64252844b0ab6 0xf644ea42fd8b8a 0x299c3fb43258b8a) (w 0x129421082fd064a 0xbf60e485c507b2 0x86c306839704d5 0x274c2ac83ad0ab6))))) (q (q (q (q (w 0x724252842105fa 0x1e142c785c507b2 0xeac11182f91612 0x11e0b68047050e) (w 0x28542ff85531145 0x1862111c0cb09de 0xfc566426b88ba 0x25b415582a30422)) (q (w 0xd5c53980c5019a 0x9ac4c5856f0bb2 0xfe21983e108ba 0x23ba108c46f05d9) (w 0x140a099c47d0266 0x11f4206426b870a 0xbe622188d885db 0xda17ec4b10805))) (q (q (w 0xee40aa4037906a 0x934593415582b2 0xf642e48588849b 0x8fe11f85d4864b) (w 0xd5e25184210949 0x201a1c2c46b1581 0x225c53043ad800e 0xed603b802e8767)) (q (w 0x1a4a1dcc2a90c49 0x10f400543cb92ba 0xf6415743e38896 0x10a427e85a4855f) (w 0x195c381897914c2 0x15bc1ec88ff0bc6 0x1b0c58143e5854e 0x32c3e287b510c2)))) (q (q (q (w 0xd2c27243fd86ee 0x2324418434b8a46 0xddc13843ff938e 0x107e00081a304e3) (w 0x70408244218e8e 0x10bc420883f0c06 0x17843198639086e 0xf8407a80cb1076)) (q (w 0x41600081a3054e 0x1f142e189cb0e8e 0x70641084c909b2 0xbe03b8559005d) (w 0x70440484210512 0x15743fe83eb0062 0x443081a28383 0x7060e087928843))) (q (q (w 0x11c44083770f89 0x20a2213c55d0062 0x22243e2855706ee 0x109e2ae8031084e) (w 0x194c37483db0705 0x109c3a3828900ee 0xe0e0e0855d07d6 0xd7403188dd0d61)) (q (w 0x202431e880b0052 0x1e4c0e083450706 0x70c0e0c9150ab2 0xf6e1538aa08707) (w 0x186a213c2c90afd 0xd72225c1290ae6 0x2961ad84e5014a 0x6ca229c55b0e69))))))))) (q (q (q (q (q (q (q (q (w 0x2cfa235c2ef040a 0x6ac43284e30a26 0x15bc4bc893f0df2 0x11f6144845288df) (w 0x1f8c58781970621 0x65e23e84530ab6 0x19bc32f82e30e3d 0x12440a681ab0e22)) (q (w 0xb3c15385c30fca 0x15b4229855b032e 0x11f42b6419788fa 0x1f9412983b485c7) (w 0x156c2ac82e30b5e 0x11f40cb81c108a6 0x155c3f741978756 0x65e0cb855b05c7))) (q (q (w 0x65c3d982870e69 0x12cc39b41978ab6 0x1c2416881b28623 0x942aa86770cae) (w 0x15bc15383e10492 0xecc4b041b3859e 0x15bc0d984af095a 0x1c2446341b3854e)) (q (w 0x63c21c855508c6 0x13ac365866d08de 0x7042b7818f8366 0x1cbc05782a70b7e) (w 0x9426484b30e7e 0xf842ae80310492 0x6ce0238311032e 0x924153818f015d)))) (q (q (q (w 0xf8440080250992 0xeac0e181c10ade 0x65c0d987f30f6e 0x155c1d640af808e) (w 0x157401740af815e 0x2bc0cb83eb0512 0x63e07d8b10805f 0x97c001c03d0005)) (q (w 0x191c2f1891d12ee 0x218201ec249059e 0xa9c44f82671656 0x940a682f30e12) (w 0x7020d9c43307c2 0x1cbc0d9826789a2 0x19e43a28737008e 0x2bc0cb83eb005e))) (q (q (w 0x165c320891c805f 0x1024207845501d6 0xf438840af859e 0xb462ab8744807b) (w 0xc1a179c1970866 0x24cc4ab815f08aa 0x15bc16788ab0356 0x155c1d682a70852)) (q (w 0x9241798739005e 0x702183c55d0062 0xbcc39c83070b82 0x11bc0e042f38852) (w 0xc415382490386 0x2472179c2f30aba 0x25e438186470006 0xc1e15382cf0922))))) (q (q (q (q (w 0x924137800304d9 0x9b617982d08007 0x115455780f70819 0x15bc499895702be) (w 0x138c1d681ab054e 0xa242ab82491516 0x165a07bc383059e 0x3fc2068455007a)) (q (w 0x72c01381950636 0x144c29b80af09be 0xe0c16785c301ee 0x9b4144856d161e) (w 0xfec0cb855d0062 0x298a013c363005e 0xf6013872f116a 0x2a2c443853504a1))) (q (q (w 0x2be013802f007a 0x2bc01383ed0f6d 0x22d4531802f007a 0xbe3c28027804e) (w 0xf617488b5029e 0xa2a057c0270e55 0x3de2e1856d0aba 0xe2c4a8841d0c35)) (q (w 0xf5415940ff8752 0x5fc55d830f093e 0x70c0e0846f0852 0xeb412482a70b86) (w 0x9c057802f0aae 0x9c01e877b0756 0xf6013877a805f 0x1e0a057c1031211)))) (q (q (q (w 0xa1c01e414f804e 0xab201ec0270e56 0x5c402d417f83f2 0x1564013878680b7) (w 0x7e62ac8786832f 0xf401782cf04cd 0x1e2c32f846a84a3 0x940a684910e22)) (q (w 0x9c2648383054e 0x53c0cb803d005e 0x1c520a7c3ab04a2 0x2a41b5815101a6) (w 0xf5c03e840d00b6 0x1a640818b5101b6 0x6ac39587170696 0x57c0a783630922))) (q (q (w 0xbbc11482f102ce 0x157401882a7005e 0x2a6013803d04a2 0x2dcc1bd820d01fd) (w 0x23fc5a888310b26 0x195c1a5869910ca 0x6ac3c5872b0caa 0x7042b784910152)) (q (w 0xc412482a70386 0x9c01284c90aba 0x9440a7803d005e 0x155c3c8402f832e) (w 0x56a013c02f004e 0x16aa017c08d05ca 0x4b40178395056a 0x1ec1ca403d81ae)))))) (q (q (q (q (q (w 0xc6a054c02f0276 0xa206dc3e314d2 0x27741ad40b5816a 0x13405240ff8692) (w 0x22a424a40438086 0x6642a788ba809b 0x53e14f8982814b 0x1fcc40081050f6d)) (q (w 0x23143d941518fca 0x9c0e083fd0fc6 0x65e1d58557074a 0x65a0ccc3770fc5) (w 0x5440ec81978386 0x13240cb81508383 0x292a0a8c3ab004e 0x6ea0cbc4e10a6a))) (q (q (w 0x70e2e288891476 0x3fe002833101fd 0x139c0e281970ad9 0x15642ad80ff0376) (w 0x54423f840881ff 0x70c07f8a490016 0x13845258513075e 0x70207fc5590ab6)) (q (w 0x5461d580270992 0x44c10580391659 0x1a6c323860510be 0x100c4d382ab0546) (w 0x3d406583e10b02 0x9243f988010fca 0x65e17481508073 0x9c40cb80470f65)))) (q (q (q (w 0xd142ab83a50072 0x132401383ab0666 0x70602387b48377 0xe40dd87e306ee) (w 0x3fc1998345074a 0x9c1d584c90ab6 0xf1c2c640398aae 0xdaa07fc341146a)) (q (w 0x22540c9806f020e 0x1ba40a888ab1166 0x15641d582530ab6 0x22520c9c0470072) (w 0x156c0a888ab038a 0xe60c980470072 0x5462b78b011239 0xe42ad897b032d))) (q (q (w 0xe601c80470ef6 0x3fc1ec8b3d0891 0x43407b89d90b86 0x277a07bc039004e) (w 0x26e428982290b86 0xa9c01380f502a2 0x3fe1d58557000e 0x1f8c41d85c307c9)) (q (w 0xeac153802701fe 0xe0c2ab8039000e 0x2762013c55b01ee 0x29244bd84e7038a) (w 0x156431e80b50ab6 0x11c01c8027068a 0xaac0f88584804f 0x10f400780da8073))))) (q (q (q (q (w 0x126c10d856b035a 0x156c2ac83d906e6 0x1c23d857d0b5e 0x2d62d7856d0aae) (w 0x277a06dc27f0061 0xec41db89e9038e 0x76c28889e281ef 0x292c34f88510432)) (q (w 0x11d456e40ff87b2 0x214410c89e30726 0x170c2ab855901fe 0x64e1ec8027016a) (w 0x151435481c713e5 0x64c30a419787b2 0x15640cb80970432 0x27642e1802701ee))) (q (q (w 0x156c05a855707b2 0x2b040d680fe81ef 0x170c4ec85570ab2 0x2d605a80f7004e) (w 0x16420c9c4290bc1 0xb3c4c14197859e 0x170c08541ad8492 0x1a8a05ac0f7016a)) (q (w 0xfba07bc1070212 0x8ea085c3e10866 0xae401841bb8592 0x7161e781ea8387) (w 0x24e20e3c64712d5 0x4b40aa41d981be 0x76e0d7827282ab 0x33e0d781b1019d)))) (q (q (q (w 0x13ca057c33f015d 0x3a401841f1882e 0x82e3bd82a701d3 0x167210cc4710b9d) (w 0x1caa11dc5290a86 0x11c2ae88a511ee 0x121c15e42518866 0x156c128878084cf)) (q (w 0x16c544893a84db 0x59c38b83d700fa 0x40c023877b02be 0x16c26b894880b7) (w 0x1e0421983770e56 0x11c3bd82a70ab6 0xeac3c8826d0f26 0x1f6074893880b7))) (q (q (w 0x154c125820706e9 0x79c21689c705ee 0x177441f865d04ba 0x17fc2fe860311fe) (w 0x214c136c165054e 0x1df40b28939017e 0xdec01387890f16 0x1caa137c0470ef6)) (q (w 0x1f43c1826f03b2 0x2ba203ec05b0f22 0xd4403481d994de 0x1c5c1b4802715f2) (w 0x16c023877b02ce 0x224c0b48a6c80d3 0x6fc0c7426f8062 0x861f082490042))))))) (q (q (q (q (q (q (w 0x1df413782a70bbe 0xdec023877b0f16 0x1e4421980270f12 0x16c3c1807d0f02) (w 0x1541e1406980d2 0x181435281150736 0x188434d883f0cfe 0x116c58885d10806)) (q (w 0x29cc06480c3030e 0x59407a89af152e 0x1e2c3be80690e56 0x1e241bd80470ef6) (w 0x1e4421983e1004e 0x16c3c1807d0f02 0x1084041868e80d3 0x20e3c180470ef6))) (q (q (w 0x177a0c7c0dd0061 0x374018826f854e 0x2fc041872b01bb 0x1f43c0843300d2) (w 0x11c3bd879100b6 0x1e4421980dc80b7 0x244405f80470ef6 0x2b9423f8b5080d3)) (q (w 0x1a640578b5080fb 0x3760848a8c815f 0x1214205834d1519 0xc406e87d316a2) (w 0x1cac02d879106ee 0x376023877b00d2 0x252a03ec07d0819 0x10d42ee40dd81ba)))) (q (q (q (w 0x3a4136c5ff04da 0x9c3c4878b0efa 0x1e0410587830ef6 0x214c02380bf0106) (w 0x1dec0b280bf0f06 0x1a439580dd008e 0x1aec0fc40698f22 0x208c02e40838d4e)) (q (w 0x15bc2c187030e3a 0xe0438b82510f26 0x20c1cd8a41077a 0x11c21988a50ef6) (w 0x20e057872a80bb 0x1763c8805b00ba 0x11c3bd81650105 0x6bc13a8b3e8107))) (q (q (w 0xd9c1548625123e 0x1d5c043845f1302 0x9443c984d70ade 0x1df403e80eb084e) (w 0x1dec01387890f16 0x1742198083008e 0x16c04187910f02 0xc5c12e405d8ab6)) (q (w 0xbc417b820703ce 0x15c4216895e80fb 0xb6c0d987928107 0x156c3c080470ef6) (w 0x1743c1805b0f22 0x1e44219894a810f 0x3761e4817a815f 0x5943958af90c95))))) (q (q (q (q (w 0x11c3bd81670e2e 0x156c05981ff01ba 0x21c2468371011e 0x1cac0b3871700d2) (w 0x376023877b02ca 0x28e0ad82170145 0x6cc3c985ad09b5 0x1dec3a581e3052e)) (q (w 0x14d426d415b808e 0x28ac316417b8b46 0x5ec16382ef037e 0x24942c389bb0a9a) (w 0x18fc35387010926 0x42c343890d0cae 0xd4056831d077a 0x56c0f281fb03ee))) (q (q (w 0xad4018826f018a 0x4ec14e80a3011a 0x1d2c00b806500f2 0x11c3bd80270f12) (w 0x1e0c1f081310e2e 0x1cc08e872a806b 0x57c3c0803514de 0x59439581670e2e)) (q (w 0x156c023877b16a2 0x1a402d879101ba 0x196057808700ba 0x5a404c803503b1) (w 0x212a01ac55b0f02 0x8404cc4ff0782 0xc43c382a704de 0xd438b855d0ab2)))) (q (q (q (w 0x1e2c3be855b0f02 0x11c3bd80270f12 0x157445240218f06 0x134c3c9851b0f02) (w 0x9c3c480470ef6 0x2d443c180210e56 0xf1c0bf8ad28043 0x1d2c01ac5270b5a)) (q (w 0x231c01a87928147 0x1d2c24a86a510ca 0x2b4a01ac0470ef6 0x28c4dd40c58b5a) (w 0x21c02d8021006a 0x1e44057805d00d2 0x9e4018402180ca 0x16e0cf8030806b))) (q (q (w 0xc202ec1a70061 0x394018406584d2 0x21e06b803080d3 0xc2051c0d50061) (w 0x158c01840af81c2 0x35e2b4803081ab 0xc206ec5670061 0x69401840e184ee)) (q (w 0x4ee12981a881cb 0xc20adc8710061 0x1c74018417b856a 0x67e1298b5282ff) (w 0xc20d2c3950061 0x27bc01841a79086 0x6fe10780308353 0x14ca0ecc2530501)))))) (q (q (q (q (q (w 0x19cc01841e784a6 0xf601e803083ef 0x263a018c0a90061 0x7400d83f30aa6) (w 0x2b61eb80ac8153 0x7e63f680270fcd 0x11920fdc6bb11d5 0x15bc2c988310752)) (q (w 0x81e15083b883ff 0xbe018802f02f5 0xdaa018c0e706c1 0xe220bdc0e701b2) (w 0x40d1420b87b2 0xd1c22887dc8347 0x12cc3c1420f8ea6 0x1b1459a42178ff2))) (q (q (w 0x10cc183826e84a3 0x156c3f183ab04a7 0x1fe410b87f3021a 0x29f43fe42178f6a) (w 0x85e3fc8289042e 0x85c3fd836f0ff1 0x1fe44e587f90b8a 0x94432142178f06)) (q (w 0x5e60bc81a884a3 0x6a626d85311369 0x2c8427d83a704b1 0x219441f845d01ea) (w 0x20fc22e88be84b3 0x424211425d90ca 0x9a62ad878e8213 0x2b02138c5590f1d)))) (q (q (q (w 0xa13ac5bd08ea 0x155c01040038196 0x6cc0d142778f1e 0xe8415381f08367) (w 0x240411d82b683e3 0xcea11dc3d10a16 0x9e633586d70a3e 0x1e3a13ac44d04e9)) (q (w 0x1e1423a816f0392 0x27417b41c984ee 0xdcc07f409b8136 0x126a13bc0270b86) (w 0xdb421e80ff08da 0x9dc5a8427f87b2 0x9fc0f5827104d2 0x9c042827107b2))) (q (q (w 0x724134878f0b86 0x1e14010878e83d7 0x9a40e4808503d6 0x504023867a8043) (w 0x2142228058810b 0x216141802080b3 0x820a0c2850041 0x2d4010407180e2)) (q (w 0x7260658902816b 0x820f5c1710461 0x74c01040e581ca 0x8c602d802083a7) (w 0x8202fc05f0041 0x15d42d041b98372 0x6de0db802084d3 0x522085c10b0345))))) (q (q (q (q (w 0x64401a805b048a 0xd60e18021037e 0xd202dc4b30041 0x272c0104035831e) (w 0x6460e780208293 0x6fe1fd85b904d1 0x7fa058c01f0161 0x59439041cf90ca)) (q (w 0x59c39c41ff8e26 0x21c09f426982c2 0x734010413f825a 0xc6405a876e839b) (w 0x1ab41bb83aa84e3 0xd8c13886d90aae 0x1a7418c80470ea6 0xc643b7855b0fb2))) (q (q (w 0x36e06d802084e3 0x9de35685570fb1 0x7fa003c557000d 0x1a540d141ff84d2) (w 0x9fe51f81a284d3 0xfd2140c5170a09 0x13c450d42838362 0xa2e16782fa850b)) (q (w 0xf209cc3910271 0x1174087403d8022 0xfe01f81a2821f 0x9f2017c16b005d) (w 0xbfc162427d8196 0x2a606480a8852f 0x82144c2890041 0x684010423d847a)))) (q (q (q (w 0x90e12180208343 0x82122c2450041 0x91c01040e181c2 0x8d611a8020848f) (w 0x82119c2330041 0x1dc010407580ea 0x1ae035802080ef 0x82033c0670041)) (q (w 0x6d4010406380c6 0x1be0378020836b 0x820e5c1cb0041 0xa9c136402183a2) (w 0x9b6381858283a3 0x283a159c07706b5 0xc6c15942b580ea 0x9c6086836304e2))) (q (q (w 0x9dc1bb80470d45 0x15ea15bc2710d9a 0x3ac2af81c902be 0xa9c12488bd08ea) (w 0x170c2b681410d46 0x1b3413b82b70db2 0x26020e4c7d904e2 0x156c34e42b7854e)) (q (w 0xae63ec81c98392 0x4aa15ec55b0fb1 0x1ac2095c1610d16 0x58416780150172) (w 0x1acc06584770916 0xddc36c82a70572 0x9c436682bd0d3a 0x1f6402386a304ee)))))))) (q (q (q (q (q (q (w 0x2e63ec83ab002b 0x31c089801b04bd 0x2b612380ac8227 0x9c62cc828d0bad) (w 0x9de40c80470f79 0xa3602385570f85 0x78a15cc0e10609 0xc2a15ec23d046a)) (q (w 0x1dc08e42c58866 0xb4603b835c823b 0x3ac0cb815f1531 0x1c4638455081a) (w 0x39a16dc5c30756 0x10fc09942e58b96 0x4ce3e682e514b6 0x40608080fd0171))) (q (q (w 0x102a179c5ad0291 0x1d9c1a38af70906 0x18c05c42ed85da 0x204c0de42fb80de) (w 0xc16194868285ff 0xc1e0d581950399 0x2d82185c2470e61 0xc3e08f812300be)) (q (w 0x8560e982150321 0x2e2188c23d03a5 0x574096812f0122 0xcc10a409182b2) (w 0x9c1fd80050a5a 0xd72019c0770512 0x74c10a80510a76 0x1dc14480270322)))) (q (q (q (w 0x4ec0c7412f8292 0x13c010812103ea 0x292413d835100a2 0x4bc03b8289004e) (w 0xfec01985590ab6 0x13e25b858a8067 0xae2019c0331009 0x732028c24505c2)) (q (w 0x131c522412f8342 0x78c11881d28277 0x22da022c1b5008a 0x8d404b4149836e) (w 0x187204bc4b50a7a 0x1140e541838306 0x3c00580b8808b 0x100423c800b8026))) (q (q (w 0x12941cb800a801f 0x128a009c9d306ae 0x52007c579001e 0x1fca00ac05f00d6) (w 0x8c40d3405f8066 0x240416182668323 0x69e047800a8343 0x4a42b9824f0529)) (q (w 0x8bc31586090bee 0x224c0c881a48253 0x6d604288f28323 0x2a0e5c17d1299) (w 0x169c1fc87070476 0x7d60b4811c839b 0x128a11dc3d904a9 0x11cc1ec85b302de))))) (q (q (q (q (w 0x9561188310849f 0x14213dc5d50015 0x1ce2028c1c30b6a 0xcbc0df405f80be) (w 0x6e41a280770566 0x3f400a41b99156 0x1ec12041bf824a 0x6dc010424182d6)) (q (w 0x4c401741b7846a 0x9ac162402f8902 0x3b4558423595f6 0x9ae01285d70b32) (w 0x2e214ac1070171 0x260088009001a 0x3638d87c90615 0x10c1c6817b06a5))) (q (q (w 0xd14459835b06aa 0x2aa008c009064e 0x10e0b58731034e 0xf3400540ab848e) (w 0x91c398804302f7 0x5f40428302834f 0x53e125814e810b 0x21fa05bc169016d)) (q (w 0x1c405b417d8046 0xefc112424b8512 0x117c447832b119a 0x197403e42b9859e) (w 0x1f62ff860311fe 0xb3c17888d30005 0xa6c19080a48007 0x206452a85d7014b)))) (q (q (q (w 0x71a14dc2490fae 0x165c4668711040a 0x71e167845f0a32 0x71c3b080a505cd) (w 0x2b7c07680f10536 0x20640658165108e 0xb3c12485570fae 0x6bc1288a4e814b)) (q (w 0x816124891f1456 0x1c8c0388707034d 0xae20d3c15f02ce 0xef410f4251923e) (w 0x94440a8a271166 0x206452a88eb1466 0x1dc16782490fae 0x1094204421f854a))) (q (q (w 0x1d34514802d0286 0x6e451382b31492 0x97a016c077068a 0x191c2f18977060e) (w 0x165c46687110452 0x247c1028a551466 0xa74152802d102a 0x1f5c40c81ad029e)) (q (w 0x50e03b82cf0492 0xb410f82051029 0xc14e82a5053e 0x2943a181a70286) (w 0x155c3eb83eb07f6 0xb6214842b0862 0xfe438381a10dc5 0x155c01688270b4e)))))) (q (q (q (q (q (w 0x69c3a1402d8012 0x2d0c0be40a582ca 0x50e47f86f304c6 0x10e3a880430e45) (w 0x23ac0ef81431355 0x53c218842b0ec2 0x8a4115804282fb 0x68638380439452)) (q (w 0x13b2001c0030359 0x77c47586d104a2 0x1f5c40c84310856 0xc14f82a50492) (w 0x68417a400387f6 0x13b451588410caa 0xc0e386490d9e 0x7341248827059e))) (q (q (w 0x1f5c40c84310856 0xe004802d014a 0x23341df82a50449 0x117c28a888f0312) (w 0x1c8a016c14f02fa 0x29651487510156 0x178c27787650de9 0x2ae06582490c0a)) (q (w 0x227c30180a91385 0x18fc32282e711fe 0x3c40e38a2b0ec2 0xb3c423802d01da) (w 0x155c001402d8492 0x92c39a400391ce 0x2a60b381650e3e 0x4cc01889390dc5)))) (q (q (q (w 0xc60048a1f0f9a 0x10cc3f68429104e 0xb5a0bec003104a 0x6b40cb83ff018e) (w 0x6260b282a7059e 0x1d0a0d0c0df03e9 0x39c4d481a10312 0x1f5c40c842902fa)) (q (w 0x209421987ed086a 0x1dc05b417d8006 0x6863318745016f 0x1bd4508860b0895) (w 0x3b400f81af1082 0x171c4c289830caa 0xa9c1248ab30b22 0x99c2cf81e5058e))) (q (q (w 0x16b41798735146e 0x1fa43e387f10152 0x10b4219855b03f2 0x62200fc00902fa) (w 0x2da054c7c70fd2 0x2a439a80b78512 0x10cc21a801f0ab6 0x8f413d401f82fa)) (q (w 0x20a43e68267130e 0xb400484291102 0x5942ad87ef0196 0x9c40b881d0fb6) (w 0xc0be801f0342 0x7e00481cc8007 0x2a016c5c30709 0x8642e1802d038a))))) (q (q (q (q (w 0x10a42ad87e5005b 0x73c31940a98006 0x20041fd83db059e 0x10bc1d6819f0f9e) (w 0x12e2076c3ad086e 0x1ee0b5807b00ea 0x110407585d505d9 0x99c11e807b03fe)) (q (w 0x16b439c819f054e 0xeb407688090012 0x1ee00180a90aae 0xa240b48103061d) (w 0x10a4016800300f6 0xc56b880480f7 0x8da001c07b0852 0x156c3d985c50282))) (q (q (w 0x1f0a03dc0090006 0x1ec02387b70866 0x23aa03dc0030aae 0xb7418440a98556) (w 0x52c27740ed82da 0x6ac10e815d01d6 0x3b40f641418492 0x3441228009057e)) (q (w 0xc03d87c10852 0xc4c1c881588297 0x240b68107025a 0x5f4477840a82fb) (w 0x1a220bec00901ce 0x5f43e8890b0eba 0x4f2073c0e71352 0x36409683130272)))) (q (q (q (w 0x1fb206cc00902da 0xc3e0842901ce 0x52c40288250866 0x10a4260407b80f6) (w 0x1ec00187c10b92 0xe214807b005a 0x26a403c80670301 0x90c0b6808f02ba)) (q (w 0x19e0838412805b 0x19f43e8847f0021 0x28a40148a248023 0x14340a9872680f3) (w 0x3b418486e305b2 0x9143d8816d0e0e 0x1d2417480d1057e 0x24dc550407b8012))) (q (q (w 0x113c21f800a811f 0x10fc1a3807881a3 0x1e600480e7089e 0xaa04ac1410129) (w 0x4ba015c00916ce 0x55405c406f80de 0x4240de806f1352 0x1fb405980950056)) (w 0xc7c519402b8fa2 0x1bc44168017033a 0xc07589a90446 0xbc7d71032))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,14429167669),(3,16711950460),(4,163),(5,14631420108),(6,923343485854547984),(7,9445746392767397372064),(8,136354945753301),(9,9445800442560465469600),(10,84122438541365),(11,303083654687402390642077176763533358950881588534255636),(12,2535563673064448460008581669003281),(15,17114833111),(16,101166882275464),(18,67),(19,2040039),(20,13960265861),(21,12656157506242983614268905933061782589890758792461511794360345),(22,74961592138863468164399249),(23,9408825854980640612404),(24,1148554259187032277),(25,123155570753623),(26,12953264180),(27,479174070493839378320782106385083955093524),(28,114859316620756203868667949),(29,589437682971393781237757212902465940373508),(30,9408839364679943987252),(31,314468810091766587698415312928),(33,1117012558717788207),(34,56221839806623086982258740),(35,2040001),(36,123709823770784),(37,113260906021007),(38,38387453493361539474243616),(39,114852565022341691370676284),(40,17114341428),(44,16980385985),(45,16711950489),(46,101166680678452),(47,123159664394264),(48,101165808427143),(49,1122439),(50,846777896022474804),(51,122060220711059),(52,10000310324),(53,10268778629),(55,96768634437765),(56,10268844169),(58,1187977),(59,1253513),(60,136353871995073),(61,139104865673409),(62,382494994515688989014953727337641728540692),(65,4612122919274396745760),(66,869299194305052825),(67,10000425012),(68,1216014784571498502),(69,71335109796399012845584558),(71,4612235508163488948244),(72,67102393526068135914029188),(73,136354543149262),(75,77380624464301681490378957),(76,309515538777373061912037949457),(77,11806281034482084618249),(81,84122639949876),(82,16644784144),(83,7674638251220450508936),(84,20771337592410081520240228794521526318),(85,1072176063635361215153327833113),(86,923325894273106056),(87,84122639835188),(88,3099219650765100589062),(90,2040033),(91,16711868569),(92,9798992004),(93,77078319276463826516295840),(94,10067542163),(98,140204444344510),(103,2150190459327278751536607739977749),(104,14832804046),(106,2072628),(107,1744948),(108,8117526765265772241041),(109,16711622708),(110,1876020),(112,12953526324),(114,11074052148),(116,14295408692),(119,15089828501747556081668),(121,12618036868861837647879),(123,968379483135443008),(125,14647097636781151133702),(127,633902076201855196124281471180),(128,10268893316),(130,32040297747438611066167321),(133,1531277205459083332),(135,1062190941012775680964485652501),(137,93097618525725993520513029),(140,87971199107205),(142,87971199107220),(147,140202833780944),(148,567611759361717762302135434586667551440912),(149,8194885799888424430850827299790865),(153,1148538315932868770),(157,119860525858949),(159,990895282853142580),(161,567608602120696844904411353793161001803796),(162,29319845686869884097708052),(163,140202833854677),(164,1892527),(166,14093884498192760496193),(167,2398355985198288732180),(168,4686036005153149460502),(169,140752992198832),(171,1927609368179474524),(173,1015860),(187,11363757346092111798297),(188,1013416031379800116),(189,119860794851473),(191,14429610036),(193,77379554359468629979152546),(195,262474421489161483201370275844),(197,127001042673703),(198,4612122914324513988633),(199,10268876852),(200,1148513573363982388),(201,8154023877266649817113),(203,4686035980413332357142),(204,529902414494705247877689942041),(205,9187491980130288386132),(209,8322211925),(210,1148513574035144756),(212,140203639136446),(214,4685765761686911057940),(217,572010484829167681),(218,1153061705292841113),(219,127005942472840),(221,1751958533525987372),(223,6789122479188268449845),(224,136903559659584),(225,12953559092),(228,9187446902900583858229),(229,869295893421031557),(232,382498151756759435198178190410558245904404),(233,101166882259080),(234,67102504206532578171371670),(235,2150158271677774314969489882955825),(236,74960485086491376385949749),(237,1396172513494818838),(240,4686035998007800348697),(241,102266259734690),(243,9297843628468399939605),(245,8191286718313780134033),(248,63144820480370397701593152072028954656),(249,4021678473083544305710),(251,7231862344207974834228),(252,14227914836),(253,567611759361745005446402918074190282473516),(254,10367642179909597126688),(255,1008889889078911009),(256,138554371768461),(259,15089999660526313381934),(261,15101255893),(263,8043748802220321210432),(264,1843419),(265,19647332235236435579535368),(266,1035929080371937414),(267,14362550358),(269,1026942225304125638),(272,14899929235),(275,15237483539476121313302),(280,11611185204),(281,11879702673),(282,4650222623862570666762513321887046147733078020),(283,140750441873570),(284,936844940499099784),(285,123709823836320),(286,1450157),(287,140751247253677),(288,114360820310152),(290,1581233),(291,1450129),(294,15385134050510213914643),(295,17114603735),(297,314474552489405253587300687896),(298,101166680703028),(299,96717644530288697423372305),(300,15237582615368918310916),(302,15237582622516415488022),(304,37782326446705681499455508),(306,136349710737540),(307,1153061706769203362),(308,4685909891720541683777),(309,1002816060207582238714305232900),(310,1945623766688956508),(311,4612100396326712680468),(312,1002834193910409017964586123268),(314,16980386007),(315,876608),(316,7951590967784583843016944327966766),(318,262473514684107295089815363609),(319,12986944728738264948768),(320,4686022491058282995759),(321,3837386691975114801159),(322,32946918338680239438708780),(323,16711688345),(324,16711622809),(325,38386973832963681685807126),(326,16711123008),(327,38386604889075008240263193),(328,25692699239116721896062996),(329,1819512527936544812),(330,118207634522244),(331,76170850058410522416980130),(332,15238051006223510855705),(342,140200551743650),(343,1153045213020946568),(344,106115557081250),(346,13289160849),(347,4686035995257544810528),(350,12483698850),(352,1445724207111176252),(354,114852565035850290759737397),(357,14905541226988472623148),(360,13960265881),(364,106115691282594),(365,14094433992330800259137),(367,314466089898014508338383159316),(369,136903425753172),(370,14295875717),(377,17114800281),(380,123709353992340),(381,1196169),(382,119998505561556615179026436),(383,126458267025575),(384,986405429000274068),(386,15369609352),(390,13023815693936053395461),(393,990909028627644563),(394,32039670540121858879045636),(401,1459212463857246217),(402,15101255873),(408,1026937276964839556),(411,13208337187768711634951),(414,1148554259522642124),(419,981902929958592674),(423,127008492937351),(424,1035945575865442438),(434,9408866404422468894882),(435,15053020595190753755202),(441,1148556458747240655),(443,4612122914324849532953),(444,4685909891719199367193),(447,1585320401457225760),(455,9445868003702573760684),(460,1720497661725876289),(461,106390084249001693230407705),(463,2072663),(466,138552828133500),(469,2039860),(470,138555176222816),(477,131401304367238),(482,1441187618913476640),(485,1544803399852851260),(493,1387177409069359124),(495,17114800353),(498,93398965311575586572345397),(499,1540300897656692758),(500,115465033918153988346748953),(515,4685909891719199367190),(520,14899929223),(524,15503909071),(525,572017632392921147),(527,436896998315434009),(531,562985691508899862),(556,119688342092277903713206338),(563,311992929976338370547801489474),(564,311992929939422362203222278210),(571,3210003713942310035476),(580,262470492037476332793661743148),(581,3210012724991264759828),(590,1013431976244936864),(605,126035128835760413234176053),(606,15089733919008555704326),(610,5497553122913793253398),(621,140754602909886),(631,10330559516384881221654),(634,14020592917858610585653),(636,4686035996358532931609),(643,77379554427031419408810008),(644,15101255887),(653,17114554581),(654,21104029996757999467943174895263260718),(661,1010196854899879905402200621122),(668,17114603673),(704,3210116313280722411545),(712,4611978786491584479254),(735,17114652897),(745,1860034479557951510),(746,140751247114413),(747,1823994134176776196),(752,4612100396326712680473),(753,3547445),(754,1860056471401144358),(755,2435051291319650533380),(756,101553347880813606199631905),(758,3318031),(759,3350799),(760,3481873),(761,3547409),(763,1769972931565568044),(768,3449113),(769,3514649),(770,3547417),(777,3252517),(779,38386973855493776128262164),(783,1783483730447679532),(785,1819512527466643500),(787,17114521793),(792,11252991316006586122306),(794,999919526551486606),(800,3137847),(803,3547447),(804,14942340130748496445506),(806,140752589643984),(807,126035128867289459990233148),(808,1761415),(815,3547457),(816,3252549),(818,314474552489432276285918773270),(820,968380035106021512),(822,3252585),(826,14610298737421724516418),(829,139104865665236),(835,15385147558010427047996),(837,11806479192864682352657),(838,3210116313280856506393),(840,2398355979149968146454),(853,29319845686888028522807328),(859,29319919527919614859681817),(861,1878069770868924493),(880,1387155418031357977),(881,136354073264332),(886,126035128867289459990429732),(890,1787965337627713540),(899,16980336855),(921,38388006895683750760792096),(928,1531292598890307652),(934,1026937276561793160),(936,16644120592),(939,4685909893919564873760),(940,15101255815),(941,9445881505701738938530),(952,3468402264857574055956),(953,12987079838376621940768),(997,123709957996749),(998,17114521807),(1000,136354408882380),(1001,14698602646),(1008,1720545490481061935),(1025,11806353092076257017881),(1037,881516070503235683983752314957),(1039,14020088513050138288205),(1045,12618036870511105556559),(1046,309514329740841444447195701270),(1049,1540282755446382614),(1051,3416421),(1052,28412966809682178847457288),(1053,1387155418501259289),(1054,936845490254913669),(1055,3383639),(1056,3383607),(1058,2287634973514098982932),(1059,3136225744846726570006),(1060,3416445),(1062,37783433323428041827393568),(1068,1589840493758890006),(1069,1544804497485185046),(1074,3383679),(1076,1711436585126060123),(1077,17114521735),(1078,12416393280),(1082,869295893421146248),(1086,136350247157824),(1089,29319919505397767626555414),(1097,12416393268),(1100,1396185707835703318),(1103,3416405),(1110,3514721),(1111,1445708812874547232),(1116,3449173),(1120,1720444885033402430),(1122,4685968444013389815833),(1125,4685909891719199326233),(1127,38387896273750158727315488),(1139,2072660),(1141,262470492037476332793191841836),(1143,968383332164452484),(1150,13758939272),(1151,3416373),(1154,1153045214564941984),(1157,14295867539),(1162,139654687866964),(1163,1148524020469465248),(1166,1396185707835727894),(1167,314470321470415540720478142508),(1168,12987070831176964505632),(1170,1711436584052072507),(1176,954847243776589908),(1183,38388006873149807557754918),(1195,4686022485557972975654),(1200,169328817643556),(1203,1117007068609527953),(1204,1441221704109391904),(1206,38387896215219308503482400),(1208,3514711),(1210,29319919527907518889558048),(1212,1711437685778513980),(1216,4686035995257544867872),(1225,3468379737511440990233),(1227,1860056471401144342),(1230,14020088513049064382509),(1231,3121493),(1234,17181958319),(1241,11806208974138261053457),(1244,4685765761686911189014),(1248,19647258394216945212899336),(1250,140203706269883),(1251,96718677692073663508422681),(1254,255044968012293734397450125334),(1259,101165808427141),(1261,13208765030283403345958),(1264,1720444884831576111),(1267,2576128491667288936085707345477676),(1275,170427591024662),(1279,886461786031288140784654999584),(1280,10330559504839539302405),(1282,886471457437845056170932953120),(1286,17114652887),(1288,421967749342159459622477478531062644752388),(1290,309514329408786528776199782420),(1291,564564738657337358001124933777),(1298,1117010918779699332),(1300,16644784337),(1305,122408425186410819356295234),(1310,1004420928095387712),(1311,12987070831177568526368),(1312,12987070831176427241489),(1315,1761487),(1319,572024229797994543),(1321,140751381332143),(1324,136349710721158),(1326,17114652870),(1327,12544240884268098854917),(1331,140752589545632),(1339,1724948484660625468),(1341,30830043577577798159613956),(1345,828750302635262087),(1346,309514329740872988338164072470),(1347,1148524020201029785),(1354,1540353673946374166),(1355,4612122917624860639254),(1360,169328817643540),(1361,15385156583352496177205),(1363,130857387614374),(1366,11437553330685716373529),(1369,11806479192865823432736),(1372,1013431976714698905),(1375,1067478470241157318),(1378,274854425459296709797646221316),(1390,1076486769141743812),(1398,15385147560759206117436),(1409,14093884498193632993367),(1411,262470492037476332790507159556),(1416,119687567288493311217205314),(1418,1396163717401845785),(1421,828750302635278483),(1424,1860038328989302809),(1432,1315079681447600149),(1433,13134550210374361653293),(1436,14020088513049668362285),(1438,1013431426019229760),(1439,1720444884832075841),(1443,227056332455986),(1452,140202833854684),(1455,10330320810210796642311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4c4371802d0055 0x5b412287d102b2 0xc3437a402b80f2 0x902016c82d092a) (w 0x29041de87230ea2 0x211437a830d1242 0xdec01582c705b2 0x1f5c00b802d1466)) (q (w 0x187c3098623053a 0xa8c40a8a4f0556 0x189c413856f011e 0x20644128003100a) (w 0xae00480790fda 0x4c4120810703a9 0x1d441ee896708fe 0xac0b18723014a))) (q (q (w 0x1ec12288050e86 0x2a9a015c00902da 0x18d41a7804b0776 0x12e0b684190016) (w 0xd1442280eb0825 0x90400b8090812b 0xf7403a8613107a 0xb54025861f0c46)) (q (w 0x20643e88095058e 0xaac151816d048a 0x189c413856f011e 0x1fb44128003100a) (w 0x28cc01640178012 0x252016c61f0c46 0xb416a873308aa 0x1f5c40c801706f6)))) (q (q (q (w 0x15bc04782ab0546 0xc4028627104e 0x19a00bc7ed104a 0x2941ee896708fe) (w 0xd1400b81630e46 0x20143a1802b0022 0x187a008c07b048a 0x1fb200bc2a30556)) (q (w 0x1d0c00880cb00f2 0x4cc227800a8023 0xae00480310f9a 0x1abc24a81f10931) (w 0x180c30288490cba 0x158441240318bfe 0x1f040b28003056e 0xc52015c02b104e))) (q (q (w 0xfdc24c802306fa 0x227c35786e107e2 0x32c2ff860511fe 0xf0445788028047) (w 0x1bd430f86750086 0x294011811700ae 0xa9438380f108be 0x1d5c423814f05be)) (q (w 0x206400182cf035a 0x209406581650fae 0x209400f882706ee 0x1f0401587ed06ee) (w 0x4600888050e86 0x1dcc1be845f0509 0xfdc2c18a3f0932 0x181444f88490d5e))))) (q (q (q (q (w 0x78a00fc56f0bfe 0x2416c402b8012 0x12e00482b08087 0xd1a02bc0090eb5) (w 0x240d240678012 0x1ee004836480f3 0x8da048c0090559 0x2414b40958012)) (q (w 0x39e00482668167 0x23ba076c00902f1 0x240c841078012 0x4b600481828213) (w 0x112097c0090579 0x2401740458012 0x4419287c08013 0x4c6108800a805f))) (q (q (w 0x23a099c2750021 0x4cc41282a70ade 0xbc001824f104e 0x4410587ed0196) (w 0x1dc33440118e86 0xbe00887c110da 0x48c08f80d30029 0x48e2da81b4823f)) (q (w 0x34c08388fd1449 0x5a408181d90232 0xba400880770022 0xaac0164011805e) (w 0x15bc0478a4f0546 0xbe221800a805b 0x205a069c2db0fc9 0x83a08cc7e706ee)))) (q (q (q (w 0xdec02980eb0fa6 0x7c016811709de 0x63415580cb0f5e 0x20f407b87d2803f) (w 0x91c1ee8305041e 0x57c0b1871b00ea 0x12ac2b287b3003e 0x9c3dd82770006)) (q (w 0x4414680470f8a 0x10344858a3c803f 0x291c17280f70172 0x3de00880470ca2) (w 0xb405584ff04d9 0x293c065808f002e 0x285c1af40178ade 0x1d412383dd001a))) (q (q (w 0x5c0af81630e36 0x3dc3d987b90f5e 0x1eec13b8003003e 0xa3402387c5004e) (w 0x5bc009400d8022 0x170c07f83d9012e 0x82c01385590aae 0x343db80138a12)) (q (w 0x4ea006c011008e 0x45c0e4806700a6 0x8c20882210816 0x3c422a845f0fa6) (w 0xb3c42282df01d6 0x1fbc414881d03ce 0x1fc200bc55702ca 0x5c0b28377056e)))))) (q (q (q (q (q (w 0x29dc06940178ab6 0x156c15385e10fe2 0x342ab8017075a 0x2c2006c0110006) (w 0x24fc48e89610362 0x1cf41f5824907b6 0x1c0c2f18647004e 0x1d142b782a70b0e)) (q (w 0x5e023872f0aae 0xfec00b82530e69 0x1cbc2ab87450e8e 0x4c39c4017808e) (w 0x44001800d002e 0x72411e806e8007 0x21ac4d2822105fe 0x16b401380e7090e))) (q (q (w 0x4405b80110006 0x360e881108007 0xcd441f84671065 0xa9c0bb85810c66) (w 0xe450840118346 0x18cc323824d0226 0x1c4438486f90bfa 0x7841698b0304ba)) (q (w 0xe3c41385130ade 0x12c15d807b0406 0x92440c87d70612 0xc3fc874301ea) (w 0x4e412880d094e 0x11dc54b884d0151 0xdc41ce80a502c6 0x1d0c07a88190fae)))) (q (q (q (w 0x23aa00bc0030ff2 0x2a5c42682ab03fa 0x15bc07a84770222 0x78416982d508ba) (w 0xf7406c8966803f 0x34400f81630e46 0x91440c87d7002e 0x11742b78565101a)) (q (w 0x209c0f082d305aa 0x1fe42b088250b6a 0x3ca011c7430006 0x28442eb864512e2) (w 0x1be431980390c46 0x92406380c104b2 0xb4c16a845d0ade 0x804045402d83c2))) (q (q (w 0x1d441ee80a70472 0x7c01181630e46 0xb54169802d002e 0x209c2b781e108ba) (w 0x1fe440c87d70b6a 0x91440a87430006 0x20940b68565101a 0x78441340238ac2)) (q (w 0x8c00982c705c2 0x15942b0816d104a 0x20543a180030ff2 0x107c3f687c1048a) (w 0x4e00187f90e86 0x3e2e483d9001d 0x18cc482883f1529 0xa74529883b0126))))) (q (q (q (q (w 0x172407a8309025a 0x1fe400787ed048a 0x18fa011c7430006 0x2c5441384a71546) (w 0x8c16382e104fa 0x1f5c00787ed07c2 0xc3a187f91032 0x201443e8059104a)) (q (w 0x3e3e088150026 0xc2441382c703c1 0x209404a80b3122e 0xf744b3401382da) (w 0x58c06887230626 0x2a8400f8017053a 0x159440688190fae 0x11742b7841f0fda))) (q (q (w 0x1fe40f082d305aa 0x2d7a00bc7430006 0x8e4025401f82c6 0x2943a883dd0602) (w 0x3042eb801f0e46 0xe43118017017e 0x1be42fe86330226 0x78416a82d30532)) (q (w 0x4c2da88270ade 0x92440c87d7048a 0x107c3f6856501ea 0x1d0c1cf882502da) (w 0x10a009c0030ff2 0x1494371812d047e 0x1934122854502a6 0x4c40283d90b92)))) (q (q (q (w 0x32007c7c1001e 0xe4094400d82ca 0x82447f88490182 0x26e40a8863f0916) (w 0x92407a8aad059e 0x239a009c56f054e 0x5e3fc88250346 0x84c2ff81430595)) (q (w 0x1f2011c0cb022e 0x74148402d854e 0xb408880ef0036 0xf8406582a70046) (w 0x178421b83670c92 0x4e0b080128037 0x1fb423184610036 0xf6422a816f093a))) (q (q (w 0x5c3fc845d100a 0x20643a1800f0006 0xa9c23b401b8fae 0x1d0c00b800f02ca) (w 0x122200ec0030ff2 0x197421a89c71366 0x59415386030062 0xb621a80988047)) (q (w 0x454077803186ce 0x20643eb80a50046 0x116c22b8165054e 0x1fe400d88270a36) (w 0xddc3f68565101a 0x31c0018017001e 0xc2011c743003a 0x294018c055097a))))))) (q (q (q (q (q (q (w 0x146c406801d0046 0x116c1bb87ed0aca 0x20643eb816508ae 0x5c15387430ff2) (w 0x6c413800f0006 0x1d0c23b87f88047 0x3c0018017054e 0x51c3f687430196)) (q (w 0x6c4138023100a 0x64c250403988aa 0x3c001801702be 0x51c3f685b307b2) (w 0x6c4138023100a 0x6e01c874308aa 0x8e1ee824712cd 0x1fe200bc003002d))) (q (q (w 0x209c00d800309f2 0xe60078743002e 0x1fb425084290ee1 0x1fe40b7812708f6) (w 0x1d0c00185b307b2 0xe400e88050036 0x12e32f809a803b 0x1d0c00e80cb11cd)) (q (w 0xcd452e881480a7 0x1661df88830666 0x12f42fe80411641 0xc41b381151072) (w 0x1f5c542843500b2 0x59400d80831032 0x159440680030ff2 0x3c0298825054e)))) (q (q (q (w 0x32c3f6851b014a 0x3d401c8743003a 0x3e3a180030ff2 0x201417c833d028d) (w 0x32c3f68039001e 0x3e3a1801d017e 0x21d409280e304c9 0x1dc436801b82e6)) (q (w 0x209433d800f0f82 0x914091401d8006 0x6e00d87ec8063 0x6c21983cb1065) (w 0x2a1c413845d0ade 0x1fe4436824500ee 0x743e0800f0006 0x10cc33288268073))) (q (q (w 0x46c05e80148083 0x5cc21987ed01be 0x68c00d4015801e 0x3c03b80030ff2) (w 0x46c05f826080a7 0x3c0b9801b002a 0x14c12281d3032a 0x1f04007886d00ee)) (q (w 0x255a00ac03901d6 0x21401082c70356 0xa74436824500ee 0x117400787c1002a) (w 0x742b780030ff2 0x1f0401888270492 0x3e40584015801e 0x178c20383db04b6))))) (q (q (q (q (w 0xa9c0a687110366 0x3c0868249002e 0xc3fc8827002a 0x1b8c03f80ac802f) (w 0x23409a81370056 0x5c40f5815d02b2 0xcb41af401b80e2 0x474514826500da)) (q (w 0x5c06f81690a36 0x22e4085401d801e 0x7c40eb86ff06fa 0x2acc17b84990592) (w 0xa9c21986570d4e 0x8622d84570346 0x212434384bb0469 0x10cc13780cd054e))) (q (q (w 0x1a9c010827e8057 0x92440c87d70056 0x743f681a3002a 0x6a00ec0030ff2) (w 0x8c12080fd0122 0x29424083dd00e6 0x3c00e81670e46 0x72a00ac015002e)) (q (w 0x21b408f826500d6 0x201400787c1030a 0xe6455c4017802a 0xd0c319809310ca) (w 0x3c05f8a5907b6 0x150200dc015100a 0x8a4289884909ea 0x22644dc81510c7e)))) (q (q (q (w 0x15bc00d811d01d6 0x209c2de8825054e 0x9240ba8539055e 0x1dc1ec82d1002e) (w 0x3e00a8805001e 0x5639f82870f79 0x5e3e282870e8d 0x3a00dc2170e6d)) (q (w 0x155c3fd401d808e 0x5a40df811e8043 0x65c23080128057 0x1fca009c0f509f2) (w 0x4643ff40318332 0x47c4eb89308073 0xaa029c1690512 0x42015c26f017e))) (q (q (w 0x3d40128633168e 0x10dc1f0824902ee 0x702008c5e1085e 0x3a02cc00f0006) (w 0xc3f1806d8ab6 0xcc4002835080df 0x8f42ea8add0436 0x269402b859b0936)) (q (w 0x1ff42ac837308f6 0x170c1ec817707ca 0x155c01380590062 0xfac001800f0042) (w 0x156c3d9400580de 0x1eda018c00f008e 0x740028057883e 0x2cf425240598062)))))) (q (q (q (q (q (w 0x740b783d914ce 0x171402b401d80b2 0x3c018801d0b86 0x156c3f2401d800a) (w 0x191c4b8871107d2 0x740078aad0c8a 0x1b41714031800a 0x11542cf4057801e)) (q (w 0x1a6c02585e680b3 0x101441c88830362 0xdec0c380591326 0xb1c06284db0016) (w 0x164454b80c70182 0x1f943f88165001a 0xa9c03687e70fd2 0x3d4012801d00ae))) (q (q (w 0x3c01380050062 0x34003800e801b 0x65c1ef87f0800f 0x3c00e800501ea) (w 0xc6006800700da 0x57c25280130335 0x1b43f483d90062 0x3c002801d000e)) (q (w 0x4c0084007801a 0x41f580391002 0x1400e81a306ee 0xa3a006c00f004e) (w 0x7400281a3054e 0x440824031800e 0x9240bb8633168e 0x1c0d1837707c2)))) (q (q (q (w 0x1e0188005003a 0x65a008c3790759 0x1c2db801101ea 0xc600e800f000a) (w 0xc40b288010025 0x170c2db801d0022 0x24540078005000e 0x1c2e185ad001a)) (q (w 0x14c39a4005801e 0x1e002800f00da 0xad445c831d0215 0x25e419981ff0dfe) (w 0x17c2198269007e 0x1cbc153873f004a 0x1c0d1800f008e 0x3600180050036))) (q (q (w 0x3c00285590e75 0xda40b785068023 0x342e183d901fe 0x41f580270e8e) (w 0x14001801b000e 0x600884ab001e 0x2c4424a85e90925 0x267c162400d8d02)) (q (w 0x68c18f84ff0216 0x3ec19c82fc8027 0x1a9c066882b001a 0x9425d826f0d26) (w 0x9c39e873f07c2 0x4400981a30866 0x1c00780470e5e 0x17c00180050036))))) (q (q (q (q (w 0x41ef8003000a 0x3ac2624001801e 0xfc0af811f024a 0x1dc179801708ba) (w 0x68c21980250512 0x5400380030036 0xcc000800f000a 0x400180050036)) (q (w 0x68c219802a801b 0x4019800f0512 0xc002801b000e 0x3c000805b001a) (w 0xe1e9817a8003 0x4c2002c4350a55 0x5bc22382f90092 0xdcc21d802e800f))) (q (q (w 0xa52006c56516b2 0x10f4033840b0052 0x1d640b787cb0476 0x3b2007c3d908ea) (w 0x406b40118002 0x444987428027 0x2e40358214802b 0x6e00080dc802f)) (q (w 0xb540f9810f02ad 0x3d40f080410c2e 0x42b7858f1032 0x860d18020803b) (w 0x192013c00100b9 0x407440298002 0xbe00080a28057 0xeaa018c001015d)))) (q (q (q (w 0x406a40338002 0xfe000815a8073 0x70a020c00102fd 0x403c40498002) (w 0x14e00081f68097 0x63a02bc001010d 0x401e40598002 0x16e0008068807b)) (q (w 0xd202ec00101b5 0x444940358002 0x19600080e080bf 0x4fa034c00101c9) (w 0x4118406b8002 0x146000805080db 0x952037c0010211 0x402240718002))) (q (q (w 0x1ce0008b30808b 0x2e2000c0010011 0x1844eb81011636 0x16e02d80b88013) (w 0x19ea008c0650021 0x22010c3a50042 0x4c3f6406182d2 0xc4083874c80eb)) (q (w 0x6c03b8121005e 0xbe08183eb00be 0x28404f80550111 0x1d401787428063) (w 0xbd404e8114805f 0x216432a85fd092e 0x1560b282cf132e 0x29ea03cc433007d)))))))) (q (q (q (q (q (q (w 0xbd43f08b33019e 0x191c41b88650bca 0xc3406180f10cbe 0x15dc35786a70d4a) (w 0x125416f80550a92 0x594167897512da 0x1a9c11581fa80f7 0x1f60b2839b0d56)) (q (w 0x23ac467820d0d21 0x3ac03e83c103ae 0x260415482a1081a 0x5943ab88250ade) (w 0x1ec22f8455059e 0x1e402080230e46 0x20140128819101a 0x2b1203dc0390036))) (q (q (w 0x21942f282f50fc2 0x30c078865f0c8e 0x15435786a5061a 0xb3c24a804d05be) (w 0x247c276404d82ca 0x11640eb866d119e 0xaa4150807d0782 0x5943ab856f1302)) (q (w 0xfc026845f059e 0x1e402080230e46 0x203440c802500f6 0x1d4017801b100a) (w 0xc0a026c7f90f82 0x10e024816d0086 0x1b401380450171 0x194020804303ba)))) (q (q (q (w 0x15c02d4027848a 0x13401387f8808b 0x6c40640278066 0x1d0c00a8060809b) (w 0xf9c1d1863080af 0x216c24b822f06fe 0x1540f4820910b2 0x231416781650516)) (q (w 0x117440c87c11196 0x9c02b80f5004a 0x68c3f640558066 0xa202bc013004e) (w 0x124022804300da 0xd43a1402980ca 0x1fb4219801c806b 0x9c0098057006a))) (q (q (w 0x154023805505d2 0x740198804803b 0x1e0158006803b 0x2034013c0b50039) (w 0x3c00e402b8036 0xd627f881e801f 0x3e00780270ff1 0x740ba80090e85)) (q (w 0x72004c74300be 0x62c4604007800e 0x210443285d304e6 0x9cc26a88c0804f) (w 0x11642088650ba6 0xbbc317812b045d 0x2ce440d851d0c92 0x195437c86850d6a))))) (q (q (q (q (w 0xac2538281008a 0xf842b782cf01ea 0x3c27c846108c6 0x133c266868c808f) (w 0x279c32381da8093 0x12459f841b0e22 0x11437c8b39006a 0x15bc16780f5094e)) (q (w 0x3c27c83e10056 0x19044fb4045808e 0x10f4035404793c2 0x5bc1ec80a512ce) (w 0x25a40b08723048e 0x7414e851d008e 0x1be401a865509f2 0x1f5c0228815004e))) (q (q (w 0x1fb407a82cf1032 0x2401f856f000e 0x8ba024c02b001e 0x15bc177812b008e) (w 0x18bc167800f01ea 0xd459c86490092 0x205401386550df2 0x13e42318461008a)) (q (w 0x206401580f5059e 0x1fb401f856f0fae 0x1e004800f000e 0x7400380110f81) (w 0x52003c01d016a 0x11ec006400980ba 0x3e0038278801b 0x4612082330095)))) (q (q (q (w 0x1fe200ac0391049 0xcdc007401d805e 0x249431185f704e2 0x227c52f889f1092) (w 0xa841e24027894e 0x1a9c502800e8057 0x129c4ff80270bee 0x3e0b2802b0866)) (q (w 0x19c034808100a5 0x1d0418e8359020e 0xef41df8469082a 0x1aec45684950736) (w 0x59436086c7113e 0x9e00382fb0866 0xd62007c68b001d 0x267418e80cf13b6))) (q (q (w 0xef423485710e82 0x249424a839b140a 0x1aec30088ad006e 0x196432e889f1092) (w 0x594253800f0cae 0x21a2007c0070866 0x227c2348741096e 0xbe00386bb1092)) (q (w 0xba01ac2cd04ad 0xbe24a839b077e 0x1bd400f86050d5e 0x10cc44f8a5f04e2) (w 0xac01a861f0c46 0x7a01bc68b02ca 0x17fc500826b0dea 0xd4311861f006e)))))) (q (q (q (q (q (w 0x7e0b2868b0056 0x195c32e88ad005d 0x1c8c013800f003e 0x94020802305f6) (w 0x10cc0b287f91032 0x5400e80130fda 0x444b3400f809a 0x3c12788048023)) (q (w 0x3e00387f9104e 0x99407e8069002d 0x1640b48a830236 0x13243a180770012) (w 0x21240278aec802f 0xce414184030d26 0x10cc1f084a701f2 0x51403986ec803b))) (q (q (w 0x13fc52083c10d4e 0x6ec47580050c22 0xb340b282a9040e 0x116c1df89cc803f) (w 0x2704191864e8047 0x1a2c11686610cae 0xb447586750a02 0x7e1668165003e)) (q (w 0x1cc01883870985 0x1a9c0a285f3106e 0x13fc52083c10d5e 0x23ac00285ed0c22) (w 0xbac10382930376 0x9e16681650552 0x123c01881ef0985 0x89c41b85f10646)))) (q (q (q (w 0x195432b865b1382 0x1404345822d0cc2 0x1447586750bde 0x6416684a7086a) (w 0x1607a81650046 0x23ac28082c10d15 0x7c01380050132 0x129c00c82cd0046)) (q (w 0x12a002c16501ea 0x5ac00182410472 0x146c00287230ea2 0x20140b28a97084e) (w 0x15f40268025001a 0x3d44138819002a 0x1c1f5800f002e 0x7404c8b06800b))) (q (q (w 0x2a5c2538019004e 0x285406180c9084e 0x1adc22d816501ea 0x42006c3e10866) (w 0x5ac000803d0006 0x115400687230ea2 0x10cc50a86b7017e 0x209c40c802502ca)) (q (w 0x143f683e101ea 0x5c0268015001e 0x2ec4134003800e 0x11ec0b780070036) (w 0x542be8003100a 0x2052001c007104e 0x209c3fc8003141a 0x6dc0374005800e))))) (q (q (q (w 0x20543a1800900ee 0x2600388270006 0x36357803b0d49 0x6a439182c70031) (w 0x2afc1a0800b0002 0x24841de85410a1e 0x32405f8819001a 0xfec0108a150186)) (q (w 0x7e40b283e101ea 0x6c41388150a42 0x2714025812f000e 0x115441385210292) (w 0x841f084330d6e 0x2400981f907f6 0xc40a8025000a 0x16fc40a4001800e))) (q (w 0x440288270006 0x1c2000c033000e 0x194014804300c6 0x1c00087c5048a) (w 0x402887c08007 0x330006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h108 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨(R u78 Z291 78),Z1436,(R u79 Z2424 79),Z3691⟩,⟨(R u79 Z543 79),Z1647,Z2771,Z3878⟩,⟨(R u78 Z817 78),(R u37 Z1908 37),Z3178,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),(R u101 Z2304 101),Z3522⟩,⟨Z379,Z1504,Z2485,Z3752⟩,⟨(R Z615 u108 108),Z1732,(R u120 Z2837 120),Z3909⟩,⟨Z921,(R u37 Z1960 37),(R Z3261 u125 125),Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1224 120),(R u78 Z2365 78),Z3575⟩,⟨Z462,(R u78 Z1543 78),(R Z2565 u58 58),Z3786⟩,⟨(R u78 Z721 78),(R u100 Z1797 100),(R u120 (R Z2908 u116 116) 120),Z3935⟩,⟨Z1020,Z2026,Z3306,(R Z4076 u60 60)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1313 u58 58),Z2394,Z3620⟩,⟨Z499,(R u79 Z1589 79),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3833⟩,⟨Z794,(R u37 Z1873 37),(R u122 (R u121 Z2978 121) 122),Z3997⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z3337,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3443⟩,⟨(R (R Z326 u5 5) u15 15),Z1440,(R u79 Z2428 79),Z3710⟩,⟨(R u79 Z556 79),Z1656,(R u120 Z2792 120),Z3882⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),(R Z3183 u58 58),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2329,Z3545⟩,⟨Z403,Z1515,Z2511,Z3760⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R u120 Z2841 120),Z3921⟩,⟨Z934,(R u37 Z1972 37),Z3293,(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 (R u27 Z1239 27) 57),Z2369,Z3589⟩,⟨Z474,(R u27 Z1554 27),Z2594,Z3792⟩,⟨(R u79 Z753 79),(R u100 Z1801 100),(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨Z1036,(R u100 Z2044 100),(R u120 Z3310 120),Z4082⟩⟩,⟨⟨(R u100 Z180 100),(R Z1335 u89 89),(R Z2408 u15 15),Z3639⟩,⟨(R u78 Z504 78),Z1606,(R (R Z2645 u116 116) u123 123),Z3841⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1889 101),(R u122 (R u121 Z2982 121) 122),Z4006⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3353,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R (R Z2221 u108 108) u123 123),Z3488⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),Z2439,Z3716⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2804,Z3886⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R (R Z3232 u59 59) u64 64),(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2340,Z3551⟩,⟨(R u1 Z408 1),(R u78 Z1529 78),Z2547,Z3767⟩,⟨(R u79 (R u78 Z648 78) 79),Z1763,(R u120 Z2887 120),Z3926⟩,⟨(R u27 Z956 27),(R u101 Z1995 101),Z3297,Z4066⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1251 27) 57),(R u78 Z2375 78),Z3610⟩,⟨(R Z481 u14 14),Z1562,Z2604,Z3800⟩,⟨(R u79 Z765 79),Z1817,(R u57 Z2927 57),Z3987⟩,⟨(R Z1040 u116 116),(R u120 (R u100 Z2049 100) 120),Z3321,Z4086⟩⟩,⟨⟨Z184,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2413,Z3661⟩,⟨(R u27 Z520 27),(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨(R u79 Z808 79),(R u101 Z1895 101),(R u57 Z3111 57),Z4013⟩,⟨(R u21 Z1083 21),(R (R Z2140 u44 44) u58 58),Z3395,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4156 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u37 Z2284 37),Z3505⟩,⟨Z353,(R u85 Z1487 85),(R (R Z2461 u44 44) u64 64),Z3722⟩,⟨Z593,(R u101 (R u65 Z1692 65) 101),Z2826,Z3901⟩,⟨Z903,(R u101 Z1940 101),(R Z3237 u59 59),Z4037⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),(R Z2353 u14 14),Z3569⟩,⟨(R u65 Z437 65),(R u78 Z1538 78),Z2557,Z3780⟩,⟨(R u78 Z705 78),Z1785,(R u120 Z2895 120),Z3931⟩,⟨Z972,(R u101 Z1999 101),Z3302,Z4071⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1305,Z2385,Z3616⟩,⟨(R u78 Z492 78),(R u79 Z1582 79),(R Z2616 u59 59),Z3823⟩,⟨(R u79 Z773 79),(R (R u100 Z1867 100) u116 116),(R u122 (R u121 Z2974 121) 122),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u100 Z2054 100) 120),Z3327,(R Z4098 u60 60)⟩⟩,⟨⟨(R u78 Z284 78),Z1432,(R u79 Z2417 79),Z3668⟩,⟨(R u27 Z532 27),Z1637,(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨(R u79 Z813 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),(R Z4017 u20 20)⟩,⟨(R u85 Z1106 85),(R (R Z2165 u105 105) u108 108),Z3412,(R Z4130 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨(R u78 Z293 78),Z1437,Z2425,Z3696⟩,⟨(R u79 Z545 79),Z1653,(R Z2776 u56 56),Z3879⟩,⟨(R u78 Z819 78),(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4161,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3524⟩,⟨Z400,Z1507,(R Z2486 u108 108),Z3756⟩,⟨(R Z616 u108 108),(R Z1734 u36 36),(R u120 Z2838 120),(R Z3915 u60 60)⟩,⟨Z922,(R u37 Z1961 37),(R (R Z3263 u123 123) u125 125),Z4043⟩⟩,⟨⟨(R u65 Z116 65),Z1225,Z2366,Z3577⟩,⟨Z463,(R u78 Z1546 78),(R Z2566 u58 58),Z3787⟩,⟨(R u78 Z722 78),(R u100 Z1798 100),(R u120 Z2909 120),(R Z3937 u60 60)⟩,⟨Z1021,(R (R Z2034 u36 36) u56 56),(R u120 Z3307 120),Z4077⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1314 u28 28) u58 58),Z2399,Z3632⟩,⟨Z500,(R u79 Z1595 79),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3835⟩,⟨Z795,(R u37 Z1875 37),(R u122 (R u121 Z2979 121) 122),Z3998⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),Z3339,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R (R Z2218 u105 105) u108 108),Z3445⟩,⟨(R u79 Z331 79),(R Z1441 u91 91),Z2429,Z3712⟩,⟨(R Z562 u91 91),Z1657,(R u120 Z2793 120),Z3883⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),Z1190,Z2330,Z3546⟩,⟨Z404,Z1518,Z2541,Z3762⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1751 100),(R u120 Z2842 120),(R Z3922 u20 20)⟩,⟨Z936,(R u101 Z1985 101),Z3294,Z4048⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),(R u78 Z2370 78),Z3591⟩,⟨Z475,Z1557,Z2598,Z3794⟩,⟨(R u79 Z755 79),Z1808,(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨(R Z1037 u116 116),(R u120 Z2045 120),Z3317,Z4083⟩⟩,⟨⟨Z181,(R u27 Z1352 27),Z2409,Z3644⟩,⟨Z512,Z1608,(R (R (R Z2669 u20 20) u56 56) u60 60),Z3854⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1890 101),(R u122 Z3091 122),Z4008⟩,⟨(R u21 Z1080 21),Z2117,Z3359,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1154,(R (R Z2222 u105 105) u123 123),Z3491⟩,⟨(R u79 Z344 79),(R u21 Z1456 21),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2806,Z3895⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64),(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1214,Z2341,Z3563⟩,⟨(R u1 Z411 1),Z1530,Z2548,Z3773⟩,⟨(R u78 Z651 78),Z1765,(R u120 Z2888 120),Z3927⟩,⟨(R Z959 u20 20),(R u101 Z1996 101),(R u120 Z3298 120),Z4068⟩⟩,⟨⟨Z141,Z1288,Z2376,Z3613⟩,⟨(R u78 Z486 78),(R u27 Z1566 27),Z2610,Z3816⟩,⟨(R u79 Z766 79),(R u100 Z1857 100),(R u57 Z2928 57),Z3988⟩,⟨(R Z1041 u116 116),(R u100 Z2050 100),Z3322,Z4091⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2414,Z3663⟩,⟨Z521,(R Z1630 u64 64),(R u37 (R u21 Z2716 21) 37),Z3870⟩,⟨(R u79 Z809 79),(R u101 Z1896 101),(R u57 Z3112 57),Z4014⟩,⟨(R u21 Z1085 21),(R (R Z2141 u44 44) u58 58),Z3399,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4157 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u37 Z2287 37),Z3517⟩,⟨Z371,(R (R Z1496 u89 89) u125 125),(R Z2482 u108 108),Z3724⟩,⟨Z612,(R u101 (R u65 Z1698 65) 101),(R Z2827 u56 56),Z3903⟩,⟨(R Z904 u20 20),(R u101 Z1941 101),(R (R Z3258 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u1 Z92 1),Z1219,Z2356,Z3570⟩,⟨(R u65 Z443 65),(R u78 Z1540 78),Z2560,Z3782⟩,⟨(R u78 Z718 78),(R Z1787 u36 36),(R u120 Z2905 120),Z3932⟩,⟨(R Z983 u91 91),(R u101 Z2000 101),Z3303,Z4072⟩⟩,⟨⟨Z172,(R (R Z1310 u28 28) u58 58),Z2387,Z3617⟩,⟨(R u78 Z496 78),Z1583,(R Z2618 u59 59),Z3824⟩,⟨(R u79 Z774 79),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u122 (R u121 Z2975 121) 122),Z3992⟩,⟨(R u85 Z1060 85),(R u100 Z2055 100),Z3328,Z4099⟩⟩,⟨⟨(R u78 Z287 78),Z1433,(R u79 Z2418 79),Z3670⟩,⟨(R Z534 u15 15),Z1641,(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨(R u78 Z814 78),Z1905,Z3129,(R Z4019 u20 20)⟩,⟨(R u85 Z1107 85),Z2170,Z3427,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R Z296 u69 69),Z1438,(R u79 Z2426 79),Z3707⟩,⟨Z547,Z1654,(R Z2777 u56 56),Z3880⟩,⟨Z822,(R u37 Z1911 37),(R (R Z3180 u58 58) u64 64),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4165 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3525⟩,⟨Z401,Z1511,(R Z2487 u108 108),Z3758⟩,⟨(R Z617 u108 108),(R Z1735 u36 36),(R u120 Z2839 120),Z3916⟩,⟨Z923,(R u37 Z1969 37),Z3291,Z4044⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1226 120),Z2367,Z3578⟩,⟨Z469,Z1548,(R Z2567 u58 58),Z3789⟩,⟨(R u78 Z723 78),(R u100 Z1799 100),(R u120 (R Z2910 u116 116) 120),Z3938⟩,⟨Z1023,(R u100 Z2042 100),(R u120 Z3308 120),Z4078⟩⟩,⟨⟨Z178,(R u122 Z1332 122),(R Z2404 u15 15),Z3635⟩,⟨(R u78 Z502 78),(R u79 Z1599 79),(R (R Z2643 u113 113) u116 116),Z3837⟩,⟨Z796,(R u37 Z1879 37),(R u122 (R u121 Z2980 121) 122),Z3999⟩,⟨Z1076,(R u57 Z2074 57),Z3341,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4145 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3446⟩,⟨(R u79 Z334 79),(R Z1442 u91 91),Z2435,Z3713⟩,⟨Z565,Z1658,(R u120 Z2794 120),Z3884⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),(R Z3208 u125 125),(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),Z1196,Z2332,Z3547⟩,⟨Z405,(R Z1521 u14 14),Z2542,Z3763⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1753 100),Z2850,Z3923⟩,⟨(R u27 Z953 27),(R u101 Z1986 101),(R u120 Z3295 120),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),(R u78 Z2371 78),Z3598⟩,⟨Z479,(R u27 Z1558 27),Z2600,Z3795⟩,⟨(R u79 Z762 79),Z1809,(R u57 Z2925 57),Z3983⟩,⟨(R Z1038 u116 116),(R u120 Z2047 120),Z3318,Z4084⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2411,Z3645⟩,⟨(R u27 Z515 27),Z1609,(R (R (R (R Z2672 u20 20) u36 36) u56 56) u60 60),Z3861⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1891 101),(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z4011 u60 60)⟩,⟨(R u21 Z1081 21),Z2135,Z3388,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4151 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2276,Z3496⟩,⟨(R u79 Z346 79),Z1470,(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2823,Z3899⟩,⟨Z883,(R u101 Z1938 101),(R (R Z3234 u59 59) u64 64),Z4035⟩⟩,⟨⟨Z87,(R u120 Z1215 120),Z2343,Z3564⟩,⟨Z429,(R u78 Z1532 78),Z2551,Z3775⟩,⟨(R u79 Z656 79),Z1782,(R u120 Z2893 120),Z3929⟩,⟨Z968,(R u101 Z1997 101),(R u120 Z3299 120),Z4069⟩⟩,⟨⟨Z146,Z1294,Z2382,Z3614⟩,⟨Z488,(R u27 Z1571 27),Z2613,Z3817⟩,⟨(R u79 Z771 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3989⟩,⟨(R u21 Z1044 21),(R u120 Z2051 120),Z3323,Z4092⟩⟩,⟨⟨(R u100 Z186 100),(R (R u27 Z1367 27) u59 59),(R u79 Z2415 79),Z3665⟩,⟨(R u27 Z522 27),(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3871⟩,⟨(R u79 Z810 79),(R u101 Z1898 101),(R u57 Z3117 57),Z4015⟩,⟨(R u85 Z1103 85),(R Z2142 u58 58),Z3403,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u37 Z2291 37),Z3519⟩,⟨Z372,Z1500,(R Z2483 u108 108),Z3735⟩,⟨(R Z613 u108 108),Z1712,(R Z2829 u56 56),Z3905⟩,⟨(R Z906 u20 20),Z1958,(R (R Z3259 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1221 120),(R u78 Z2359 78),Z3572⟩,⟨(R (R Z455 u89 89) u105 105),Z1541,(R Z2562 u58 58),Z3783⟩,⟨(R u78 Z719 78),(R Z1788 u36 36),(R u120 (R Z2906 u116 116) 120),Z3933⟩,⟨(R Z988 u91 91),Z2011,(R u120 Z3304 120),Z4073⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1311 u28 28) u58 58),Z2388,Z3618⟩,⟨(R u78 Z497 78),(R u79 Z1587 79),(R Z2620 u59 59),Z3825⟩,⟨(R u79 Z775 79),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u122 (R u121 Z2976 121) 122),Z3995⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2056 100) 120),Z3331,Z4100⟩⟩,⟨⟨(R u78 Z288 78),Z1434,Z2420,Z3689⟩,⟨(R u79 Z539 79),Z1643,Z2753,Z3875⟩,⟨(R u78 Z815 78),(R u37 Z1906 37),Z3158,(R Z4020 u20 20)⟩,⟨(R u85 Z1108 85),Z2188,Z3432,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R Z2196 u59 59),Z3441⟩,⟨Z306,Z1439,(R u79 Z2427 79),Z3708⟩,⟨(R u79 Z551 79),Z1655,(R u120 Z2791 120),Z3881⟩,⟨Z830,(R u37 Z1912 37),(R (R Z3181 u58 58) u64 64),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R (R Z2325 u105 105) u125 125),Z3536⟩,⟨Z402,Z1513,(R u57 Z2490 57),Z3759⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1749 100),(R u120 Z2840 120),Z3920⟩,⟨Z926,(R u37 Z1970 37),(R u120 Z3292 120),Z4045⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1227 120),(R u78 Z2368 78),Z3579⟩,⟨Z473,Z1553,(R (R Z2590 u113 113) u116 116),Z3791⟩,⟨(R u79 Z751 79),(R u100 Z1800 100),(R u120 (R Z2911 u116 116) 120),Z3939⟩,⟨Z1032,(R u120 (R u100 Z2043 100) 120),Z3309,Z4081⟩⟩,⟨⟨Z179,(R u122 Z1334 122),(R Z2406 u15 15),Z3637⟩,⟨(R u78 Z503 78),(R Z1601 u91 91),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3840⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2981 121) 122),Z4000⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3351,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3447⟩,⟨(R u79 Z335 79),(R Z1443 u91 91),Z2437,Z3715⟩,⟨Z566,Z1659,(R u120 Z2795 120),Z3885⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z3211,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1205 u20 20) u56 56),Z2335,Z3550⟩,⟨Z406,(R Z1524 u14 14),Z2545,Z3764⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1754 100),Z2858,Z3925⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),Z3296,Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57),(R u78 Z2373 78),Z3602⟩,⟨(R Z480 u14 14),(R u27 Z1560 27),Z2601,Z3799⟩,⟨(R u79 Z763 79),Z1811,(R u57 Z2926 57),Z3984⟩,⟨(R Z1039 u116 116),(R u100 Z2048 100),Z3319,Z4085⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u79 Z2412 79),Z3651⟩,⟨Z516,(R (R Z1628 u28 28) u64 64),(R (R (R (R Z2673 u20 20) u36 36) u56 56) u60 60),Z3866⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1892 101),(R u57 Z3106 57),(R Z4012 u60 60)⟩,⟨(R u21 Z1082 21),(R (R Z2138 u44 44) u58 58),Z3390,Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u85 Z1157 85),(R u37 Z2278 37),Z3500⟩,⟨(R Z349 u69 69),(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2824,(R Z3900 u20 20)⟩,⟨Z901,(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),Z2346,Z3566⟩,⟨(R u65 Z434 65),(R u78 Z1536 78),Z2553,Z3776⟩,⟨(R u79 Z657 79),Z1784,(R u120 Z2894 120),Z3930⟩,⟨Z969,(R u101 Z1998 101),(R u120 Z3301 120),Z4070⟩⟩,⟨⟨Z152,Z1296,Z2383,Z3615⟩,⟨(R u78 Z491 78),(R Z1577 u15 15),(R Z2615 u59 59),Z3820⟩,⟨(R u79 Z772 79),(R (R u100 Z1866 100) u108 108),(R u122 (R u121 Z2973 121) 122),Z3990⟩,⟨(R u21 Z1052 21),(R u120 Z2053 120),Z3325,(R Z4097 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),Z1431,Z2416,Z3666⟩,⟨(R u27 Z528 27),(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3872⟩,⟨(R u79 Z812 79),(R u101 Z1901 101),(R u57 Z3118 57),Z4016⟩,⟨(R u85 Z1104 85),(R (R Z2143 u44 44) u58 58),Z3410,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2299,Z3521⟩,⟨Z377,Z1501,(R Z2484 u108 108),Z3746⟩,⟨(R Z614 u108 108),Z1729,(R Z2830 u56 56),Z3907⟩,⟨Z920,(R u37 Z1959 37),(R (R Z3260 u123 123) u125 125),Z4041⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1223 120),(R u78 Z2362 78),Z3574⟩,⟨Z459,(R u78 Z1542 78),(R Z2563 u58 58),Z3784⟩,⟨(R u78 Z720 78),(R u100 Z1796 100),(R u120 (R Z2907 u116 116) 120),Z3934⟩,⟨Z1018,Z2020,(R u120 Z3305 120),Z4074⟩⟩,⟨⟨Z175,(R (R Z1312 u28 28) u58 58),Z2390,Z3619⟩,⟨(R u78 Z498 78),Z1588,Z2639,Z3830⟩,⟨Z777,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u122 (R u121 Z2977 121) 122),Z3996⟩,⟨(R u85 Z1064 85),(R u120 Z2057 120),Z3333,Z4101⟩⟩,⟨⟨Z289,Z1435,(R u79 Z2421 79),Z3690⟩,⟨Z542,Z1645,Z2770,Z3876⟩,⟨(R u78 Z816 78),(R u37 Z1907 37),Z3166,(R Z4021 u20 20)⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),Z3433,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

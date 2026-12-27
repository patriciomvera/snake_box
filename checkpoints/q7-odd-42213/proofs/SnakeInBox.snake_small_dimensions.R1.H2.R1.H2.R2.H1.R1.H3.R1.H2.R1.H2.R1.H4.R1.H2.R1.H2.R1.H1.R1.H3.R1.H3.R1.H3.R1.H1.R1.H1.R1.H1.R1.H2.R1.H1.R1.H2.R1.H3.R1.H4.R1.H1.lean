import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 797232803100295312) (lf 6510256205) (lf 3408183)) (node (lf 792713258540826760) (lf 139100905906333) (lf 128108608413863) (lf 3539313)) (node (lf 10404369013426366930962) (lf 127007083520135) (lf 1144045712696787118) (lf 16912449560)) (node (lf 127005338427527) (lf 6510223433) (lf 9445881521099734106302) (lf 17046683683))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 103366241173652) (lf 69825498701903) (lf 3424585)) (node (lf 15944596496389) (lf 12819341489) (lf 8121032805) (lf 3391869)) (node (lf 86440483642843358226989070) (lf 13490512069) (lf 2023651) (lf 10469859356)) (node (lf 1532079) (lf 14295916691) (lf 3162371) (lf 17047027838))) (node (node (node (lf 9597689991) (lf 139653010145376) (lf 9597689991) (lf 9597689991)) (lf 171531867422744) (lf 8265145767599913156766) (lf 3424599)) (node (lf 954848892909928580) (lf 1728707) (lf 893035) (lf 10939924496)) (node (lf 10625473221738958618640) (lf 630853) (lf 25233924200) (lf 10604077086)) (node (lf 15906218149) (lf 1540278906820018198) (lf 3358995) (lf 1597494))) (node (node (node (lf 92918464454789) (lf 17046683755) (lf 92918464454789) (lf 92918464454789)) (lf 68723570745373) (lf 13134568224772871192612) (lf 3391845)) (node (lf 86871553228934) (lf 8412634141899923931268) (lf 139104127590605) (lf 286744)) (node (lf 125905692598437) (lf 100949364644900102929432590) (lf 8389500989) (lf 14228414548)) (node (lf 16040452263) (lf 136354475983060) (lf 3326245) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 6510190621) (lf 3178813)) (node (lf 1543675923) (lf 69823216705567) (lf 9076870068535266394278) (lf 3506547)) (node (lf 102814874558611) (lf 127008023044231) (lf 1657385143260479536) (lf 10940022812)) (node (lf 128104984289445) (lf 114912858284177) (lf 9408965512754617893054) (lf 1376323))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 3691405335) (lf 69825364418639) (lf 3162443)) (node (lf 46732801155093) (lf 140750240579760) (lf 136904835916005) (lf 3506557)) (node (lf 999903581552459918) (lf 12175328519692063703106) (lf 2056371) (lf 10940039198)) (node (lf 1053944579064430754) (lf 5704933445) (lf 3252619) (lf 109963242962996))) (node (node (node (lf 10134610055) (lf 136354743648356) (lf 10134610055) (lf 10134610055)) (lf 8254906427) (lf 17248821471) (lf 3211615)) (node (lf 30238650343447) (lf 55530505183301) (lf 1941739) (lf 13087408144)) (node (lf 417827) (lf 15906480325) (lf 8523849851) (lf 139648580960286)) (node (lf 1433647) (lf 15101255893) (lf 3375385) (lf 15033172022))) (node (node (node (lf 24740152582149) (lf 139654889193596) (lf 24740152582149) (lf 24740152582149)) (lf 16980091067) (lf 130307497435301) (lf 3359079)) (node (lf 13745439023113) (lf 56630151028807) (lf 1957999) (lf 442392)) (node (lf 125906229502117) (lf 14966972615) (lf 1153060609606910140) (lf 15033720928)) (node (lf 8781505959783715618958) (lf 778331) (lf 3326247) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 8389304349) (lf 3350935)) (node (lf 10403111059) (lf 11732412989545260630046) (lf 9076870067985174806694) (lf 3424633)) (node (lf 4093878299) (lf 44535120453701) (lf 1007715) (lf 10469531676)) (node (lf 1044931881915957384) (lf 1008921229187940496) (lf 141304358969569) (lf 14362673238))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 34638307680295) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 17181409456) (lf 136904835915945) (lf 3408255)) (node (lf 53328528793629) (lf 1925325) (lf 1126035161941164210) (lf 10603749406)) (node (lf 7315267629) (lf 14295916693) (lf 3391749) (lf 125356405981236))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 12819325083) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 47832447000599) (lf 55531042086981) (lf 1941613) (lf 123154966773776)) (node (lf 1466531) (lf 5436465223) (lf 17114833147) (lf 12080930868)) (node (lf 4228243495) (lf 16711950551) (lf 3522841) (lf 1925174))) (node (node (lf 112710479126669) (lf 12685058205) (lf 1062975421309026468) (lf 3506535)) (node (lf 2214797333) (lf 56630687948871) (lf 8523735119) (lf 14227767320)) (node (lf 1368103) (lf 8781650092566125265038) (lf 2089087) (lf 15436374118)) (node (lf 1369121227842879504) (lf 16846119067) (lf 3326251) (lf 1925187)))) (node (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 11363464594523139899412) (lf 69825498701915) (lf 3211591)) (node (lf 15944596496403) (lf 17114325167) (lf 57731273498697) (lf 3539321)) (node (lf 103364630364308) (lf 12101424440460528091144) (lf 811059) (lf 117658213859356)) (node (lf 10994736881380318609442) (lf 5704933395) (lf 17249050873) (lf 1376363))) (node (node (node (lf 4764852231) (lf 15033262176) (lf 4764852231) (lf 4764852231)) (lf 3691421721) (lf 140202833862815) (lf 3473749)) (node (lf 99516339626117) (lf 680003) (lf 128108474212521) (lf 3539327)) (node (lf 18143888220177) (lf 1794243) (lf 17114783975) (lf 117658348077086)) (node (lf 90673421238059478307602444) (lf 52232641470535) (lf 3547567) (lf 136351522422836))) (node (node (node (lf 40133852274697) (lf 16643981419) (lf 40133852274697) (lf 40133852274697)) (lf 68723570860085) (lf 59930162520133) (lf 3539297)) (node (lf 47832447049751) (lf 125907571875973) (lf 8389501005) (lf 138548129792016)) (node (lf 10773132750418740527108) (lf 7449731143) (lf 17114816699) (lf 1597603)) (node (lf 11879702695) (lf 16711852233) (lf 3326241) (lf 13422362691))) (node (node (lf 113809185431687) (lf 16980091037) (lf 13208364209916567371846) (lf 3441009)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 110621361574202983892762670) (lf 15435874328)) (node (lf 10847144907794593103878) (lf 6510223439) (lf 1720444884831944766) (lf 16643981347)) (node (lf 11879686313) (lf 6510305309) (lf 3244337) (lf 16912449603))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 8389402709) (lf 3506487)) (node (lf 936845489248256140) (lf 1564735) (lf 127008828350631) (lf 3359091)) (node (lf 87421711769747) (lf 127008023109831) (lf 7449976913) (lf 17046683672)) (node (lf 783718705347707014) (lf 53331750363153) (lf 9445881521099733975230) (lf 17046986878))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 99517749035156) (lf 69825498701855) (lf 3457353)) (node (lf 46731190542357) (lf 17248542897) (lf 7047258185) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 13490512009) (lf 2023603) (lf 136349911810076)) (node (lf 1925295) (lf 14698602707) (lf 3187075) (lf 12080037940))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 1531963) (lf 9371954918371161129118) (lf 3473751)) (node (lf 1237015) (lf 1859779) (lf 909419) (lf 11275468816)) (node (lf 1335331) (lf 7315497029) (lf 17249018089) (lf 15771877406)) (node (lf 15906349229) (lf 1540282755446259734) (lf 3490067) (lf 13422362678))) (node (node (node (lf 110510650499205) (lf 17047576702) (lf 110510650499205) (lf 110510650499205)) (lf 11658617006051033448476) (lf 13134568226422339960868) (lf 3424613)) (node (lf 117658348609682) (lf 8412670172895966150788) (lf 139104127590573) (lf 1335320)) (node (lf 99517145063557) (lf 14027448519) (lf 1711436586065690684) (lf 14362001443)) (node (lf 12819226767) (lf 136353804878024) (lf 3211559) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 13422649416) (lf 1204359) (lf 1204359)) (lf 3691405331) (lf 8389402653) (lf 3244351)) (node (lf 82814444134824463330082835) (lf 69823216672815) (lf 8781695141208057757862) (lf 3252619)) (node (lf 102815008776339) (lf 7896134315035445444742) (lf 1657385143260282928) (lf 11275567132)) (node (lf 792726454291169416) (lf 114912724066449) (lf 141304359002361) (lf 1597608))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (lf 4228309031) (lf 52232641437727) (lf 3195211)) (node (lf 46732801187861) (lf 17181425852) (lf 128108608659657) (lf 3539325)) (node (lf 999903581552427150) (lf 1695949) (lf 1859795) (lf 11275583518)) (node (lf 1417261) (lf 5704818709) (lf 3293443) (lf 116560312827956))) (node (node (node (lf 11208417415) (lf 138553766936676) (lf 11208417415) (lf 11208417415)) (lf 12819341499) (lf 140752589668560) (lf 3318163)) (node (lf 47830836387863) (lf 55531042054213) (lf 1958123) (lf 109960827043856)) (node (lf 811043) (lf 13758931085) (lf 8389615675) (lf 1376291)) (node (lf 3288719399) (lf 14430150857) (lf 3408153) (lf 15301640246))) (node (node (lf 9887797121271134814221) (lf 103916399665309) (lf 1062977070778040516) (lf 3408231)) (node (lf 18143619768329) (lf 56630687899719) (lf 8523735143) (lf 548888)) (node (lf 125906229436549) (lf 16040714439) (lf 140754468946108) (lf 15301640227)) (node (lf 1450033) (lf 745555) (lf 3162411) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 8389238813) (lf 3547567)) (node (lf 12013756563) (lf 12819325087) (lf 1908841) (lf 3449251)) (node (lf 4093911069) (lf 40136939708425) (lf 1007699) (lf 13087506460)) (node (lf 1044931881915941000) (lf 1728595) (lf 17249067257) (lf 15033761888))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 34638307680279) (lf 105785658228184424664121374) (lf 3359055)) (node (lf 99516339626131) (lf 1597507) (lf 128108608430249) (lf 3441023)) (node (lf 18144022437905) (lf 1695939) (lf 17114800375) (lf 13087522846)) (node (lf 4094009381) (lf 14295802005) (lf 3449251) (lf 126455917625396))) (node (node (node (lf 40133315338247) (lf 136354877866086) (lf 40133315338247) (lf 40133315338247)) (lf 16845856923) (lf 15504023779) (lf 3473761)) (node (lf 47830836371475) (lf 97926090784102505085681668) (lf 8389501029) (lf 126453501706256)) (node (lf 1859747) (lf 6376005711) (lf 16980599003) (lf 442403)) (node (lf 3154436111) (lf 16711868617) (lf 3326235) (lf 16643981366))) (node (node (lf 918828891648401540) (lf 16980091061) (lf 1062977070777794724) (lf 3342703)) (node (lf 1677893641) (lf 56630687883271) (lf 8523735087) (lf 14362001432)) (node (lf 56628540203047) (lf 1712209) (lf 69826438225983) (lf 1925155)) (node (lf 11879702697) (lf 1126021967331868826) (lf 3457325) (lf 1597547)))) (node (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 99517816152213) (lf 53332690001999) (lf 3227975)) (node (lf 29138736029715) (lf 17114325151) (lf 8121032807) (lf 3187075)) (node (lf 846763051944411276) (lf 12101532526851584983048) (lf 679987) (lf 123155772080156)) (node (lf 1433773) (lf 6107619411) (lf 17249050849) (lf 1925288))) (node (node (node (lf 2617434119) (lf 15772418144) (lf 2617434119) (lf 2617434119)) (lf 8120623157) (lf 122610245099679) (lf 3490133)) (node (lf 117108525670533) (lf 811075) (lf 136904835670185) (lf 9663873040)) (node (lf 53328528777241) (lf 1925339) (lf 17114783959) (lf 123155906297886)) (node (lf 11879686309) (lf 47834326425623) (lf 3383707) (lf 138550545711156))) (node (node (node (lf 92918464454791) (lf 16644923512) (lf 92918464454791) (lf 92918464454791)) (lf 68723570860061) (lf 13134568226422340206660) (lf 3228003)) (node (lf 47832446984199) (lf 125908377247941) (lf 8389500973) (lf 139647641436176)) (node (lf 10773348927599370608674) (lf 5302181903) (lf 9372081034554964132026) (lf 13422362659)) (node (lf 12819243183) (lf 16711950537) (lf 3178789) (lf 13423370312))) (node (node (lf 96217938927759) (lf 103915996946589) (lf 13208364209916567371814) (lf 3457393)) (node (lf 17044376608787) (lf 127007486189767) (lf 140203773452495) (lf 876568)) (node (lf 96218610196615) (lf 5436448841) (lf 1720444884026638398) (lf 16644333688)) (node (lf 97318390276241) (lf 8389353557) (lf 3326257) (lf 16913031292))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 6510256157) (lf 3522871)) (node (lf 936845489248256136) (lf 34638576148511) (lf 131407143297191) (lf 3391859)) (node (lf 102815008792731) (lf 118211393151111) (lf 7449976881) (lf 86871887822876)) (node (lf 1035923583015338118) (lf 5436416017) (lf 9445881521099197104318) (lf 12080971828))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 846776247694688404) (lf 69825364451415) (lf 3490121)) (node (lf 29138736029701) (lf 17248526513) (lf 66527500738633) (lf 3441021)) (node (lf 86441664369572614550765582) (lf 13490495625) (lf 2056419) (lf 138548935098396)) (node (lf 1532067) (lf 14430134419) (lf 3195139) (lf 12080144436))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 4228358203) (lf 1843297) (lf 3490135)) (node (lf 30238247673875) (lf 1613893) (lf 876643) (lf 98965710602256)) (node (lf 303139) (lf 893005) (lf 140754200477928) (lf 136350046027806)) (node (lf 15906218125) (lf 14430134471) (lf 3522835) (lf 14227767350))) (node (node (node (lf 110512261111941) (lf 138555109113976) (lf 110512261111941) (lf 110512261111941)) (lf 12685107381) (lf 125909316706469) (lf 3457381)) (node (lf 117657878806662) (lf 1630279) (lf 1067481769849749676) (lf 1376280)) (node (lf 125906229469349) (lf 16040730831) (lf 141304224653501) (lf 14362632278)) (node (lf 16040583343) (lf 136354475983048) (lf 3227943) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 15772221512) (lf 1335431) (lf 1335431)) (lf 92484965266054652776169490) (lf 8389304397) (lf 3309887)) (node (lf 10403094675) (lf 69823216672799) (lf 9076843046387410583718) (lf 3375481)) (node (lf 981886983818403986) (lf 8486430125394151096454) (lf 1657385142991847472) (lf 98966515908636)) (node (lf 1044931881915957412) (lf 1008921229322191048) (lf 141304359002337) (lf 13423149128))) (node (node (node (lf 13221666949) (lf 15772336214) (lf 13221666949) (lf 13221666949)) (lf 4228309015) (lf 69825364418591) (lf 3244363)) (node (lf 46732801122309) (lf 140750240579760) (lf 128108608659625) (lf 3359103)) (node (lf 8191210140077751713934) (lf 1679555) (lf 1859763) (lf 98966650126366)) (node (lf 3288703013) (lf 1531270608053633044) (lf 3326211) (lf 117659824472116))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (lf 12685107355) (lf 1859683) (lf 3375457)) (node (lf 30238247673863) (lf 46734143692805) (lf 1925347) (lf 116557896908816)) (node (lf 1351843) (lf 15906480269) (lf 8523833435) (lf 1376419)) (node (lf 4228259887) (lf 16711868629) (lf 3473689) (lf 15435874358))) (node (node (lf 86321394720901) (lf 139100906021045) (lf 1062977070778040484) (lf 3424615)) (node (lf 2214797335) (lf 47833655336967) (lf 7449927759) (lf 1597464)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 139105000063164) (lf 15302156388)) (node (lf 3288719377) (lf 14967070875) (lf 3195179) (lf 15435874371)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1482805) (lf 1826911) (lf 3178821)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 7047274597) (lf 3473785)) (node (lf 4093878293) (lf 44535120453641) (lf 1007667) (lf 109961632350236)) (node (lf 385069) (lf 5839167571) (lf 17249067233) (lf 15302197348))) (node (node (node (lf 4764803079) (lf 125359358771296) (lf 4764803079) (lf 4764803079)) (lf 34638307581975) (lf 140202833862871) (lf 3375445)) (node (lf 117108525670547) (lf 565315) (lf 136904835899593) (lf 3473791)) (node (lf 53328528793625) (lf 1794255) (lf 16712130791) (lf 109961766567966)) (node (lf 7315234853) (lf 117112082825364) (lf 3482023) (lf 12080472116))) (node (node (node (lf 40133852209159) (lf 138553901154406) (lf 40133852209159) (lf 40133852209159)) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3490145)) (node (lf 47832446984211) (lf 97926681115943859833552900) (lf 7315693645) (lf 15771762704)) (node (lf 1351717) (lf 7449747535) (lf 16980598971) (lf 1335350)) (node (lf 7449468967) (lf 15101239497) (lf 3408159) (lf 16912449590))) (node (node (lf 1171471) (lf 12684992669) (lf 1892455) (lf 3375473)) (node (lf 2214797321) (lf 98530627489893313900199942) (lf 69826438291535) (lf 15033171992)) (node (lf 56628540137479) (lf 53331750412361) (lf 1720444884832075870) (lf 1335403)) (node (lf 97318524493969) (lf 6510305365) (lf 3178801) (lf 16643981379)))) (node (node (node (node (lf 4630814725) (lf 14227955796) (lf 4630814725) (lf 4630814725)) (lf 103915996881045) (lf 69825498701911) (lf 3375433)) (node (lf 46730922074131) (lf 140200551866527) (lf 7047274569) (lf 3219847)) (node (lf 103364630315148) (lf 12101532530700077023240) (lf 1666398938913718322) (lf 125354795368476)) (node (lf 1417379) (lf 5839151123) (lf 17249018081) (lf 16644374648))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 8120623129) (lf 122609976598687) (lf 3359063)) (node (lf 117110136348821) (lf 1614019) (lf 1117020816129425608) (lf 85771570872336)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 16577781975) (lf 125354929586206)) (node (lf 12685025453) (lf 1540282755446358086) (lf 3178765) (lf 139650057355316))) (node (node (node (lf 110510650499207) (lf 16912449643) (lf 110510650499207) (lf 110510650499207)) (lf 68723570810925) (lf 13134568226422340206628) (lf 3309923)) (node (lf 118208171532435) (lf 125908377182341) (lf 68726792429645) (lf 10469212184)) (node (lf 10773348923200854310916) (lf 7449862223) (lf 2072701) (lf 13423108168)) (node (lf 16040468655) (lf 1117015867253227720) (lf 3227941) (lf 14227767363))) (node (node (lf 96217938911367) (lf 139100905971885) (lf 13208337187768711561254) (lf 3482023)) (node (lf 32437673615379) (lf 127008023060679) (lf 140203773452463) (lf 1925144)) (node (lf 127005338443943) (lf 6510223437) (lf 14093884496544365527102) (lf 16912449571)) (node (lf 11879686289) (lf 6107602973) (lf 3309875) (lf 17046683715))))) (node (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 3557187603) (lf 8389402701) (lf 3227961)) (node (lf 936845489248239752) (lf 69823216705591) (lf 9076870068535266394310) (lf 3424627)) (node (lf 120407194837147) (lf 127007486173319) (lf 1657385143260479568) (lf 10469269532)) (node (lf 97318121824421) (lf 6510223377) (lf 9445881518900173848766) (lf 1376310))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 103366241058964) (lf 52232909938719) (lf 3539273)) (node (lf 46730922074117) (lf 12752224432) (lf 8121032777) (lf 3473789)) (node (lf 999903581552459926) (lf 8560226109437932765320) (lf 2056403) (lf 139648446742556)) (node (lf 1925307) (lf 1744981) (lf 3227907) (lf 13087703092))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 4228341811) (lf 1585320401457250336) (lf 3539287)) (node (lf 47830433718291) (lf 46734412161093) (lf 1007723) (lf 9664118800)) (node (lf 319523) (lf 15906513101) (lf 2056315) (lf 138549069316126)) (node (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 3178773) (lf 14362001462))) (node (node (node (lf 110512261177481) (lf 139654620758136) (lf 110512261177481) (lf 110512261177481)) (lf 12685107357) (lf 130307766132901) (lf 3506533)) (node (lf 117658348609670) (lf 47834058006599) (lf 1135037413930401964) (lf 12080021528)) (node (lf 125905424130181) (lf 14027448463) (lf 140754468946156) (lf 15033172003)) (node (lf 16040452239) (lf 136354475966664) (lf 3309863) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 136352864600136) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 5704884253) (lf 3326271)) (node (lf 12013707411) (lf 69823216607263) (lf 9076870068535266164902) (lf 3408249)) (node (lf 981886983952621714) (lf 1646665) (lf 1657384043480219696) (lf 10469425180)) (node (lf 1044928033423917192) (lf 1008921229322158224) (lf 17249067261) (lf 14228455508))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (lf 3691307031) (lf 69825364353055) (lf 3293515)) (node (lf 83417800140907063963435012) (lf 17181425840) (lf 136904835915977) (lf 3383707)) (node (lf 18144022470681) (lf 1794253) (lf 1728691) (lf 10603642910)) (node (lf 4094042157) (lf 14295916741) (lf 3350935) (lf 123157382692916))) (node (node (node (lf 7305658333200028598407) (lf 15435915366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16845873339) (lf 6913040483) (lf 3408225)) (node (lf 47830433718279) (lf 55530236715013) (lf 2056427) (lf 117657408552976)) (node (lf 1368227) (lf 1695823) (lf 8523833403) (lf 12080021539)) (node (lf 7449485359) (lf 15101255881) (lf 3490073) (lf 876598))) (node (node (lf 95118293082253) (lf 12685058221) (lf 1044961022799544484) (lf 3457383)) (node (lf 1677910025) (lf 56629748359175) (lf 7449927727) (lf 13422362648)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 140754468831420) (lf 15435874339)) (node (lf 3288702993) (lf 14698569883) (lf 3309867) (lf 15436636262)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (lf 29140480991253) (lf 53332690034775) (lf 3227973)) (node (lf 1220629) (lf 12819226783) (lf 66527500755045) (lf 3506553)) (node (lf 86321998758028) (lf 12101532530700077023300) (lf 811091) (lf 116558702215196)) (node (lf 483373) (lf 6107603027) (lf 141304224751841) (lf 15436415078))) (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 11437260579116744491030) (lf 123710025162911) (lf 3391829)) (node (lf 117110136283283) (lf 581699) (lf 136904835899561) (lf 3506559)) (node (lf 53328528793617) (lf 1925327) (lf 16712130775) (lf 116558836432926)) (node (lf 7315365933) (lf 1761367) (lf 3514795) (lf 15772057652))) (node (node (node (lf 40133852209157) (lf 139653412798566) (lf 40133852209157) (lf 40133852209157)) (lf 1548349) (lf 1876069) (lf 3514795)) (node (lf 30238650327047) (lf 125908377215173) (lf 7315693613) (lf 136349106503696)) (node (lf 29140078338053) (lf 6375989319) (lf 17114816731) (lf 1335363)) (node (lf 7449600047) (lf 16711950549) (lf 3522847) (lf 17046683702))) (node (node (lf 87420906365063) (lf 16980091053) (lf 61029808365639) (lf 3408241)) (node (lf 10330320810210796666888) (lf 98531217785703672605851654) (lf 69826438291503) (lf 15301640216)) (node (lf 10846928735012479320070) (lf 5436465225) (lf 1720444884832075838) (lf 1925283)) (node (lf 11879702673) (lf 8389402715) (lf 3211569) (lf 16644595832)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15772319828) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 103366241173668) (lf 53332690001951) (lf 3408201)) (node (lf 46732801122323) (lf 140200551768223) (lf 66527500755017) (lf 3375485)) (node (lf 1302559) (lf 12101532530700077006856) (lf 2056439) (lf 126454307012636)) (node (lf 1532077) (lf 14430150867) (lf 1157564759124410592) (lf 16912810108))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 8120606745) (lf 140202699579551) (lf 3408215)) (node (lf 117110136283269) (lf 1630403) (lf 1925227) (lf 9663963152)) (node (lf 53328528744465) (lf 663629) (lf 2039929) (lf 126454441230366)) (node (lf 15906250925) (lf 1540282755446358038) (lf 3326221) (lf 548918))) (node (node (node (lf 110512261111943) (lf 16913358972) (lf 110512261111943) (lf 110512261111943)) (lf 68723570810909) (lf 13134550210374361710628) (lf 3375461)) (node (lf 118208171532423) (lf 7822338331541218279556) (lf 68726792429613) (lf 10603446296)) (node (lf 99517413531813) (lf 7449731087) (lf 8389615725) (lf 14227767331)) (node (lf 12819226791) (lf 123159665344712) (lf 3309861) (lf 14228676692))) (node (node (lf 26940249612297) (lf 139100905971869) (lf 13208364209916567142438) (lf 3506545)) (node (lf 10404369013426501156891) (lf 118210990497927) (lf 1076488969238724782) (lf 16643981336)) (node (lf 127004935774343) (lf 5436448785) (lf 9445881521099734106334) (lf 16912769148)) (node (lf 11879653521) (lf 8389353501) (lf 3522869) (lf 17047249022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef2435c2eb0779 0x1f32436c2f10836 0x58c113486f8936 0x15242bc48718172) (w 0xefa43ac28d10e7 0xa640d44877872a 0x144c2bc4295852a 0x21ee259832690f3)) (q (w 0x19dc330c6a30cc1 0x1ce1a5807290fb 0x18f243fc41f0785 0x220e30e88818d5e) (w 0x1a82442c42310e9 0x14b424446a18d46 0x13ac2bb48878a46 0x222e28d83be9113))) (q (q (w 0x1ab2446c5510acd 0x224634f888f8d5e 0x224e1ca80d90781 0x21fa44ac6a10ced) (w 0x162c446487f8196 0x16642ce883e911b 0xa4c14b81a8912f 0x226e0b2818e9133)) (q (w 0x1eaa44ec44f08f1 0x1ee43d4889f87b2 0x1bbc1ec86f09143 0x1bd2452c6ff1147) (w 0x1bfc453c6ef07b6 0x1ab4357868c9153 0x15442c7856a9157 0x18f43578634915b)))) (q (q (q (w 0x16ec341851c915f 0x164c2cc88688d07 0x22ce34e862a9163 0x193245ac2731159) (w 0x22e635688b78d5e 0x57c0c548bb888e 0x22bc1d648bd83f2 0x22fe24d850c915f)) (q (w 0x16de2db8655088d 0x22c4432858f10cd 0x19bc33e86429183 0x231628b845e9187) (w 0x1bfa463c6a30c6d 0x232637786f7096a 0x195245bc8b70c79 0x15242ba46558cae))) (q (q (w 0x233628985749197 0x15242bb48cf877a 0x234e2a8856891a3 0x57c0b288470351) (w 0x1abc34f48d5829a 0x23660af81a891af 0x19d246dc1f90351 0x237e33488dd8d5e)) (q (w 0x18ba470c165043d 0x66419485ef0c96 0x2396108822091c7 0x2dc00a48e7816e) (w 0xd6c1af88ce91d3 0xd7e139856a86b7 0x17c2467c29b055d 0x4aa2f8c1990b5e))))) (q (q (q (q (w 0x9fc2b548eb8536 0x23be2aa81a891db 0x6a2478c4eb0af5 0x1fdc00a48f38376) (w 0x19f431c47f78ef6 0x117c1d688f58cca 0x23e625086f691ef 0x1c0231dc6570c75)) (q (w 0x53c0c748fb8806 0x1a4c34848fd829a 0x2406357866891ff 0x15342bc49038cbe) (w 0x17be2f78198920b 0x15dc46ec8dd0d59 0x24260bf8190920f 0x16d434a490b8966))) (q (q (w 0x7e40af81928b6b 0x23ae21c88ea921b 0x18f43568879077d 0x1ccc00a490f8b76) (w 0x9e415847298e52 0x23a605f88e88e67 0xa9a488c8910ac5 0x139a489c1df03b2)) (q (w 0xb5c23749158692 0x24663498640922f 0x24761de891b8d66 0x194448fc6930c41) (w 0x248e223831d1243 0x1b92492c5510afd 0x1a2c2d3492782fa 0xa0c09586de9253)))) (q (q (q (w 0xf0c2bc88850186 0x152420e863d0d5a 0x13cc0d781f09257 0x143c283856300fe) (w 0x17d430a82d509a6 0xfdc19486290b46 0xc5c2238019080e 0x193433a869f063a)) (q (w 0x1bec49585bb0c3a 0x15241c0841d0dd6 0x11bc0e084e680ff 0x7040c945f588d6) (w 0x46a495c4e7037e 0x6a403982670212 0x11b40c38161010a 0x1b7418c80511256))) (q (q (w 0xe040a7861d0816 0x1bf42fa82c50e02 0x42c2ad85308213 0xa0c36f812d0126) (w 0xf0c2bc88850186 0x4242dd863d0d5a 0xecc1d782dd002a 0x1fc25186f70bea)) (q (w 0x152449386e50dd2 0x1bf40a785990e02 0xd3c19a832b074e 0xdb41b183690a8a) (w 0xf6437782bf0616 0x14d4172804d0906 0x1bcc20e85710902 0x9f40d4407f879a)))))) (q (q (q (q (q (w 0x24a4316410984da 0x88a096c3290002 0x1a2c316426d91b2 0x2366288845c875f) (w 0x151403f85930e05 0xef203fc4810a6a 0x1a8c30f4927883a 0x1840c949298c6e)) (q (w 0xfce08383f2925b 0x11b2497c20f0351 0x16bc2d6493189c2 0x11bc0df89148b5b) (w 0x16be0b2846d0326 0x116a48ac8fb0de1 0x1fc48a49338a2e 0x195c322407f8b32))) (q (q (w 0x2392301c603126b 0x21c400a88e58166 0x24e629a8544926f 0x1fe03f893b8902) (w 0x1f2a49ec2390f8d 0xe541de493f89a6 0x250e11c87c49283 0x18924a2c5590351)) (q (w 0x16e42e846258cae 0xabc13a88988ba3 0x99c15549478562 0x251c0fc81a91132) (w 0x252e1c384469293 0x24a6c0a30e19 0x201a2d3c5a90b4e 0xb2c3d845a989a6)))) (q (q (q (w 0xb2c3e1494f8f52 0x16e430249518f96 0x254e10880148c0b 0x1e524aac17d0351) (w 0xa0c2bb495789a6 0x14160f58505054e 0xc5a2dcc5b90bfd 0x144422d45ff8702)) (q (w 0x18b6316832892b3 0x6a24adc271126d 0x9ac0d4495d84ca 0x58c4a9427b84f6) (w 0x9b24a9c2270442 0x93e2678529049e 0x1340c1c14f0305 0x257e33e867a84db))) (q (q (w 0x128c18b49618ca6 0x198430f49638596 0x1f0c11c87a892cb 0x25a62cc854492cf) (w 0x1734311c67d0c45 0x2536054894c92d7 0x25b61c083870d95 0x12044b7c53512d1)) (q (w 0x25ce271846c92e3 0x172a4bac5150af1 0x16840004977918e 0x8e43ea45a18b46) (w 0x25e620287248b47 0x8e43dd879f12b6 0x1340a782bf0faa 0x256e03f840312e2))))) (q (q (q (q (w 0x16024a2c4cf1289 0x1014387497b8aa2 0x25fe065872e92fb 0x8441da80270029) (w 0x6f411181930a5e 0x2606474895302be 0x14c40b183a10029 0x260449788e90446)) (q (w 0xf341ec830b066e 0x14d40be8953049e 0x13447484830902 0x158a127c2bf029e) (w 0x5ac2dd869f12ae 0x249c00a85490c7a 0x16241c983a10f42 0x16ee17282bf0a62))) (q (q (w 0x88c2dd85930ab5 0x1e6c3cf82bf11d2 0x4ac39545bb84ae 0x19042d986b3110a) (w 0x3943d0841d0786 0x16ec29482110b12 0xdb419a879f05ca 0x34415f830b06d2)) (q (w 0xed2072c7910f0e 0x14bc1088015005e 0x77c0728221044e 0x14d41e6826d0342) (w 0x23a403f8483090a 0xf6415f814f009a 0x3964b8824f1276 0x24da127c2dd08dd)))) (q (q (q (w 0xda60a7817d04f6 0xda4242c40b0e2d 0xafc3c78823103e 0x256c0728971009a) (w 0x1eac4a1807e81cb 0x4621b4c95b01ca 0x7fc04245b38206 0x14402c87870d8e)) (q (w 0x1f0c16283810632 0xdb41b182fb0bea 0x18743e882e50656 0xdb6037808286c7) (w 0x16ee1e188b7088d 0x10743d04641883a 0x17d43d848b78f22 0xc6418e82c50946))) (q (q (w 0x18f407a86af0c3a 0xcac19b83c30c82 0x1e8a320c381083a 0x164c3de864101a2) (w 0x120417287ad0f52 0x3944b8807f0906 0x1f2a072c2fb0606 0xc7416284a30bea)) (q (w 0x194434986210632 0x3bc0768381088e 0xcdc241848105ca 0x3d418e46418656) (w 0xe043e584470946 0x193430e82e506c6 0x19041e1863d0d5e 0xd8e241848105ca))))))) (q (q (q (q (q (q (w 0x1f1c1b1841d0fad 0x164c17d87c30606 0x25c403f80e50472 0x1fe24085350a8a) (w 0x1fc15f83cd0615 0xda41ec804d06d2 0x3961c085ba80ff 0x158a17dc4030f89)) (q (w 0x19221b1c4db04ba 0xf021b4c3291166 0x1eaa240c2370c06 0x9bc4ae44838806) (w 0x15d446e85088c07 0x22ce11c87c88c83 0x11bc474c34908d9 0x24de357865e925f))) (q (q (w 0xac0b681bb0561 0x241c284493b8442 0x11e4288857c92a7 0xbac21683c292b7) (w 0xf0428b847892bb 0xaac0fb860292e3 0x28c3874981855e 0xac40fe82949307)) (q (w 0x6ec10f49858556 0x6fc2b48529130f 0x24ec0b488989313 0xc720b4c21f0556) (w 0x1ec042493b870a 0x263627585749317 0x1432356c9370d59 0x3da4c7c57511ba)))) (q (q (q (w 0x1a4c359497792ee 0x21dc48d857c9323 0x12a4229848c9327 0x13f40d449958a6a) (w 0xeb4494831e932f 0x28c4bb83ac9253 0x6ec1134977825e 0x217c30141bb8562)) (q (w 0x9d40d4499984e6 0x10e42c1499b84ce 0x267e1628470933b 0x11ec2b188d70cd1) (w 0xf02334c44f09a6 0x87a46bc47f1186 0x26860cf820f02da 0xc744b5c96b01ed))) (q (q (w 0x2696351866a9347 0x14024d3c155044d 0x259418d49a986d6 0x26b613882a69357) (w 0xc6a4d7c51708f9 0x1a4c33c49b19106 0x26d633685091367 0x11ea483c9070a19)) (q (w 0x13ac33449b5936a 0x134c4da46698a92 0x21d24dac44f09d6 0x240c22e49b7885a) (w 0x26e643e85089207 0x146432b867108f9 0x144423c46458c8a 0xf0432284809377))))) (q (q (q (q (w 0x226413781688903 0x1916349866282d3 0x116a331c6570ccd 0x264433649bd91ea) (w 0x263e2a4898e9323 0x18da337c67d0cdd 0x134c2b14637934a 0x199633e8664934b)) (q (w 0xaba310c9b30c41 0x9bc301889903b2 0xac40fe8898937f 0x1ec0f449c18556) (w 0x180c4df889903ee 0xac24dfc9c104de 0xa6414a860303fa 0x14a411049c39302))) (q (q (w 0xeb404b89c58ad6 0x2726172848c938f 0x1a324d7c9af0781 0x15041e189cb9102) (w 0x22ac2a049cd85d6 0x15044e583be9157 0x166c2b549cf872a 0x274e082825493a3)) (q (w 0x21ca4eac91b10ed 0xb1422f49d79156 0x8c012822693b3 0x269e04b89a68047) (w 0x20aa4edc42d13ad 0x18f24eec81b072a 0xf0422f863d926e 0x24de22782eb0596)))) (q (q (q (w 0x26da479c1db11e5 0x275606c842d13aa 0x12324efc4110e45 0x9bc0dd49e1808e) (w 0x89c10788f28377 0x15024f1c2b10442 0xa944c549cb9396 0x2796296821e9317)) (q (w 0xe1418f49e788da 0x27ae296822293d3 0x24f6c1dd0b01 0xa0c15545ad8b5a) (w 0x276c39749ef84ae 0xa0c14a88990fae 0x27c6175847e93b7 0x88a4f9c0770109))) (q (q (w 0x188418e49f582d6 0x18861c284eb0a1a 0x15024fbc44f08f5 0x1a422dac67b0b6a) (w 0x1a3c2a0467b9366 0x26ce27585088d23 0xbac4fcc44f08f9 0x13442a3856893f7)) (q (w 0x27fe48d83be93fb 0x1b72500c1c10add 0x28161388a038822 0x235e27582eb11ad) (w 0x38a331c6630b9d 0xaba071c0e70016 0x26442bd40e79132 0x19b6349866c940f)))))) (q (q (q (q (q (w 0x2512504c3850d75 0x9a40d44a0b83ba 0x184c2eb4a0d84ee 0x244648888728baf) (w 0xebe19483af0c2d 0x278c29484c90ad1 0x278e13982ab0442 0x16162c2851f0b0d)) (q (w 0x161e39f80d90f99 0x283e4c488ef0ad5 0x1ca508c42d10e5 0x133c2ad40738052) (w 0x13fe26584fe8ab7 0x1152186c2bf0619 0xafc18544558586 0xb8e15e82e28617))) (q (q (w 0xb8216fc2bd05bd 0x53c0c242e1857a 0x14062658500830b 0x139a272c4c909c9) (w 0x5340b644e78992 0x5be0a6816e82db 0x26a2479c14d11e5 0x51c0bb49a98996)) (q (w 0x5e60a3817882ef 0xb52106c1490419 0xadc17a42d5856a 0xbe615b82f885eb) (w 0x56217bc2b705ed 0xad41694159828a 0x13e626184f885a7 0x572228c4c508a1)))) (q (q (q (w 0x5140ad415d828a 0x242e02f890a82b7 0x25724fdc49913f5 0x9f44c4495d8196) (w 0x24ae264892a84fb 0x270a0d2c1a51341 0x12544da49898b2a 0x19a624a86689343)) (q (w 0x235a1adc42906b5 0x127431048d7893a 0x26d63e889da8c43 0x22d5c5ab0001) (w 0x16c400f40018b4a 0x16962e0808a803f 0x22a2d8c5c30115 0x17ac0cc408b8b8a))) (q (q (w 0x6662f681988b83 0x8320dcc5f30371 0x18a4194420d8bfa 0x171631583288b87) (w 0xca22f5c62f0651 0x18cc1b043298c62 0x17b632d845086c3 0x1472228c65d08a1)) (q (w 0x1a1c28e45f38d0a 0x1476344851c8bfb 0xd822d2c6af0b49 0x1a8c00f43618d5e) (w 0x17ce35185f2803f 0x17f20dcc67d0371 0x195c2e745fd8d26 0x16c632b85b08b9f))))) (q (q (q (q (w 0x1702045c6130115 0x1a6c2e145c18d36 0x634e80008b87 0x17120ccc69d0331) (w 0x1a2c2ee45c58d3a 0x179634585e48bbb 0x185a303c68b0c0d 0x1a2c30d46138d16)) (q (w 0x17b634585ec8c2f 0x17aa2d5c64b0b55 0x184430745eb8c96 0x178630885e08c1f) (w 0x17a22e9c6110ba5 0x18442df45e98c22 0x176630885d88b7f 0x522fdc6110bf5))) (q (q (w 0xb0400a43338666 0xaf615e80148583 0x52308c7f30029 0xafc00a42b38566) (w 0xb0e1618014857f 0x52196c32d0029 0x1e2c00a43398672 0x18a63f580148c37)) (q (w 0x52315c7db0029 0x1fec00a462f8fbe 0x18ce3ff80148c63 0x52325c7e30029) (w 0x1fbc00a46578f82 0x197637680148cb7 0x5233ec7e70029 0x1b2400a46858f4e)))) (q (q (q (w 0x5638980148d0f 0xcf2009c0130679 0x2419e46898eb2 0x3e007833c8013) (w 0x115219ec7770d11 0x1dd4308445582a6 0xace3ab82b28c23 0x1142161c1530585)) (q (w 0x52c2f644518296 0x186e3a6861a8bdb 0x18aa314c76d0c51 0x1d84317462b8eba) (w 0x18c63bf86308c5f 0x192a319c7830c65 0x1d5432b464b8eca 0x196e3b8865a8caf))) (q (q (w 0x19f232ec6e30cb9 0x1d44342467d8ed2 0x1a1e36086868d0b 0x273200ac7090029) (w 0x12dc2d7449f893e 0x1a263aa89b48b5f 0x1fda345c499126d 0x216c004800f0026)) (q (w 0x48c08889a48d27 0x1ae435885d70d42 0x1524216828d136e 0x59410882228223) (w 0x1ea417587b28d37 0xe7417685a68d3b 0x1eca351c3bf0786 0xb2c40946af89d6)))))))) (q (q (q (q (q (q (q (w 0x12843e546c1909a 0x128425388068d93 0x1f2c25287c28ddb 0x169607d85a48e27) (w 0xe142a0867b0a1d 0x6f4505467b894e 0x1dde14c82ae8eb3 0x87a3c5c2c50769)) (q (w 0x69410787a78056 0x1f0630a82d2834b 0x4b61cc83970259 0x15aa1cbc381063d) (w 0x6fc47747db8a3e 0x160a3efc56f0ad6 0x69411047e38aa2 0x7dc0d441a5841e))) (q (q (w 0x3142d341fd83fa 0x1f9e20c8904818b 0xdf61bc837d0651 0x274a3f5c5290ad9) (w 0x10542bf47ef841e 0x130c28447f389d2 0xe8c1f947fb8982 0x1a021d1c5530876)) (q (w 0x37404a43f38ba2 0x2cc0818211074a 0x6960d281fc812b 0x234a1d2c53b0fc5) (w 0x1fa43fe845b09a2 0x1cba21dc2b50576 0x1a0a2a9c7d70536 0x15542b5445988b2)))) (q (q (q (w 0xa34211857a8fff 0x2dc05f82b291df 0x24de2758478920b 0xb2c18f49b5889e) (w 0x1b403180869387 0x273602e89f280c7 0x276e03b806f0101 0x3124f9c2890af1)) (q (w 0xa6c3f140c5819a 0x134c22d40cd8b1e 0xad415d87e90ff2 0x131c2b1885c9417) (w 0x15244d24a138982 0x98e3048262942b 0xed41a5802905c1 0x1fda304c0bd023a))) (q (q (w 0x1fda4e6c063139a 0x15da06ec0dd01be 0x15ea50bc1cd039e 0x11720e6c1cd039e) (w 0x17ec1944a19898a 0x287601e847c9437 0x287e0e781cb13ed 0x11e2510c6650d29)) (q (w 0x1c921aec35706ba 0x2872511c27304e2 0x113c22d403b8076 0xd041a28462943b) (w 0x131c2618574944b 0x217445a8860944f 0x28ae1a2845a9453 0xed2516c2fd090d))))) (q (q (q (q (w 0x10fc3974a2f873e 0x28ce26885669463 0x108422383550ae9 0x28662608a18946b) (w 0x28de26f81af0ac5 0x1f5a4acc9590ac5 0xbc15e4a319462 0x28ee1c1831e9473)) (q (w 0x28f626f88d9146d 0x24009800f0c51 0x290621189d6947f 0x2662521c0bf0c61) (w 0xed24ccc2730efe 0x28e2522c39f017a 0x131422d4a39829a 0x153c2bb4a478982))) (q (q (w 0x292e33786949493 0x192a526c6170c59 0x20b40098009001e 0x111c490831e949f) (w 0x2946167831a9243 0x294e21084190bd5 0x295621084190c59 0x295e412843f0e6d)) (q (w 0x180a52cc4d30a1d 0x27044df898103ca 0x133c2bf8862937f 0x5440a6821e94b7) (w 0x296e2658a5a94bb 0x1f5252fc5290445 0x9c41134a618806 0x2996330845a94c7)))) (q (q (q (w 0x203439a89bf0d95 0x9c452e4a678eba 0x7840c147098e12 0x11520c1c48d090e) (w 0x1e9c1104455899a 0x29a60f284fe8f4f 0x1ce2535c3a5124a 0xd942804a6d8192)) (q (w 0x28ee02c8a3a86cb 0x137616484dd08b5 0xbe2537c34905c1 0x29c618f831700aa) (w 0x11e21aec35d088d 0xd761ae835506a2 0xadc15a83170fb1 0x214010808294e7))) (q (q (w 0x194447f85408043 0xefc289898c91ff 0x29de1c1844694eb 0x17cc3584a79827e) (w 0x13ac2a4864094f7 0x1ac435089a48c83 0x44606c811094fb 0x254e269854912a5)) (q (w 0xac40ed827d0401 0x6ec14a420184e6 0x27543d0427d8b2a 0x278e2cd89e294ff) (w 0x283a540c28312b5 0x141a541c2b103b6 0x257c2864a8592be 0x2a263308690950f)))))) (q (q (q (q (q (w 0x24ea310c2eb0c41 0xbac1e086430c46 0x278602289e09517 0xf0c28b822f08f9) (w 0x8be4408901077a 0x116a546c34909c9 0x23fc2234a8f89a2 0x25ee2c7897a9523)) (q (w 0x2a42549c4a70a81 0x21da548c4a70702 0xe042234a959102 0xefc1168578952f) (w 0x143a54cc881111e 0x1b0c0f58a9b870e 0x1d343cd89850562 0x107c17585ba953b))) (q (q (w 0xba423c4a9f8702 0xe1c3614aa189da 0x2a962118a909547 0xbac43587f308f1) (w 0x2aa64f5846e954f 0x2a92555c4e30ad9 0x102c3854aa58262 0xa6c1554aad8f3e)) (q (w 0x1b0c09b872a955f 0x1e6c15589850536 0x8041554ab18e9a 0x121c03f84888403) (w 0x12a4229846a9567 0x2ade1e9878c956b 0x1b9455cc23d0f0d 0x194c4af8a9c9577)))) (q (q (q (w 0x2ac42698381088e 0x1e1411c8786953b 0x1b9454e8271157b 0xf643c6840b0e16) (w 0x14cc2c985450926 0x100c3c78abb0f3a 0x14cc2c98544953b 0x2ae655c879c957f)) (q (w 0x251a560c3cd0f1d 0x1c2c561c26703fa 0x4ec558872b0d86 0x1d343cd8135027e) (w 0x3bc4914ab18dca 0x1e4417585bb158b 0x2ac4201878f079a 0x12d43cb878d0702))) (q (q (w 0x14cc2a284930952 0x2a743ca86e50b26 0x22b254ec6e51572 0x9cc55e4ab184f2) (w 0x1e7c45686e5158f 0x2ae43724a9d953a 0x12a42298ab29593 0x13ac3cb8acb8a6a)) (q (w 0x14d42548544959b 0x1e5c0688a74959f 0x14dc29a87910f0e 0x2b4644788810dca) (w 0x1b9453a80d10f0d 0x18b253aca9d0f42 0x145c1f5845b068a 0x2b4e1df86a305ce))))) (q (q (q (q (w 0x2b2256ac4011581 0x13c42ba4ad7879a 0xeb4289812d15b3 0x1e4456a8ad70f1e) (w 0x223c48f831715a6 0x15c46386611102 0x194407780f300aa 0x111c490864f0c9a)) (q (w 0x1e643c4874b0702 0x2b2454e87a10dca 0x22044478a7495a7 0x2b562498ad294eb) (w 0x1a8c06380cf0b59 0xd8256bc62d0652 0x220427882e706b6 0x2a643c3435b911e))) (q (q (w 0xd6c56b854d07d6 0xe04223864d1102 0x1e243a583cd0f22 0x2a743d086e50f32) (w 0x1e3c16783411592 0x2b5a1b0cad50596 0xfdc167835b080e 0x1e7c1c084a315a6)) (q (w 0x220456885450b32 0x1b943cc87890e96 0x2a743d083611592 0x2b56461847895a7) (w 0x193454b4adb8786 0x25a43cf4a9795a6 0x14dc1e6878f0806 0x2b241b08a970f22)))) (q (q (q (w 0x194c2688a8486c3 0xe0413c84470ade 0x1e5c3cf870b09d6 0x124c2548403080a) (w 0x14dc1e685450f1e 0x1e7c2018ac0952f 0x2b3254bca970b32 0x223c2ba8acd89d2)) (q (w 0x2b4e1c084470c9a 0x2b762cc879f0a92 0x1e5256fc4a90f2d 0x1e84564836115a6) (w 0x2b7c2a24ad3953a 0x19344408ad110d6 0xe0456984470a26 0x1e5454b879115ba))) (q (q (w 0x2b2454e87a106c2 0x147c563856a86c3 0x7f41584a978dca 0x15ac2aa8aa3158f) (w 0x1c2c3268279088e 0x1e443cb840514ea 0xf641e984af0f1e 0x1d343cd8a970a8a)) (q (w 0x29d61b0878d1592 0x2a5e20183d90f1d 0x2b2453a8aa38f3e 0x2a8a53ac3610f1a) (w 0xd843c68a750b32 0x3bc1e143619592 0x3be3128935063a 0x263446ec8dd0a0d))))))) (q (q (q (q (q (q (w 0x286c0f84a7589d6 0x143c0d784f109e6 0x1a844af89a50a0e 0x286e2a486b10d6a) (w 0x146413882190f09 0x1aac22e82a70b72 0x28dc0d781ad1132 0x143c0f581f10356)) (q (w 0x1d343cd866512be 0x1e140d282a69547 0x1e6c0d5825d1132 0x21ca0d2c2570e9a) (w 0x26940d288e3048a 0x17142fb8aa30d4e 0x1b0c3a584f109e6 0x1e643ca8a1b0a92))) (q (q (w 0x101c50d85750f12 0x1e341c084a307ee 0x1e243ca8957152e 0x1cac078813f0f32) (w 0xd8409d870b026a 0x16643cf85490dca 0x69654e87a11592 0x19d44abc88f0ae9)) (q (w 0x8dc3c34a1b8a0e 0x5c412b82a70506 0xb940f589950ac6 0x257c1e1888b0a16) (w 0x1acc35a86051232 0x12743cb85750d72 0xf641e6878d0f22 0x1e32445c5491436)))) (q (q (q (w 0x2a5e24e8a1b87b2 0x1e343c882eb0639 0x247c54b83d9079a 0x7a54bc98d0d66) (w 0x2b5c2de801f80d6 0xefc17383eb0b86 0x1ac435989190786 0x1e4416281550aea)) (q (w 0xf34235846d0f1a 0x1e5c254845307b2 0x134426d84d9152e 0x1e643c4874b1116) (w 0x3d4078813b027e 0x1524372836101da 0x69456685990f3e 0x1ae54e87a11592))) (q (q (w 0x2b2403583811435 0x1ac4ab869e80d7 0x69456684030f1e 0x1e842cc879f0a92) (w 0x2702035cac9153a 0x1c2c03580ed9586 0x1cac09f86c30276 0x1d343728361026a)) (q (w 0x7744cd406b8f36 0x251c14d82ab0b0a 0x69629987e281eb 0x8021b0c2cb11ed) (w 0x100c202879f1446 0x3d43f18aac8403 0x1e4420f872b0536 0x10543a6879b079a))))) (q (q (q (q (w 0xfae299859300d6 0x1e3c20188b50f3d 0x270410043eb87d6 0x10143cf8a230b32) (w 0x1cac3a6879b0806 0x1ac1f587a10846 0x1ac1f588b71582 0x8062c9858280d7)) (q (w 0x2ae4372806b1579 0x164310406b8dca 0x16f602c89e887d7 0x1886440890112e1) (w 0x1e72445c22b0aed 0x1ac3c98abb07ae 0x22dc208878e916f 0x9c4139870b0f3e))) (q (q (w 0x165414c82aa8e17 0x14a44c38944916f 0x3dc54385cc91ef 0x3440998097070a) (w 0x13a43c3872b0376 0x160c2bf829b052a 0x262436186e500b2 0x14cc2a284930f36)) (q (w 0x22dc47b81eb0b2a 0x1d34385806b0f26 0x3dc54a85c8916f 0x1cac04b80cb0266) (w 0x105421c82ab04fa 0x1b9402c85950e16 0x1d343cd89890d86 0xac213ec06b0f26)))) (q (q (q (w 0x23de03587930b2a 0x1e7447b827d116d 0x1b943858787047a 0xf443c883db0f1a) (w 0x1b943c3823d0f3a 0x1e3a13ec06b0f26 0x8f43ce827d07ae 0x1ac3c986e50f0e)) (q (w 0x1d343cd8a8284fb 0x1ac3c9859d0e16 0x9f613e8a7e916f 0x12a43ca82cb1251) (w 0xe142498a8b0f2e 0x148c02c80970a8a 0x22640b486c30376 0x1e7c13e872b137e))) (q (q (w 0x1e6c06882ab116e 0x1e3438586e50e9a 0xf443c8839507b6 0x1e1c03587930b3a) (w 0x5a63c786e51572 0x5a403583d70f25 0x1b943c3823d0f3a 0x5a630e831c80d7)) (q (w 0xeb20ddc9910aed 0x1b0e165827d937a 0x2af2385c0591275 0x235a035c6e500d6) (w 0x125422e472b872a 0x3441e0478f889e 0x12845448a0a8f2b 0x114c29848b78fd2)))))) (q (q (q (q (q (w 0x175c146812291ef 0x48e44284230d72 0x38408384050e21 0x100c3fc41078122) (w 0x12c42a289298b32 0x1f7408383c7061a 0xf4c1e883cd0fca 0x14dc1f683ef066a)) (q (w 0x8e43d241078f12 0x25c61d383de92af 0x84451c4987888a 0x255a4dec2270442) (w 0x16642b58a1b84e6 0x26f41da4a7f87e2 0x2a0e05e8271137b 0x1e94541840b0e21))) (q (q (w 0x1f7453f87f90472 0x112a1f7c3ef130e 0xadc18c83730b3a 0x3cc1d64987856a) (w 0xf5c3ee82b50572 0x18fc46383ed130e 0xae43ca86430c46 0x1f641f787e5056e)) (q (w 0x23b44ab43ed8fc2 0x10143fc87110b32 0x1f941ec87dd0806 0xfb61f883ed07b6) (w 0x1ff21f7c4030fb9 0xfc644089270b26 0x1fe24abc4e91595 0xfb437549878b32)))) (q (q (q (w 0x1e52083c7bf020e 0x1e921f6c2b9056e 0x252a53fc56b04e6 0x1e543f04a87826e) (w 0x2a2e11e87f49513 0x41e37587bf020e 0x1ff254ac165044d 0x14f45164a97886a)) (q (w 0x934138810c945b 0x8440b182b2953b 0x1612551c221044e 0xb5c2394aad8872) (w 0x2ae611e86ea88e7 0x25243c44abb8f7e 0xaac12881db021e 0x16643f887570562))) (q (q (w 0x2aec3fa810704f2 0x93412882aa821f 0x41c2cc810f021a 0x1baa087cabb0fea) (w 0x23411087a50472 0x162c0d2408d8126 0x23450d86ea834b 0x1182046c7bf021e)) (q (w 0x88c3f4815509a6 0x2a8c54e80930d36 0x1f843ca863f0cc2 0x1e243d28905079a) (w 0xad415c82b70472 0x24e37587f90576 0x24a087c4bb0f11 0x41c55d87f5011a))))) (q (q (q (q (w 0x100c3f240938f7e 0x24c3ee808d0ff2 0x94c12885828127 0x9362588788820f) (w 0x9461d680f30635 0x1e9408189f50565 0x80c10280970e22 0x17cc1d684111416)) (q (w 0x1cc431f88c70cc2 0x1f843ee89d50f2a 0xae415b83d107ae 0x1fe42a482bb056a) (w 0x1fd404680930dd6 0x2a22129c7bf1576 0x24e43f642b387a2 0xf6c3ec8461893a))) (q (q (w 0xadc15947318926 0x167439842b38572 0xae4102851c8e63 0x94a482c5490576) (w 0x2aec3fa80930e62 0xfb405488ae84a7 0xf441eb87e10fba 0x1f62398c2b50572)) (q (w 0x12dc3c44949821e 0x282c31e82b293eb 0x14cc2a284570926 0x14cc2a242b38b22) (w 0x18f64fa85918b22 0x94c3fe82b30fd2 0x1fd404680930dd6 0x1f72046c7bf1576)))) (q (q (q (w 0x189431d83cd04a2 0x12ec3ec8a0b0cce 0xae415b8789096e 0x24e3758493056a) (w 0x94615a82b70bfd 0x94e12883d10fc9 0x1c4413f8543138d 0xeb405480a30f4a)) (q (w 0x1bac31c82b50572 0x26d454b87e48567 0xacc311866f04a2 0x12dc3f48493056e) (w 0x10ea159c4bb0fb2 0x11e4140866b0cc2 0xcd427481a9021a 0x41c535857f03ca))) (q (q (w 0x1ff42c58551074a 0xaec3f88757056e 0x94a083c7ed0a6e 0x41c4da86710c4a) (w 0x12ec3f487d90566 0x9343f68789096e 0x124c04983cd0fba 0x2e046800b056e)) (q (w 0x1664049c5370a89 0xf341f787e4820f 0x41c3fc410d87a2 0xf1a005c00b021a) (w 0x128c505410781be 0xa0643e850684a7 0x9fc4e3433588b6 0x1e941d680a30e22))))))))) (q (q (q (q (q (q (q (q (w 0x1fe415a82b90e62 0x1bac1f6863f118e 0x2a41d643a58fca 0x151221dc2b50572) (w 0x164c126c535049a 0x24d448289868e63 0xadc39887fd124e 0x2c12687e10572)) (q (w 0x5fc44d47318f7e 0x128c02887e90f12 0xad415b83170632 0x22043ca86ea8eaf) (w 0x1e941c087570c3a 0x1f8415c82b70e62 0x234005824d0a86 0x24a43ee408d8f7e))) (q (q (w 0x93404687d907b2 0x2342ce87e4811b 0x13ac3fe408d849a 0x127450584790c7a) (w 0xf6c3ec82bb056e 0x18fc321866f0cc2 0xe942ae86eb07da 0x1f941eb87dd0b3a)) (q (w 0x29a42c1424d8fda 0x9321d2c5330afe 0x1efc00587e1011a 0x18f616b846a849b) (w 0x12ec2a2851f11d9 0x1fe43d287110f12 0x231c201843b080a 0x1bac3ee87950c7e)))) (q (q (q (w 0x1f8415c82b707b2 0x1cc612687bf0016 0x9423abc3ed0dd5 0x1d5c3218623093a) (w 0x2c3f087310fb2 0x93404687ed0f7e 0xc5c1f8861c8e63 0xae415b849d0702)) (q (w 0x15244c343f1856a 0xfba3abc41d131a 0xfbe2c587f907b2 0x1ff4493891b0ead) (w 0xadc1f887d907de 0x1fb412687310572 0x2e00587e1011a 0xf1a046c13f1295))) (q (q (w 0x2264153424d860a 0x2c55c87f487df 0x8142f9400b8f7e 0x1cc6138811887e3) (w 0x25c05187a50e22 0xad415c83ad0876 0x5540c747118fba 0x6340ef82ae90fb)) (q (w 0x23b6229846e9137 0x123a482c59b06bd 0x139a17ec53d05fa 0x2c388491b8386) (w 0xae43ca863f118e 0x1efc1e887e1056e 0x2aec3fa83d70dd6 0x1fb424e89368017))))) (q (q (q (q (w 0xadc29985350ffa 0x9443f247118576 0x252431184930016 0xacc1e687dc84a3) (w 0x11e43fe84e9124a 0x19844808a0b136a 0x14dc539861f0c3a 0xe0424982bb056e)) (q (w 0x2c3f2810f0fb2 0x12c43f684b70fd2 0x154455342b38f12 0x14cc33089011416) (w 0x29cc3fe861f0c3a 0x1fb415987e1124e 0xe043c484b1096e 0x944321810f0fb2))) (q (q (w 0xaec15c82b70926 0x1512087c00b0fca 0x94608789010e22 0x94430e846114e5) (w 0x2c3f287d90702 0x10ec53f4251821e 0x15241ec87f90fba 0x24d446386b70aea)) (q (w 0x147c3df83ed0c7e 0x13ac00587e5083a 0x14d43f685330ffa 0x1bac08782510a8a) (w 0x94404987e084a3 0x94c3f44093821e 0x13a41ec8acb0fb2 0x1d5c2ba87dd0fda)))) (q (q (q (w 0x24d433086b70806 0xae415b83bd0c7e 0x152400587e5083a 0x16643fc85930ffa) (w 0x220c539400b8126 0x1f641c0886b093a 0x4343f0410f8572 0xb4113400b8016)) (q (w 0x11b449882df0aca 0x4360b283cd08de 0x261a128c8bb0af5 0x18fa005c0930016) (w 0x2c545409394ca 0x5fc0c7400b8f7e 0xace250854084a7 0x1baa1f6c4a50a81))) (q (q (w 0x28cc22d400b8016 0x118610b85f28877 0x15fa375ca4b0a81 0x42c12a457f886a) (w 0x9561d9846e8217 0x3c00480130c5d 0xa743f74711903e 0x1e260ee85008eaf)) (q (w 0x1efe0b2820f043d 0x121a3ecc1f311b5 0xa2c47147dd8a72 0x7540bb47e1850e) (w 0xc5a3f4c47908fa 0x111a3f6c37b0682 0x2a82075c31d01d6 0x2b42d647ef893a)))))) (q (q (q (q (q (w 0x4c32e409f813e 0x2b637e8009001e 0x159c0e1824b0351 0x4dc223424b8ad6) (w 0xdbc27f43838706 0x24d443b41e783ce 0x236e201875e8ff3 0xe5420e87f90a39)) (q (w 0x1d2a28ec14b0292 0xe5434547f9896e 0x27ec46183c28d17 0x12ec3a5492985d6) (w 0x51c175847c9263 0x23341df49378296 0x25262978222919b 0x9cc15881f3141d))) (q (q (w 0x261e3b981430e96 0x1b824e3c51f06bd 0x12e44f349f5847a 0x16644c349e782ca) (w 0x1de44fa8752930f 0x221a4c3c9870ef3 0x281c23d49f583ba 0x282e1a482de940f)) (q (w 0x261c3be83cd11b5 0x283c1e88766941f 0xe541eb875e941f 0x286e0a581490d06) (w 0x1e3c24989390edd 0x134c50d865f08ba 0x1d6a50dc14b028a 0x1e043b7875f0e56)))) (q (q (q (w 0x14d41eb83db01a2 0x51c2a286e10a66 0x1d8c3fc8a338b3a 0x270a3fcc753141e) (w 0x1b843ad838500b2 0xf5c1ed86bf0ebe 0x199c3c086251312 0x134c50d845d0a92)) (q (w 0x28cc24987f90ed6 0x52c0a287730286 0x1d8c4c3877d0ea6 0x17ca0a1c59d141e) (w 0x1dce0a58149072a 0x1dbc2698903126d 0x1d2c25b84b10ed6 0x51424989310eb6))) (q (q (w 0x1d8c4c3877d0296 0x182438347f9941e 0x15242b1840b04ae 0x100c3af85930f02) (w 0x14d455985450a56 0x24dc283876f09d2 0x283c3b1830f0702 0x115c0a187670ff2)) (q (w 0x198433b865f1202 0x134c22e86650d4e 0x261c3be81450296 0x152420e898c828b) (w 0x14cc29a87810ede 0x1d6c1ec88da8297 0x1d9c4c3877d028a 0x100c3be41458286))))) (q (q (q (q (w 0x236e0a18767130e 0x15d44c689570edd 0x1c1c0bf8a829207 0xe4c3b7813b132a) (w 0xefc49b844705ca 0x2464336865501de 0x107448186b30d6e 0x1d6c3c083810a92)) (q (w 0x1df42a283d90b26 0x3440a18767130e 0x1b843a98a0f0ec6 0x1dac3fc88db0ebe) (w 0x19b449b4931828a 0x245c3b786b30eb6 0x24c429085350296 0x1dac0b288db0ebe))) (q (q (w 0x1d8c4c3877d028a 0x1fe40a18767141e 0x152420e8574828b 0x5160a2874a8297) (w 0x14743ad83d90ebd 0x1c1a28ec5490946 0x1afc20581ff135a 0xf643a5875b14f2)) (q (w 0x195411b875f0506 0x1ac435b86050ee6 0x14743b589030d72 0x5240a386e101a2) (w 0x1df42a481450ea6 0x283c3b1841d130e 0x1e020a1c1430ece 0x1de43fc8143157e)))) (q (q (q (w 0x51613287be8287 0x51e244836b0615 0x52637082390ea5 0xd361a681c509c9) (w 0x28d41a88513124d 0x14760df84e486d7 0x50e0a181490e9d 0xb82017c02f05bd)) (q (w 0x26444c641498696 0x114615d84508697 0x27e22f6c2bb0bd9 0x125c4fb46bf892e) (w 0x1b8629a8ab2892f 0x23da100c5330401 0x12544da47078a6a 0x1d3e0f9889a8e97))) (q (q (w 0xd6a3a9c1ad1479 0x12dc086435b8852 0xe44195838e821b 0x122c290848e871f) (w 0xd6e1bb835a8723 0x122e3ce80670dad 0x123e3ce805f0fed 0x1d6e1fa84010651)) (q (w 0xf023afc4610759 0x1d8e175839d018e 0x113c3b3c2eb08f1 0x1dbe4238a3e8ed7) (w 0x105c1cd80c7077d 0xb4c30a85c30b42 0x192421947738286 0xbac1e044338b8a))))))) (q (q (q (q (q (q (w 0x145c1648a2a8ef3 0x16842e380ae8efb 0x107c41940af8286 0x10743a447818846) (w 0x1c8a39cc7810e72 0x145c1df47818816 0x269244dc45d0ff3 0x198435084d311b2)) (q (w 0x1244265899691b3 0x4c34348db8a72 0x1b5636a800f0012 0x1432481c58b1249) (w 0x2b620eac1cb03aa 0xa6c4ce49278a26 0x22ee45d898c9263 0x11741a184d711c5))) (q (q (w 0x233249bc14308be 0xefa4c3c0cb085a 0x238a213c0cb084e 0x26260a184250852) (w 0x111a295c52b0769 0x50c2d04997867e 0x60a180008b43 0x16b2096c1430259)) (q (w 0x50c2d345ad8286 0x16ae0a185aa8b4f 0x17c22f7c1430bdd 0x50c2e045f18286) (w 0x6660a181988b83 0x238a351c1430d45 0x50c06248e38286 0x26760a18ad6818b)))) (q (q (q (w 0x27a3f0c1430fc1 0xf34379409f8286 0x12dc42141438dfe 0x50c37849ad8962) (w 0x125450341438a7e 0x1f5a4dac44f09d6 0x15ea4e1c5450a66 0xe0428649f98852)) (q (w 0xd862278360940f 0x283e299853510ad 0x4c004800f0cf9 0x16b41944a1b9076) (w 0x8c108865c9467 0x266c1584a35843e 0x644012818c947b 0x282650486ee804b))) (q (q (w 0x116a4aac14f12a9 0xd4c28349ab9356 0x1a3444784f10aea 0x123251fc69512be) (w 0x14f40bf8a4b8612 0x106c20b862c94cb 0x29a61638a32882f 0x1514535c4b10f35)) (q (w 0x1f42539c5350546 0x8ec3e84a7f8472 0x11ac017846c9513 0xbe26684c90662) (w 0x2b2545c0470615 0xcec19b8331047a 0x2a7642d8a978fa2 0x1342434a7394e6))))) (q (q (q (q (w 0x13342658aa18912 0x18b430b82f69547 0x2a9e184810685ef 0x15a2559c0d9139d) (w 0x110255cc4c9099e 0xcdc4318a5b0536 0x2a243db44418676 0x22262a4888894b7)) (q (w 0x1eda544c23d0fa1 0x132431e4abb847e 0x13ac4a9463d899a 0x2b0611c87b6957b) (w 0x2b0e54b8abf10b5 0xcdc19d82390159 0x198c22d4ac98662 0x25c02c82cb01ee))) (q (q (w 0x1b54113880d0266 0x1e6c0ff81890976 0x113c1508ac90f6e 0x2a5c42d8a7310a2) (w 0xa6c3a187d10192 0xcc419b833b015a 0x1102099c8631586 0x4cc40f83cd07ae)) (q (w 0x7ac55e88630a66 0x29cc42882a30506 0x4ce2698a9710b6 0x217a331c3cd103d) (w 0xa8c1508ab90266 0x4ce5398851092a 0x11b43e888d51581 0x13240d381a3096e)))) (q (q (q (w 0xcdc19d80ad099a 0x216c09988470662 0xba099c79b152e 0x136c47141a7879a) (w 0x164c29985808543 0x217c4cc8ab88e87 0xf6440648d58346 0x4cc3a18a9c94e7)) (q (w 0x22fa099c4cf0996 0x166c50d83870b6a 0x15a44cc8a5a8b6b 0x217c26481a3099e) (w 0x1b540f5849b0b6a 0xcc419d833703fe 0x1e6c099886309d6 0x13242b341a390be))) (q (q (w 0x216c2cc8567899e 0x238a0d1c85f0346 0x11740d9824507d2 0x13744d287ef03a2) (w 0x12fc22789a109a6 0x137624e85490fe2 0x20b42dac2eb062d 0x12dc23581a7058a)) (q (w 0x69e18784cd0992 0x15dc0d384dd0edd 0x1a84480888f123e 0x19dc33a86790cc2) (w 0x12741c2898f0a1a 0x13ac19d83370662 0x100c40f41a78a92 0xf6426eca1b08d7)))))) (q (q (q (q (q (w 0xcc40d3880d07b6 0x20ea0d3c33b066e 0x10541b983870896 0x223c4af898d117e) (w 0x13ac2a0868d0d2a 0x126c0d3885b0a92 0x4cc43181a710b6 0xcec19b81ff0daa)) (q (w 0x68c0f5879b0662 0x18f42ce84dc834f 0x1274423885b101a 0xcc424984950936) (w 0x11aa225c33b066e 0x1074527846b879a 0x167450d8387131e 0x13ac19d83370662))) (q (q (w 0x279c55d44dd8896 0x134c1c28847101a 0x1a544af89b3117e 0x112c26e885b0a82) (w 0x2b443184eb0992 0x4cc0d181a7054a 0x7ac3cd81ff0daa 0x4ce19d83370662)) (q (w 0x68e0998a6b10a1 0x1b8418583d11075 0x132c0d184871546 0x214429a84cd066e) (w 0xf6c41d41a38266 0x132c0d184af0dc2 0x4ce0998851099a 0x4cc0d1ca8910b5)))) (q (q (q (w 0xcec19b8331015a 0x4ce06a83be815b 0x18b20d3c53912f5 0x169c05783fd081e) (w 0xc2e4ec83b4815f 0x6ce0d981b708b9 0x132c267853b0afd 0xcc62b3885e836f)) (q (w 0x26ba19dc4951579 0xcc2207c2f301b6 0x148c10f444b8806 0x13762f886728993) (w 0x158a2b3c04d0619 0xbac539457f8a92 0x246443b83c3103e 0x1074068814b0d66))) (q (q (w 0x14dc431882d09d6 0x197c22d45f18a66 0x113c16586210ce7 0x127417584eb09a6) (w 0xbc4288863108e 0xf6c40689390b22 0xf5c40f83d1105a 0x235453f87b6805f)) (q (w 0x344017883a8cf3 0x14dc428882d0be2 0x1f4433c85450a6a 0x3ac1e1402f8dfa) (w 0x3ae1c082eb093a 0x217c2ce846b1075 0x1dca2f8c02f0b32 0xbcc178833f003a))))) (q (q (q (q (w 0x1e3c3a58a7508b6 0x211c2698495089e 0x1fc425f881f0c7a 0x19b435886610a92) (w 0x1adc32a80eb101a 0x52c3598919123e 0x3ae201841d09d6 0x1bf407585f11059)) (q (w 0x20ec42f86e110a2 0x164c2ce859910c6 0xbe01784cd0996 0x3ae3f485ab0bcd) (w 0x1d0a266ca6b005d 0x132c26788630882 0x19a412b82b08883 0x145c3b340ad815a))) (q (q (w 0x246433684cb90d6 0x16ae20e814b0d66 0x17c621181351175 0x112e22586631059) (w 0x218c299846b0881 0x110637e8679088a 0x110427585ab0895 0x214424986fd0cf2)) (q (w 0xbc25d880d099a 0x152453e85768883 0x8bc339444b89d6 0x207c3e882eb0596) (w 0x6dc1eb8415105a 0x124c19b84cf074a 0x214422784bb101a 0x134c220883b099a)))) (q (q (q (w 0xbc25b88470662 0x8be1158888836f 0x1f4433780ad0d6a 0x124c1e6882d0ed6) (w 0x12ec40684b7108e 0x133442884eb005e 0x2b619881b710c6 0x28dc1bd824511c5)) (q (w 0x141c4d283e903a2 0x1fbc4c688890a12 0x223c33b86a713ee 0x197c33086651202) (w 0x2b440f82cb08b6 0x6dc43184eb0a92 0x2034227833109a6 0x12fc25b84bb108e))) (q (q (w 0x214401784930fe2 0xba056c79b099a 0xc5a017c0ad0a86 0x238a056c45b12ca) (w 0x26320dbc4d709aa 0x19b43b34331923a 0x263419886b30a2e 0xeb219bc2eb09d6)) (q (w 0xbc0d143a58596 0x1440c8402f8dfa 0x13c428641a382e2 0x31c06785ac87d3) (w 0x152c12c85628883 0x12fe2a4898c88d7 0x133628681b10a0d 0xc5a267c5950b09)))))))) (q (q (q (q (q (q (q (w 0x27c22d5c35306ae 0x144423d463d89d6 0x19ce275898d0cc7 0xf1a207c175081d) (w 0xb445154679808e 0x1b561ac88ca85a3 0x83237ec3fb0651 0x151c2ba420d848e)) (q (w 0x158a3cdc56d0ee7 0x1034194454b8a96 0x28ca3dbc4250852 0xac23e8c2cd05ce) (w 0x1c0a3f8c2730b36 0x20363738701116a 0xd461a883590a0d 0x13a40fc54f13e5))) (q (q (w 0xd642f5482d80ee 0x14544ba8575041a 0x9142bc420d944e 0x17ac22842458a9e) (w 0x1c3a41dc2e705d6 0xfec316484784f2 0x28a43da4851881a 0xb1c17687d090b7)) (q (w 0x1f4627187ea858f 0x6a214ac02f0529 0xbc44c41a9805e 0x218e017894690bf) (w 0x9ea2d7c02f0b5d 0xbc2fa427b805e 0x180e01786028beb 0x23ca44cc02f1335)))) (q (q (q (w 0xbc4e048d5805e 0x39e01780e691e7 0x42248ec02f1419 0xbc4c04109805e) (w 0x260178008928f 0x1f7a4bdc02f1309 0xbc0fe47df805e 0x3e017800e83fb)) (q (w 0x26fa009c02f0025 0xbc0764981805e 0x3d601780f481db 0x92a4c2c02f158d) (w 0xbc3ec424b805e 0xfbe01783ee8fb3 0x25524c7c02f1479 0x8c4341402f805e))) (q (q (w 0x26660f582a692ab 0x98a22cc55f08b1 0x9c415542638b82 0x238c14284329337) (w 0x9943ec42858fc2 0xa6c2ca82af0556 0x1b8c38186df0dea 0x3ee07d808a8867)) (q (w 0x1c0c4d0c23d0fad 0x26ce11d86e8935f 0xac44dfc26f0529 0xa5415549c1855e) (w 0x27040f981f90c06 0xac40fc82949383 0x14c18e49d98556 0x5440a6822280a7))))) (q (q (q (q (w 0x1c006865693cf 0x8fc4d949f38022 0x28a63ec82a6941b 0x26cc4064a2b90be) (w 0x8f43d14a3d8aba 0x29ae10787d894b7 0x29ce14a87d9055d 0x163c4ec827704d2)) (q (w 0x141a53fc75114fb 0x9e455743438686 0x1c00680150e52 0x2a262c78a7d0022) (w 0x1fc454bc1f30fbd 0xa7c0d44a9d84e6 0x1e8c05486e8853f 0xee01d87e89547))) (q (q (w 0x2aa60b284b91551 0x1b1a476c4ad11d9 0xbb41e04aaf870e 0x2aee227845e9573) (w 0x15a255ec17b031d 0x2ac3734ac189c6 0x2ae2055c94d0dba 0x8f4380494d81b6)) (q (w 0x22d4563c7d51587 0x16544e04ac98806 0x1ac3e48755159b 0x9c42ca89d895a3) (w 0x2b4411e86f50dc6 0x8f436e4ad180d6 0x2b1a568cad10e1e 0x2b2445a8ad10822)))) (q (q (q (w 0x2b4626984629593 0x29ca476c16511d9 0x27664ec826704ea 0x1d443c28a738b2a) (w 0x100c3d784110e1a 0x29fc3dd4ad39592 0x29fe564878515a6 0x29fc564c23b0f91)) (q (w 0x8fc3744ad38806 0x1f54544878695af 0x107c202823b15a6 0x29fc11d87c914fe) (w 0x1e1c539870e9513 0x2a265448ad38eaa 0x1e1c3aa8a7d0fa9 0x8ec544841115b3))) (q (q (w 0x2a263eb8a7f94fe 0x2a2456ec23d0e05 0x4145144a7f94fe 0x100c45a87d49453) (w 0x2032544cad70f46 0x8f411d8adf8806 0x2abc2234a899512 0x4c0078014955f)) (q (w 0x2b4c3e44ae18012 0x260e4c186e895c7 0x1f243aa8acd0f45 0x1172572c06b1512) (w 0x2acc2194ae782aa 0x1ac572823d0dce 0x2b3253fca8914fe 0x4242b54ab393ce)))))) (q (q (q (q (q (w 0x2cc05c865c95cb 0x24d41de4ae98dba 0x3ee10380fa95d7 0x81e53f8a891591) (w 0x8ec103841115a5 0x8ec56c420794fe 0x81e4d78a7f040e 0xf824d7c4050e4d)) (q (w 0x14fc1db83a7088a 0x195c081873087c3 0x260c397827110e2 0x18b42d38031012e) (w 0x10342148425056e 0x1ac37480a7013a 0x1eda53fc207085a 0x29fc1e0800b0882))) (q (q (w 0x22041ca86e9014e 0x110610385410d1a 0x1bdc0aa83ab15a1 0x281404b8a95044e) (w 0xeae2a0868f0cc2 0x1106220806b047a 0x281639786891451 0x89c08c814d02be)) (q (w 0x10b4035870f04e2 0x49a514c2070822 0x1a2453fc1290092 0x1a263978755140a) (w 0xc1c4858a8b0315 0xc1e274817f0922 0xa0c44485770f9a 0x7e44f284c9054e)))) (q (q (q (w 0xedc32b868902be 0x9c42a4842d082a 0x223c03580b30172 0x1c3c10385410d1a) (w 0x28aa344c4111452 0x89c0af8a05820a 0x29fa398c2710e62 0x1be2514ca0510be)) (q (w 0x13244448577060e 0x57c0fc87e113ca 0x2cc32e8a290356 0x1b7413888710e62) (w 0x1a2411e86e30dbe 0x10b420a806b076e 0x15242068429084a 0xad4208868d111e))) (q (q (w 0x231c1ca8441075a 0xc1e10385410d1e 0x1b9a220ca050231 0xc1e183868994b6) (w 0x1c04502c59b1539 0x1f52515c6f50dc6 0x278e113814d13c6 0x1f244f182730fa9)) (q (w 0x1d5450287d493c7 0xf841838a7f8f92 0xc1c515823d00d6 0xc1e344806b07c2) (w 0xeac05385a710a1 0x273c01e82b70112 0x1524447857506b2 0x15043468881077a))))) (q (q (q (q (w 0x278a044c395040e 0x8f451543ab812e 0xf8404483ab13c7 0x1142044c06b060e) (w 0x91c22c868308ee 0x223c2ba82450a96 0x11dc17b42478a92 0x834163c2c70d06)) (q (w 0x75c01e829101a6 0xd6415a85eb0c1a 0x22041de888f0aea 0x8cc16340d3872a) (w 0x17ac12380d301aa 0x15d415a803d06b2 0x220444783ad077a 0x10341fd88c70d42))) (q (q (w 0x15044e7868f0d1a 0x81c1ca854913ae 0x1ac1f08a7e81a7 0x81e183808901a6) (w 0x81a106c2731389 0x1ac04480d313c6 0x226344830707c2 0x64a069c171046d)) (q (w 0x5940a284b90fb2 0x8ce0fc885e840f 0x39a123c2ab0562 0x9dc13482c78fb2) (w 0x28121d5c247060f 0xb3453443e194ba 0x11662f4817888a3 0x27604e80a70b59)))) (q (q (q (w 0x1422053c4f30aed 0x2b5c044447789e6 0x17a411d80888bd3 0x95c4cc87fa8113) (w 0xa0c41c8a051426 0x257c2ba8577083a 0x1a3434a86a1111e 0x131c3ba85410d1e)) (q (w 0x1ed404487990986 0x2b3441c45e98112 0x1e6442d87750806 0x2242f488610f6a) (w 0x17cc10287ce8bd3 0xe5426385410d1e 0x22604485e9098a 0x27ea2f4c1f31131))) (q (q (w 0x12323fdc7791186 0x12220a3c4b1028e 0x1de242dc48d1352 0x1ecc34e889d1186) (w 0x24c3bc48c3861e 0x1642049c4d3089e 0x264423f49c5896e 0xeb24e7c4eb1112)) (q (w 0x165c2b549e388a2 0x278e46389e293f7 0x24e231bc6370e95 0x255c3d94a138962) (w 0x25ca4abc98d0aea 0x22544d24a2b82c2 0x28a422482aa912b 0xe9c1f14a6990be))))))) (q (q (q (q (q (q (w 0x26444fb4a7f876e 0xa0c42984eb1112 0x22f4153890b02e2 0x29fc2478a6903f2) (w 0x2cc3fb8403107a 0x1dec13888710e62 0x2243e989d50e8a 0x1d5a45ec08913be)) (q (w 0x2b323abc1a9128a 0x22445e88670ef6 0x2646201883c917b 0x180a45ec089117a) (w 0x7fc153808500f6 0x1dec1b983870dae 0x1dec502883c94d3 0x116622c875a94ff))) (q (q (w 0x23c427884f3046e 0x1b5a3adc57b12ea 0xa9c22381ff027e 0x123c3ad828314d2) (w 0x1fdc1658031101e 0x1cc404b80b3075a 0x101439188710ef6 0x49401b823694d3)) (q (w 0xa3409a89750eb6 0x1adc37f8a690e8a 0x18142eb88c70c9a 0x191c31f8881126a) (w 0x22d4433841d10ee 0x1b5a01bc273072a 0xdc53f4a69810a 0x1014391403790ca)))) (q (q (q (w 0x2a2606886fe94ff 0x1f4c00588bd006e 0x180411b48bd8112 0x1de441d81790be6) (w 0x17b254ec94d0782 0x24d42f986b71112 0x15242f28a9d0c7e 0x13cc0f689068bdb)) (q (w 0x17b62a485ed070a 0x21c43bd848f040d 0x59413882270166 0x276e02d89da920f) (w 0x5a61ad82e702d1 0x10341fd85ed10a1 0xe1402c8169072a 0x241c40789db0dae))) (q (q (w 0x1fdc141874510be 0xa9c4ea80b30406 0x219c113821f10e2 0x1f640b28acd04e2) (w 0x2243bd8849028a 0x264404486ff13be 0x22445e87d30016 0x17b604487d31512)) (q (w 0x1fc24c8c4eb1375 0x21243bd81450fb2 0x1b5a3f8c08910ca 0x5ec53c818b00b6) (w 0x21c40d4880f0fee 0x15b439184e3120e 0x21dc44084050c9a 0x5143bd87d90dfe))))) (q (q (q (q (w 0x9cc10f82110a52 0x3343a2490782ca 0x105420e841f10ce 0x20f413984c9120e) (w 0x219442481650fe2 0x1f441f740cd8112 0x9cc0a287d9043e 0x219406680d90e8a)) (q (w 0x22f442481650bda 0x336044877b0fa6 0x2af2129c4b304a5 0xb415e81a9091e) (w 0x87c23789730422 0x1dec3df822713ca 0xaaa2f6c4b902ca 0x225c49c47bf90be))) (q (q (w 0x1a2c3e8c8550962 0x1f5420187c88fe3 0x241e208871a917b 0x27024b9c4b1157d) (w 0xd2427349bb8b26 0x11bc23681c38386 0x59425b8a9513d6 0x2a26208870e9383)) (q (w 0x2a7634f888f1111 0x11b255ec4110e39 0x275439f4ac99416 0xc5c281845a95a7) (w 0xbac31b83ac95b3 0x1f0c3e689510c6f 0xbac3a54aed872a 0x16ac00b80ae95df)))) (q (q (q (w 0x220431289410636 0x35406d865f0cce 0xbac1b0868b08be 0x2be1658395089e) (w 0x1a0c4fb82311111 0x1c021b0c901111e 0x17cc49a85490f2a 0x113c3a5866b0ce2)) (q (w 0xe5416586368b57 0x2bb413889828c6f 0x2b4e56988549307 0xbac40889d50e69) (w 0x1f640738ad30b56 0x80c107898304de 0xe544f382270446 0x16431189e89307))) (q (q (w 0x26041d686d30c72 0x1dc437c8ad30596 0x87a569c3951012 0x1c24138886314d6) (w 0x275439a84110e2a 0x2bb456986371022 0x3342ce8983012e 0x2224141899a9307)) (q (w 0x1adc208871d0b3a 0x1bdc1758795126a 0x201c3e5884b1086 0x260e06683951306) (w 0x7d60be81f50319 0x24e24cdc171031d 0x2b4e2588a6b8b3a 0xeb24c1c0cd1306)))))) (q (q (q (q (q (w 0x220431d877901d2 0x116c4d5865f0cce 0x24fc3e6844f05d6 0x1f5c37485910962) (w 0xe543ea87c312a2 0x215c068809281d3 0x1c0c40988690d82 0x1dc45664aed872a)) (q (w 0x1e54449843295e3 0x18d44408af105d6 0xe545598097075a 0x1c52219c2cb088a) (w 0x2b32559c2710822 0x10cc4088ab314ba 0x10ce56980e915da 0x1db4559cacd1099))) (q (q (w 0x10ce06689830866 0x260e1c084d30159 0xedc1d3843307bd 0x2740678ab88867) (w 0xd6c31d8329075a 0xfec32f86671102 0x3a449f8463081a 0x2c1ca87d50dd2)) (q (w 0x2bc37c40e98596 0x118e50b8476815f 0xeb404e82e70df9 0x220431d894d0f2a) (w 0x2b4432f8667081a 0x2b4c1658395015e 0x1fc2057c0cd0016 0x3a4057870101a2)))) (q (q (q (w 0x11142198155019a 0x11ec1188576815f 0x197c480888f0d06 0x3a622784eb0f1e) (w 0x15240748ad31011 0x2b3440940e9872a 0x1f0c40885a901d2 0x5540a680cd015e)) (q (w 0x1cc438e40af8866 0x275439e80970146 0x26b453588428147 0xa1c07f808a81d3) (w 0x1d9c44484510a32 0x19bc35b83ad0ba6 0x10a40ba88c70f6e 0x190c49a841107f6))) (q (q (w 0xcdc39586470c7e 0x28c074877909d6 0x3441ca854913aa 0x1f2c42586f71566) (w 0x33400580af100e 0xe9c1ef8433029a 0x9cc1f0408b876e 0xedc1d383df0147)) (q (w 0x6b4284408b8116 0x11b40168a0a815f 0x16742a2402d88de 0x2704016852101d3) (w 0x3fe1d38165096e 0x1484291802d0445 0xf7c2cb80fe87c3 0x12dc0b283e10a8a))))) (q (q (q (w 0x3341db83a70116 0x3fe32f878e8117 0x10ce17981750901 0x153c1048a7b1491) (w 0x3341ed808a88ef 0x120447d86f48903 0x94e02f82528a43 0xd9419582e310f5)) (q (w 0xc041c881dd0f12 0x16a602f817f1216 0x9cc2cc87db0a89 0x148437ec4bb0d07) (w 0x6a2290c0cd0116 0x884113820f02be 0x190243dc27b0fe3 0x28a4153841503d6))) (q (w 0x16a4486883710be 0x21c4059867d00be 0x104438d82710e62 0x1da44ea873b09a6) (w 0x12ec1d3883f106a 0x8fb8ae2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,67),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,567635518703615654761033194116099912826885),(16,936845489248256133),(17,103366240837765),(18,1044931881915957381),(22,70126147164364328548991125),(23,1040433780048076967),(27,2765538797133904755882826860594887474012413974),(29,886453928013460644046087569431),(41,99135754491495030974455815),(49,7674750854955835465861),(53,168),(57,108313439240333),(63,1121523314164293729),(68,66527433515093),(69,495230725842966607584578674740),(70,1585320401456799761),(73,2535558723118196651328428464177174),(74,968373436358566035),(78,15089819494548301324294),(79,15089819494550180372486),(81,139103321890985),(83,1720444884831682607),(85,98966516178965),(86,267426484283635819374929559620),(87,13577299093589848334373),(98,14647012062339038109700),(102,74960079298628309811388501),(105,11437733460926244732950),(110,9150553421901131186296),(113,14362591383),(114,29319919505393919335858198),(115,1153018273174143135),(116,136905708339425),(117,59485062437019034444379789088444694532),(118,1153010575720292497),(119,1062183989246545999232332513305),(122,9445881505700933525661),(125,1072080858955935917306779172883),(127,1855542427017584676),(131,74357129229057803179778183),(132,1139514621721690274),(133,75564874335441879278280851),(134,5213205741062439599101694346436777),(135,7379161553578062700611),(136,314474552636983693281715281949),(145,314474552489265612859512143894),(150,262468981064678267941168398340),(153,12617996332616565317651),(161,136894969708568),(162,125906632220841),(163,5050929127632399317604550258770054),(164,1026930679424852100),(165,14093884498193632993367),(172,1315079681447600132),(173,1315106070263595045),(174,1315106069726666756),(180,38387232087388961232199688),(182,1026915284316102788),(183,1026919682631049348),(187,1324087980348203014),(188,1324114368627269638),(193,74357498236005667501834374),(194,126455515504774),(204,1769972931565568044),(209,1044931881914916873),(210,1148557009912316094),(211,1148557009174192318),(212,102266259734690),(217,13134550210374361653293),(219,269902968825080357342314709038),(220,128452353101016640017170444),(221,1616862093402554430),(225,138554371514557),(230,1720444882952527919),(234,1657381842846081063),(243,16040902799),(250,8560329677933764706449),(254,102266460979345),(256,1148555360644874430),(259,8449514108801221148808),(262,140754468380820),(279,14093884498193162887207),(281,860284846949548191),(290,1720444882952626235),(291,1153024870042583199),(293,9445872513896787853474),(294,74357129229057803783684231),(295,8560320698775009263749),(296,38387453493361538668937248),(297,1040442026183917703),(298,8560320698775009263765),(305,32038784983802034472189980),(310,109413085282471),(317,851279847053607069),(318,267426484283635822124312592404),(320,1607845547359404112),(322,144295676237479092629783422816950273032236),(330,140200551743650),(335,9408699767386824523935),(336,2535571103424878000936832075251758),(345,25233924197),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(355,9445570729839324053663),(360,13134550210374361849933),(361,11953868503918762827780),(362,11953940565911115702276),(367,954875284611965060),(368,1026932878649892996),(369,1026937276964839556),(378,12027664488512367419398),(379,2150187984958800258232302042628102),(380,12027736550504854511622),(381,116556621946934),(382,8781695141207319584934),(387,9445872480360206712991),(389,881477691019384335615975505956),(390,1035941177416278150),(404,15053020595190753755202),(406,923326993851793540),(408,38387896242240905932324934),(409,932334193106534532),(410,33249445004552116728627268),(411,38387896246749453831823433),(412,986377388634980484),(413,4686036001307274756144),(414,119860593524899),(417,13577299091389214728261),(421,1616862093402497118),(422,15906668685),(424,1657384043480211527),(429,1860056470931497033),(430,886471457437845056170932953120),(431,140754468946101),(432,562167574183426718256319061290772257718327),(433,1711436586065240109),(434,139654017458350),(436,12950091770787864870978),(437,7748752081750438496603893685411872),(438,7674638263315883761806),(446,15053020599039849799746),(449,12986944728737324982289),(455,123159329702032),(456,1071984270166769830),(459,12101532540045925842952),(465,1139531116677685405),(466,12544240880419607224340),(469,1153060604170485919),(471,11990861078954968186946),(496,74659729681894429093699748),(500,13577375652582880043056),(501,38387195193896963441631249),(502,206716307021897),(503,846773498512949407),(504,15385134050509878386741),(505,3023129),(519,108211478896886720403791879),(523,119687567288493311217205314),(531,12617982821817683009561),(537,257522661221316971963724513287),(541,881490688558824550380616826948),(544,56825859963046335436005524),(549,4686036001307274756156),(552,2150158272886700121074969509773318),(554,15436906723),(556,2150187987074678705978834074001414),(560,126035018141776923609833493),(561,115465993148859566548385839),(565,1711436585125765173),(569,8707908163812835532964),(571,38387453497858540018556983),(576,557127727807235621329534885940),(577,954862085438447668),(578,954848891298914388),(581,1117003217701371920),(583,9150490364358582894712),(587,13208413752811003355174),(591,4464575988282216226838),(607,1720444885033345118),(612,135802303979684),(613,886468435344661454830715985993),(614,1657385142991847469),(615,1148548761964495038),(622,1652879341253935148),(626,130307430383788),(627,138554371571884),(636,13503584176538181550126),(639,131407076245678),(640,139654017433774),(642,14094159218871219626033),(654,130307430383793),(656,448185375248364543418246266904),(661,124808865546388),(677,1711436585125773371),(681,105011816611870),(685,1144052860663316666),(691,1035941177416278183),(703,1711437685778645052),(706,1153061708313116862),(707,1035914782559625239),(712,140204444549345),(720,1751936540138848260),(721,138546787033113),(722,1022563257273840241868556894227),(723,1787965337157812228),(724,5152306513329631457046234678747268),(725,5111481688023765922662374535782450),(726,1842008532686258180),(727,76171514145718916993065096),(728,129660319644891343849947155),(729,846764151657365651),(730,99135754595085519656919108),(731,1932097572764778528),(732,3547445),(733,29319919505397767626555414),(734,12101532526851450413073),(735,3350797),(736,1751958533056086060),(737,14352044320389790793794),(738,14499618272979467206722),(743,3514649),(744,3547417),(745,3350811),(747,3547423),(748,3350817),(750,3252517),(752,3350821),(754,3252519),(756,851277647694807197),(757,14942340130748496445506),(758,626472621728732638758105849976),(759,1819512527466643500),(760,38387896242242554729586713),(761,1878068121400131634),(762,9298203974172413624516),(765,3350833),(766,1896082519909613618),(767,12101532540045925859396),(769,103915996954786),(770,3547447),(771,3252537),(772,68916630976875148755771549),(775,3350847),(776,80273342496875),(777,3252549),(779,3252551),(781,92368775725188),(784,124825649627337670324174870),(785,3481929),(786,3514697),(788,1026900988382969956),(789,900800198816596040),(790,14610298737421724516418),(791,954843394345042004),(792,1134987379439861884),(793,1143994578694602878),(795,38387195256955057289633812),(797,3514709),(798,108203546796935025296744486),(800,38388006945228844958466096),(802,3449189),(805,963850593599782998),(810,3514721),(811,80273342496822),(813,1035908187637710950),(814,80273342496792),(816,3416421),(817,13208422760010325221414),(818,3481957),(820,4686036001307274739750),(822,3449191),(823,3481959),(825,115465624213968196417077286),(828,74357129229057799958372487),(829,544994933439070225),(830,1008886589873487968),(833,139104932921525),(834,810728206269186100),(835,657604719426961424),(836,12080586804),(837,31133566489239492302766102),(840,27918278760),(841,1117012568181407864),(845,1031423831812767891),(846,8486403092793753395252),(848,3416445),(849,983027757818548728225922727940),(854,3137893),(855,1035926878865449012),(863,13208413748962578186278),(864,9371972920119111884869),(865,267426484283635822124312633364),(868,125352446599222),(874,14093884498192559104071),(880,9187550532977523703905),(885,24093073512),(886,125357748330601),(894,1139547608412758185),(899,9224493560170953719986),(900,12148039708),(901,12101532526851584630801),(904,981901280825409620),(905,1026930674324283446),(916,711649014467035166),(917,38387195193903562189226006),(920,6678482552090996744340),(921,140754468339869),(924,1144031963700273247),(929,1148555360645005502),(933,1612358492500041798),(935,1153049059701104804),(937,114861087508177387602190381),(939,631406246227570903356657623197),(940,9408970012502665863330),(941,4259864304157975592420323848370409241428803590),(943,8458606640825314068308624958464037),(945,12618036865012607426579),(947,108202919607636519910301769),(949,108202919607636520111628361),(951,1026940575633997924),(953,1720513054888542302),(955,140754602557615),(956,12618036865013211799574),(958,13134550210373355151433),(960,1116978477884440673),(964,139654017433777),(965,117112082432069),(967,1603340847884836900),(970,12617964804669589348377),(973,115461750888651257893732446),(979,103366241173637),(987,1010197460063806521014512951362),(991,1153024870243909791),(992,14315051745353585434628),(1000,9298280502373884149856),(1004,102266461036706),(1005,140754468921532),(1006,9408911461862038323398),(1007,9445872479810987868322),(1008,2576128490155799620174094440783916),(1009,9445881522749001416894),(1011,1720444883154198590),(1012,886453928013460644046087569414),(1013,139104060145843),(1014,1477237857550147654),(1015,1612345298024783945),(1016,6936791018916199809172),(1017,9445881521099733065823),(1019,1116972980930379896),(1020,1540285504695230486),(1021,31133566489237843035340822),(1023,140754468438203),(1030,69277554475032),(1039,1720444882952609823),(1046,59847953106111429574983815),(1053,2150183035919168982243682177048642),(1059,139100904931356),(1064,14610384314611207356482),(1069,76775866388575340004229286),(1071,105014904504479),(1073,1153018272503029917),(1077,12618036868861838114889),(1078,12618036870511105556559),(1079,126451958226998),(1080,846776247090651269),(1081,1720444885033271358),(1082,14093884498192558907423),(1083,1540282755446382614),(1084,1720444882952806462),(1085,6678505073937625620628),(1086,1044928033423687717),(1087,12618009843414641926169),(1088,3383639),(1089,2810185),(1090,14093884498192760234015),(1091,1071984270166614182),(1092,1720444885033345086),(1093,14093884496544365207591),(1094,140204713124076),(1095,3383679),(1096,3137917),(1097,12617964806318856790047),(1098,1661896990164557884),(1099,141303955292256),(1100,103915527094429),(1101,7221384602531700378310817012285462),(1102,13208364209916567396422),(1103,1121506820214128692),(1104,810713909262090292),(1105,136894835392536),(1106,65976335400984),(1107,136895640698904),(1108,65977140707352),(1109,25703686248),(1110,17114833084),(1111,1544781406935744532),(1112,141303955308668),(1113,123151745196057),(1114,17114833077),(1115,138553766912067),(1116,3137889),(1117,38387896242242555669512224),(1118,138553498181686),(1119,13577348634285194215472),(1120,141295700902008),(1121,38218955984923233087388565466427850774),(1122,13134550210373355077668),(1123,3416405),(1124,1049404690586468376),(1125,1720444885033402462),(1126,115465033918161135642271766),(1127,140754602557599),(1128,1720444885033402430),(1129,1153061709319864508),(1130,105015844151461),(1131,38387195193901912921784342),(1132,15385147564608570490916),(1133,631419243840446821342454792354),(1134,1724939137671037008),(1135,3023207),(1136,1031427680909017257),(1137,262470492037476332793191841836),(1138,103366241001619),(1139,117110606307475),(1140,8560320698774472663204),(1141,1148541610709139598),(1142,1040457421158785193),(1143,14093884489946423025695),(1144,1720444883556876350),(1145,1153024869572796561),(1146,2924885),(1147,9224480049372071608498),(1148,125352446599192),(1149,23021427541113679117279529345254233868908383346743),(1150,127554691555464),(1151,23690420328),(1152,3383655),(1153,9408979025203304448222),(1154,139104999973045),(1155,1008892086827352149),(1156,8560329678483520290951),(1157,1040442026653720711),(1158,1044934630963486856),(1159,15237582613719651172374),(1160,38388007008281438160666684),(1161,12617900199),(1162,138552692973592),(1163,8560320698775009566884),(1164,3449175),(1165,138554371571901),(1166,139100905914530),(1167,3449161),(1168,257520848090832965900827885576),(1169,257520848090832965900962103304),(1170,9445881522749001547998),(1171,1720444882952806479),(1172,31133566520765789206003734),(1173,9298226493818341236872),(1174,8560081976655388745861),(1175,1044961022799618212),(1176,9445881521099733999775),(1177,13134568226422340083780),(1178,3514711),(1179,484579704875981214396874133141171615416356),(1180,140754200363239),(1181,12101532526851584565256),(1182,117653515968537),(1183,125352715067446),(1184,1540282755446382662),(1185,116553870123033),(1186,1148555905367113890),(1187,1153025970359517329),(1188,116010624778388),(1189,1585320401456857105),(1190,12617964804669790674951),(1191,8412616116498780954676),(1192,1026930671908069430),(1193,38388006954236044078727216),(1194,124826092322162295106363431),(1195,7748497031952146794153034841309236),(1196,940942028867007175288410374204),(1197,7748766872050519959116362566647870),(1198,103367843513964111937658905),(1199,3481969),(1200,3023201),(1201,12101519022650443767878),(1202,2924873),(1203,109963242962969),(1204,139104933036264),(1205,12138101729434332725256),(1206,109960827248721),(1207,139104932921575),(1208,123159665246293),(1209,140204444541097),(1210,1720444882952634419),(1211,210474592166713568188476604424),(1212,1134992876326625365),(1213,1153061704957182097),(1214,85768417222710),(1215,711616573504430103),(1216,1153021021282099345),(1217,309516445619338758067348619332),(1218,1153024871183433873),(1219,115465033918161135172050969),(1220,2576128491667288936085707345477676),(1221,77681158607051135160295560),(1222,1720444884832018526),(1223,1153018273308360861),(1224,13208440781555660283974),(1225,314473646274691918429740843030),(1226,1121523316177813670),(1227,1585320401457225760),(1228,12752224305),(1229,1044928033289469991),(1230,465523892125557326400555437718122614956036),(1231,1062975421308764229),(1232,139646433435673),(1233,2109568691251538281200733216997384),(1234,1711436586065633340),(1235,103366240018453),(1236,139654017376430),(1237,267426484283635815526437519368),(1239,1144000075715584085),(1240,12654934849062871531528),(1241,8120606744),(1242,4685936921015491215398),(1243,14093884498192089145375),(1244,1607845547359404080),(1245,1148554806325223586),(1246,7859258834688257720454),(1247,1148522921024987298),(1249,1153058409374793782),(1250,1148554809546907817),(1251,140754468921525),(1252,9076843046387410321479),(1253,23019331688),(1254,5030552625516973389041000359534712),(1255,38388006927213894478315558),(1256,139104999973052),(1257,75564874335441879278280861),(1258,4686035992510107934751),(1259,4686036011203080994878),(1260,1153061703682113693),(1261,53199119397688945929232519),(1262,1035945576267300947),(1263,1116978477884440661),(1264,9076843046387410083975),(1265,567608602120696846113410996416178353750022),(1266,124807187701924),(1267,12148039828),(1268,12101532526851450347528),(1269,124806717800596),(1270,77380661420849018577494191),(1271,17180385341),(1272,108202919607636519171989542),(1273,1335350),(1274,8560329680133324923046),(1275,13208364209916567396390),(1276,14093884489945752133694),(1277,1139548161390158012),(1278,1153060605445234797),(1279,1724930340168548374),(1280,1153060605445644453),(1281,85770296270872),(1282,1139534412930949282),(1283,13577299091390355546160),(1284,109960827117592),(1286,991285),(1287,136905774579814),(1288,14093884498192089202719),(1289,140754200354985),(1290,1711437685778587708),(1291,1720444884831576111),(1292,1603340298196131876),(1293,1008926177124515936),(1294,13134568226422474448964),(1295,13208337187768912715823),(1296,3088741),(1297,103915996545052),(1298,1603338648727167012),(1299,210015244607582),(1301,9335097462319832473769),(1302,8781695141208057897161),(1303,118211795779732),(1304,1004420922859765790),(1305,262470492037476332790507159556),(1306,6936791013416493957144),(1307,14020088513049668231213),(1308,108312969494662),(1309,99135754568056224505602065),(1310,139096677621784),(1311,13909417055807135875151),(1312,38388007003775639711367199),(1313,76170185763930494244798588),(1314,968391031027835037),(1315,1603340298196131908),(1316,1720444884026376251),(1317,74357498236005668642668679),(1318,12064648055249806393410),(1319,981902380337037398),(1320,99135754586070623149162501),(1321,122408425186410819356295234),(1322,119688342092277903713206338),(1323,8228216247351033626654),(1324,13577366645385034596400),(1325,98964167098393),(1326,12617949347),(1327,138000857333908),(1328,138544975355958),(1329,99516809453716),(1330,8560329705974398263431),(1331,9445633785175398924304),(1332,74961075454353280875823120),(1334,7895918079571503816727),(1335,1067478469435760772),(1336,54504960150234700186573878032471719961),(1337,1148541611380326557),(1338,38387896264764402701156432),(1339,12986944728737324990481),(1340,12986944728737324933137),(1342,140204712468642),(1343,1116978477548707925),(1344,7748766891393960289271083610914886),(1345,959382181498822790),(1346,1914090322020597840),(1347,1585320401456848913),(1348,85770296270902),(1349,963883583378350217),(1350,130307430326444),(1351,13135149190774271000644),(1352,544988887534608416),(1353,25233924169),(1354,1031427680908943508),(1355,9445872479810987827362),(1356,124826276897696021939372087),(1357,13577290084191100600337),(1358,1715941285405974590),(1359,31133418915280302805082134),(1360,9076870068535266394247),(1361,98961751195669),(1362,4686017983608351088669),(1363,74357461301979076927676551),(1364,8449514117048363720852),(1365,1139548160047677613),(1366,9445881514501254660255),(1367,12987156399570488311840),(1368,17114833053),(1370,1121526065091354820),(1371,136903627440200),(1373,13134550211474074664996),(1374,1026906485336866901),(1375,17114800360),(1376,9445872513899338105005),(1377,138546787590199),(1378,2109610787560103656660681550405655),(1379,16912449657),(1380,574473397570472579475550011524),(1381,1121527164602982497),(1383,140754200355045),(1384,13134644787616005259300),(1385,136904701649065),(1386,12654961887705280823366),(1387,8120614965),(1388,7221349941117294752376289801846852),(1389,272378244514564324466885181462),(1390,139646433435703),(1391,567506885067309080),(1392,981897982155915292),(1393,140194175434780),(1394,9445872513896116764834),(1395,13134824933800324931682),(1396,815233455163146264),(1397,1932095923027591238),(1399,13208440770560342548553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc40b8887d126d 0x113c2758adb0ce6 0x1d6c42a828b050e 0x18c4018805f0b52) (w 0x288c392887111ca 0x100c425840507ea 0x1814330866f0d6e 0x191c31f8643126a)) (q (w 0x34447d841d10ee 0x2c1d38571117a 0x1204066808b0976 0x7ec4ed45218a42) (w 0x12ec55f88408b53 0x21f62c987d68eb7 0x106c1bc82f10b75 0x22f62c9885686f3))) (q (q (w 0x148424084030eb5 0x21a2240c0cd0116 0x12ec2908481157e 0x22c37e80cd0116) (w 0xc942d74481819a 0x59455489eb064b 0x13bc0b9847a8a43 0xa8626c82a089df)) (q (w 0x241a37ec4030de9 0x17c032867d0166 0x19f641f8769040e 0x21c4472805f0c61) (w 0x1dfc5118725040e 0x148433e8403080a 0x1204066808b07b6 0x1486139821e8903)))) (q (q (q (w 0x22c25d86830901 0x336373808b819a 0x24e25880930f65 0x1de2240c9e1028d) (w 0x1ea43d9869d1362 0x1fec0aa899a8cfb 0x1eca341c3950d16 0x344049868315a6)) (q (w 0x2243dc87bb0f46 0x19f2049c08b072a 0x1ebc049805115a6 0x253c3d180cd01a2) (w 0x2243dc87a90f62 0xf7a049c3950116 0xedc1d38093088a 0x19f620187ae8127))) (q (q (w 0x1b141f5c1eb07d5 0x104438680ed10c6 0x1cb42ce8a130f66 0x1d444e287bd13aa) (w 0x1ee404987a90f76 0x22c3d180cd0112 0x24e1db83a707be 0x24c04483db0f71)) (q (w 0xa6c10040938116 0x19f2341c72d019b 0x24e04587bb0126 0x253c2278ad91185) (w 0x1ecc3d483950f62 0x1444445467d8d3a 0x34439584eb0ece 0x1adc33e89c50f7a))))) (q (q (q (q (w 0x24d433086230cde 0x3443ca863f0c86 0x284c3d9869d0dce 0xe541ed85970f52) (w 0x22c3dc80930f46 0x166450945978112 0x165c1db89708cfb 0x1fee13c870c8eb7)) (q (w 0x151428f84050ad6 0x24c3ad84bb0b32 0x165c3d780890f72 0xb7c2fa408b8116) (w 0x19bc35b895a8127 0x13d41de8643126a 0x151216fc2f10852 0x165e25b816507c2))) (q (q (w 0x1d6e54a89e50059 0x25da445c4bb07bd 0x107c34148c380b2 0x138c42f4683882a) (w 0xc1c47dc5690556 0x18fc463875e929f 0xb2c1ca87790d16 0x85c22f468b889e)) (q (w 0x231c33085f3075a 0x1d7e1768a32842f 0x1e3a0ddc1bb13ed 0x7640c2495b82aa) (w 0xd8c3f08576830b 0x109434f840d0d6e 0xbac31089350852 0xe542758779066e)))) (q (q (q (w 0x8d42bb41d98a92 0x18d4480888f08fe 0x109406a8451075a 0xcdc17581d90852) (w 0x3562a4839509d6 0x1f4a4b8c1eb0a19 0x266e37f89778472 0x238a4d6c0890116)) (q (w 0x15d440f828f09e2 0x1a8435b83631422 0x18fc49a840d07f6 0x207e2a4842d10ee) (w 0x26c620683fb11c5 0x1bd24e0c59d1359 0x22c4e089db9166 0x207e065881e9383))) (q (q (w 0x2b52505c4031381 0xcdc175886b0a22 0x29ae275841d1453 0x168a505ca0b0e01) (w 0x27040458a0b0806 0x1f4c4ea87449383 0x104439188631417 0x99c1234a7b8ef6)) (q (w 0x10443a287d90e46 0x29ee3bd89d514f6 0x29ec4338a7313bd 0x2704432877b0fa6) (w 0xe9c18783dd0112 0x100c45443dd876e 0xf76044886507ba 0x22c1ee808912ed)))))) (q (q (q (q (q (w 0x29ee25b854487bb 0x17a612385e910c5 0x2aa54aca130df1 0x134c381827d14e6) (w 0xb2c22783950b56 0x1ba410286e305d6 0x22a437a8a95042a 0xf744e0808b0112)) (q (w 0x8e438745ab8806 0x2a5611c87cc94e7 0xf74258808b0b56 0x9f43ca893e9553) (w 0x220422b844f05d6 0xe5416583ad0c6a 0x207c39746358152 0x99c15582930472))) (q (q (w 0x940b747958016 0x66c0ef874f004b 0x1e543ec898f055e 0x104453941df842a) (w 0x104457141df83be 0x1e5604582390fae 0x1dc40a3c535028d 0x77c006814f02a6)) (q (w 0xc3c31a8aa90f2a 0x115c1ee89c1076e 0x1f0a0efc08b0b56 0xf6c45946358472) (w 0x16ac1ee87958c6a 0x22a0efc1df0116 0x100c0ef45ab8c6a 0x35404f87b683bf)))) (q (q (q (w 0x1be419b81d901b6 0xf740058a130dd2 0x27e2a4808b1382 0x1c0a06ac4b70ded) (w 0x27c06a85450a66 0xf744e080891152 0x1f2a04fc40303be 0xfac36340d58472)) (q (w 0x1c3c39780ed10c6 0x1d543e68411103e 0x270450982390016 0x3b6045809f07ba) (w 0x7663e483db0f85 0x27c1ee80ed0f29 0x8e44e140ed8116 0x22c07680d5096e))) (q (q (w 0x27c0ef83dd1382 0x35625b87ca813f 0x1c0404fc403013d 0x3b404f85a281db) (w 0x168c380409f8116 0x1ccc13c8a9681db 0x27c2cc89ac83bf 0xf7633a8506813f)) (q (w 0x1f321f5c4eb1451 0x198421d47959426 0x1de4345863f0a8e 0x1a2e22782cb072a) (w 0x198410b85470875 0x258c281889c842f 0x9f410b861f0cd6 0x240a13ec2cb089e))))) (q (q (q (q (w 0x25043b5841509d2 0xb2c10b863f0cd6 0xbac2998395089e 0x141c4b084468877) (w 0x113c16582168f6f 0x207e1ca8a6a842f 0x1e0c20281df0e4d 0x2762481ca7b0a66)) (q (w 0x1d223b6c84d0eda 0x10ec06c87830756 0x101438e468b8d16 0x207c481868b0eda) (w 0x1a2e374808b013e 0x1ccc0ff8a870da5 0x220432684050e3e 0x161c39f841f077e))) (q (q (w 0xe5434587710756 0x23ba2c3c09f1426 0x1a2e20e80d913fe 0x13ac34587bf0dbd) (w 0x1b72345c6e304f2 0x9e42b5476d880a 0x12ec2a2851f0eda 0x161e04f85870dde)) (q (w 0x18fc1fe80fb13c5 0x224c21982df0c8e 0x253c36f80d9051a 0x18dc37b8a7b0a3e) (w 0x8541ca86dd0156 0xbac371800b0116 0x2ae04f8a130df2 0x27ec15885550fb1)))) (q (q (q (w 0x10ec37b40fb84f2 0x3ec0558703138a 0x284c37186f50df2 0x27c3748587114e) (w 0x8cc15540ab8116 0x222c2a240fb90c6 0x1c3c13c856b0a3e 0x11141db83a7080a)) (q (w 0x8e405542338472 0xa442bc42df8116 0x8640ae8197032a 0x178c3f485190a22) (w 0x1684000860b0bb6 0x33c06380cb0b4e 0x68c46b415d85d6 0x211c25b812f01ee))) (q (q (w 0xc1c3ec872f0f96 0xbac1de86470ba2 0x57413480a9072a 0x19bc32385b904ae) (w 0x2c49a86b70c86 0x2a446383ad059a 0xef431f82170eaa 0x2a02097c39505d6)) (q (w 0x15543ec82a909d6 0x1adc3aa812f0ad6 0xef432189350cde 0xeaa097c2eb072a) (w 0x4bc216872f0eaa 0x22c11982df03b2 0x270a097c09f0156 0x764175827d01aa))))))) (q (q (q (q (q (q (w 0x8cc3ca80a9072a 0x2ac16f8795025e 0x1a2a055c08b013e 0x23242a2851f1582) (w 0x35613c853f0dee 0x1f7a055c0ab00d5 0x2b3c41a412f83b6 0x1dcc2b5415d906e)) (q (w 0x65643b89350d6e 0x271a0d1c2b508a1 0x1adc51341db8b32 0x85e20e8877126a) (w 0x234c15581bf0529 0x1aa13ec2790e66 0x101439042cd9426 0x1dd410b886104fa))) (q (q (w 0x1f3a10bc0ab0b32 0x85c05586fb01a2 0x9f653d806a842f 0xf6c40586c3108a) (w 0x166426284c1072a 0x83216fc6fb0152 0x165c3cc420d812e 0x202c10686c3108a)) (q (w 0x13041ca83a707b6 0x83641c8599098a 0x20e410682df0f69 0x15f2106c0ab042e) (w 0x1ac41df847b046a 0x1ed210bc63f0cd6 0x107410b83f106be 0x131426184c7072a)))) (q (q (q (w 0x14cc430851f0b32 0x85e3e78535109e 0x19ac3b383db1015 0x130c263839507e2) (w 0xa344c942df898a 0x3443df8741085a 0x13242b481c10df6 0x20e416f87b504e6)) (q (w 0x218442787cf042e 0x83428f85330a6a 0x1dd426384c30b32 0xb8c19340ab8156) (w 0x2ac2498968841b 0x125429a86f8842f 0x1c7a16fc2170156 0x1dc43cb840503be))) (q (q (w 0x1db20efc5990a6a 0x1c0c1ef830f01aa 0xe541db83a70dd2 0x77c2cc84450a66) (w 0x22a206ac2df042e 0x14fc06a86f9093a 0x35610b85350156 0x1f3411c81db0f65)) (q (w 0x125406a82170a6a 0x5943cb41db8156 0x8e43d98273043e 0x210c29a87cd0a46) (w 0x8cc0ec41df8a6a 0x77c11c8787093a 0x85c06a81db0b32 0x271c3d842338156))))) (q (q (q (q (w 0x101438642df8b32 0x1ebc20e819504f2 0x1abc24e87a907b6 0x166429a85330f7a) (w 0x9cc470419581a2 0x1ac16f819505c7 0x1f2a055c5230156 0x2ac3c387a305c6)) (q (w 0x3540ed81df0466 0x6a2055c2170a46 0x26b43ce407d80fa 0x1bfa06ac0ab0112) (w 0x128c42441958156 0xb640b5846e83b7 0x85e4d9819483bf 0x8ce47e87d90321))) (q (q (w 0x69a16cc23b0f99 0x128441a41a789fa 0x1f64017818c85bf 0x114c0a281651456) (w 0x124c37388f905c7 0x1ac3718217032a 0x1eca06ac6f901aa 0x1bec06a421785b2)) (q (w 0x2404447867281ab 0x65424d808885b3 0x2ac4bb40d581aa 0x25dc06a419581aa) (w 0x15740688036860f 0x1fd442c80d5006f 0x1f4c2f688490156 0x6543dc879d0156)))) (q (q (q (w 0x69a0cac0ab101e 0x69e48e8277052a 0x65413989770f71 0x15b20cac0ab01aa) (w 0xc1c3dc43ab89ca 0xfc611f8a5a860f 0x4c004800f0c55 0x10ce11f87a287fb)) (q (w 0x124c43782e30d91 0x8f404483f10f0e 0x3540ca823d0eaa 0xfc611c8754832b) (w 0xc1a21dc49b1085 0x129c04443078156 0xc1e0ca830708a3 0xda23dc1650eb5))) (q (q (w 0x11ec42480d50fea 0xc3c18382730926 0x1e744d68195074e 0x2ac3e980ab10b2) (w 0x2ae11e87ca806f 0xde0ca8451006d 0x1e3a06ac29d053d 0x1ab450c41959372)) (q (w 0x128c3be429d944e 0xc1e2ca8930853f 0x109a096c2b90259 0x9ec3ab44278736) (w 0x11464f3887a84f7 0x1fc223dc423150d 0xadc17b44c794ba 0xaee15d883a85ef)))))) (q (q (q (q (q (w 0x6da150c4c10541 0x12b417141b78982 0xcde24e833685c7 0x5a21f5c49d07d5) (w 0xa1c23b416986ee 0x65624a819488ef 0x2392260ca19126d 0x70454644e584fe)) (q (w 0x15b429783b508d2 0x2f411382210a52 0x12643b5427f84fe 0xaee26282ba88d3) (w 0x13162b4851d0561 0x265226ec4dd09f1 0x131a0c0c3010302 0x1ffc0d444f98212))) (q (q (w 0x128421d451d8212 0x15a624d87b28877 0x22b22bec49b1011 0xdac22341a7834e) (w 0x1344281879a86d7 0x1b405d811c8a07 0x114c25589168b0f 0x138416d84708957)) (q (w 0x6d40d6850e88e3 0xaac09782b0836b 0x223c27488cc825f 0xb9432683911102) (w 0x138620e85bb088e 0x17b6035867d0fa5 0x1a8c1cd829f0c59 0x69c3eb429f877e)))) (q (q (q (w 0x10cc2f6460b8eaa 0x17b611e84338dd2 0x10ca2d9c0b50b65 0x19f43dc46378472) (w 0x17b603585ed0c6e 0x17b4373823b0dfd 0x19f437244338866 0xaf2219c5ed0866)) (q (w 0xb6c19e800f0026 0xb243af42dd85ba 0xef219ec31f063a 0xb5215bc2b70572) (w 0x166c09742b98c2a 0x9e409745ed84f2 0x18de068897e8c2b 0x14a321ca130f41))) (q (q (w 0x171c0584053870a 0x4ca058c00b0b42 0x13444cf4133873a 0xe4c28b830a8b43) (w 0x171e11e880c8617 0x28ca323c15f043d 0x164407466b859e 0x34436f466f8dae)) (q (w 0x8e4381467381b2 0x2974097468b8fae 0x11a437746a384e6 0x54429044698df2) (w 0x13a42654151829a 0x14862b88a3c8997 0x1d8c3f7839b1465 0x8fc290439b8ef2))))) (q (q (q (q (w 0x148445a823d0f46 0x15f6253857c8a43 0xd7c0b28529043d 0x19844ad46ad84e6) (w 0x13a420a8ada8d5f 0x1c7c09d86f88d87 0x1cce4a586ba8dcb 0x1d0636e813d0d75)) (q (w 0xa423abc2730ff5 0x926478898d0492 0xcde19b851307d5 0xfae27682f11139) (w 0x1a34447888106d5 0x9221b5c6970caa 0x223c16c88f103a2 0xefc01e82f683a3))) (q (q (w 0xfe41be403d877a 0x19545574249888e 0xb9c14f42d98d2e 0xc5c00c82d4853f) (w 0x26c2d642d5863a 0xc541e1409b814a 0x2962048417088e 0x157417bc23b0b8d)) (q (w 0x21e401e43158ae2 0x7fc153828311e2 0x265c1fc87330702 0xdac4478655088e) (w 0x107437d868d0d2e 0x8ec37382730a82 0x1b9c13f86dd1396 0xc5403587030476)))) (q (q (q (w 0x7142b64315847a 0x197402d80770102 0x191c05f80b70a52 0xa9c14b885f09f2) (w 0x1d0409881ff0dbe 0x1b9c139827f0dba 0xc5403586e30476 0x71605e873080ef)) (q (w 0x1d243c187270f7a 0x1de11e8076862b 0xee423c44178dd2 0x8fc20b44798a2e) (w 0x125a27cc0770f46 0x22d427c417782ee 0x223c4c381d08b8f 0x183c2a0868d1102))) (q (q (w 0x1c3c47f84eb0492 0x105c03b87d704fe 0x1dc3e785c709f2 0x154c3ed87e283a3) (w 0x10543eb858f04e6 0x163e25c89168493 0x74420e841f0491 0x746005807709f2)) (q (w 0x7fc28b8ae70325 0xb6401e84b300ce 0xfe41c085030f86 0x223c32a8447132e) (w 0x1a5c1b586611102 0x1c3c2a0868f0d1a 0x9cc171827f0f96 0x1d543e784f900d6)))))))) (q (q (q (q (q (q (q (w 0x1f5c0e880770f9a 0x182a01ec0770b8e 0x1dc3e6803d083a 0x16a41f7403d83a2) (w 0x161c2d981ff0cae 0x1c3c423872f0d8e 0x4ec03b806b0eaa 0x105c01e813f026a)) (q (w 0x1be203bc49b007b 0x1de03b81d18866 0x10cc01e823f0ad1 0x129c3e1407780ee) (w 0x9cc4f2858e8493 0xb8c47c42d982ca 0xdae24d86f90dc6 0xb6621d82d90af9))) (q (q (w 0x1ac01e823d06d5 0x129c3ae82e286d7 0xb6616c81650956 0x1ac16c836b0d91) (w 0x1be201ec077007a 0xb6611e80778936 0x141a171c03d0de9 0x1bac234436b86fe)) (q (w 0x148438184eb07aa 0xdfe171843b0dee 0xdfc20bc23d0f91 0x5443a84469807a) (w 0x126e01e841682a3 0x8f43eb8aef0f85 0x14842a0868d1202 0xf5423444f98156)))) (q (q (q (w 0xdfe21d837f09f2 0x294221dc0bf0cb9 0x1d8c075446980ae 0x8d423f40eb85d6) (w 0x1ab211ac9010c42 0xb8c37384f98b36 0x140e1bf806b1366 0x126c11e84f90f45)) (q (w 0x1ac1bf8503047e 0x1ac502821686ff 0xdfc3b8803d106e 0xdfe0ff82a6842f) (w 0xf601e841705c5 0x85a14fc29f0785 0x280428e42178866 0x28c01e41098212))) (q (q (w 0x268a01ec06b042e 0x24040754217870a 0xa1c2bc40eb9102 0x23d450e42e38a9e) (w 0x291a24dc2cb074a 0x5cc0dd44f98596 0x9b424341bb8516 0x148c4e9426d8912)) (q (w 0x282c43245038a3e 0x2834344451d806e 0x1eac01b87ac8a43 0x62c233816e8a47) (w 0x164400416f8322 0x198450e44678d9a 0x15a61658a1c8a9f 0x1d82147c28f014d))))) (q (q (q (q (w 0x1c422c7c765006e 0x19722cdca4f006e 0x171e32b85a9847a 0x1aa25cc4b900d5) (w 0x17c035460b8316 0x1a2611c86848c1f 0x1ab621084f10af5 0x1f722dac49d0b69)) (q (w 0x42a181c4fb0606 0x93a085c55504d2 0xb1a134c16b13d6 0x1ac123826f04ca) (w 0xb1e1fb8328848f 0x102c3178a450029 0xdc3e240158806 0x107419b44fb8f8e))) (q (q (w 0x1c46254846e8dd7 0xf0a072c2eb01c9 0x1cc644086210fe6 0x24aa399c8990555) (w 0xf440b4749804e 0x180c263475b806e 0xf5c1e8858e8ebb 0x1d7e25b861a8b1f)) (q (w 0x1aa1b4c3690861 0xbbc23f44b38966 0x4f453b417582ea 0x1dae45588ca85df) (w 0x139c0a9814d125d 0xb9c1e1477188da 0x5340ce87708ee7 0x16a44f9419d82a6)))) (q (q (q (w 0x16a60068011000e 0x6660cc85f703e1 0x1dfa0cec75f0339 0x1d440a887090816) (w 0x7c20a8c6e307e2 0x8f43fb43f18bf6 0x1c261438a488bf7 0x7c23afc23d0cad)) (q (w 0x293417a4771827e 0x16a62d487f68efb 0x1da23cac2390cad 0x1da23cbc15107b6) (w 0x196a3ccc15107ae 0x22c0a380a90936 0x54c0a783b7072a 0x34003862b0eea))) (q (q (w 0xf44325414f8022 0x1dfc26984a3029e 0x1da43cc87610b1e 0x1c3cb862b02a2) (w 0x1d343718011001a 0x3400380110c52 0x5442c78768829f 0x34003814f033a)) (q (w 0x2254284414f8022 0x134c24a84eb0a92 0x1c0a785a882a3 0x1fda003c00d0022) (w 0xc4422d400d8b8e 0x196c25884868023 0xb0c2bd88f109d2 0x195a0a7c007057e)))))) (q (q (q (q (q (w 0x78428041538bf6 0x54a0cec48d090e 0x121e32e831187a2 0x545708a2301f5) (w 0x1a4c1e6862f080a 0x195c1468729047a 0x121c50d865d057a 0x1c19c832d0666)) (q (w 0x54318448d8c36 0x121c50d82bd0b32 0x1c19c832d0666 0x197432b85fb091a) (w 0x121c3ca8684890f 0x53c30d44878cba 0x18c20a7c64d111e 0x1a1c00a89810b32))) (q (q (w 0x121c0a782bd14f2 0xf4c315865d0a6e 0xcb419983d11436 0x5634480070672) (w 0x195c2b884430cba 0x1c19c833307a2 0x197400a80e0829f 0xb0415f814f078e)) (q (w 0x5600386570a6e 0x53e13982650ab5 0x18bc221c4030c61 0x23541584487879a) (w 0x121c2cc85550556 0xb0c298814f043e 0x1c19c85370582 0x166447d84c4829f)))) (q (q (q (w 0x286c3178443000e 0x1c19c832d0666 0xb0413984428583 0x8e4342814f0a52) (w 0x1ca41e6865d0c5e 0xf4450d80150846 0xcb419c83330cae 0x560068571000e)) (q (w 0x10143188ab115c1 0xcb419c83330806 0x5600a8633000e 0x18ba0a7c3cd02a5) (w 0x286c32e814f002a 0xce4199865d0622 0xaaa00ac007065a 0x53e2c282af0eb2))) (q (q (w 0x17d2160c4af0305 0x1e5432e4311896a 0x24e42c9819c8887 0x125432d8535090f) (w 0x166c04583110c52 0xb0c25d83d90c5e 0x293c15f82bd0c22 0xccc19c83fd002a)) (q (w 0x342218007065a 0xb0629a82c0801b 0x186a006c00d0c35 0x128c32d876f11da) (w 0xccc15e8339093a 0xc460068007065a 0xb0c29a84b1090d 0xafe0038333057e))))) (q (q (q (q (w 0xb0e44089010735 0x286a1cdc0071375 0xe6c31986eb07ae 0x18bc00682bf0cb6) (w 0xc4410a86110116 0xcb41998015149e 0x3630d80070672 0x3600684430d09)) (q (w 0x54a00ac4eb0ecd 0x118c4714153801a 0x104c1ff825b04c2 0x54e0a9865c857f) (w 0x2692196c1710c79 0x134c2a48a3f057e 0x1a34447868f0d42 0x21a215fc69512be))) (q (q (w 0x238a199c0370806 0x96c13083ff0826 0x11a42d380a48673 0x173c312865501ee) (w 0xbac24c87fd10c2 0x2963b1813b01a2 0x117c16482cf0585 0x218444080a50cce)) (q (w 0x34424c844f0ffa 0x102c43440a59066 0x21042a186a30737 0xa4c1bf43fd87ae) (w 0x24a430181a90e72 0xff40c8817102f6 0x14402c86db03fe 0xc405285c901ee)))) (q (q (q (w 0xf64409884d0f06 0x4ec1e6883301a2 0xe6a052c3d71082 0x8841eb884104e6) (w 0x29431980b70422 0x134c22e40a58e06 0xc5443f863f0cc2 0x294393827f10d2)) (q (w 0x113c1eb88410f7a 0x204c175884d0932 0xf34419870307b2 0x28416482c2814b) (w 0x21fc207831508be 0x187433088811202 0xe04079831d0c3e 0xf5c42087fd10c2))) (q (q (w 0xbac4268499089e 0x20cc06883d91026 0x209438180a5079a 0x15c02a80ea814b) (w 0x29605287d681d7 0x9c4079c40b0e4d 0x16c48442c39182 0x8844fa84c6862b)) (q (w 0x1c9c20588b08737 0x12c41cd83fd817a 0x5f44f081911426 0x88426386330a5a) (w 0xff416184b111ce 0x29442b8a0f1426 0x58c0af83d71082 0x1ef4412815502ca))))))) (q (q (q (q (q (q (w 0x202052c7a110ce 0x16ea040c08706ce 0x292161c41b06ea 0x16dc33340a58d16) (w 0x1c0c4d080a486cf 0xe6e2298710814b 0xcea1fec2731235 0x158a0a8c15113de)) (q (w 0xabc12b8283153a 0x134c0a881eb0562 0x22c3d541518a92 0x103e27889b08677) (w 0x1eec3a88a7d0f09 0xe041b385688837 0xf4c3d44367892a 0x110e3dd83a70a46))) (q (q (w 0x171452a854d1319 0x227a22fc6190c2e 0x1eca221c7a90886 0x106c3de84330dd6) (w 0x1eb2243c7bb0886 0xd9a246c487079a 0x108c09a85f113fa 0x1c343ab80fb0e5a)) (q (w 0x1b9c3d88381080a 0x12343d5859914f6 0x106c3de87bb0ea2 0x121c3d685370886) (w 0x1ecc33e87ba81f7 0x1eba07dc78501f6 0x148a1b3c0fb07a2 0x1ebc3dd836707ae)))) (q (q (q (w 0xcec3d640fb81f6 0xcee3da83d107ae 0x240432280111139 0x46227869f0d4a) (w 0xd9e24e8a130f65 0xcee035859d0676 0x1d2220dc1ff1259 0x59c236846f0692)) (q (w 0x1ebc24180fa8887 0xf343dc84878676 0xcec3d7841d0f5a 0xa940c9448d8f72) (w 0xa40138a39023a 0xf72002c003000a 0xe4c27487a31532 0x12c429583b50dc2))) (q (q (w 0x29d43d983cd0f5a 0x2ec00280fb0a92 0x1ecc3868a130962 0x134c3d58a750816) (w 0x3ec2a484a30806 0x1619d87af0702 0x1ecc45d813f0dcd 0x110c20d84530d8a)) (q (w 0x143d884b702ce 0xe0407d85490aba 0x120a002c33b0f5e 0x3ec37587ad079a) (w 0x2ee20180fa8053 0xb3c02b84a3063d 0x247c4ab899d0f62 0x1944440888f06b6))))) (q (q (q (q (w 0x15243da87a50c9a 0x3ec1fb84070702 0xb842328146854b 0x2264038802f03ea) (w 0xed408b827504ce 0xe8405a81030b66 0x1cb40ff8315001a 0x111c53c81350d8a)) (q (w 0x1b9c205870d054a 0x2ec3d583cd0f5a 0xc3c3a880290f66 0x29d2006c38101f6) (w 0x12dc3d987b109a6 0x1400684930962 0xe0407d8549091a 0x163dc833b0f5e))) (q (q (w 0x1442fc87711245 0x5640f5818b0bba 0x5c41678155035a 0x2b422e850f143e) (w 0x19fc333867108fa 0x1a743d980ef089e 0xf343d68a130dce 0xd9c26984030f56)) (q (w 0xcec3d7830f0702 0x14cc2c98a7b0f62 0x1f64467400d81f6 0x1a0c20f85590e5a) (w 0x164c3a883cd0f5a 0xcec3d7800d090e 0x1e143dc80050f7a 0x134c24a8a1c800b)))) (q (q (q (w 0x100c00288a0801b 0x1ea41ed87af01f6 0x263a002c7b9000a 0x1542d340298eee) (w 0x12b403540b580ae 0x108c09a84468177 0x15d41ac831681df 0xbe208bc42106ea)) (q (w 0xd618b831f006a 0x19da0c5c28d04a1 0x14fc00241ad8a9e 0x75c1228290800b) (w 0x18342a485791196 0xafc2a042678bd6 0x92c0f289248523 0x2562125c5510b06))) (q (q (w 0x1402152c6610d42 0x6b428442e183ca 0xe920d6c4eb092a 0x231c16584d31266) (w 0x96c471431f8cc2 0xb4e00c82d28677 0xf0c1de85170075 0xaf201dc9011102)) (q (w 0x54a15ec46f049e 0x54a15ec2bd02d6 0x1bca1acc0b30172 0x20ba1b3c6f1006e) (w 0x156a1c9c821006e 0x10ea1d0c9a90342 0x8440a943bd816e 0xf76113816b0442)))))) (q (q (q (q (q (w 0x232a20dc0070529 0x22a21dc87303ae 0x9bc3234465842a 0x4260a6810888fb) (w 0x42a0a6c0bf04d1 0x127400a410b8526 0x9a617382c2802b 0xafa008c4990021)) (q (w 0xadc14f42bf8942 0x99e5138266853f 0x1da15bc8f90111 0xb0e0a2826f005e) (w 0x64c16180451469 0x5140b287d9031a 0x22424986e3056e 0x23c3af42b780d6))) (q (q (w 0x8e113821f0046 0x8c137802f10dd 0x1f640c68193008a 0x59411e8493028a) (w 0x8e044800700d6 0x8c11e86c90111 0x54a011c521056e 0x59456440098012)) (q (w 0x62a047c45311da 0xdc40c41458846 0xade11e87c28317 0x232a161c3570da9) (w 0x1de21a9c35506a6 0xe921aac395115e 0x168c0454483872a 0x1f44408885d093a)))) (q (q (q (w 0xf6c380879f088a 0xf441eb88311046 0x4ac0488128890f 0x4a609f86d88123) (w 0xbe0c8890d005d 0x1236243802310c9 0x219424dc23d0fa9 0x24a25ac701095b)) (q (w 0x6740c1832b0006 0x1bac408418388a6 0x23a263c855098b 0x212c291c4530886) (w 0x204424e84a310aa 0x2cc4bc452b8926 0x242c0be83110eba 0x212c0b1849510aa))) (q (q (w 0x7fc10381910326 0x193404686d900ce 0x1c0406888771102 0x21a43ea841d0a56) (w 0x20fc1d3877f157e 0x124c25a80fb091a 0x21743cf80ed0116 0x137c0d9857e80cf)) (q (w 0x10ea059c6a10cc2 0x170c3e040ed883a 0x6ce1628ad081f7 0x2a7a188c3f706f9) (w 0x25142c4437d8196 0x10b43fc443b89fe 0xdd4223448d8196 0x12d606583c286eb))))) (q (q (q (q (w 0x8a611483bb0be5 0x29e47187e1014d 0x1600285210f71 0xeee2b181af0a11) (w 0x141c28681b10331 0x6c64c586028333 0x1226fc6030009 0x239c521427384e6)) (q (w 0x5f43bf86030eba 0xf456144ff82fe 0x6c07d45218faa 0x1984440829e8037) (w 0x279412a82268a57 0x150e202882284ab 0x1f820c5c03d0315 0x26322a7c879124e))) (q (q (w 0x19c411457b9322 0x1524488457f9062 0x1c6401187168b13 0x20c4290857e8b1f) (w 0x121620184848a43 0x20a22cdc75b104d 0x18d4377418b8316 0x5bc1918a8a8b47)) (q (w 0x1b840ce878900fe 0x164c2fa87c90656 0x2b3c0e0802b0b3a 0x1f2c55a839b08a6) (w 0x1f141d98535042a 0x12c40b280050806 0xecc17d402b8faa 0x1f543e4802b0736)))) (q (q (q (w 0x115c56785990b3a 0x1fe2c985008057 0xd94280836f06d9 0x12a44b7416f8336) (w 0xf641e984fa833b 0x2b3c2ce87c88647 0x23b4192808e86db 0x1f52192c4a908a6)) (q (w 0xdb40ce836f85f6 0x51c0f088988767 0x7fc18a816f0882 0x102c363872f0e1e) (w 0x1adc32a808d01de 0xac0a5841d0702 0x14d453d85930fae 0x13a40ce87d50eaa))) (q (q (w 0x12a4229836d0dc2 0x1f1c1ec87c30dd2 0xae3c383b3079a 0x20fa0a3c16700d5) (w 0xdc4134167890e 0x6761e682fa82df 0x1d7409a817d09c1 0x1c3c0e280bd0e5e)) (q (w 0x1ba43e183810816 0x1f1c20187c507b2 0x1c4b987d7033a 0x7863e487d50962) (w 0xd8c23580ed0bdd 0x193c32686a1111e 0x152413484470bd6 0x54a1b1c381083a))))))))) (q (q (q (q (q (q (q (q (w 0x7d21b6c5870b66 0x9d444c817d004a 0x1c0ff831506da 0x1b1c39780258962) (w 0x101c1b1813f026a 0x1f0c205870f07ee 0x1f3c00583d90dd2 0x1401587cb09a6)) (q (w 0x1f5c3e487d503c2 0x7863ea87c905f6 0x7840cec19d0f8d 0x7864b987d50f92) (w 0x4fc0b4866b1241 0x71401286c700b2 0x102c1fb84070e1e 0x15142c987d7083a))) (q (q (w 0x31c31b80cf07be 0x1f3c0058007076e 0x12c43ea86e903c2 0x1f2c251830f0a6a) (w 0x6743e483810056 0xbea012c7c90faa 0x1f5401287c307b2 0x1c3a012c67d0f92)) (q (w 0x7fc3a78411131e 0x16f456886c702aa 0xc7c31c861f0cca 0x27c0338aa30906) (w 0x13ec25182cb08ca 0x7643e286e90f8e 0x9422283d707a2 0x1f2c3e784b1000e)))) (q (q (q (w 0x33439740258056 0x105420e841f0fae 0x27e46e814a8057 0x2102012c02500d5) (w 0x2132063c3db0666 0x218423284a30a46 0x204c2588037074e 0x12063c833018e)) (q (w 0x19a063c0c70d16 0x1e82067c0370806 0x2302063c3d1018e 0x31c420853f0806) (w 0x1e8425885350a8a 0x43401385ae818f 0x14d42a2808f11da 0x2092013c4a908a6))) (q (q (w 0x2dc112408f87b2 0x7cc0c6410d8422 0x2f4531414b82fa 0x3ca0f0c005033b) (w 0x230411c8005033a 0x190c1eb88410e06 0x14fc0638825014a 0x246c12a40c7804a)) (q (w 0x114c236839b05b6 0x19dc295867481e7 0x7d60b280f2833b 0xc92112c973018d) (w 0x9d625884530886 0x36e06d82ed0785 0x26543f0822901a5 0xc6417282e70576))))) (q (q (q (q (w 0x36c09980b1002e 0x246448f82190816 0x1ac435986050b72 0xb140aa85750d72) (w 0x2b2c55a846d09d2 0x134c26c86f708a6 0x1bec00584d109b6 0xfdc01282050a92)) (q (w 0x6e200bc381083a 0x5040ab806903de 0x1f8422385d90b5a 0x195406d81330652) (w 0x102c203888106b6 0xa3434f86a70d52 0xfdc00b85890ac6 0x107437d80250016))) (q (q (w 0x142a00bc3810a92 0x13c433a82a703d6 0x2c14187e106b6 0xb8456540698df6) (w 0x128c0f586f7054e 0xd3c27885070a16 0x8da058c381018e 0x7b40e5814101b2)) (q (w 0x238c2ec84f30a16 0x195422380b10652 0x1ad435b860512be 0x101c03488730d72) (w 0x1bec012800b07ee 0x15841c080c7083a 0x95c12e825904be 0x31c0128205002e)))) (q (q (q (w 0x1a620186f0802f 0x952058c6ef07b2 0x278411940d382ca 0x6840be865d0a5a) (w 0x2f422888710442 0x14473840b0dba 0x2c420186f1002e 0x2c6258853504ae)) (q (w 0xa3436e81c50dbd 0x107426985890816 0x25cc33e80c70e02 0x941e686f30dc6) (w 0x4ce37883d70dea 0xb6c23685651235 0x114c476816501a6 0x284c25881330dee))) (q (q (w 0x25cc00b40d38de2 0x1bbc25883cd0de6 0x1bc41eb86f507b2 0x34c00284330e02) (w 0x1f9c0aa84c0802f 0x1bd4058870081a7 0x1bcc2ce85930cfa 0x1bc41e68a13002e)) (q (w 0x19f4201857e802f 0x1bd2058c017074e 0x2c4258853501d2 0x5c1e886fc8163) (w 0x1ac058867d0e02 0x2c60b78816802f 0x3a626982cb0549 0x251a099c4031031)))))) (q (q (q (q (q (w 0xe6a0a0c97b137e 0x884002415791d2 0x6e62c5824a82df 0x220e5c0d114d9) (w 0xc5a004c013001e 0x19dc30f837706a2 0x156c0d0826c801f 0x84419787070742)) (q (w 0x60c22981530126 0x13c412840138a6a 0x12a422981568127 0x7be13a800482af) (w 0xc7c5688257134d 0x128c165866101d2 0x1c0e2879281d3 0xf0c0be89c8838b))) (q (q (w 0x1acc3c9891908a2 0x71439d842d136e 0x34429a8abf018e 0x9fc0b38025002e) (w 0x2f413882210a5a 0x12c43c941c5800a 0x1e4a0e2c1c5040b 0x7d400242199426)) (q (w 0x2dc0bf815283eb 0x1c3ae885b017e 0x52c30189e50453 0xffc053414b800e) (w 0x1a9c4d282610826 0x197c332888f06b6 0x6a4226824308ba 0x1524003800b0452)))) (q (q (q (w 0x238a053c4d30946 0xce44d2422987fe 0x113424042338a92 0x8cc352864508ba) (w 0x7cc017805102d2 0x29c0d081c902fa 0x134c0a5815502be 0x1e4c0fa88350946)) (q (w 0x2afc4b78897018e 0x71438d82050a8a 0x2c29a83d9100a 0xedc0028839004a) (w 0x1e9c0f9816c814f 0x774244888713ca 0x1c6c13882a71226 0xa5c0cd84570822))) (q (q (w 0x2afc06389d50e76 0x94058881700ce 0xedc05383df095e 0x23920b4c0050a6a) (w 0x10442b1871b04ae 0x2ad431f84d10d42 0xb9419081530782 0x7bc0c082c103be)) (q (w 0x3440b4883508a6 0x31c2a48395004a 0x5c1ef84af157e 0x2c440b8067000a) (w 0x8320b4c3b7014e 0x274a0b6c3650656 0x86c15187d90a4a 0x5fc129890b10b6))))) (q (q (q (q (w 0x1c6c3c9845106b2 0x1cec0b486030822 0x151455f80c713aa 0xf7c0588067095e) (w 0x14d41db80a7102e 0x29e0028007004a 0x11440ff831506b1 0x187c2de86d10f26)) (q (w 0x14d42a2889701d2 0xf3440b82cb002e 0x209c1e988050946 0x54a0b4c005014e) (w 0x2140108391008e 0xa9c1b981e303ca 0x185c0fb8a711226 0x3c2de88510da2))) (q (q (w 0x225c26980e90c3e 0x2394102854502d2 0x2c29a847504e2 0x205c1658839002e) (w 0xf4c40284a3079a 0x8600280a7104e 0x1c6c10c8411112d 0x209c1e688170042)) (q (w 0x246c1134021814e 0x5ac016815708da 0x60c1e283090026 0x12a401385990b26) (w 0x8441a815d08a6 0x29c41383cd07a6 0x4e002853508ea 0x4e009859d0599)))) (q (q (q (w 0x1172010c4030e8d 0xe440aa84e90502 0x2994184844d13ca 0x2394438815302fe) (w 0x128c269848504e2 0x9e40c88230702 0x4c4bc84030025 0x100c42540a78cfa)) (q (w 0x9d4053802682af 0x19f4187844507be 0x29e00280130962 0x217c15389d30fb1) (w 0x4d41c0814482bb 0x11f4274815d0042 0xc24292852d0722 0x21c40a9817f14ca))) (q (q (w 0x9c053827111ca 0x111400b83df04ea 0x12c4003830f0026 0x144b980c70cfa) (w 0x27840174021804a 0x54c0d081f30a5a 0x2f4472875d0442 0x52c0b1800704e2)) (q (w 0x9e29a84b112e6 0x9c017c40b0e31 0x19f401083cd1062 0x86002801300d6) (w 0x153c28781af1429 0x223c54c86770d4e 0x117432f86610cca 0x101c1fb86e1089a))))))) (q (q (q (q (q (q (w 0x134c14e809f09d2 0x9400583810946 0x8942a48013083a 0x12c44b9814b02aa) (w 0x111401083b707be 0x14d4002830f0026 0xe0409d84e0813f 0x1c72053c4ff0e4a)) (q (w 0x29c04f80c78816 0x19f411281f5004e 0x9406880050962 0x5c01083b707be) (w 0x1ac1878013088a 0x59407982748043 0x1e4204fc4b1000a 0x2042053c021156e))) (q (q (w 0x1e32079c57f07a6 0x1c5a0a5c021095e 0x57638a83d90806 0xe440f9816d00fd) (w 0x5fc485805f0602 0x9c43883df02a6 0x4c222827111ca 0x12c429a80050a8a)) (q (w 0x9c205815c804f 0x1ac112809f0ae2 0x4c2ae8021076e 0x1fe242801280bf) (w 0x5761ec83cd1005 0x9c1e984031001 0x574009857100fe 0x157404f802100be)))) (q (q (q (w 0x4e02f80a7044a 0x57440083d31029 0xe9c4b780f2804f 0x29a02fc0210026) (w 0x3cc01b805f0962 0x17e0108013074e 0x208c03fc3d91021 0x19f40a5896e813f)) (q (w 0x4c010805f013e 0x8603f80f28027 0x5c01282390025 0x5e2e182b88027) (w 0xf4445485ab1005 0x12ec40583d71002 0x111429f85910926 0x12fc4488a14804b))) (q (q (w 0x1fe49e86f280bf 0x1674403859712cd 0xf5c222853f1152 0xdc243859d02a2) (w 0xf441eb88031002 0x9440980131012 0x27e2ce8150804b 0xb52053c2710009)) (q (w 0x274a079c4d309b2 0x52e138820f0526 0x11720a2c4eb0289 0x1432057c4d7015e) (w 0xea0aec4f3039a 0x2f4002403b85d6 0x5a61088004817b 0x5ae2798a170a19))))) (q (q (q (q (w 0x120afc15f0009 0x88c002416d843e 0x60e13280048303 0x120cdc26f0009) (w 0x2e400241a1844e 0x2de05b80048173 0x1205fc0bf0009 0x83c002416382c6)) (q (w 0x7261358004838b 0x120b2c1650009 0x279400241cd843a 0x25604a800483bb) (w 0x120f2c69b0009 0x182400241ef948a 0x7de45a800483eb 0x12102c9810009))) (q (q (w 0x26f4002420d94ce 0x8461af8004841f 0x1210cc9050009 0x28d4002421b9506) (w 0x87e2648004843b 0x12103c2070009 0x9ec002422195d2 0x89647280048447)) (q (w 0x12051c0a30009 0x9fc002422787c2 0x94e27280048467 0x7420efc1df0009) (w 0x42400241d1842a 0x5360a680048213 0x1210ac2470009 0xff4002424795ca)))) (q (q (q (w 0x976473800484b3 0x1212fc2bd0009 0xd640024265877a 0x9b61ee800484d7) (w 0x12137ca5f0009 0x6c400242719292 0x95612a80048363 0x12086c10d0009)) (q (w 0x3a400241418282 0x160a5800481d3 0x52e41080131035 0x9d6417851d10cd) (w 0x1f1c13dc23d0de5 0xd4c161831c84ff 0x15640e285308503 0xdcc1c38a688527))) (q (q (w 0x1f1411e86f0853b 0xae611e87c4854b 0xaee06c841f1251 0x19a15ec03d09f5) (w 0xa344da42c1806e 0x163c39142cd8846 0xb6e216833685ab 0x50a170c449078d)) (q (w 0x71446d41438806 0x18dc0e587c6862b 0x5960b2806a8397 0x602094c1290e01) (w 0x223c4664319816e 0x194035431f9102 0x2dc0f2879c80cb 0x796032848f1336)))))) (q (q (q (q (q (w 0x79400382070f39 0x7fe0ff806a83cb 0x81e20e84eb063d 0x6e2128c38104a1) (w 0x117c17a41b98a66 0x1b405c811c85eb 0x2e61bb850680db 0x13ac0b581d50cc5)) (q (w 0x257c346888f1202 0x1554002416b8d2a 0x1444547856c83ab 0x7cc03543218a8e) (w 0xf41e486f283e7 0xc9611c83d70dfe 0xd9c197c3d10dfd 0xc9611c823b064a))) (q (q (w 0x2112012c0250f19 0x1aa19cc80b09f2 0xc9619280a38146 0xed21a7c4e906e1) (w 0xd2c3a5427184e2 0x58e0b1806a8697 0x1ac030805b0fed 0x5860b0806a86a3)) (q (w 0xd4e37b84a50ddd 0x1c921acc4990ad1 0x1f121adc4850a86 0x8c3e3435f92fa) (w 0xc943e343638f8a 0x1ac25d854486cb 0x1eda1b3c58b0a66 0x13a420a888d09a2)))) (q (q (q (w 0x12742a88581034a 0x4ec1c080131056 0x209c1ef82330e32 0x1f1c299858b064a) (w 0x1bcc1b3880300fe 0x69414c8246834b 0x1d942a8858b00fe 0x1344139856e834b)) (q (w 0x15dc35a895f0a0e 0x13ac1eb88270702 0x4c41581a51066 0x200c24985470506) (w 0x84428f85450976 0xd941ef41a580d6 0x147c2a284bb034a 0x15da0d2c06b0422))) (q (q (w 0x2a5c154424791ba 0x1ac3b281a504e6 0xc6a0d2c07f0b32 0x64c035403f807e) (w 0x57e0af806a8327 0x1aa1b3c4b700d5 0x14b40b7417f82fe 0x5f60be806a86db)) (q (w 0x275a1b8c37f00d5 0x14a40b7437f883a 0x6a44f682a88737 0x102c38a43a1852a) (w 0x9d613a88208767 0xb521dec7d900d5 0x276403543c58822 0x164c0a7820087bb))))) (q (q (q (q (w 0x1cbc2f4806a829f 0xff625d806a87c3 0x1cbc3878aa50f85 0x63e0c7806a8867) (w 0x219a220c23d0de9 0x4c415425184a2 0x127425388528887 0x114601186f08893)) (q (w 0x21a4426800d10ad 0xaf615e87c688bf 0xf82232ca8900cd 0x270a1f0c59d0eaa) (w 0x254425b86b71422 0x1de41aa806b126a 0xa0c23283e10196 0xe5400987cd0b3a))) (q (q (w 0x13ec3e280a900ce 0xf6c1eb86e90f8e 0x19e22283d103b2 0x19e0338a0d0fa5) (w 0x2a6187844507cd 0x42a0ecc0131179 0x1044160410b8426 0xf864ea82c08427)) (q (w 0x13721f5c49507d5 0x13dc0dd44658986 0x97e003825e8377 0x6a07dc2b501f5) (w 0x128c4c1401b856a 0xd642af8460856b 0xce4035808b089e 0x2aec1aa830f08ae)))) (q (q (q (w 0xe543bc863f0cc2 0x22e16582c10932 0x1aa0fcc1f900d5 0x61c03541fb83f6) (w 0x6260c4806a830f 0x1aa030c06100d5 0x5ec035405b80b6 0x6360c6806a82f7)) (q (w 0x11ba035c19100d5 0x4c37c419182ca 0x1adc338857a8673 0x1b5c337893a86ab) (w 0xa542674461901e 0x1884433841509d2 0x1dec065895d096a 0x2e214ac88105d6))) (q (q (w 0x10404140b989da 0x8f41b14041810e 0x114c05d846c8107 0x1c0401e86f088fb) (w 0xc040bf83908903 0x114c0a3824e8603 0x6140c741478176 0x12744e741858326)) (q (w 0x41403e8152849f 0x1f6093812b0206 0x40e1e08357077d 0x1bd2093c15511b1) (w 0x57c0c9412b882e 0x1160bd80450352 0xaba1abc3250f89 0x1140c643c183fe)))))))) (q (q (q (q (q (q (q (w 0x138c0b0846c808b 0x6fc0e0819282c3 0x1f2405487c2831b 0x16c30541bf8a7e) (w 0x1f1404487c68383 0x1ac0b284bc8907 0x1e400444858c16 0x1c6020808500e2)) (q (w 0x1e60fc841b0555 0x88a17bc57105ed 0xa6c15381f903e6 0xbde17b81be8447) (w 0xbdc0df84030881 0x1f542a8821085ef 0x1e415844878b2a 0x2a2403cc595014e))) (q (q (w 0x2b0a158cad7090e 0x15641de4487864a 0x280a1dec583055a 0xac4243823b00f2) (w 0xbdc158823d05ee 0x16541ee42b1854a 0x5540b8860a85ef 0x9ac17f810687bb)) (q (w 0x41e0b681a10a5e 0x1360c7804d0309 0x6163a381350e01 0x9fa17fc86f0905) (w 0x29c11144838046 0x2b7c201849a8447 0x7dc0958a0d0ae2 0xac615883cf141a)))) (q (q (q (w 0xbfc16c808904f5 0x7cc39942b18562 0xac415242d9855e 0x71c1a3838c8563) (w 0x20603780870102 0x1bba0d3c007034d 0x246c0d041c7894e 0x11b4237802d0692)) (q (w 0xbfe22980bb02ca 0x54a1c6c1c502d9 0x21a032c60f00ca 0x682037c06f03f6) (w 0x11bc016834904b2 0x114c05d816508da 0xac40d3849a810f 0x7ee5068571101a))) (q (q (w 0x121e11e81f70fa9 0x7ea244c571101a 0xaf20fdc12b0806 0x163412544a5847a) (w 0x20b2125c4350a72 0xc240bf805b01be 0x12be074868e8953 0x1bba258c49b1019)) (q (w 0x8f42a086f7095e 0x21c37684b11512 0x1e424183cf0496 0x1c2b88a0d03f6) (w 0xbb402940798562 0x7ee20f8a8680a7 0xb203cc0790549 0x9ac136402d83ba))))) (q (q (q (q (w 0x37c126424b814e 0x16c0308152849b 0x159c02583c680b7 0x7cc20d843a80c3) (w 0x1212136c00703f2 0xa961868567008e 0xf1c03080430909 0x236437b4061854a)) (q (w 0x60412b815502ca 0x1b720c0c16904ba 0x38411182b18816 0xf1c03082650302) (w 0x14ec29f826d054a 0x20342be8079073e 0x38600386f50ae2 0x7fc503838f069d))) (q (q (w 0x124021848503d6 0x14fc18283c70096 0x15f403c839f0a76 0x58c0f082b08093) (w 0x124132818102a6 0x1bbc03c86f501c2 0x150434a895f0d1e 0x15f42b88a0d101a)) (q (w 0x8fc025c0790792 0x384243804a81c3 0xbb611e870e8303 0x9b403083058436) (w 0x1e41cf853b0a7e 0x186025840b01c2 0x102c03080490609 0x3841e4804b073e)))) (q (q (q (w 0x2a4c34a895f00f2 0xf2402584170302 0xf2c02582b700f2 0x144305404980f2) (w 0x1bda030c1eb0097 0x5540b28a2f0366 0x2032070c1e1017a 0x38450685710562)) (q (w 0x1bd42a0868f0cc2 0x283403c8571101a 0x5fc18483148303 0x86c0af816f06da) (w 0xe7c0f080a7017a 0x28340248079000e 0x86e205870e8367 0x69c24d826d847a))) (q (q (w 0x20420d3c0490366 0x69c20b41b38766 0x5fc52541818302 0x23dc0b48153034f) (w 0xc0c23782dd0aae 0x1bb40a3816508a6 0x28341e481810926 0xe7c29d80490796)) (q (w 0x2834244404980f2 0x198407086dc8303 0x2a4c548868f0262 0x10fc20a86df038e) (w 0x28340248181061e 0x105454840e180f2 0x60607081350092 0x3840c0823d1461)))))) (q (q (q (q (q (w 0x4aa070c0490ae2 0x1260708049086a 0x12403c83cb0ddd 0x1e41e58049056e) (w 0x3864d788248093 0x14320c0c76d0de1 0xade14185731332 0x257c346888f02b9)) (q (w 0x1243eb415d8d2a 0x24e210809285bb 0xc0e37c849d0ddd 0x1852123c4eb048d) (w 0x10145398305800e 0xc361e685991286 0xcd218ac59904f9 0x261450486ef0596))) (q (q (w 0x1bdc227849507a6 0x15bc2aa84d1062a 0x101436e82790ad6 0xc3437c86f109d6) (w 0xf342cc85370026 0x206a186c9db000e 0xdba18ac8550806 0x276c48a834f8472)) (q (w 0x1c3a186c30d079a 0x101411c87d71562 0x6021c7c3cd1286 0xe3c3818ab1079a) (w 0x79e0f385848303 0x1cda1c7c3f30a0d 0xece0038a5701ea 0x24521a7c3cd069d)))) (q (q (q (w 0xc340c0834f079a 0x42c0d4418193b6 0x6044cd410b80f6 0xa74037810a8303) (w 0x1b5c24581ff139a 0xdcc1c08387101e 0x14f4553406f800e 0xa7619287d28217)) (q (w 0x266a186c4f3081d 0x1bc20c0c18107a2 0x1c0d4434f9406 0xfce003885e8353) (w 0x2512207c00710c5 0x1c26f4417800e 0x10ee0038898886b 0x39a21fc00711e5))) (q (q (w 0x1c48e40e7800e 0x7f600381fc8907 0xfba07ac00701e9 0x1c09743ef800e) (w 0x121600385ec825f 0x35210ac0070429 0x1c3ac40d5800e 0x6c600381b0890f)) (q (w 0x502102c0070409 0x1c0dc4141800e 0x53e003814e8373 0x1f21d0c0070741) (w 0x1c17b407d800e 0x88e003822285ef 0xef216cc00705b1 0x1c01443bd800e))))) (q (q (q (q (w 0x1e00380448053 0x10ec022c3f30555 0x10ee20781f303f2 0x5fc03544898b3e) (w 0x1860b880608917 0x11620781f90089 0x9f2207c0131529 0x138c06a449b8b26)) (q (w 0x1274251884281ab 0x19bc09c80f6895f 0x24d443644b18dae 0xbc41a583550a26) (w 0x10a419844b5883a 0xcfc19a44b785e2 0x10a41a544bb8682 0x12ea264c54905e2))) (q (q (w 0x144c5754345868a 0x16d21a5c34b06aa 0x240431286750686 0x3ea1a1c37b0ce2) (w 0xb4c00640fb803a 0x193c2e8866101ee 0x7e40d443558cb2 0xabc0f9848286f7)) (q (w 0xfcc03e42ab8556 0x12ee14e88648907 0x8442a86eb10d1 0x139a010c0131062) (w 0x133e0c9846d03f2 0x13660098a950671 0x1c7c39386eb0e29 0x1376375863489b7)))) (q (q (q (w 0x604017840b09b5 0x20c226dc99b0026 0x136c26344df805e 0x60426f899b0026) (w 0x2a540e844c78d16 0x6040d280130dd6 0x74634585a31336 0xaac21f827707e5)) (q (w 0x131c0e889da84ef 0x8e436f41d193b6 0x154420a841f019a 0x240426587428557) (w 0x19cc326829b1102 0x127415580e5088e 0xaae1c0855109b2 0xbac24e8ac501c9))) (q (q (w 0xaac37487cd0056 0x6941c085510026 0xae0e881811336 0x4c43a082770dbd) (w 0x266c2c5802b0276 0x10540dc402b83a2 0x34438741b981ca 0x4c38f86dd0372)) (q (w 0x6e64cd8181034a 0x4fc38282770d79 0xac36e81b9026a 0x168c0e8899b0b16) (w 0x60403f402b93b6 0x8e4205870080ff 0x102c3ea41b98056 0xf02015c02b0372))))))) (q (q (q (q (q (w 0x164c38286bd0536 0x268a0dcc135027e 0x1b720e8c059012e 0x276c015827794e6) (w 0x8e419187d48057 0xc3c45242ab9336 0xac03f82ab0582 0xae4ed82770816)) (q (w 0xd5a155c1811279 0x84c3e2432387ae 0xaac4cd823907ae 0xdc19143c18056) (w 0x11140c08167034a 0xf5c4cd40379336 0x10e414d81e68647 0x30e061867311d6))) (q (q (w 0xf0401b8323069d 0x8d4444402b8056 0x27c201bc4eb111e 0x13ac480888f045e) (w 0xae015827683cf 0x4ba0d2c1a51061 0x2154117c2790b32 0x225c18242358026)) (q (w 0x9de0d286eb02ce 0x8be13b822f1021 0x8bc43488b10609 0x6141be422f846a) (w 0x59c38088110e8e 0x8bc2c98ab10876 0x266c0d2802b046a 0x6164cd83d90302)))) (q (q (q (w 0xb040c289430de1 0x6160c0899b034a 0x2004c3890011 0x178c2da839d0032) (w 0x220401d891f10d6 0x111c019864d0ca2 0xe0424e82eb1246 0xce207899a8003)) (q (w 0x141c0798341075d 0x127417584eb0b6a 0x187419b8429084a 0x1374459403b8cea) (w 0x266c1ec82ab0066 0x73c3a984648067 0x1a844af846b0a1e 0x9a432786530cc2))) (q (q (w 0x4d41c084470f6e 0x202426980cb083e 0xf64421873f0926 0x76424d843b0a8a) (w 0x4c41b8a0f10ae 0x1cd42c9843a81e7 0x53c3eb41cf9026 0x105401985531336)) (q (w 0x76611c82ab083e 0x10ea000c00101c9 0x409a872f10fa 0x3cc0ec810f0472) (w 0xac0c282ab0066 0x184c1aa422f9336 0xca431682f30136 0x111c2dd837907ee))))) (q (q (w 0x32c09a8407100e 0x202c0e785330936 0x43c1d3822f1026 0xaac01980f303b2) (w 0x26e4cd802b030a 0x204c0ff85930051 0x266c04d838112da 0x266c1ec80330056)) (w 0x34400040299166 0x181ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,255044968012293730548287012889),(2,1126002721851416628),(3,8560127016499953066036),(4,981899631423725713),(5,67),(6,1603350193733673028),(7,15348177515266009800772),(8,115154243088435036375621705),(9,2040039),(10,13208440770560141221961),(11,2150183033198864486649485104529412),(13,262470492258846274375459053589),(15,567635518703615654761033194116099912826885),(16,9372081033454109556833),(17,8120885333),(18,136904298790984),(19,136894969708616),(20,1008923422572847129),(21,10469965877),(22,574473397053909695616869638196),(23,963856090553655382),(26,6653437518339196800118881595760708),(27,1022576860456651320962295840823),(29,68457817958459881372675899839868379202),(30,139102516093015),(31,99135754459967082723344391),(32,936845489248239751),(34,140750106124445),(36,17114521721),(37,96768164659209),(38,1044961570743156872),(41,12101532534548367286279),(45,9799082121),(47,4686036001307275018300),(48,90163242131465),(49,7674750854955835465861),(50,13490077833),(51,123707876360245),(52,116556621946904),(53,127555161342088),(54,846763051340308532),(55,76473708391844515706314833),(56,65894131807251809006846087),(57,108313439240333),(59,126451958226968),(60,17114497145),(62,67102393526066486445260932),(63,8053768245),(64,4543754984059695882088566936969352),(65,117661972242457),(67,1040457422232682548),(68,66527433515093),(69,3800484190580992712726),(70,1585320401456799761),(71,1144051208039678036),(72,999903581552402574),(73,4685909887871848267808),(74,968361341596360756),(78,15089819494548301324294),(79,9187491928450892882021),(81,16980385844),(82,139649050722388),(83,12684861492),(84,136353669718089),(85,125352446558233),(86,267426484283635819374929559620),(87,111234309981779505667915821),(88,1139533865390080096),(89,126035202730826948493983789),(90,14647043593583743614985),(91,117107988783156),(92,13577290084191503507529),(93,15638257893),(94,117108525670452),(95,117107988668468),(97,77380661330765474244780055),(98,14647012062339038109700),(99,1026906485336866913),(102,1148555360644874399),(103,6510272597),(105,34897321348528111394905332454234348476499594002478),(106,9408979018605093445791),(109,12617996332615961337863),(110,9150553421901131186296),(112,1144030864054665313),(113,14362591383),(114,31133418946813199529541654),(115,140749300924575),(116,15385147562958229413940),(117,68623504908040331697814292930874253321),(118,14093884498192760496175),(119,12987079838375883300889),(122,1153061707238858909),(125,262470492258846274375459053605),(127,1855542427017584676),(129,1540278906820091926),(131,4990022472862932875303928978448436),(132,1153060604506054708),(133,8523395679382683246727),(134,959370085729984564),(136,314474552636983693281715281949),(139,7748692595648605558154338106941508),(145,314474552489265612859512143894),(147,15385327720138739064892),(148,1134986279256858657),(149,15033376864),(150,32039670540121858879045636),(151,17181941948),(153,1026937271662444641),(160,140754602303540),(161,1121465033202253848),(162,38387195238936808475852831),(163,127008962683013),(164,1026930679424852100),(165,116556286443604),(166,1044961021926613044),(167,140204444467390),(168,1152991331984662629),(169,9798992004),(171,1135032457134612565),(172,1315079681447600132),(173,1315106070263595045),(174,13909417045910591504431),(175,11611185204),(176,1139538264443338925),(177,11074052148),(178,15369281588),(179,138555176222816),(180,12013690932),(181,13909417045911195484207),(182,103366039732276),(183,103366039601204),(186,108202919607636518232317959),(187,7261830583424462606339795862274054),(188,1324114368627269638),(189,11745419399),(190,15503581351),(191,15503515783),(192,14429388853),(193,12685107252),(194,8322482229),(195,11879637157),(196,15637815461),(197,1139536064412590180),(198,130307698565256),(199,127554490237064),(200,1044961022799544372),(201,127555161325704),(202,4058770141607484588068),(204,911157118285257446600089124880),(205,12684992564),(206,913631789253496119636640579588),(208,103365100077108),(209,262470492295739760873408970758),(210,136903559970902),(211,9076843046387410722951),(212,12483674284),(214,4685959440113609506864),(216,77681158607042338127675444),(217,1135017067729920072),(218,1657381842846064677),(219,32946955232168386186657838),(220,77078208181596187642789913),(221,38387896246749454301323311),(223,1008922878186299446),(224,792724804889354375),(225,138554371514557),(226,12550823988),(227,109959283810328),(228,103916399468596),(229,117658347577367),(230,103914923008052),(232,3022336546653480184462232327995409),(234,1139513520733528116),(237,1117018059967373385),(238,124807187562548),(239,8560320698774203703348),(240,117108995498036),(242,9150616501986083668020),(243,1022576860456651320962295865399),(247,968391031027638324),(249,1450159),(250,68916630976875148755574836),(251,17114832948),(252,1450157),(253,1585320400987086865),(254,12483698833),(255,1450129),(256,1148555360644874430),(258,140748159852596),(259,15237582618668124790806),(262,9445633725250673033232),(263,7859258834686043013172),(264,140754468945972),(265,5839167517),(266,17181171764),(267,2109551359182891937089464029028360),(268,139104999972916),(269,85770296369206),(270,6936714437379219685400),(271,135802303840308),(272,671110015247155224),(273,140198404137012),(274,103364630306868),(275,74659729681894429093560372),(276,2535563667321644988465622114730013),(281,139102516387892),(290,1720444882952626235),(291,38387896264764402701041726),(292,109959283810358),(293,125904618569780),(294,74357129229057803783757959),(295,38388006922693802176528422),(296,5152346093858843145334888935702560),(297,139098758209588),(298,8560320691626505961524),(300,130305819648052),(302,117110606028852),(303,70126147164364874680680500),(305,32038784983802034472189980),(306,959348643239198744),(307,519972560685161018099072178292426002579486),(308,3579060206902842753046),(309,86321663098932),(310,702630269467500569),(311,137999716352052),(312,959374483776503860),(313,16980090932),(314,9372062999814012649592),(317,117655865049143),(318,140754200477925),(319,14362288214),(320,945885326617274931470811078664),(322,144295676237479092629783422816950273032236),(327,1720444884831559711),(328,314474553374939051565683064861),(329,9408947487359112798260),(330,562187680785227722500306860823648716185625),(334,139104865755256),(335,7221384601927126756510013545693188),(336,37782953658532082238308398),(338,74961887246232402982731828),(341,65976469463065),(344,85770296369176),(345,25233924197),(346,37782658546666145734770756),(347,111228111952331932521070655),(348,116556353404953),(349,255046177048793809618980880415),(350,139102583201846),(351,933445177628180504013431128093),(352,8322211925),(353,1720444885033148487),(355,123315045764145495258267714),(358,38387195256960552834220063),(360,13134550210374361849933),(361,11953868503918762827785),(362,1117010369560412188),(364,17181425821),(365,572013783363952671),(366,118205956694070),(367,1026943868463816800),(368,77682560721752317327098006),(369,1720444882952609847),(374,85770027368473),(375,12986944728737324965905),(378,4259615213976105129298435426925399016731066374),(379,17114603677),(380,12027736550504854511622),(381,116556621946934),(382,8781695141207319584934),(383,9298199470571846697012),(384,1071984270166794375),(385,126457259827224),(387,1148555360443572383),(389,107602256925267323051991076),(390,314474553006004159643782692908),(392,15053106172381041926210),(394,1135033564162474081),(396,959364588171845684),(399,15237582622516214161430),(400,107603732844947650472878148),(402,16980385847),(404,15053020595190753755202),(406,108205022640044264320065609),(407,123709487513624),(408,38387896242240905932324934),(409,1143983581094928469),(410,33249445004552116728627268),(411,572013783833829449),(412,16710942744),(413,20771337592410081520240228793716146205),(414,29961965646353279914391515904291907012083186728964),(417,108505151062540176465698889),(418,495453140394197069),(421,38387232159458101148966982),(422,15906668685),(423,116558702551064),(424,1116972981668618360),(425,1026930674324283416),(427,139103322144852),(428,13134568225872584286281),(429,138552693456993),(430,886471457437845056170932953120),(431,116558702321718),(432,562167574183426718256319061290772257718327),(433,117661972242486),(434,139103322161238),(435,16712016101),(436,2150173131189928875084353894891550),(437,13577299093589848596497),(438,124807187431476),(439,138552692973622),(440,12752224401),(442,12986944728737727979552),(445,12483698862),(447,38388007003775639711572030),(449,12986944728737324982289),(454,103366643712052),(455,1265571975679246416),(456,1071984270166769830),(457,1139547059529613432),(459,12101532540045925842952),(461,138001326964788),(464,77380661420849018443350188),(465,1139531116677685405),(466,12544240880419607224340),(469,9335178526561893056684),(473,633902377068169934494468046878),(477,940945655644529072869722619949),(478,9445881518899099844796),(482,9150548947438897438805),(494,96766150369317),(496,572004987136565279),(500,13577375652582880043056),(501,1612345298226176079),(502,206716307021897),(503,103365905580191),(504,1841999188716781584),(505,12819202207),(510,16712016073),(523,140204578291884),(525,17114325164),(531,1540281106178498585),(537,60452120854490119932747830),(538,12685000756),(541,17181171869),(544,123153423269943),(545,136903559790678),(548,136354877743177),(549,4686036001307274756156),(552,116556353429528),(554,15436906723),(556,2150187987074678705978834074001414),(559,107603770026725006237483076),(560,812163626551371781150496833561),(561,115465993148859566548385839),(562,38085258954455229361668140),(563,7822320286348798533641),(564,99135754586070623149301765),(568,9335083949870810767524),(569,8707908163812835532964),(571,4685968444562810036279),(572,108202919607636519708975187),(573,1585336894332592145),(574,129757876101284),(576,558512880086581272),(577,8191129075284660371588),(578,16980385949),(579,1148555909729329329),(580,9372081032905025118365),(581,1044962118955237511),(582,12618144958001673658393),(583,9150490364358582894712),(587,13208413752811003355174),(589,140204444664037),(591,4464575988282216226838),(594,139102583201817),(596,1040449722094067847),(597,1040457422299799716),(598,138555109113881),(599,126459138875465),(600,5679688767733557450794167292837908),(601,15638257865),(602,38387232159458101350293583),(603,4686022490507453284431),(604,15638241481),(605,136354542354552),(607,1720444885033345118),(608,59152755433121046056936128967443071012),(610,76169705905376451137118295),(612,4686036001307274960975),(614,1657385142991847469),(615,76170886956420412411773064),(620,16710942773),(627,138554371571884),(631,13208337187768711438383),(641,9113547359708362563741),(642,14094159218871219626033),(656,138552827412601),(677,1711436585125773371),(702,126457259958377),(703,138552828133500),(706,1153061708313116862),(717,1139533865389334624),(720,1031448570488528965),(722,1022563257273840241868556894227),(726,1842008532686258180),(728,129660319644891343849947155),(730,12101528030949210136644),(734,12101532526851450413073),(735,3350797),(736,1751958533056086060),(738,14499618272979467206722),(744,3547417),(745,3350811),(747,3547423),(752,3350821),(754,3252519),(757,14942340130748496445506),(759,1819512527466643500),(766,1896082519909613618),(767,12101532540045925859396),(770,3547447),(771,3252537),(773,96768164659336),(775,13490004103),(777,3252549),(779,3252551),(785,3481929),(786,3514697),(790,14610298737421724516418),(797,3514709),(800,38388006945228844958466096),(802,3449189),(810,3514721),(816,3416421),(818,3481957),(820,4686036001307274739750),(822,3449191),(823,9150485859658302169097),(825,86867257516055),(828,74357129229057799958372487),(829,544994933439070225),(840,27918278760),(848,3416445),(854,1720444883154100286),(855,1878091761571389541),(863,13208413748962578186278),(864,9371972920119111884869),(865,591802740230241978953385951254),(868,125352446599222),(882,1035913683048079393),(885,572013784035156041),(900,1720444884026351671),(901,12101532526851584630801),(905,1026930674324283446),(917,38387195193903562189226006),(920,68626588210679803741823939762308300822),(929,1148555360645005502),(933,1612358492500041798),(937,114861087508177387602190381),(941,1139533859148005463),(945,12618036865012607426579),(949,4686036011203483730014),(950,85768417222680),(953,12617996332616364138518),(956,12618036865013211799574),(958,2150158273188931589491075288940550),(960,1116978477884440673),(964,139654017433777),(965,117112082432069),(967,1603340847884836900),(987,33249445004549917436936224),(1005,140754468921532),(1008,2576128490155799620174094440783916),(1009,9445881522749001416894),(1011,1720444883154198590),(1013,139104060145843),(1014,1477237857550147654),(1015,1612345298024783945),(1019,1116972980930379896),(1030,69277554475032),(1064,14610384314611207356482),(1069,76775866388575340004229286),(1081,1720444885033271358),(1082,14093884498192558907423),(1088,3383639),(1089,2810185),(1090,14093884498192760234015),(1092,1720444885033345086),(1095,3383679),(1101,7221384602531700378310817012285462),(1105,136894835392536),(1106,65976335400984),(1110,17114833084),(1112,141303955308668),(1113,123151745196057),(1115,138553766912067),(1116,3137889),(1117,38387896242242555669512224),(1119,13577348634285194215472),(1120,141295700902008),(1121,1724207860542239893189139798081553),(1122,13134550210373355077668),(1123,3416405),(1125,1720444885033402462),(1128,1720444885033402430),(1129,1153061709319864508),(1135,3023207),(1137,262470492037476332793191841836),(1143,14093884489946423025695),(1144,1720444883556876350),(1148,125352446599192),(1152,3383655),(1155,1008892086827352149),(1159,15237582613719651172374),(1162,138552692973592),(1165,138554371571901),(1167,3449161),(1168,257520848090832965900827885576),(1178,3514711),(1185,116553870123033),(1190,12617964804669790674951),(1193,38388006954236044078727216),(1194,124826092322162295106363431),(1197,1603372184301789285),(1199,3481969),(1202,2924873),(1204,139104933036264),(1205,12138101729434332725256),(1208,1657421977034227792),(1210,1720444882952634419),(1214,85768417222710),(1220,2576128491667288936085707345477676),(1222,1720444884832018526),(1227,1585320401457225760),(1229,16643981365),(1232,139646433435673),(1233,2109568691251538281200733216997384),(1237,267426484283635815526437519368),(1240,309517049491862665987245850668),(1243,14093884498192089145375),(1256,139104999973052),(1259,4686036011203080994878),(1262,1035945576267300947),(1263,1116978477884440661),(1264,9076843046387410083975),(1268,12101532526851450347528),(1275,13208364209916567396390),(1276,14093884489945752133694),(1284,109960827117592),(1290,1711437685778587708),(1296,3088741),(1298,1603338648727167012),(1302,8781695141208057897161),(1303,118211795779732),(1305,262470492037476332790507159556),(1307,14020088513049668231213),(1309,99135754568056224505602065),(1311,13909417055807135875151),(1312,38388007003775639711367199),(1316,1720444884026376251),(1321,122408425186410819356295234),(1322,119688342092277903713206338),(1324,13577366645385034596400),(1328,138544975355958),(1335,1067478469435760772),(1338,38387896264764402701156432),(1343,1116978477548707925),(1346,1914090322020597840),(1352,544988887534608416),(1353,25233924169),(1357,13577290084191100600337),(1359,31133418915280302805082134),(1360,9076870068535266394247),(1365,1139548160047677613),(1366,9445881514501254660255),(1368,17114833053),(1373,13134550211474074664996),(1374,1026906485336866901),(1375,17114800360),(1379,16912449657),(1384,13134644787616005259300),(1390,139646433435703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12741f588df0171 0x1b7c2c980f48067 0x107c20e899b0e06 0x10540c086f30dea) (w 0x1d4a04dc02b0052 0x29640f886610d42 0x5cc2fb81370c7e 0x171407283c3033a)) (q (w 0xb3c16480d90576 0x1b7c01983f70dd2 0x10ec22784d3056a 0x2c24d85930dee) (w 0x14cc1c082eb0df6 0x4c37c86eb0e06 0x266c00988a50606 0x61437983a70056))) (q (q (w 0x26c0c080290dea 0xb62014c99b07b2 0xf5c01440338b3a 0x14cc24d40299336) (w 0x32e38186f70137 0xaac01480cf1285 0x2624178833081cb 0x15241ca840d1362)) (q (w 0x39607288b281e7 0x1bd40c2802900d1 0xa44a140e581ca 0xca014c0290de2) (w 0xac072823900ce 0x167421d40339336 0x22c06540678dbe 0x19c37480d907c2)))) (q (q (q (w 0x394014807f09b2 0x94019899b0056 0x266c1ed80e51336 0xa611d802581ca) (w 0xae27884210ae9 0xce02b801d072d 0xa4374823f0049 0xa621e824c804b)) (q (w 0x20c202bc3571045 0x7cc1bd406786ca 0x165414d8aac80ff 0x36619287008197) (w 0x7f435d40e58dd2 0x43e16e87c681eb 0x4de41380491081 0x1f520c0c75b107d))) (q (q (w 0xdd42f54185857a 0x67620483f914a6 0x73e47181b706d5 0x209a0ecc4b305f9) (w 0x15c40b406780ce 0x261c5800883e3 0x2002117c5170981 0x15a11ac8030582)) (q (w 0x166c0338023007a 0x54c02e80708473 0x2600481fd00c6 0x11ca02ec0791049) (w 0x101c16340638972 0x7f6160848080e3 0xa0209ec13d0339 0x1a5c312868d111e))))) (q (q (q (q (w 0x9744f081528477 0x6441a4891b099e 0x114c05d847d028e 0x8fe01281650a7a) (w 0x13342f7813d0331 0x223c275816b0e12 0x257c34b86550d1a 0x69a09ec3810d2a)) (q (w 0x5ec02541998176 0x69e0f981a88097 0x9de0bf89e1031d 0x1be413cc13d0a81) (w 0x8cc36e86fb0016 0x129c37480490e06 0x66401283cb0dde 0x6840ee821f04ca))) (q (q (w 0x1bd4012827302ca 0x19e20cccac701ca 0x1edc30584150086 0x6a426881f302f6) (w 0x14a410f8aab0fd6 0x594139816d038a 0x129c1cf8043804a 0x9740d080bf02a6)) (q (w 0xf2c3e1838104e6 0x2a82140c02502ca 0x13a427587cd0176 0x27443e4813b0502) (w 0x5b405f852902a6 0x9740d081dd043e 0x594087870f04e6 0x8cc01e8199047a)))) (q (q (q (w 0x6120ccc025158e 0xf40cc86f3047a 0x3544694199958e 0x13ac02140d58fc6) (w 0x214c22488ad10ce 0xf2c4078381073e 0xf340d080bf0fee 0x940b28273021a)) (q (w 0x219411987230276 0x10e01281990dfe 0x10c086c29d1079 0x203a021c19910ca) (w 0x20bc01281e50dd6 0x4340cc84750086 0x1fda140c19910ca 0x96412e821f04ee))) (q (q (w 0x2ec23e814708e2 0x664432845302ca 0x87c06a4147804a 0x219c43288c104e6) (w 0x105420f8745004a 0x203c3fa81650002 0x4ec41788530502 0x1bfc43282330e46)) (q (w 0x6640f281470086 0x664432810d004a 0xf6426281a48087 0x4c42a8167079a) (w 0x26c02140d58086 0x25a204dc0d510d2 0x3560128273043e 0x10c04d816506ce)))))) (q (q (q (q (q (w 0x7742364043804a 0x87c4f0821c8137 0x6441a48259099e 0x43622980bb08fa) (w 0x7ac0828a9b01e9 0xfdc15681190542 0xa0c36e80bd014e 0x3b4015859f05c6)) (q (w 0x111420e837f0816 0x15242b8800b0aba 0x944db86df0dfe 0x11f40e1846e8057) (w 0x594021855d0176 0x2c13c40ed804a 0x3d41e486f481eb 0x1bbc11f81c70df2))) (q (q (w 0x1bec021855d0796 0x940b281e10dba 0x10c2ae810c81eb 0x1a32082c02502ca) (w 0x1bbc086c54103ce 0x1dc20586f507aa 0x3d437981050df2 0x1bfc0b281e10dba)) (q (w 0x1bba07ac0250086 0x1fb400b411987aa 0x16d4215831d0032 0x282424f862507fe) (w 0x50406186970dbe 0xf541758541042a 0xac437a81190b2a 0x78437c80770dba)))) (q (q (q (w 0x1240b281050de6 0x3d437d86ff0e06 0x2c02183a708ae 0x2842d64017804a) (w 0xc6200cc0990652 0x940f0407782d2 0x3d604c8a328187 0x1361a3804d064d)) (q (w 0x133a03bc02500ed 0x97c1a4821f13c2 0x2ec23e80ed0322 0x1dc021855d08a6) (w 0x20f205dc02502ca 0x10c1e487230816 0x5c11e81650186 0x6c415340ed804a))) (q (q (w 0xec12783730506 0xd44102860b02e2 0x10b4230874503fe 0x79c17583370c3a) (w 0x10c1d380ed105e 0x59403b88590016 0x214c0f2880f0892 0x9400b823d0176)) (q (w 0xa540cd81a08077 0xe144d1861d012e 0x1d1436b866f08c2 0x20f42ca82150282) (w 0x9440782eb0816 0x942ca8140820b 0x4ec36b883d028f 0x20bc06881050272))))) (q (q (q (q (w 0x1c8c01d886701da 0x2ec061844910a6 0x8f40f2880f02ca 0x5e0128043002e) (w 0xf243e4403b8dd2 0x1c3c02187c70816 0x3b601281650186 0x1940c6804d09cd)) (q (w 0xb5c25c80630956 0x59403b80430aba 0xcb4305404d804a 0x7fc0a3805b0fae) (w 0x1f34175870b0d8e 0x1f0c20587c90176 0x1a5c4808625009a 0x1c3c07685410d1a))) (q (q (w 0x59403b80430186 0xee01d8017004a 0x5c01d804d0491 0xec00b87d28077) (w 0x10d40f98006802f 0x5340a982550306 0x5c0b2836700ee 0xee48a8017804a)) (q (w 0x54c0d4817b031d 0x7140b081df00ca 0x9cc0b681dd02d2 0x940b284b90076) (w 0xee00b844507ce 0x64c0de818d0135 0xea021c02502ca 0x940ea403b847a)))) (q (q (q (w 0xd6c21d8746809b 0x6d447140638806 0x64c02181a680ef 0x92c0b6860f038a) (w 0x9425c8165014e 0x11140df835f0087 0x2201dc0170076 0x9404a83a3009a)) (q (w 0x20840218a7e8137 0x51201dc03b002e 0xec1f340bb826a 0xe3201dc445002e) (w 0x682076c0250392 0xd9c0128017005a 0x502016c02502ca 0xb040d24141804a))) (q (q (w 0x354021835a828b 0x9400b836702ca 0x94053414d8076 0x29c06a835a814f) (w 0x5c1b38165005a 0x102c38f40d5804a 0xec0a680d482c3 0x3840fb835a8077)) (q (w 0x8143a340d5804a 0x902070c0250db2 0x940b6414d804a 0x5be012816e82db) (w 0x6820c1c0250335 0x9405e418d804a 0x2de01280b6817b 0x5a205fc025017d))))))) (q (q (q (q (q (q (w 0x940ac4169804a 0x63e01281c482b3 0x7320adc02502b5 0x941394191804a) (w 0x66601284348327 0x2520cdc02503b9 0x940f74095804a 0x6f601281f48343)) (q (w 0x8320e1c02503ed 0x9410741c5804a 0x7260128210838f 0x87a0e6c0250431) (w 0x9440641d5804a 0x786012822083bb 0x98a0f2c0250449 0x9411341ef804a))) (q (q (w 0x7de012825283eb 0x4220efc02503bd 0x9410a4109804a 0x83e0128232841b) (w 0x28a108c02504b9 0x9413240a3804a 0x866012826e842b 0x120d8c0250361)) (q (w 0x941024005804a 0x876012826a840b 0x1b2074c02501d1 0x94149406d804a) (w 0x5960128164843f 0xe6a110c02506d9 0x940b14225804a 0x57e012815e82c7)))) (q (q (q (w 0x41a111c0250445 0x940034107804a 0x89e0128270800f 0x21a119c02505fd) (w 0x941524087804a 0x96012824a847f 0x5b410e852f0215 0x29c0b74241831a)) (q (w 0x93e01d86f48497 0x302129c3d31079 0x5c02184b903be 0xb411e883c8183) (w 0x6340b681690182 0xec0b281930336 0x30601d883f049e 0x94c0efc23d049d))) (q (q (w 0x29c483424f8076 0x93c0ef883d005a 0x30400b803b102e 0x30600b83de805b) (w 0x205c0608043120d 0xb401d80b10afe 0x2c606c802d802e 0xada060c3cf0059)) (q (w 0xa0c05383711412 0x223c4af8889069e 0x15043b5868d0d2a 0x5c2be86f909d6) (w 0xf4437f80c10162 0xf3c11940d9805a 0x5c058855d01b2 0x36611e80b1805a))))) (q (q (q (q (w 0xf4406c832510c9 0x11342d041df805a 0xba43f780b9062e 0x1acc336891f06ee) (w 0x120a05cc6b512be 0xa9c00180df03f2 0x277c127c0a7004a 0xa0c14684150e8a)) (q (w 0x15242758577097e 0x214c00b882103be 0x94e06c802d07a2 0x9564d882a10775) (w 0xeb40d180fd0b61 0x2d42de801e81fb 0x3f41cc83a9025a 0x5cc12a819702b6))) (q (q (w 0x177c31680c9046e 0x104404e85bf0bd6 0x231c350840d0652 0xb84151823e803f) (w 0x10ec06f824f049a 0x75401283d1086e 0x594053816d0a5e 0x1d14146801e813b)) (q (w 0x29c0b68203013a 0x257c0ba84110e46 0x18141fd891f0cda 0x1acc35a86b70172) (w 0x152412986b90d62 0x203c275844903be 0x364410885910a6 0x2c00b84570182)))) (q (q (q (w 0x2c401683d102ca 0x77c2ae8232803f 0xb400b801f079e 0x2760b38864803f) (w 0x1bc2058c37707d1 0xf4441040b9802e 0x20041ed88208183 0x5141c940d9802e)) (q (w 0x110c41740fd8afe 0x1bcc11e882e825b 0x1bfc01180b882b7 0x10c1e240b982b6) (w 0x8f406c880f01fa 0x9f2021c0170172 0xf6c05cc1f50b3a 0x10c07ec36701b3))) (q (q (w 0x7c016801702ca 0x2084086881a8087 0x181c0a6410d8892 0xcdc212840d0c5a) (w 0x15241ca84b70016 0x434011885910a6 0xc942bf830f0466 0x7c0ad80170086)) (q (w 0x5c40e0414d805a 0x1cac0ff82d5004a 0x53406884610426 0x214c17581e70c3a) (w 0x8cc224810d0046 0x5c0ad83250afe 0x594021830f003e 0xd9c05c401f805a)))))) (q (q (q (q (q (w 0x10c1878165003e 0x208200fc017005a 0x4dc41e402580ba 0x17603c8adc8087) (w 0x27405cc2f713bd 0x10c02e8867064a 0x5c00f80250076 0x219c17b83c48087)) (q (w 0xedc01182c1107a 0xec00b80250086 0x364016401f803e 0x5c0b2801f06ce) (w 0x160c27e8416803f 0x53a016c41b0b0a 0x1f22021c4390536 0x17600f803b079e))) (q (q (w 0xa3c144842f04a9 0x152444484bf07f6 0x1f1400584850faa 0xec3e487cf002e) (w 0x366275801f0d42 0x64c0b685290399 0x36438784110faa 0xec3e480870f9a)) (q (w 0x1a34447868f02ca 0x9242a0869512be 0x36600f80170f8a 0x8ec058806108fd) (w 0xfec27583690586 0x1f543e684bf081a 0x257c06c80a3010e 0x1a3434a8901111e)))) (q (q (q (w 0x1743e182490a82 0x5941e887d3021e 0x1f3c00b87c50016 0xedc01d801f0f92) (w 0x1f240b280fc80bb 0x5c02e83630fa6 0x54a00bc01f0076 0xb8a00fc0b7017e)) (q (w 0xfba01dc4471172 0x23e44eb405d814e 0x17436f8423051a 0x1c040c781a903e6) (w 0x83c374815f02de 0x5c05e80c3014e 0x5c0c983aa80c3 0x7e40af860a810f))) (q (q (w 0xf2c54886ee8163 0x1b7436f84230262 0x57447140b780c2 0x102435687e70356) (w 0xa9c14183f30702 0xb8c17786bb03fe 0x223c0c986fb0016 0x150434b86550d1a)) (q (w 0x3f60b1818c81b3 0x84410a810d82a6 0x105408586f88263 0x1bbc2a080d9027a) (w 0x1ba405b83cb06a6 0x2c38081930262 0x18436e839f0df6 0x18436e840b002e))))) (q (q (q (q (w 0x8f421940618de2 0x2de256820f0796 0x113c3a5835d05e9 0x54c05f80fc81b3) (w 0x4c611e806081fb 0x1f340b584eb02ed 0x24043e580310216 0x71a09bc0170d1a)) (q (w 0x179c09b8153017e 0x1a5c20a8655033a 0x4ec1f68a910702 0x84438787c30e26) (w 0x1f540c9820f0796 0x2dc09887cb0f9e 0x5c030839f0016 0x2fe0ea8106816f))) (q (q (w 0xae2086c21d0219 0x1b1a05bc061016e 0xa0c32a83710706 0x1c4c1f68a410d2e) (w 0x108c05383cb0f86 0x8f43e5872f0e1e 0xbb2098c40b002e 0x15c42ae81310912)) (q (w 0x1f0c15f83ec8263 0x8f43e587cf0796 0xae400b800b0262 0x92a030c061016e) (w 0x84407e40b7817a 0x186030812a81fb 0x13a427581d90df1 0x13d43be86be8263)))) (q (q (q (w 0x28b40f08220826f 0x4dc37c817f0966 0x4c40b8823701ae 0x25d4274851105a2) (w 0x223c47787e70af2 0x1a3430286611202 0x2c2a086990d1e 0xa3421186fb0dee)) (q (w 0x5c36e80a7061e 0x35e202801711f2 0x223c0c983210af1 0x1a3c34687010cc2) (w 0x1bbc2a084030596 0x108c14680d706a6 0xa4206bc0170dee 0x1b7437d86f70016))) (q (q (w 0x1c0424488f9002e 0x172098c0170ae2 0x125c0f581710162 0x1aec27583870a1a) (w 0xe8c02680650012 0x1db400b86f7012a 0x240406b86df0df2 0x150434a895f0d1a)) (q (w 0x13a44b8806a8013 0x434259830102fe 0x26c03286bb070e 0x243b68193012a) (w 0x1b7c2a0869512be 0x1b7c09888f901ae 0x2600b806101ae 0xd642758505117d)))))))) (q (q (q (q (q (q (q (w 0x171430c8381006a 0xfd42008321022e 0x223c312895f0326 0x1a5c34a87010cc2) (w 0xb2c201868f0d1a 0x241a986ef0a82 0x2c03086f70df6 0x69c0354009802e)) (q (w 0x194086817f0162 0x12cc0c98095009a 0x2611e8008806b 0x1f340ff84b30915) (w 0x265c23d80d90d8e 0x1a5c480888f0caa 0x1b2415980310d1a 0x1f3c1878065021a))) (q (q (w 0x108c3e5800b0326 0x6fa06bc01703ee 0x35c4be4117874e 0x29843978135022e) (w 0xafc15940d78dd2 0x15c43ea84890e1e 0x45e00b87cb0016 0xc409f840101b1)) (q (w 0xd408686c70f9a 0x1ba43e780950136 0x240436481930016 0x1a5c32a868d111e) (w 0xd7c00b87cb0566 0x35c08b81bf0152 0x1841d380090f9e 0x243e484410013)))) (q (q (q (w 0x243e3827b0013 0x46c0b181488013 0x2f406183cb0342 0x48c07c84031042) (w 0x29c37f81350192 0x10ec3a24061802e 0x15c42cf878100c2 0x20bc3e9883d10ca)) (q (w 0x7fc02040618012 0x3bc23d83730dae 0x74c22c40418dfe 0x8dc09286ad11e2) (w 0x193430285d7111e 0x32414680410cb2 0xc437f88590fea 0x12542758a848083))) (q (q (w 0xd422388530ca6 0xd34020874500de 0x2084424856d09a2 0x7dc086820f0fa6) (w 0x5c2a385150326 0x1d1404d86d68083 0x26e37f8135027e 0x37c241815f017d)) (q (w 0x10420a84230e8a 0x7dc08680030136 0x83c41e83e70326 0x1060308009105e) (w 0xdcc36b81ff0109 0x494077847b00ea 0x1ae435b85d70caa 0x1bfc064828d0af2))))) (q (q (q (q (w 0xd445d885280eb 0x26c03a874500de 0x43400187d3091e 0x20f41f3819303ee) (w 0x41c25e4035841e 0x57c0ea80070482 0x13406f807f0906 0xd420a84230e8a)) (q (w 0x20f408680030082 0x7dc0c98009105e 0x66a01ac01700c2 0x1984447844d01a6) (w 0x14f4184817f0922 0x13cc429864f0c9a 0x3bc049803b09d2 0x76c1c082510176))) (q (q (w 0x1f4c14683cb101e 0x21243fa857101fa 0x1bfc391813b0326 0x5c41e87450846) (w 0x13620288208083 0x106391883d0082 0x117427984f100ed 0x15b416484d10f6e)) (q (w 0x151c288854d0642 0x194c4af864f0cc2 0x12c2037c381088e 0x1244110822d012e) (w 0x14f418484a902fe 0x22ec2ba885309d2 0x1744447806f0af2 0x111c01d86590c9a)))) (q (q (q (w 0x4ec42488590fea 0x3f41e5880f0702 0xc4c07b406f802e 0x174448080c50e96) (w 0x1a0433a809714aa 0x141c51782c9059e 0x15b42688a6f066a 0x13ac22783810a8e)) (q (w 0x8fc1e34077802e 0x90c28f807f0052 0x64c26881b70ada 0x27da014c10b01be) (w 0x91c33a89010456 0x1dc0dd80290a0e 0x1084085885309d6 0xe0403784150832))) (q (q (w 0xf2c001880f03b6 0x21643fa839f01fa 0x1bfc09d81931092 0x10402680170fa6) (w 0x1c8c030882f107a 0x1f2a004c009006a 0x57c0404029802e 0x29c04a805d00b6)) (q (w 0xf34400403583fe 0x120a020c8110806 0x108406f88e30356 0x1cdc14383f7082a) (w 0x6ec1238a75080e 0x1bc440e80030176 0x5c40c84d30a92 0x2c41187c50296)))))) (q (q (q (q (q (w 0x1360a187008007 0x73a030c01702ad 0x19fc3f084ef1492 0x10642108901111e) (w 0x16f4490861d0c4a 0x135c09486d900b2 0x1d1c19a803509aa 0x113c20182cb10ba)) (q (w 0x13ac1c080bb00c2 0x13418a800b06de 0x12bc1c083cd0006 0x29c0f2810d0082) (w 0x241e9853f0026 0xf340044003802e 0x1f22001c00306b6 0x22240088a37050a))) (q (q (w 0xcd40d68463097e 0xfec33b86b1001e 0xf3440b80e90596 0x134c2758549068a) (w 0x59c4028499089e 0x20d43f28839106e 0x241e980130006 0x64c0974003802e)) (q (w 0x25942de40118b32 0x240088002806b 0x69420180268007 0x19844ad80c28023) (w 0x141c20586770e32 0x100c40a80110702 0x209c24a84eb09a6 0xc0d2812d1052)))) (q (q (q (w 0xe00b80090a7e 0x2192004c1fd0dfd 0x6143e940118a42 0x1740af818c804f) (w 0x212a020c0a7043a 0x13600b88490316 0x238c133848d0165 0x28541fb8245080e)) (q (w 0x220444781d70986 0x28fc4eb876b0d42 0xacc250868f0d1a 0x15242ae841d116e) (w 0x1863e9801709a6 0xd2a037c6eb0f99 0xe9c4514077892a 0x27dc1ee8aba8103))) (q (q (w 0xc844c686b30cda 0x197c24a84eb083a 0xb4c07b4085840e 0x184c0ff80850036) (w 0x1024046862d0dae 0x203c2e4864d0c1e 0x1bac24a84b5040e 0x64c07e83a7083a)) (q (w 0x3441fc88590fea 0xf410787230276 0xcac2aa80868037 0x1ac058878900fe) (w 0x15c4259860f0602 0xb3c462408582fe 0x247c14f83bf0066 0x193432886611102))))) (q (q (q (q (w 0xe040ed84470c9e 0x6c4298085101e 0x64c07e841d01a2 0x83c391813b10b2) (w 0x440138017007a 0xc1db8009009a 0xce437580808013 0xedc2b880208037)) (q (w 0x13c0f181088043 0x5c4172860b0552 0x1dc0ff805b01c6 0x201c365811f059a) (w 0x3f410883d9038a 0x23401081930b32 0xedc37582070c9a 0x5c00d80d1083a))) (q (q (w 0xa2c019822e8043 0x243c48f829f077e 0x193432886611102 0x9a4223803b0c9e) (w 0xfe440484930702 0x1c7c37283d912d2 0x64c2cc820f0fb6 0x8442a8843109e)) (q (w 0x4c20e800b01a2 0x1f0a010c0170036 0x84013c06f07b2 0x2600180090026) (w 0x223c4af802b0dd1 0xacc250868d0d2a 0x8600b86ff0dee 0x1d14032813500e9)))) (q (q (q (w 0x1c8c053848903ca 0x10742b8823d0816 0x2401085490aba 0xc1db83e50006) (w 0xa603080288057 0x2400180210056 0x1bac1ec88068043 0xae00b80131086)) (q (w 0xe1c18881af07e1 0x12540dd8a750c82 0x1c8438f803b80be 0x134c0058549083a) (w 0x13e10380fe809b 0xe0444288b901dd 0x17402788090e7e 0x57c0c783d900fe))) (q (q (w 0x13406180b702aa 0x4c01584d30816 0x9a00dc01b01a2 0x24010801b0026) (w 0x12942bf40098006 0x6e16086f1076e 0x1f6c11a83fd12d1 0x20840a585990dd6)) (q (w 0xb042bf81930036 0x6e0048003076e 0xa4067823d1041 0xc004801b00d2) (w 0x9e00b81328043 0x33c40e803b1035 0x134c2a4841d0016 0x8400982fb004e))))))) (q (q (q (q (q (q (w 0x2600180090036 0xca423487630b59 0xd0c0188625126a 0x3f421484250ce2) (w 0x201419b801505d6 0x13ac24a819307b2 0x20f40098837089e 0x1bd441a8181107e)) (q (w 0x2441c87e50006 0x242204015802e 0x255200dc0090f92 0xc7c4fb88890772) (w 0x1524480888f006e 0x1254275844f002a 0x6c41e8013106e 0x2437a80d1106a))) (q (q (w 0xcea010c0170006 0x554061871b07fe 0x28543c780af068a 0x8434f865f0cea) (w 0x152441c87e50376 0x5400184c909a6 0x20dc24a84eb089e 0x20d400d883d0026)) (q (w 0x243e480170012 0x6e2508088802b 0xb042a4839506c1 0x20dc24a84eb089e) (w 0x205c00d883d0026 0x2441a8003002a 0x2bc0794021802e 0x6ec010865f0cea)))) (q (q (q (w 0xe5441c87e508ee 0x13ac22782c10a92 0x20f40098837092a 0xc00a88170036) (w 0x1f2400b8009106a 0x5c37b40038012 0x42004c0170156 0x14bc0de40118472)) (q (w 0x6e22886fe802b 0x5c0538015016d 0x17042ed8158802b 0x9e1e780028043) (w 0xa607483c90f89 0x2122015c32f0005 0xa01bc01707a2 0x1c2412a403b8792))) (q (q (w 0x3c33b86b10d4e 0xb2c07483fb0cca 0x304013880f06b2 0x13ac24a81bb0076) (w 0x216401b84d30a92 0x1f2026c00307a2 0xa0c21b80dd0356 0x21cc1718745061a)) (q (w 0x216400188751196 0x7600e8020809f 0x39411e80a30fa9 0xf4425d40218006) (w 0x1a4202dc0030042 0x1bbc01d86f101d2 0x128402d823d004e 0xa434740618012))))) (q (q (q (q (w 0x18401387c31526 0xa602d80030012 0xfe0bc8055007d 0xe409080f10749) (w 0x199c18d863b05f2 0x82c22d8101016a 0x8dc28c851b0412 0x13c21880c9007e)) (q (w 0x1b42e986490506 0x179430b80a706e2 0x118c36b83290b8a 0x10341fd88510e46) (w 0x19dc358800f0b7a 0x104430085d50c3e 0x76c06080e90596 0x134013880f0076))) (q (q (w 0x2c1e888590fa6 0xa401b802b09a6 0xc222805b0a92 0x9e13f800f802e) (w 0x9c417809f0259 0x1114007882900ce 0x27e2007c0170006 0x52013c00f09e2)) (q (w 0xafc36e801587aa 0xc01186fb0de2 0x8e0058021001e 0xa600781130221) (w 0x1c3a011c0230a81 0x8f42a082bf002a 0x128400580210006 0x2425080230012)))) (q (q (q (w 0x1f3c11e86fa8043 0x84041801a8047 0x14fc00783b70046 0x861eb80028037) (w 0xb0425d83d703e1 0x6c0078003088a 0x6b400e81948047 0xcfc114401d89d6)) (q (w 0x7ac1538283048e 0x95c12d8261003a 0x132426988590016 0x212424a81bb001e) (w 0x6c3e980230a92 0x11e42fe401d802e 0x1a7c35282311202 0x2854225805f0cd2))) (q (q (w 0x13ac24a844f003a 0x21243e98549001e 0x7600b80230036 0xe1425884e9071d) (w 0x25c40784910dae 0x754032804706a2 0x57c058818d0336 0x85a015c17f0036)) (q (w 0xc04172880f0cde 0x6c36b817f0722 0x28944c48574806f 0x19dc33a8661111e) (w 0x13a44a985090516 0x25c0aa8189006e 0x63c09c816f02da 0x7ac0ff807f0dae)))))) (q (q (q (q (q (w 0x152401583f3054e 0x134c00780d110b2 0xde00b801b1092 0x128c01cc3d5101d) (w 0x8443a280370077 0xa412d826101fa 0x1bfc011800b04ae 0x7442988490fa6)) (q (w 0x6c00180150e46 0xac1f94029802e 0x1c8c07e8211054e 0xae00d8003002a) (w 0x14c16482cf01e9 0x203c33789e90962 0x7a403d86d707aa 0x21cc01384e9084a))) (q (q (w 0x2164007800311a2 0x5c0be801b1092 0xde1ea8002804f 0xa7c03d80a10961) (w 0x2164274857303d2 0x3c00d880f1092 0x2441a8403f802e 0xe1436b81b100f6)) (q (w 0x15d4283841506e6 0x9c01b880f007e 0x60c0be829701ce 0x134c2a4802b0332) (w 0xc00a87231092 0xe2013c0170036 0x7fc28786d7070a 0x134c001802703d6)))) (q (q (q (w 0xec00b801b1092 0x19144af89b70e8a 0x1744440888f123e 0x1aac34f86a50d4e) (w 0x744298029142a 0x2c00180150e46 0x1bfc06888490046 0x5c00d800f0fa6)) (q (w 0xa0c0f7844a802b 0x29c02e82a70356 0x6540aa80ec803b 0x11dc00e81eb00fe) (w 0x13ac24a844f0376 0x7601184d30a92 0x57c00384b307c5 0xedc02e8041033e))) (q (q (w 0x61c42d4007801e 0x140c07685250312 0x7cc03f82a3000a 0x11400e8853000e) (w 0x9d420882d5014e 0x212400a8821072a 0xedc2b888590fa6 0x5c011801b001e)) (q (w 0xb6c106873c800b 0x1e00b800f100e 0x1a00ac0210009 0x10ec39f400782a2) (w 0x206c20883e10e3e 0xc1ed859d000e 0x1e0098023001e 0x1c3e5809f0f99))))) (q (q (q (q (w 0x8c0028013002a 0x1c0a001c0170006 0x1600186f30092 0x341f580fb0f1d) (w 0x2684433400789a6 0x12007c0030e06 0x16001810f047a 0x19cc0aa841f1135)) (q (w 0x30c33088810dbe 0xac4347868d0446 0x1ba447c82b309a6 0x12401e85210dee) (w 0x1e2c5684015802e 0x30c05e852f02aa 0x9b400dc4a1016e 0x24159868f0cc2))) (q (q (w 0x1401e8521002a 0xc012800f0092 0x760e18864802b 0x24040034021801e) (w 0x193c32688530cc2 0x1b5c03581fb0966 0x6a41fb837102f6 0x101c032807f0836)) (q (w 0x5a40c780fd02be 0x2dc05380c30e8a 0x8442c800f0446 0x5c4248025101e) (w 0x20bc01087810006 0x9400a880f0796 0x57c1d040078006 0x29c06185290043)))) (q (q (q (w 0x1cc08e4023816e 0x57c20d83710342 0x3c05380c3017a 0x1c8c205801c804f) (w 0x541f2800f004e 0x942228007061e 0x288400d40078006 0x148441a82df0a82)) (q (w 0x3c0248ab105ee 0x1c0954015802e 0x9e11e81188037 0x6c01383d50f85) (w 0x152a00dc003004a 0x10ac3b9402784b6 0x1b7c339802711c6 0x7b427480cb07fe))) (q (q (w 0x19ec20985070ea6 0x1b740a386bb1412 0x2c37d86e90dea 0x1a3c3508661061e) (w 0x1a544af868d1102 0x129c2a0800909a6 0x121c1de4029800a 0xa6c0658307055e)) (q (w 0xb9c232402b8872 0x141c3a981ed05d6 0x1b1c1c2867b0e16 0x1c3c3e48027028e) (w 0x242698029047a 0x1984350862512be 0x150434786970d2a 0x129c00a8011000a))))))))) (q (q (q (q (q (q (w 0x9400780490036 0x92002c003000e 0x14003883d0072 0x1abc08240098006) (w 0x134c17584610c3e 0x76c18781391092 0x3da008c0170dae 0x22044a681030032)) (q (w 0x189c30e85170ba2 0x16409c85bd08b6 0xe742d2401581a2 0xb9c311833d0416) (w 0x12c44d185c90b9a 0xc3c09c884910b2 0x5c06886d700b2 0x45409382268033))) (q (q (w 0x60c016401b812e 0xc406d80fd082a 0xca430e85ad1102 0x1182013c539067a) (w 0x10ac173829f1106 0xb3c00c8099004e 0x134c42c83ff002a 0x1641c281db061e)) (q (w 0x1bfc068801110a6 0x21242098661001e 0x1d1200ac0170dae 0x3c41e85950056) (w 0xb2417380268033 0x1c2c21380990142 0x187c31f80f70b7a 0x14e400c80150b96)))) (q (q (q (w 0x20bc068801110a6 0x76c1c280590792 0x1b5c39181390012 0x16540a384bb05ee) (w 0x212437f87d3107a 0x2c003800510b2 0xc00b8025001e 0xe9c03c801c800b)) (q (w 0x20f4201800f000a 0x1400783a700f2 0x1c05c84ba800f 0x3c00283a700f2) (w 0xff455f808e800b 0x20ca003c003000a 0x2afc1e980070666 0x2104001800507fa))) (q (q (w 0xc00283fd157e 0x5b429481c8800f 0x1445888690326 0x1c9c2058003014a) (w 0xc41280a50186 0x64c458812e8013 0x14004840310d2 0x8a004c0031082)) (q (w 0x164c29980b7031e 0x63c010400f800a 0x14cc0b7818d044a 0x1d0a008c0050b26) (w 0x2afc24982010d86 0x31c41a4015800a 0x2400781c31096 0x6cc4024019802e))))) (q (q (q (q (w 0x2400781c3000e 0x77400782b0803b 0x5c405840218006 0x38415482bb0836) (w 0x87c028805900fe 0x4404b83b11346 0x124c2c9853308aa 0x4c42a82eb157e)) (q (w 0x141e6883101a2 0x3c0e187250276 0xc2c3bc4023802e 0x187c30e86611102) (w 0x86416281550bfe 0x1455f8493076a 0x268a012c52705d6 0x25c00f81910096))) (q (q (w 0x7cc0028abf0926 0xa6400a80250332 0x113c09d80230332 0x215439282eb01a2) (w 0xf3400987d51062 0xe0400781c3000a 0x2400c801d0042 0x1af40e88024802b)) (q (w 0x10543828205019a 0x124c2c98001153e 0xe040078005157e 0x6e4002400185d6) (w 0x6205800f0002 0xbc00080d10435 0x3c00283cd0016 0x4c00a81610042)))) (q (q (q (w 0x64004800f000a 0x6c30f4001803a 0x5602c870b1346 0x5400dc1410da1) (w 0x124c2c980ad058a 0x344007871b157e 0x209c175844f0dea 0x134c0098837079a)) (q (w 0x70c002853f013a 0xe1400d40158012 0x240028593002a 0x164c09c801a802b) (w 0x5437a80050012 0x7400087c90e36 0x6004800f0032 0xd6a007c1c30011))) (q (q (w 0xc00285930766 0xcc0da8158802b 0x188c4af85e10f1e 0x172c2e680710cc2) (w 0x25c4d180f705d2 0x29c0a0801108ce 0x2afc249859301aa 0x2074009881b0016)) (q (w 0x4d4411881909a6 0xe0400780150192 0x205c00383df1002 0x1f1400286f10012) (w 0x600b80030002 0x1c40284031021 0x772003c001001e 0x2e00180010806)))))) (q (q (q (q (w 0x5c000800f02ad 0x1644b58a3a802b 0x32400886d9012e 0x18c0538141026a) (w 0x2afc249859301aa 0x2c1d3800f000a 0x400380150596 0x100c3ea80030012)) (q (w 0x6a005c001001e 0x3433386250b7a 0x20dc37a809d0596 0x3c003800b106a) (w 0x2afc2c984930002 0x1429f80130012 0x84c38a4001802e 0x200c1eb82f71002))) (q (q (w 0x41ed83d11026 0x1bc2003c003000a 0xf5c37486730116 0x1bdc37983390086) (w 0x1400083d10e06 0x260018017000e 0x1400083d71049 0x55410c400b8006)) (q (w 0x25c33087310f1e 0xc744d1861f0c3a 0x4e41c282eb09a6 0x206440a80570e2e) (w 0x119c36681cb1036 0x51c02183d705ee 0x4c257800b0a66 0x42ce83db07a2)))) (q (q (q (w 0x5c0048007000a 0x344075865e8017 0xbac045845f1356 0x20cc36084d3089e) (w 0xf6c3fe884d10ae 0x2c0a2855d0012 0x1c257800107a2 0xc00b80050026)) (q (w 0x2c55e81448007 0x1400083d105ee 0x1b3a007c0170006 0x514045800d006a) (w 0x72c0a38013095e 0x1400083d10086 0x3c16580090006 0x3600b800b000e))) (q (q (w 0x1b4c39f88c30e3d 0x3c165800d13ba 0x51c02182f70396 0x2400583a70006) (w 0x4c00083d1000e 0xa 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h44 h46 h56 h58 h59 h64 h76 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1231 u120 120),(R u46 Z2340 46),Z3574⟩,⟨(R Z400 u80 80),Z1546,Z2630,Z3832⟩,⟨(R Z643 u5 5),Z1801,(R Z2856 u120 120),(R Z3938 u76 76)⟩,⟨Z981,(R u56 Z2028 56),Z3259,Z4015⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1337 u92 92) u122 122),Z2390,Z3654⟩,⟨Z470,(R u96 Z1634 96),(R u56 Z2658 56),Z3874⟩,⟨Z745,(R u108 Z1846 108),(R u121 Z2936 121),Z3955⟩,⟨(R u85 Z1066 85),(R u121 Z2100 121),Z3317,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2430,Z3719⟩,⟨(R Z507 u76 76),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R Z798 u32 32),(R u46 (R u37 Z1910 37) 46),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3975⟩,⟨(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3401,(R Z4052 u91 91)⟩⟩,⟨⟨⟨Z179,Z4160,Z179,Z179⟩,Z1520,(R Z2566 u58 58),Z3776⟩,⟨(R (R Z559 u76 76) u91 91),Z1761,Z2796,(R Z3920 u76 76)⟩,⟨Z922,Z1983,(R u46 Z3178 46),Z3996⟩,⟨(R u85 Z1168 85),(R u108 (R Z2272 u76 76) 108),Z3496,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R u46 Z2344 46),Z3598⟩,⟨(R u1 Z408 1),Z1569,Z2642,Z3840⟩,⟨Z650,Z1811,(R (R u56 Z2881 56) u64 64),Z3942⟩,⟨Z1028,Z2044,Z3263,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4125,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1344 28),Z2399,Z3661⟩,⟨Z475,(R u96 (R Z1654 u92 92) 96),Z2675,Z3878⟩,⟨(R Z774 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3962⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u46 Z2122 46),Z3322,Z4038⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1462 21),(R u108 Z2467 108),Z3752⟩,⟨Z518,Z1724,(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),(R u57 Z3106 57),Z3980⟩,⟨Z1129,(R u108 Z2250 108),Z3432,(R Z4056 u91 91)⟩⟩,⟨⟨⟨Z259,Z4167,Z259,Z259⟩,(R u96 Z1530 96),Z2586,Z3784⟩,⟨Z567,Z1771,Z2806,(R (R Z3924 u76 76) u91 91)⟩,⟨Z927,(R u101 Z1995 101),(R Z3206 u122 122),Z4000⟩,⟨Z1180,(R u46 (R u37 Z2278 37) 46),Z3506,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1271 121),(R u46 Z2348 46),Z3613⟩,⟨(R u65 Z443 65),(R Z1574 u32 32),Z2646,Z3860⟩,⟨(R u46 Z681 46),Z1819,(R u57 Z2923 57),Z3947⟩,⟨(R Z1040 u92 92),(R Z2063 u120 120),Z3296,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1352,Z2404,Z3670⟩,⟨Z481,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2682,Z3882⟩,⟨Z781,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),Z3967⟩,⟨(R u21 Z1080 21),(R u108 Z2147 108),Z3330,Z4042⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u85 Z1487 85),Z2511,Z3760⟩,⟨Z522,Z1729,Z2753,Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),(R u121 Z3132 121),Z3984⟩,⟨(R u21 Z1140 21),(R u108 Z2255 108),Z3439,(R Z4060 u91 91)⟩⟩,⟨⟨Z288,(R u96 Z1538 96),(R Z2592 u122 122),Z3791⟩,⟨(R u28 Z577 28),Z1782,(R u56 Z2814 56),(R Z3929 u76 76)⟩,⟨Z936,Z2009,Z3211,Z4004⟩,⟨(R (R Z1203 u20 20) u32 32),(R u101 Z2322 101),Z3525,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1313 u58 58),Z2385,Z3644⟩,⟨Z460,(R u96 Z1588 96),Z2650,Z3864⟩,⟨(R (R Z720 u80 80) u110 110),(R Z1840 u44 44),(R u57 Z2927 57),Z3951⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R u96 Z3303 96),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u28 Z1397 28),Z2418,Z3712⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),Z2689,Z3886⟩,⟨Z788,(R u101 Z1898 101),(R u121 Z3036 121),Z3971⟩,⟨Z1102,Z2181,Z3339,Z4047⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,Z1507,Z2547,Z3764⟩,⟨Z531,Z1754,(R u56 Z2767 56),Z3916⟩,⟨(R Z904 u20 20),(R u37 Z1970 37),(R u121 Z3144 121),Z3992⟩,⟨(R u85 Z1156 85),(R u108 Z2263 108),Z3475,Z4079⟩⟩,⟨⟨Z333,(R u96 Z1542 96),(R Z2615 u59 59),Z3828⟩,⟨Z618,Z1791,Z2832,(R Z3933 u76 76)⟩,⟨(R Z959 u20 20),(R u56 Z2019 56),(R (R Z3234 u59 59) u64 64),Z4011⟩,⟨(R u96 Z1219 96),(R u46 Z2333 46),Z3547,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,(R u46 Z2341 46),Z3578⟩,⟨(R Z403 u80 80),Z1553,Z2636,Z3833⟩,⟨Z645,Z1808,(R u56 Z2862 56),(R Z3939 u76 76)⟩,⟨(R Z983 u91 91),Z2029,Z3260,Z4016⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1338 u92 92) u122 122),Z2392,Z3656⟩,⟨Z472,(R u96 Z1641 96),(R u56 Z2659 56),Z3875⟩,⟨Z747,(R u108 Z1853 108),(R u121 Z2938 121),Z3958⟩,⟨(R u85 Z1068 85),(R u121 Z2102 121),Z3318,(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1447,Z2432,Z3721⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3900 u20 20)⟩,⟨Z830,(R u37 Z1911 37),(R u108 Z3095 108),Z3976⟩,⟨(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3408,(R Z4053 u91 91)⟩⟩,⟨⟨⟨Z180,Z4161,Z180,Z180⟩,(R Z1521 u32 32),(R Z2567 u58 58),Z3778⟩,⟨(R (R Z561 u76 76) u91 91),Z1763,Z2797,(R Z3921 u76 76)⟩,⟨Z923,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64),Z3997⟩,⟨(R u85 Z1169 85),(R u108 (R Z2273 u76 76) 108),Z3500,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1251 57),(R u46 Z2345 46),Z3609⟩,⟨Z429,Z1571,Z2643,Z3854⟩,⟨Z656,Z1813,(R (R u56 Z2883 56) u64 64),(R Z3943 u20 20)⟩,⟨(R Z1036 u92 92),Z2050,Z3291,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1346 28),Z2400,Z3663⟩,⟨Z478,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2676,Z3879⟩,⟨(R Z775 u80 80),(R u101 Z1889 101),(R u121 Z2942 121),(R Z3963 u20 20)⟩,⟨Z1076,(R u46 Z2135 46),Z3325,Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1475 85),(R (R Z2485 u80 80) u110 110),Z3756⟩,⟨Z519,Z1726,(R u101 (R u85 Z2742 85) 101),Z3906⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R u57 Z3112 57),(R Z3981 u20 20)⟩,⟨(R u21 Z1130 21),(R u108 Z2251 108),Z3433,(R Z4057 u91 91)⟩⟩,⟨⟨(R Z271 u5 5),Z1532,(R Z2588 u122 122),Z3786⟩,⟨Z570,Z1773,(R u56 Z2811 56),(R Z3926 u76 76)⟩,⟨Z929,(R u101 Z1996 101),(R (R Z3207 u110 110) u122 122),Z4001⟩,⟨Z1182,(R u46 (R u37 Z2281 37) 46),Z3517,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),(R u46 Z2349 46),Z3620⟩,⟨(R u65 Z449 65),(R u96 Z1582 96),Z2647,Z3861⟩,⟨(R u46 Z687 46),Z1822,(R u57 Z2924 57),Z3948⟩,⟨(R Z1041 u92 92),Z2064,(R u96 Z3297 96),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1353,Z2406,Z3680⟩,⟨Z491,Z1659,Z2683,Z3883⟩,⟨Z782,(R u101 Z1894 101),(R u121 Z3026 121),Z3968⟩,⟨(R u21 Z1081 21),(R u108 Z2158 108),Z3333,Z4043⟩⟩,⟨⟨⟨Z148,Z4151,Z148,Z148⟩,(R u85 Z1493 85),(R u121 Z2516 121),Z3761⟩,⟨Z525,Z1734,(R u56 Z2764 56),Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),(R u121 Z3137 121),(R Z3985 u91 91)⟩,⟨(R u21 Z1141 21),(R u108 Z2257 108),Z3449,(R Z4062 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1539 96),(R Z2593 u122 122),Z3825⟩,⟨(R u28 Z579 28),Z1785,(R u56 Z2815 56),(R Z3930 u76 76)⟩,⟨Z954,Z2011,Z3231,Z4006⟩,⟨(R u96 Z1213 96),(R Z2325 u110 110),Z3531,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1322,Z2387,Z3645⟩,⟨Z462,(R u96 Z1589 96),(R u56 Z2652 56),Z3866⟩,⟨(R Z722 u110 110),(R Z1842 u44 44),(R u57 Z2928 57),Z3952⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R u96 Z3306 96),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1398 28),Z2421,Z3713⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),Z2693,(R Z3895 u76 76)⟩,⟨Z790,(R u101 Z1901 101),(R u121 Z3037 121),Z3972⟩,⟨(R u85 Z1103 85),Z2185,Z3341,Z4048⟩⟩,⟨⟨⟨Z173,Z4157,Z173,Z173⟩,Z1510,(R Z2562 u58 58),Z3769⟩,⟨Z532,Z1755,(R u56 Z2768 56),Z3917⟩,⟨(R Z905 u20 20),(R u37 Z1971 37),Z3155,Z3993⟩,⟨(R u85 Z1157 85),(R u108 Z2266 108),Z3488,Z4080⟩⟩,⟨⟨Z334,Z1543,(R Z2616 u59 59),Z3829⟩,⟨Z619,Z1797,Z2849,(R Z3934 u76 76)⟩,⟨Z968,(R u56 Z2023 56),(R (R Z3236 u59 59) u64 64),Z4012⟩,⟨Z1220,(R u46 Z2335 46),Z3551,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),(R u46 Z2342 46),Z3579⟩,⟨(R Z404 u80 80),Z1565,Z2639,Z3835⟩,⟨Z647,Z1809,(R u56 Z2863 56),Z3940⟩,⟨(R Z988 u91 91),(R u56 Z2030 56),Z3261,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1339 u122 122),Z2394,Z3658⟩,⟨Z473,(R u96 Z1647 96),Z2661,Z3876⟩,⟨Z749,(R u108 Z1859 108),(R u121 Z2939 121),Z3959⟩,⟨(R u85 Z1069 85),(R u121 Z2106 121),Z3319,Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1449 21),Z2435,Z3722⟩,⟨Z515,Z1712,(R u37 (R u21 Z2719 21) 37),Z3901⟩,⟨(R u21 (R u1 Z836 1) 21),(R u46 (R u37 Z1913 37) 46),(R (R Z3100 u92 92) u122 122),Z3978⟩,⟨(R u85 Z1112 85),(R u108 Z2198 108),Z3410,(R Z4054 u91 91)⟩⟩,⟨⟨⟨Z183,Z4165,Z183,Z183⟩,(R u96 Z1527 96),Z2577,Z3780⟩,⟨(R (R Z562 u76 76) u91 91),Z1765,(R Z2802 u120 120),(R (R Z3922 u20 20) u76 76)⟩,⟨Z924,(R u101 Z1987 101),Z3199,Z3998⟩,⟨(R u85 Z1170 85),(R u108 (R Z2274 u76 76) 108),Z3501,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1256,(R u46 Z2346 46),Z3611⟩,⟨(R u65 Z437 65),Z1572,Z2644,Z3858⟩,⟨(R Z669 u69 69),Z1814,(R (R u56 Z2884 56) u64 64),Z3944⟩,⟨(R Z1037 u92 92),(R Z2058 u120 120),Z3293,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1347 28),Z2401,Z3665⟩,⟨Z479,(R u96 (R Z1656 u80 80) 96),Z2677,Z3880⟩,⟨Z776,(R u101 Z1890 101),(R u121 Z2943 121),Z3964⟩,⟨(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),Z3327,Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1481 85),Z2488,Z3758⟩,⟨Z520,Z1727,(R u101 (R u85 Z2745 85) 101),Z3907⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u57 Z3117 57),(R Z3982 u20 20)⟩,⟨(R u21 Z1131 21),(R u108 Z2252 108),Z3436,(R Z4058 u91 91)⟩⟩,⟨⟨Z284,Z1533,(R Z2589 u122 122),Z3787⟩,⟨(R u28 Z571 28),Z1774,(R u56 Z2812 56),(R Z3927 u76 76)⟩,⟨Z932,(R u101 Z1997 101),(R (R Z3209 u110 110) u122 122),Z4002⟩,⟨(R u56 Z1192 56),(R u101 Z2317 101),Z3519,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1288,Z2382,Z3632⟩,⟨Z455,(R u96 Z1583 96),(R u56 Z2648 56),Z3862⟩,⟨(R u46 Z690 46),Z1825,(R u57 Z2925 57),Z3949⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),(R u96 Z3300 96),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4133,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1358,Z2414,Z3707⟩,⟨Z492,(R u37 (R u1 Z1666 1) 37),Z2687,Z3884⟩,⟨Z784,(R u101 Z1895 101),(R u121 Z3027 121),Z3969⟩,⟨(R u21 Z1083 21),(R (R Z2168 u110 110) u122 122),Z3335,Z4044⟩⟩,⟨⟨⟨Z150,Z4152,Z150,Z150⟩,Z1496,Z2537,Z3762⟩,⟨Z528,Z1737,(R u56 Z2765 56),Z3913⟩,⟨Z883,(R u37 Z1961 37),(R u121 Z3138 121),(R Z3986 u91 91)⟩,⟨(R u21 Z1142 21),(R u108 Z2260 108),Z3462,(R Z4063 u91 91)⟩⟩,⟨⟨Z300,(R u96 Z1540 96),Z2594,Z3826⟩,⟨(R u28 Z582 28),Z1787,Z2823,(R Z3931 u76 76)⟩,⟨Z956,Z2016,(R (R Z3232 u59 59) u64 64),Z4007⟩,⟨Z1214,(R u46 Z2330 46),Z3545,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1331,Z2388,Z3652⟩,⟨Z463,Z1595,(R u56 Z2653 56),Z3868⟩,⟨(R (R Z723 u80 80) u110 110),(R Z1843 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩,⟨(R u85 Z1061 85),(R u57 Z2080 57),(R u96 Z3309 96),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1404 28),Z2426,Z3716⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R Z2694 u120 120),Z3896⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z3973⟩,⟨(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),Z3372,Z4049⟩⟩,⟨⟨⟨Z174,Z4158,Z174,Z174⟩,Z1518,(R Z2563 u58 58),Z3773⟩,⟨Z551,Z1758,Z2770,(R Z3918 u76 76)⟩,⟨(R Z906 u20 20),(R u37 Z1972 37),Z3158,Z3994⟩,⟨(R u85 Z1159 85),(R u108 Z2270 108),Z3491,Z4081⟩⟩,⟨⟨Z343,Z1544,(R Z2618 u59 59),Z3830⟩,⟨Z630,Z1799,Z2850,(R Z3935 u76 76)⟩,⟨Z969,(R u56 Z2025 56),(R Z3237 u59 59),Z4013⟩,⟨(R u96 Z1222 96),(R u46 Z2336 46),Z3560,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1245 57),(R u46 Z2343 46),Z3583⟩,⟨(R Z405 u80 80),Z1566,Z2641,Z3837⟩,⟨Z648,Z1810,(R (R u56 Z2880 56) u64 64),Z3941⟩,⟨Z1016,(R u56 Z2031 56),Z3262,(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1340 u92 92) u122 122),Z2395,Z3660⟩,⟨Z474,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u56 Z2664 56),Z3877⟩,⟨(R Z773 u80 80),Z1867,(R u121 Z2940 121),Z3960⟩,⟨(R u85 Z1073 85),Z2117,Z3321,Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1458 21),(R (R Z2460 u44 44) u64 64),Z3724⟩,⟨Z516,Z1723,(R u37 (R u21 Z2720 21) 37),(R Z3902 u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),Z3105,Z3979⟩,⟨Z1128,Z2222,Z3412,(R Z4055 u91 91)⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,(R u96 Z1529 96),Z2580,Z3782⟩,⟨(R (R Z563 u76 76) u91 91),Z1770,(R Z2803 u120 120),(R Z3923 u76 76)⟩,⟨Z925,(R u101 Z1988 101),(R (R Z3205 u110 110) u122 122),Z3999⟩,⟨(R u85 Z1171 85),(R u108 (R Z2275 u76 76) 108),Z3505,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1268 121),(R u46 Z2347 46),Z3612⟩,⟨(R u65 Z440 65),Z1573,Z2645,Z3859⟩,⟨(R Z670 u69 69),Z1818,(R (R u56 Z2885 56) u64 64),(R Z3945 u91 91)⟩,⟨(R Z1039 u92 92),(R Z2062 u120 120),(R u96 Z3294 96),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1349 28),Z2402,Z3668⟩,⟨Z480,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2681,Z3881⟩,⟨Z778,(R u101 Z1891 101),(R u121 Z2944 121),(R Z3965 u91 91)⟩,⟨(R u21 Z1078 21),(R u108 Z2145 108),Z3328,Z4041⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,(R u85 Z1482 85),(R u57 Z2490 57),Z3759⟩,⟨Z521,Z1728,(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u57 Z3118 57),Z3983⟩,⟨(R u21 Z1133 21),(R u108 Z2254 108),Z3437,(R Z4059 u91 91)⟩⟩,⟨⟨Z287,(R u96 Z1537 96),(R Z2591 u122 122),Z3789⟩,⟨(R u28 Z573 28),Z1775,(R u56 Z2813 56),(R Z3928 u76 76)⟩,⟨Z934,(R u101 Z2000 101),(R (R Z3210 u110 110) u122 122),Z4003⟩,⟨(R u56 Z1198 56),(R u101 Z2320 101),Z3524,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1296,Z2383,Z3635⟩,⟨Z459,(R u96 Z1587 96),Z2649,Z3863⟩,⟨(R (R Z719 u80 80) u110 110),(R Z1839 u44 44),(R u57 Z2926 57),Z3950⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),Z3302,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4134,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1367 u59 59),Z2415,Z3708⟩,⟨Z495,(R u37 (R u1 Z1672 1) 37),Z2688,Z3885⟩,⟨Z786,(R u101 Z1896 101),(R u121 Z3028 121),Z3970⟩,⟨(R u21 Z1085 21),Z2170,Z3337,Z4045⟩⟩,⟨⟨⟨Z156,Z4153,Z156,Z156⟩,Z1500,Z2541,Z3763⟩,⟨Z529,Z1752,(R u56 Z2766 56),Z3915⟩,⟨Z900,(R u37 Z1969 37),(R u121 Z3143 121),Z3991⟩,⟨(R u21 Z1144 21),(R u108 Z2261 108),Z3467,(R Z4064 u91 91)⟩⟩,⟨⟨Z331,(R u96 Z1541 96),Z2606,Z3827⟩,⟨(R Z587 u44 44),Z1788,Z2824,(R Z3932 u76 76)⟩,⟨(R Z957 u20 20),(R u56 Z2017 56),(R (R Z3233 u59 59) u64 64),Z4008⟩,⟨(R u96 Z1216 96),(R u46 Z2332 46),Z3546,Z4098⟩⟩⟩,⟨⟨⟨⟨Z61,Z4119,Z61,Z61⟩,(R (R Z1336 u92 92) u122 122),Z2389,Z3653⟩,⟨Z469,Z1599,Z2655,Z3873⟩,⟨Z724,(R Z1844 u44 44),(R u121 Z2935 121),Z3954⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),(R Z3311 u120 120),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1410 28),Z2427,Z3718⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),Z2700,Z3898⟩,⟨Z795,(R u46 (R u37 Z1907 37) 46),Z3052,Z3974⟩,⟨(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3380,(R Z4051 u91 91)⟩⟩,⟨⟨⟨Z177,Z4159,Z177,Z177⟩,Z1519,(R Z2565 u58 58),Z3775⟩,⟨Z556,Z1760,Z2771,(R Z3919 u76 76)⟩,⟨Z920,(R u37 Z1974 37),(R u46 Z3166 46),Z3995⟩,⟨(R u85 Z1166 85),(R u108 (R Z2271 u76 76) 108),Z3495,Z4082⟩⟩,⟨⟨Z370,Z1545,(R Z2619 u59 59),Z3831⟩,⟨(R Z642 u5 5),Z1800,(R Z2855 u120 120),(R Z3937 u76 76)⟩,⟨Z972,(R u56 Z2027 56),Z3258,Z4014⟩,⟨(R u96 Z1225 96),(R u46 Z2339 46),Z3570,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

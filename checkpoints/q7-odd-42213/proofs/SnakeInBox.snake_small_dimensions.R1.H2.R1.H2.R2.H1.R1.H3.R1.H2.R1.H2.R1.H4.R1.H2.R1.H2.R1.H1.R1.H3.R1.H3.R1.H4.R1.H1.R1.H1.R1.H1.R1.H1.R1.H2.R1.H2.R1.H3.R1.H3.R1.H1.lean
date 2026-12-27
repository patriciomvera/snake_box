import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939990040) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 40136872591368) (lf 9298240007368015970476)) (node (node (lf 22541666164741) (lf 12080300084) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 62128917192777) (lf 17114800375)) (node (node (lf 12147925139) (lf 126458870415456) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 16980353243) (lf 17249050873)) (node (lf 120958896783500) (lf 12819325111) (lf 1892455) (lf 3326271))) (node (node (node (lf 1597587) (lf 17046896664) (lf 1597587) (lf 1597587)) (lf 22542538801160) (lf 1925327) (lf 140203773255855)) (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 6107619411) (lf 8389615675)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 34088551759894) (lf 1576312102422495310) (lf 3350935)) (node (lf 303139) (lf 12819341489) (lf 9076843046387410583718) (lf 3178833))) (node (node (node (lf 13221601413) (lf 15302156388) (lf 13221601413) (lf 13221601413)) (lf 385059) (lf 15906480325) (lf 132507192107185)) (node (node (lf 11745222791) (lf 15436636262) (lf 11745222791) (lf 11745222791)) (lf 11879702697) (lf 47834326425623) (lf 68726725247036)) (node (node (lf 13745439023113) (lf 17047683192) (lf 13745439023113) (lf 13745439023113)) (lf 12819341499) (lf 53332622835744) (lf 3211553)) (node (lf 55528894275589) (lf 1630403) (lf 1117024664621465768) (lf 3244397))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14027448463) (lf 1007667)) (node (node (lf 5570207763) (lf 876616) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 6376087579) (lf 9445881521099733975230)) (node (lf 1269907) (lf 16980091067) (lf 1876069) (lf 3162411)) (node (lf 8412526037914533249156) (lf 43435608825863) (lf 68727060930605) (lf 92368640737296)))) (node (node (node (node (lf 548871) (lf 10201096216) (lf 548871) (lf 548871)) (lf 127005338427527) (lf 630851) (lf 62129856897071)) (node (node (lf 40133852274697) (lf 12080472116) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 101553901283135817486237712) (lf 17114783927)) (node (node (lf 99516071190661) (lf 136354475212896) (lf 99516071190661) (lf 99516071190661)) (lf 32988905898004) (lf 16980386013) (lf 141303956250849)) (node (lf 14966546583) (lf 1564855) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 1679437) (lf 1974385)) (node (node (lf 9731940485) (lf 136351656640566) (lf 9731940485) (lf 9731940485)) (lf 16040452239) (lf 1728659) (lf 16980598971)) (node (node (lf 10256777027746147745798) (lf 16107044971) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1107989974220161190) (lf 15101321423) (lf 3178773)) (node (lf 1351843) (lf 12752224432) (lf 136904835916005) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 1335403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876603) (lf 15906480269) (lf 141303419347177)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 47834259308566) (lf 1153060609606779068)) (node (lf 13745371906056) (lf 12819325083) (lf 141302345490649) (lf 3178789)) (node (lf 95119098552453) (lf 55530505183301) (lf 909419) (lf 3211631))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 16040845519) (lf 67076786634802)) (node (node (lf 10403111059) (lf 16912449608) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14832853147) (lf 141304359002361)) (node (lf 10403094669) (lf 16980091061) (lf 55531914428452) (lf 3309867)) (node (lf 56628003282983) (lf 56630687948871) (lf 110016824868412175078228012) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 876635) (lf 140203907735783)) (node (node (lf 79791760533807327459983364) (lf 138550545711156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 132506252353741) (lf 141303956185305)) (node (node (lf 1220741) (lf 15301697636) (lf 1220741) (lf 1220741)) (lf 99517749035156) (lf 16980353229) (lf 9482770506747171700960)) (node (lf 122056126677134) (lf 2089151) (lf 60480052314150) (lf 3211591))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 6241755205) (lf 62129789829200)) (node (node (lf 13758472325) (lf 1597512) (lf 13758472325) (lf 13758472325)) (lf 62125695688745) (lf 14564237461) (lf 2072701)) (node (node (lf 10268893319) (lf 16912449643) (lf 10268893319) (lf 10268893319)) (lf 9076653868811560468630) (lf 1144037465621479630) (lf 3211543)) (node (lf 1351717) (lf 17181425840) (lf 136904835915945) (lf 3277151))) (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 97316510998665) (lf 16912449603) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833321) (lf 16711884953) (lf 141304358985951)) (node (lf 84122707067016) (lf 9224227824150620029082) (lf 1153045214564942040) (lf 3309861)) (node (lf 125905424130181) (lf 11953940561512599404548) (lf 1958123) (lf 3309935))) (node (node (node (lf 13745036271623) (lf 131952670539816) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 1712209) (lf 2023603)) (node (node (lf 29138736029715) (lf 15435874390) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 1810525) (lf 141304358969585)) (node (lf 14832328845) (lf 12685058221) (lf 130307766132901) (lf 3309873)) (node (lf 56628540203047) (lf 98531217821735768159698950) (lf 139104396091597) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 1794253) (lf 140203907735727)) (node (node (lf 92919001325703) (lf 12214403126) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 1080987069898670284) (lf 136905708339416)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 1826911) (lf 3227907)) (node (lf 53328528744465) (lf 12819292335) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 11074084997) (lf 704547) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 14832771277) (lf 62129655382064)) (node (node (lf 9731956871) (lf 15033983072) (lf 9731956871) (lf 9731956871)) (lf 62125695672337) (lf 120960373522580) (lf 68726792364093)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (lf 8254890043) (lf 53332689952801) (lf 3195163)) (node (lf 55528894308389) (lf 581699) (lf 136905372803241) (lf 3228003))) (node (node (node (lf 9597689991) (lf 2080931) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 936845489248256136) (lf 704584) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879653521) (lf 6241869907) (lf 141304358887615)) (node (lf 118757524684936) (lf 1423171021246464044) (lf 1859683) (lf 3227943)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 68727060930661) (lf 3219847))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 53331750395977) (lf 1859795)) (node (node (lf 10268876947) (lf 16643981398) (lf 10268876947) (lf 10268876947)) (lf 6863008549520194945170) (lf 1567320846287716428) (lf 17249067249)) (node (lf 14832607373) (lf 1564735) (lf 1062977070778040484) (lf 3211583)) (node (lf 88859811120685952352403462) (lf 44535120453641) (lf 139104127590573) (lf 136349106503696))))) (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 43985364631560) (lf 9298226494919463764140)) (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488437388) (lf 53331750363153) (lf 16712130791)) (node (node (lf 10268876933) (lf 15033262176) (lf 10268876933) (lf 10268876933)) (lf 32988906012708) (lf 1810651) (lf 141304224686305)) (node (lf 120958896734348) (lf 1564859) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 11274616867) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841352) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 684626317392527492) (lf 12214689846) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 5839151123) (lf 13946297033705294348346)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 279253416822489110) (lf 140202833862875) (lf 3178761)) (node (lf 319523) (lf 17248542909) (lf 9076870068535266164902) (lf 3293521))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 13758931085) (lf 141303419363561)) (node (node (lf 13892706439) (lf 1925187) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 52232641372183) (lf 141304224522429)) (node (node (lf 18143619768329) (lf 17047715964) (lf 18143619768329) (lf 18143619768329)) (lf 12685107379) (lf 53332488618016) (lf 3244321)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 1117024664621449384) (lf 3309933))) (node (node (node (lf 11208351879) (lf 11274879016) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 14966972615) (lf 811091)) (node (node (lf 3025491222364862709779) (lf 1925192) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1466419) (lf 4501428942933745877018) (lf 9445881521099197104318)) (node (lf 1532059) (lf 16980091067) (lf 59930162274341) (lf 3195179)) (node (lf 8412526040113556504708) (lf 56630687899719) (lf 68726792429645) (lf 98965710602256)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (lf 127005875298439) (lf 745549) (lf 61029808201775)) (node (node (lf 40134926016521) (lf 15772057652) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 132506252353743) (lf 16577781943)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 103915996995749) (lf 1843421) (lf 17249018097)) (node (lf 12819062927) (lf 17114325175) (lf 60480052543558) (lf 3260741))) (node (node (node (lf 4630585349) (lf 12214255651) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 5436448837) (lf 62129856946257)) (node (node (lf 11611021453) (lf 138550679928886) (lf 11611021453) (lf 11611021453)) (lf 8781505959783715618958) (lf 14161584277) (lf 17114816731)) (node (node (lf 10256777044238822162438) (lf 16108052592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1107989974220161174) (lf 17114603743) (lf 3227925)) (node (lf 1368227) (lf 140750240579760) (lf 128108608659625) (lf 3293533))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 132507057856721)) (node (node (lf 26940249612297) (lf 16107724912) (lf 26940249612297) (lf 26940249612297)) (lf 132503030849681) (lf 51682885550102) (lf 1139548160517701820)) (node (lf 17593863946248) (lf 16845889723) (lf 141302345474265) (lf 3195173)) (node (lf 125905692598437) (lf 42336097181701) (lf 876643) (lf 3244399))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 14966972559) (lf 2056439)) (node (node (lf 12013723795) (lf 2080840) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 16846151899) (lf 141304359002353)) (node (lf 12684845205) (lf 1548461) (lf 59380406452260) (lf 3326251)) (node (lf 30239321546759) (lf 47834057990151) (lf 139104396091621) (lf 9664266256)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 79791760605864921497911300) (lf 17047126068) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243471) (lf 123709085556881) (lf 1153058410315186392)) (node (node (lf 1482901) (lf 15772450916) (lf 1482901) (lf 1482901)) (lf 846776247694688404) (lf 1810637) (lf 3162371)) (node (lf 122058542629014) (lf 12819325111) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 7315497029) (lf 62129789829168)) (node (node (lf 13758734477) (lf 704579) (lf 13758734477) (lf 13758734477)) (lf 62125695688721) (lf 120960776290500) (lf 68727732019293)) (node (node (lf 12282175639) (lf 16913358972) (lf 12282175639) (lf 12282175639)) (lf 1531963) (lf 1843297) (lf 3227927)) (node (lf 29140078370853) (lf 17181409456) (lf 136905372803301) (lf 3318163))) (node (node (node (lf 2617434119) (lf 16912449571) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 792713258540826760) (lf 16913031292) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686289) (lf 136354476007576) (lf 141304358985919)) (node (lf 972861642219094152) (lf 1548349) (lf 1153045214564942032) (lf 3326245)) (node (lf 99517413499013) (lf 15369609413) (lf 1925347) (lf 3342703))) (node (node (node (lf 40133315338247) (lf 136350717116456) (lf 40133315338247) (lf 40133315338247)) (lf 11879686285) (lf 53331750412361) (lf 2056419)) (node (node (lf 29138736029701) (lf 876630) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 68725987057755) (lf 141304358969569)) (node (lf 14832607387) (lf 139100905971885) (lf 128108474179749) (lf 3178813)) (node (lf 56628540137479) (lf 127007486173319) (lf 139104396091565) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 1925325) (lf 140203773452495)) (node (node (lf 84122371432581) (lf 12214517814) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 1080987069898670224) (lf 140754200363224)) (node (node (lf 47830433718291) (lf 17047519332) (lf 47830433718291) (lf 47830433718291)) (lf 34088551858214) (lf 53332690034775) (lf 3252619)) (node (lf 158331889188880) (lf 140200551833775) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 13221568645) (lf 1335382) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 15906513101) (lf 132507192107241)) (node (node (lf 113809185431687) (lf 15301640259) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 120960776175764) (lf 68727664902236)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 4228341811) (lf 53332555735073) (lf 3277083)) (node (lf 55528088969221) (lf 680003) (lf 1117024664621465828) (lf 3309923))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 936845489248239752) (lf 15033172040) (lf 936845489248239752) (lf 936845489248239752)) (lf 16174686377) (lf 8255152219) (lf 140204578824383)) (node (lf 118757524668552) (lf 1423205656064114732) (lf 6913040483) (lf 3260711)) (node (lf 6641602578041397330052) (lf 1630279) (lf 62129722662989) (lf 3342715))) (node (node (node (lf 13745036271621) (lf 12080144436) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 62127843418185) (lf 1859763)) (node (node (lf 10268876947) (lf 16912449622) (lf 10268876947) (lf 10268876947)) (lf 1482805) (lf 15101305051) (lf 17249067233)) (node (lf 103364428988556) (lf 174826577150006) (lf 1044961022799544484) (lf 3244351)) (node (lf 100617059377319) (lf 44535120437257) (lf 130307497500845) (lf 138548129792016))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 100617059360903) (lf 43985364615176) (lf 1957999)) (node (node (lf 40134925950981) (lf 125356405981236) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 62127843385361) (lf 16712130743)) (node (node (lf 12147957909) (lf 15772418144) (lf 12147957909) (lf 12147957909)) (lf 32988906012692) (lf 16980353243) (lf 17249050865)) (node (lf 10403111055) (lf 17114325179) (lf 61029808365607) (lf 3178821))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (lf 26391030824968) (lf 1925339) (lf 9372026984762365821102)) (node (node (lf 756683911430455428) (lf 15772074038) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226767) (lf 12470404365078690807826) (lf 17114833147)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 105015642841255) (lf 15101321435) (lf 3211529)) (node (lf 417827) (lf 17248542897) (lf 9076870067985174806694) (lf 3162451))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 876591) (lf 15906611405) (lf 132507192074417)) (node (node (lf 13892968591) (lf 1597547) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 51682885648454) (lf 1153060609606910172)) (node (lf 18143619751945) (lf 12685107355) (lf 123710025212121) (lf 3293473)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 1925227) (lf 3342701))) (node (node (node (lf 13355835527) (lf 11274993704) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 16040714439) (lf 811059)) (node (node (lf 10134659219) (lf 16107044936) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 1794203) (lf 12685058221) (lf 59380406698052) (lf 3244331)) (node (lf 1368103) (lf 47833655336967) (lf 68726792429613) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 10201137176) (lf 548883) (lf 548883)) (lf 6715398561535624495238) (lf 876621) (lf 13503521126143666798638)) (node (node (lf 40134926082057) (lf 131953475846196) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 123709085573265) (lf 2039929)) (node (node (lf 12147957909) (lf 17047486560) (lf 12147957909) (lf 12147957909)) (lf 103366241173668) (lf 15101305037) (lf 17249018081)) (node (lf 14966513807) (lf 1564847) (lf 60480052543526) (lf 3293509))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (lf 128104984289447) (lf 6241787981) (lf 62129856946225)) (node (node (lf 13758505101) (lf 17047142454) (lf 13758505101) (lf 13758505101)) (lf 1450033) (lf 14832836805) (lf 17114816699)) (node (node (lf 10268893331) (lf 16643981419) (lf 10268893331) (lf 10268893331)) (lf 1107986125593821334) (lf 17114587355) (lf 3277077)) (node (lf 1466531) (lf 17181425852) (lf 136905372803303) (lf 3342685))) (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 1695823) (lf 132507057856689)) (node (node (lf 2951623176328392572936) (lf 16643981379) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686313) (lf 16711950553) (lf 1153060608667254972)) (node (lf 17593863929864) (lf 12550824091) (lf 141302345441489) (lf 3227941)) (node (lf 99517145063557) (lf 55530236715013) (lf 1007723) (lf 3260783))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 16040714383) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 15033172054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 14967070875) (lf 141304359002337)) (node (lf 14832328853) (lf 16980091053) (lf 128108474425509) (lf 3178801)) (node (lf 56628540153895) (lf 56630687883271) (lf 132507057823949) (lf 9664380944)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 1695949) (lf 132507192058031)) (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 132505178579089) (lf 140754200477928)) (node (node (lf 12147925125) (lf 131956697071716) (lf 12147925125) (lf 12147925125)) (lf 103366241058964) (lf 2072797) (lf 3187075)) (node (lf 122058542629006) (lf 140200551866551) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 9463472261) (lf 589859) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 7315628109) (lf 508967238280806448)) (node (node (lf 918828891648401540) (lf 1597526) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 120960776290452) (lf 68727732019261)) (node (node (lf 100615582834823) (lf 2080875) (lf 100615582834823) (lf 100615582834823)) (lf 4228358203) (lf 53332690051153) (lf 3277079)) (node (lf 55528357437477) (lf 1597507) (lf 132506789388457) (lf 3162467))) (node (node (node (lf 4764917767) (lf 16912769148) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 936828446616682632) (lf 2080835) (lf 936828446616682632) (lf 936828446616682632)) (lf 16174686381) (lf 1794139) (lf 141304358953199)) (node (lf 118757524684948) (lf 68723570860085) (lf 1153045214564909264) (lf 3162407)) (node (lf 125906229502117) (lf 13758931077) (lf 2056427) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 62127843434569) (lf 2056403)) (node (node (lf 1243006692703223812) (lf 1925206) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12550856883) (lf 68725987057741) (lf 17249067257)) (node (lf 12684796045) (lf 16980091061) (lf 130307497435301) (lf 3326269)) (node (lf 88858040197222780681601030) (lf 113263053914246) (lf 132507057627309) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 26391030841380) (lf 1695939) (lf 140203773452463)) (node (node (lf 92918464454789) (lf 123157516910646) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 1080987069898653840) (lf 2056315)) (node (node (lf 30238247673863) (lf 15435915366) (lf 30238247673863) (lf 30238247673863)) (lf 34088551858198) (lf 53332690001999) (lf 3293443)) (node (lf 158336117121040) (lf 17114325175) (lf 9076870068535266394278) (lf 3293515))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 14027432077) (lf 141303419363565)) (node (node (lf 11745239183) (lf 15302418532) (lf 11745239183) (lf 11745239183)) (lf 11215841098488869093392) (lf 52232641470535) (lf 68727664902204)) (node (node (lf 1253401) (lf 17047617648) (lf 1253401) (lf 1253401)) (lf 4228341787) (lf 53332622934096) (lf 3326235)) (node (lf 29140078338053) (lf 811075) (lf 1080992019110461608) (lf 3342691))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 14966989007) (lf 1007715)) (node (node (lf 1204243) (lf 15301640264) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 155035032051730) (lf 12685107381) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 8412526040113757855906) (lf 47834058006599) (lf 62129722662957) (lf 83572547584016))) (node (node (node (lf 22541129293829) (lf 13087703092) (lf 22541129293829) (lf 22541129293829)) (lf 12684992653) (lf 62128917192781) (lf 1728691)) (node (node (lf 12147925139) (lf 2080854) (lf 12147925139) (lf 12147925139)) (lf 33538661834789) (lf 139103322218715) (lf 141304224751857)) (node (lf 120956615032972) (lf 174826577149998) (lf 1062975421309026468) (lf 3277119)) (node (lf 127005338443943) (lf 43985364631620) (lf 9298240007368016167116) (lf 17046831120))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 647245) (lf 62129856897103)) (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 62128917192721) (lf 17114783975)) (node (node (lf 1253525) (lf 131956428636256) (lf 1253525) (lf 1253525)) (lf 29140413874196) (lf 15101305037) (lf 17249050849)) (node (lf 12819062935) (lf 12819292335) (lf 56631493189671) (lf 3195205))) (node (node (node (lf 1409359877) (lf 12080021539) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 756688309476966532) (lf 131953610063926) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040583343) (lf 1794259) (lf 16980599003)) (node (node (lf 10256632912558071889926) (lf 17047535718) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 855784546461073558) (lf 140202833862863) (lf 3326217)) (node (lf 811043) (lf 17248526513) (lf 132506789404901) (lf 3178845))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 483363) (lf 14832738445) (lf 132507191877809)) (node (node (lf 927837190414786694) (lf 1925315) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702673) (lf 51682885648406) (lf 1153060609606910140)) (node (lf 17593863946260) (lf 16845873339) (lf 123710025179345) (lf 3326241)) (node (lf 99517413531813) (lf 1613893) (lf 893035) (lf 3162479))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 13893165199) (lf 679987)) (node (node (lf 10403094675) (lf 16643981384) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 14698111123) (lf 1548469) (lf 59380406698020) (lf 3260715)) (node (lf 30239724216359) (lf 56629748359175) (lf 110016382146554406048989228) (lf 9664225296)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201251864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 647235) (lf 13503516619794991923246)) (node (node (lf 79790579942186610048679940) (lf 136351522422836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3154436111) (lf 132505178595473) (lf 141303956300009)) (node (node (lf 12147925125) (lf 126459138850916) (lf 12147925125) (lf 12147925125)) (lf 103366241173652) (lf 16980386013) (lf 17248952545)) (node (lf 104463940632718) (lf 17114325167) (lf 56631426072614) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1597475) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 7315529805) (lf 62129722499121)) (node (node (lf 11610988677) (lf 589891) (lf 11610988677) (lf 11610988677)) (lf 26941189333009) (lf 14832836757) (lf 9372081034554964132026)) (node (node (lf 100615582834835) (lf 16644923512) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220062870) (lf 17114587343) (lf 3326229)) (node (lf 1859747) (lf 140750240579760) (lf 132506789404841) (lf 3211615))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 5436465223) (lf 141303419314353)) (node (node (lf 97316511015053) (lf 16644595832) (lf 97316511015053) (lf 97316511015053)) (lf 97318390276241) (lf 15101272217) (lf 141304358985967)) (node (lf 119307280507017) (lf 16845856923) (lf 1013431976714764496) (lf 3260709)) (node (lf 125906229469349) (lf 11953832472922519257092) (lf 1941739) (lf 3285391))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 1220629) (lf 15301640278) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 9224371956933029675162) (lf 17249067261)) (node (lf 12684845197) (lf 2072765) (lf 130307766132933) (lf 3211569)) (node (lf 56627600613383) (lf 98531217785703672605851654) (lf 132507057823917) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1679555) (lf 140203907735759)) (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (lf 4058562945784431820814) (lf 132506252353681) (lf 140754200477912)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 16980353229) (lf 3195139)) (node (lf 122058542596238) (lf 17114325179) (lf 135805324288167) (lf 3162443))) (node (node (node (lf 10000343173) (lf 1335368) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 14027432133) (lf 62129789599792)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 62125695672361) (lf 118761350267028) (lf 68727731888189)) (node (node (lf 12282159251) (lf 2081003) (lf 12282159251) (lf 12282159251)) (lf 4094124083) (lf 53332690051105) (lf 3326231)) (node (lf 29139809902597) (lf 565315) (lf 136904835899561) (lf 3195235))) (node (node (node (lf 4765048839) (lf 2080803) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 936845489248256140) (lf 2080963) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833297) (lf 6376104027) (lf 141304358887647)) (node (lf 972861642219094152) (lf 68723570810925) (lf 1153045214430691536) (lf 3211559)) (node (lf 125905692565637) (lf 15369543813) (lf 1941613) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 17047027752) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 62128917192783) (lf 2056371)) (node (node (lf 1243022085866012676) (lf 16107044950) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12282388627) (lf 1567305453124927564) (lf 141304358904033)) (node (lf 14832279693) (lf 16980091053) (lf 1062977070778040516) (lf 3162431)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 139104127590605) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 216195324652584968) (lf 1794255) (lf 131407143362735)) (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 1728595) (lf 8389615707)) (node (node (lf 47830433718279) (lf 15772467302) (lf 47830433718279) (lf 47830433718279)) (lf 30239925518358) (lf 1576312652513886286) (lf 3326211)) (node (lf 1335331) (lf 17114325167) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 11074117765) (lf 15301640227) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 14832738501) (lf 132507192107217)) (node (node (lf 13892722831) (lf 15435874371) (lf 13892722831) (lf 13892722831)) (lf 11216124826914795126800) (lf 52232641470487) (lf 68727664771132)) (node (node (lf 18143619768341) (lf 138555109113976) (lf 18143619768341) (lf 18143619768341)) (lf 8254906427) (lf 53332622934048) (lf 3178785)) (node (lf 55528894341157) (lf 1614019) (lf 1117020816129425576) (lf 3178861))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 16040730831) (lf 1007699)) (node (node (lf 1543675923) (lf 15435874376) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 8255168603) (lf 9445881521099734106302)) (node (lf 155037179789339) (lf 1548475) (lf 15504023779) (lf 3326247)) (node (lf 8412490009117514285188) (lf 56630151028807) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 40133315338245) (lf 12080185396) (lf 40133315338245) (lf 40133315338245)) (lf 15906349229) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 1220755) (lf 125359358771296) (lf 1220755) (lf 1220755)) (lf 29140480991253) (lf 15101305051) (lf 141304224751841)) (node (lf 120958896783508) (lf 174826577117230) (lf 1062977070777794724) (lf 3309887)) (node (lf 100616656707719) (lf 360328107062231048) (lf 8855504637150434525356) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312351c5cd0d45 0x1474262494587c6 0x1b2a4a4c3e9128f 0x19c4197494b8a2a) (w 0xbbc1954327864e 0x43c0e68314865f 0x9dc13c817a929b 0x25461c7825e929f)) (q (w 0x1bec2ab4385870a 0x255622180b492a7 0x10024abc367061d 0xf8c265495987c6) (w 0x25760f3831a92b7 0x31a115c22b0751 0x19ec2ce495f8552 0x1141ec49618ce2))) (q (q (w 0x1b1425984b50bd6 0x52a4b1c4a70d4e 0x198418e49658112 0x14a4292842692cf) (w 0x25ae33384c692d3 0x1b144b6c6750969 0x25c6172831c92df 0x8a4b9c6a50d89)) (q (w 0x1d6a4bac12d0262 0x1ba44b9475b8f9e 0x25de44788911126 0x25e6380870d1215) (w 0x97a4bdc66b0d89 0x162a4bec383071a 0x1bbc364497f8ab6 0x43425a49818d4a)))) (q (q (q (w 0x1bd438089429307 0x261e3ec8798930b 0x15424c4c391031d 0x2636295898b8df6) (w 0x25024c7c4cf11b5 0x26464c2893f0dde 0xcaa4c9c39d064d 0x1b1a4cac689073a)) (q (w 0x244c12f49978d4a 0x26660d481c7039e 0x49a39cc7d90e71 0x19c4187499b8e62) (w 0x267e166825e933b 0xa3e149828f0635 0x23f2149c2e5060d 0x43444949a18d02))) (q (q (w 0x1da43d9879c9347 0x1a5a4d2c24b0826 0xbcc18749a78d0a 0xb6c1d549a98202) (w 0x26b60e383149357 0xec24d7c3690d91 0x1c843b549b18722 0x41c0a9476b8496)) (q (w 0x26d6344832a9367 0x26de1c481ff064d 0xcaa4dcc391032d 0x19942b449bb85ee) (w 0x26fe354825e937b 0x12d2399c7d50e65 0x1c8439b49c18a2a 0x270e137825e8e6f))))) (q (q (q (q (w 0x233e42888cf0045 0x2716100868b0b45 0x97a4e3c1fb064d 0x176440949c9872a) (w 0x273633e84b89397 0x92a4e7c5d70d99 0x1a0434b47698ed2 0x274e295855493a3)) (q (w 0x8e24eac4e90aa1 0x10fc21349d78406 0x15542ab846309ca 0xb340e3823a93b3) (w 0x277616d83b093b7 0x25d24dcc52b1371 0xeca4bac83b116a 0x176436049df86de))) (q (q (w 0x278e172830493c3 0x1aba4f2c4f10d7d 0x96412b84eb0da2 0x1b4634e86be89d7) (w 0x279e14f82990751 0x14c24f4c1b90605 0x65c0c7846309da 0x27b633086be93d7)) (q (w 0x1f224f7c4810a81 0xff24f8c413130e 0xb9418d49f3878e 0x27de35286dc93eb) (w 0x1f724fcc117032d 0x1f5438c49fb8116 0x18024fec00f0eca 0x27fe2bb857b04f6)))) (q (q (q (w 0x180413a827b0475 0x280e0dc821c9403 0x12e2502c5d70c71 0x19dc3734a0789e2) (w 0x282e0f2831e9413 0x18e2506c3d713fd 0xb941814a0f8bb2 0x284e3ea879a9423)) (q (w 0x208250ac65d0acd 0x166434186950dea 0x286604e823a942f 0xd8e1b1837704bd) (w 0x1c7a1bbc1b90ad1 0xbcc076471f8e42 0xe4c13b825e8e43 0xbbc1978311061e))) (q (q (w 0x287617a867e9437 0xeb250fc2f504bd 0x12042a14a218702 0x116c2fa84269447) (w 0x28961e086590ca6 0x194632c82750ca1 0x100a513c6ad04bd 0x28ae0468a298902)) (q (w 0x132a516c08d0805 0xb9418f4a2f8242 0x25f2519c1211463 0x28d61d983b106d6) (w 0x166451bc6830d29 0x1c6c38c800e9473 0xa7c14c83aa8e33 0x196421d86028e37)))))) (q (q (q (q (q (w 0x58c0c946038ca6 0x28f61a986be9477 0x28fe46e85d911c9 0x1002520c0870295) (w 0x10cc35d4a43811a 0x81c50f832a948b 0xbbc1864a478356 0x292e0fe825e9493)) (q (w 0xea2526c1630301 0x27f41254a4f85b2 0x294624083fc93fb 0xc6a3b2c7650495) (w 0x80444c4a538cca 0x19742b24a5590c6 0x1e6e3cd841294af 0x29661b8835d04bd))) (q (q (w 0x13ba52dc6770625 0x2976355852d02ca 0x29a52fc043061d 0x9dc1874a618072) (w 0x2996055828294c7 0x299e24084870fd5 0x29a604680890fc1 0x3a535c5f90af1)) (q (w 0x64a389c7150e26 0xe241d4471582c2 0x29be1a983a894db 0x4842644a71855a) (w 0x29d61c586de94e7 0x1b9a513c5d5144d 0x21c3f64a778a5a 0x29ee08e814a94f3)))) (q (q (q (w 0x1b7a53ec1b70441 0xf041fa4a7f8d4a 0x2a0e079814c9503 0x2a1607784f10969) (w 0xc7a543c121063d 0x484544c4c90cce 0x2a361eb857a9517 0xea2547c6670991)) (q (w 0x2340a54a9186ce 0x2a561ce86e69527 0x24ea54bc1b90441 0x5840bf4a999456) (w 0x2a7605580d69537 0xc1254fc9ed0609 0x1bd44564aa185c6 0xf6c54588fc9547))) (q (q (w 0x2a8c37a8a1703ca 0x2bc16980d6954b 0x4dc0b1802304be 0x1ff41c489eb032a) (w 0x2a9e03581ab0782 0x97c1b580af0305 0x65401181630222 0xe244f54aa9826e)) (q (w 0x118c0cc8aa69557 0xfd4210846708b6 0x2a9e299806b0782 0x2ab64388a9311c9) (w 0x2aa4557c4f10a85 0xe2403581ab0782 0x23ac24085331556 0x119c2318421040e))))) (q (q (q (q (w 0x2ab403583c107ea 0x8042998aab022e 0x1ac1e083f508ce 0x285c37a870b154e) (w 0x35a1facaa5040e 0x120c2a04a1785ae 0x2a9e1eb84ba954b 0x2a5a554c08d0299)) (q (w 0xbdc33f4aab811a 0x5840764aad8952 0x12a417b8ab181fe 0x2ad61cb86e69567) (w 0x1a621fac3f51471 0x16643418ab789a2 0x2b424c43f587ea 0x35255cc0d301b2))) (q (q (w 0x45c0a84abb8136 0x2afe05080d8957b 0x5fa560c4d10d25 0x1bc2014ac382ca) (w 0x2b1e2ec86ba958b 0xd361a7834d0cfd 0x2b262f083570d79 0x542565c1170991)) (q (w 0x1eba566c11700de 0x261e2908413130e 0x2ad255dc0a91575 0xa840634ab58d5a) (w 0xe745048994959f 0x2afa569c13315a3 0x1a0c3494abf85ba 0x2b5e266869295ab)))) (q (q (q (w 0x15e256cc08d0445 0x12ea56dc57b0882 0x1c344864add878e 0x28e437a8a3907ea) (w 0x2b7e099832a9473 0xc1c570c6650acd 0x196421d865295c7 0x2b9e266869695cb)) (q (w 0x1324574c6630b15 0xeb41638a5895d7 0xb4c1c24aed8762 0x100a577c3ad0766) (w 0x3140ca4af1890a 0x2bd605e80d895e7 0x168257bc70d15cd 0x2be634185a90abe))) (q (q (w 0xb8257dc61d04bd 0xec41d6829d04e2 0xbbc52f8a4895fb 0x23404387ea94bf) (w 0x2c063428ae695ff 0x2c0e1af836b04bd 0x15f2582c52b0dc1 0x156c2c64b07878e)) (q (w 0x1e1e3ec87869613 0x94417881df0619 0x2c3623286249617 0x163a587c2790305) (w 0x157c2ce4b118cc6 0x2c560f685909627 0x4240ad80390621 0x2c5e3428ab68213))))))) (q (q (q (q (q (q (w 0x2c0a58cc2c90761 0x2c6e1d883b3070e 0xb2412f8b031441 0xc42510cb1b05aa) (w 0x222c4b44b1d821a 0xb544be496990fa 0x155258fc3ad0766 0x13fc2a84b218916)) (q (w 0xa6409a820e9647 0x2c96194832b0356 0x1692593c5d90d79 0x16541944b2987b6) (w 0x552595c38b0dbe 0x12da596c159006e 0x12ea597c15b0076 0xec25d4b3189e2))) (q (q (w 0x1a0c2d486989667 0x2cde2d6869a966b 0x101259cc10d061d 0x2cf60458b3b890a) (w 0x25f459fc2990761 0x25f25a0c36514b2 0x2d0e1d683b305a6 0xb1c5a2c0bd0555)) (q (w 0xd9452c8b4112fa 0xb5412f4b419686 0xeb41d98381070e 0x7941ed85a0968f) (w 0x2d2e10383289693 0x97a5a6cb110991 0x58c1a84b4f8702 0x2d4e28486cc96a3)))) (q (q (q (w 0x2d56344838b0651 0xc525abc3c70ad1 0x5fa5acc0370072 0x17ac3634b5b82c6) (w 0x23dc1f188e496bb 0x270e14d89c296bf 0x12da5b0c05f0b41 0x19cc36f4b63821a)) (q (w 0x2d9e34385a516cb 0x10125b4c67b0619 0x19ec1884b6b878e 0x2dbe14e86de96db) (w 0x3a5b8c43b0aad 0x1a1c2ce471f8e3e 0x2dd613a857c96e7 0xca25bbc08b0809))) (q (q (w 0xcb259fc387167e 0xaec3fe4b798416 0xf8c2c84b7b927a 0x2dfe05e819696fb) (w 0xc424e4c39b1391 0xa8c1944b8183b2 0xcbc14f832c9707 0x175c32b4b8585de)) (q (w 0x2e263458b4a970f 0x1b9a531ca630621 0xa840cb4b8b8c0a 0xc9a5c6c399064e) (w 0x121431c4b8f8532 0x2e4e01f81829723 0xf8c5cac55b0b1d 0x286e5c28a1a972f))))) (q (q (q (q (w 0x2e163ee82bb1035 0x24ea5ccca270dbd 0x1fca5cdc7fb0576 0x34a5cec9210576) (w 0x1faa5cfc05d00c6 0x1fc25d0c8e50576 0xec25d1c9150576 0x6b458e4ba592fa)) (q (w 0xa745134ba78352 0xd8c14e8a7e9753 0x2eb633b86de9757 0x2e3e1c38b8f0761) (w 0x5525d7c389064d 0x18645134bb18266 0x1b825d9c6e50dc2 0x198434e831d06f2))) (q (q (w 0x104c5098788976b 0xbbc09989949427 0x2ad44a88bb2976f 0xeca5dcc6870c22) (w 0x15f25ddc36505aa 0xe5c3704bbd8ce6 0x1b925dfca2704be 0x77a371c6e30cd6)) (q (w 0x257a372c03f04f2 0x1044aa495f88da 0x2b3e0318ace92ab 0xbe2372c1a90dc9) (w 0x175435742f9835a 0x189e2e886268d5f 0xf62311c5d10c45 0x6ac10643d9877e)))) (q (q (q (w 0x8460d58210841b 0x1892107c1ab041d 0x173c2fe46258ba2 0x17fe2e785fe8bfb) (w 0x77a300c5cf0c01 0x6a40ed41df8352 0x7860d481e083b7 0x7720f1c1a903c5)) (q (w 0x1a1434a41dd8352 0x270e0d489c29783 0x255a586c5d11619 0x171c2f44957820a) (w 0x179e2e385e68bd3 0x7e20fac1a303e9 0x68c0fb41f98346 0x12961dd84a483ef))) (q (q (w 0xfc21e8c3b707a1 0xee41f743f18772 0x18362e4860c87df 0x183a1e7c3b7079d) (w 0x172c2ae460f8b92 0x70e0d081c28abb 0x26da0e2c1a10389 0x1a1456f49b78272)) (q (w 0x27661df89d895bf 0x2892523c68b148d 0x173c5004a2584a6 0x96e12d8b0a9403) (w 0x2eaa4b1c42312c5 0x1a245954b0b874e 0x1c7638e800e9657 0x92a007c717001d)))))) (q (q (q (q (q (w 0x1d8c12547178ec2 0x92e3b3824a8ec3 0x104a3b1c7970825 0x1e7420947678f32) (w 0x104e3cf84128f2f 0x1572252c7a50949 0x1ef42ae47998f72 0x1e7e3db855c8f3b)) (q (w 0x15723d2c7bb0ab9 0x1f6c351455d8f6a 0x1dde3eb87768d47 0x1f1a3aac7d70ea9) (w 0x1f5c38b47b58fae 0x1d8e3eb87628e2f 0x1572252c7d70949 0x1f643a5455d8fae))) (q (q (w 0x3e3ec800e8e97 0x1d9a3b0c7d90ec1 0x1f643cf47678fb2 0x1cae3ea872a8f3f) (w 0x1d623a6c7d50e99 0x1f543c447598faa 0x1e4e3ea87928f13 0x1d3a3ccc7d50f31)) (q (w 0x1f3c3e6474f8f9e 0x1e2e3e7878a8f6f 0x1d12125c7cf0495 0x1ecc3c647458f66) (w 0x1e8e3d987a28f1b 0x1c723d5c7b30f55 0x1ecc3cb471d8f66 0x1e063c187808f2f)))) (q (q (q (w 0x1cf23a9c7830ea5 0x1e0c3af473d8f06 0x1c9e3c187268ebf 0x1dd2397c7830e5d) (w 0x1e0c3a347758f06 0x1e0e46380228e8f 0x8a20ec41d0045 0xefc01143c38786)) (q (w 0x1ece4178022877f 0x8a3dcc8c50045 0xf0401143b5876a 0xf161e280228783) (w 0x8a20bc4170045 0x218401144238846 0x1ef645e80228f77 0x8a3e3c8b10045))) (q (q (w 0x235c01147cd91a6 0x1f5646580228f9f 0x8a3ebc8b50045 0x230401147d9912e) (w 0x202e40580228fb7 0x8a417c8b90045 0x1fa4011486190fa 0x8601084268047)) (q (w 0x109a3f4c833084d 0x742134017802e 0x109e42587e8803b 0x1eca3c1c84b0f05) (w 0x21243dc47b3833e 0xed641883b48f73 0x1e721e2c1af0789 0x69c3d2479d834e))))) (q (q (q (q (w 0x15760d3855c8f4b 0x1e623cfc1a70f3d 0x20943dd4799834e 0x1ef642087bc8f77) (w 0x1f323f4c8370f8d 0x21643e747cd90aa 0x1f5642787d48f9f 0x1f623ebc83b0fad)) (q (w 0x21143ed47d9905a 0x202e400880a8fb7 0x2182417c83d105d 0x1f7c01148339052) (w 0x1f7e52383268047 0x2c2a430c41912c5 0x6e457143a18742 0x225e2eb857c90fb))) (q (q (w 0xc0a458c1b90ad5 0x27f245ac1b9137a 0x6dc45cc2e905ce 0x233a45ec309060a) (w 0x24bc00b801d0042 0x4d409783be9183 0x231e34585a0918b 0x9fc36448cb8402)) (q (w 0x19d446bc5ff11a7 0x25bc25a84bb0882 0xbcc18849638a12 0x27244da4a47839e) (w 0x2c2e1e384b695c7 0x2eae43f83e3110d 0x132c25183e50e31 0x7341884bc3898e)))) (q (q (q (w 0x235e46b86c4978b 0x270a5e3c4a9077d 0x8e411b8329072a 0x1a2430885af12c2) (w 0x4bc4194bc98402 0x21c1124bcb826a 0x2ea61388ba8979b 0xec25e7c2bb1799)) (q (w 0xd8c1d08bd1871e 0xb1c1698b4e8743 0xec25a7c3b3075a 0x14543644bd3870e) (w 0x2f5e1e384b897ab 0x27a21d0c3a10759 0xc725eccb270cc2 0x10c1864bdb85c6))) (q (q (w 0x96e12d82f117bb 0x1d8c0dd8785079d 0x60a5efc5670aca 0x1aea5f0c3150dca) (w 0x10125f1c5670cba 0x11f42a14be58902 0x1b2413a89be97cf 0x7bc4fe49bf8d9a)) (q (w 0x1a943704be983d2 0xbc412d830e97d7 0xb4c163825e84b7 0x2fbe08c871897db) (w 0x104a5f8c3790751 0x1b2a5f9c47708fa 0x2b418985ff0cee 0x2fd60c186e50156)))))))) (q (q (q (q (q (q (q (w 0x2c225fbc5db0c61 0xbc45a84bf983da 0x18ca5fec6a917f7 0x8725ffc5c70b92) (w 0x1fe2600c1a30342 0x300e428892f17da 0x3bc09f8bdb0625 0x1e5c3e185e8980b)) (q (w 0x301e176831c8bd3 0xe241954c098232 0xdec121837e9817 0xe241c888ac86f7) (w 0x3036333831c86ff 0x2fd2607c0b9032d 0x30463f685150226 0x304e31482130332))) (q (q (w 0x15942b381bb079d 0x1d8c3d384f8982b 0xf6260bc4d709f3 0x7b42c74c19808e) (w 0x30761c886e29837 0x18cc29f86050a32 0x265c36485d709e2 0x304c47e86ef0d4a)) (q (w 0x307e08984b49827 0x2302610c4450d91 0x1b242228c238a02 0x18e2612c6a5132e) (w 0x120420282250ac6 0xdd46094c27811a 0x30a60f5831e9827 0x24dc00b801d0f9d)))) (q (q (q (w 0x30b63778bea9857 0xeba617c5d70c61 0x2ac0694c318722 0x18c261ac0b91867) (w 0x20fa61bc5c70b92 0x30e60d081a70ace 0x30425f7c11d17dd 0x304c15d86290426)) (q (w 0x304e0778a069823 0x1592608c3751821 0x22ec4688c3b8bb2 0x24c245dc3b7077a) (w 0x23462e385cd0d7a 0x1c5c61ec77306b1 0xe2c3884c3f8672 0x30f2620c3b30752))) (q (q (w 0x92c3be4c438ec6 0x15023bec33506fa 0x104c31b8c4588b2 0x2f7a623cbff17e6) (w 0x30fa5efc65d0d3e 0x30fe36086bb0b9a 0x12e4221804107b1 0x312e08981831893)) (q (w 0xf3a626c5cd0d75 0x313e112856b0102 0x6d4307824306b1 0x1f2460a855b189e) (w 0x1d8c3b387750f0a 0x1aec279853b188e 0x11dc23e8bdf164e 0x176461386390c66))))) (q (q (q (q (w 0xbac334435997fe 0x2f7e35086be8eeb 0x44c60ac36717c1 0xadc61f84f1184f) (w 0x20e410982fb0562 0x23ec1ac88ef0bb2 0x304417d88bb11de 0x18240f4858c86b3)) (q (w 0x304637789969177 0x882623c0ef0299 0x25f41d74c4f8102 0x314e37c8c3098a3) (w 0xafe15f87170ed9 0x1e8262ac0310ad5 0x1e3a62bc4890ec6 0xedc01883cf0e3e))) (q (q (w 0x316e177830e98b3 0x3176389872901ed 0x290a62fc39d17d5 0x159a630c3b9076e) (w 0xa1c1904c638b96 0xa2418d4c658512 0x31362e38c4c98cf 0x882634c36718a5)) (q (w 0x1b02635c1a30342 0x295c35d4c6d84ca 0x163a637c5e30856 0xa1c5844c7180aa) (w 0x156c2b34c738516 0x31de22c858a98eb 0x3142638c05318e1 0x1592628c859126e)))) (q (q (q (w 0x6ec62a4c798ab6 0x10c421a856a98ab 0x136407084a498f7 0xc4c33b86c8894b) (w 0x1bbc382893c98fb 0x24ec37c894298ff 0x10d42b24c8198fe 0x321630886e29907)) (q (w 0x1af2631c5c718c5 0x1af2643c5e504ca 0x11cc2014c8994ae 0x323606f8c5c9917) (w 0x1012647c047077d 0x28546434c918906 0x81c1984c878bca 0x325601782209927))) (q (q (w 0x5c010801d0f79 0x32662f386ba992f 0x892636c26718d9 0xc7a64dc1bb0102) (w 0x14c6464c9d842e 0x3004111814b029a 0x32860d88224993f 0x323a651c1130971)) (q (w 0xb7c49e4c8f8352 0x123c06b4ca58ffa 0x7941984ca7817e 0x2ecc16a83ae9953) (w 0x179a655c6f90722 0x1672656c7970f86 0x23da657c615040e 0x32c61568c6998d2)))))) (q (q (q (q (q (w 0x31a404382df0fd9 0x23dc64d82fb193e 0x31a64778cb11166 0x8400b801d0fad) (w 0x32c62978c9f91ea 0x23f2659c11318b5 0x23f2634c35918d2 0x1fb41b382df18a6)) (q (w 0xd6447b8c690332 0x31a6046840486b3 0x308a65ac6730dcd 0xe145cc4c238a2e) (w 0x2e6637c82d50592 0x15a265bc3cd0801 0xd9c6594cb98ab6 0x32f60f682209977))) (q (q (w 0xeba65fc42f0d75 0xd1c12d4cc185be 0x10fc1ec4cc38d5e 0x404662c4b5096e) (w 0x5c1ec4cc78026 0x332625a84b7087e 0x30aa665c4730a81 0x18ca615c9370042)) (q (w 0x11943734ccd8c1e 0x2bb41538a58999f 0x150a5a0cb431682 0xb2412f447f88fe) (w 0x6a41864cd185aa 0xd9c18a4cd3835a 0x238c5a087ea99ab 0x44c1894cd7906e)))) (q (q (q (w 0x336e34f86ba99b3 0x16842cd82a30419 0x2f765ee830e99bb 0x188a66fc1ed0439) (w 0x139c3574ce1854e 0x338e056818289cf 0x339616580bd01ad 0xc3a5a5c3991695)) (q (w 0x34a673c11314b2 0x7b43074ce98172 0x33b622f862499d7 0x52a648c0891921) (w 0xf7c63b4cef80ee 0xf242f1856498ef 0x33ce22083d899e3 0x33d61dc83b707f9))) (q (q (w 0xff267bc45507f9 0x33ee2398cf987be 0xc7a67ec78d0f85 0x1d9438e8bef03e6) (w 0x113c2c54cff8ed2 0x1f243064d0188a6 0xedc1fe88ae9a07 0xd406b4d058772)) (q (w 0x175c360403581b2 0x28e651c859c9a0f 0x342e3408d098b36 0x1a4686c4631501) (w 0x1b4c1a586ae9a1f 0x1b4e0cc8aa48697 0x2742688c5750971 0x3ec0aa4d138de6))))) (q (q (q (q (w 0x345e2ec86329a2b 0x346609681310f75 0x1b1268dc7030d89 0x1a241d04d1d8bd6) (w 0x33445e943a18716 0x2d1e5a3836106c6 0x2de268fc56f11ad 0x19f45b14b798d16)) (q (w 0x1a1c3088b989a43 0x2d8602e8b609a47 0xe824e8c6f513a1 0x1bbc53f43a18dde) (w 0x2d1e3828b469a4b 0x1a5a693c0bd031d 0x121c31c4d298e02 0x34b624385429a57))) (q (q (w 0x34be30383df0b15 0xeb2698c29d05c1 0x77a699cbbb070a 0x56a69ac0470ae6) (w 0x26c269bc15500b6 0x298c0ef4d398df2 0x12e269ec3111a77 0xb4c1d44d3f894e)) (q (w 0x350e1b583a89a83 0x1a526a2cb111289 0x16726a3c6830b5a 0x15e21fac59b07ea) (w 0x16cc34a4d498abe 0x353604d81509a97 0x157c2bb4d4f8206 0xa9c5c14d518b52)))) (q (q (q (w 0x4dc09c87ba9707 0x35561058af89aa7 0x2d526abc6fd1a95 0x81c30e8bad975a) (w 0x356e033820e9ab3 0x28d26aec4810c71 0x26026afc35f17da 0xfd26b0c36f0a2a)) (q (w 0x358e34185a90abe 0x1a526b2c121098d 0x1c7a6b3c6830b52 0x104c5e1811b023e) (w 0x9d41d54d698f36 0x17ac4bd8d569ad7 0x35b65f683b292f7 0x100a6b7c3c70965))) (q (q (w 0x357c5a14d7187c6 0x1b8c14e8b029abf 0x35ce51a8391075a 0x34d26bac68117d5) (w 0x2fb41d44d7794c6 0xe401f80d29af3 0x35f637a86e09af7 0x2cea6bfc1b117c5)) (q (w 0x13346894d818112 0x36160448af09b07 0x5f26c3c10f1701 0x146c29f4d898312) (w 0x69418d4d8b89e6 0xee45394d8d8346 0xd244e14d8f8776 0x15426c8c3b3075a))))))) (q (q (q (q (q (q (w 0x11425a4d938e1a 0xbcc64740458966 0x12e46cac315061e 0x36666c788b29b2f) (w 0x1a5a073c0e70769 0x18643714d9b89a2 0x1b8c15481969b3b 0x39e08580e69b3f)) (q (w 0x36861db83b914a1 0x154a6d1c36f0d91 0xee45654da5892e 0x73c18a4acb8776) (w 0x1a1c30886dc9b4f 0xce619c87749b53 0x36ae1dd83b90991 0xedc1dc806f0801))) (q (q (w 0x1bc20088ae9b5b 0x36c629386e29b5f 0x36bc0a84db38c2e 0x39c56583b70772) (w 0xee420040e79166 0x9ec0ed4acb876e 0x36d61b786cc9b5f 0x16926dbc2db1361)) (q (w 0x14ac3714db98c36 0x36f629786e29b77 0xdb43634dbf8c2e 0x20226e0c5f90d4a) (w 0x39e44a80e71b32 0x35d26e1c0a102a1 0x10fc25b4d758dd2 0x18142c54dc5896a)))) (q (q (q (w 0x372628585509b8f 0x12ea56ac5a915a9 0x1ad42b24dcb8a0e 0x373e2fd81da9b9b) (w 0x37461dd83b90989 0x1a0436e8ce10dc1 0x374e090831c99c3 0xc126eac1210295)) (q (w 0xd244a84dd781de 0x3540cb80d904e6 0x120c03787e70172 0xee4682840108e2) (w 0x22bc1db88c31062 0x36ac26281170a32 0xd2646a83bb0772 0x12ec33e86c3061d))) (q (q (w 0xd2407347e796c6 0xd2608389c081cf 0x22ca4a8c97d0751 0x36ac45940e781ce) (w 0x36b44d94d05822e 0x36644048d051367 0x366440488af099e 0x39e07388b7112a)) (q (w 0x154a44ac4ed13a9 0xd9c0bf49d58a16 0x36b629585529b33 0x12d26ecc2db0cb5) (w 0xa043004ddb8952 0x377e2af857a9bbb 0x1b8a6f0c4c51165 0x1b126f1c45d08be))))) (q (q (q (q (w 0x10dc21d84b30cea 0x379e13f86009bcb 0x37926f4c5b10d31 0x2a40bd4de58872) (w 0x37b607789e29bd7 0x37826f7c2130b7d 0x64a6f0c3bb0772 0x36ac46a81170722)) (q (w 0x378428c80e71166 0x378608384b681cf 0x19e42bd8daf0aed 0x37ce08381549be3) (w 0x163a6fac201046d 0x26cc4574df783ca 0x37e61ce83309367 0x37ee6d084cf116d))) (q (q (w 0x18326fec4710aa5 0x163c2c58dff8522 0x49c39a8da10f6e 0xeec20783b90992) (w 0xc5c1de800d0012 0x22dc459813d01ce 0x1ba434b4009899e 0x23543088ad2801b)) (q (w 0x1314073868b0a32 0x14242594735917e 0x22fe100832c8f6f 0x2b4e4578dfb1365) (w 0xee445980090e69 0x2b4c46488af0776 0x35ac4cb40099366 0x2668280088e6b)))) (q (q (q (w 0x76a4d9c75903f1 0x1a2454a4ad384f2 0x37ee3448df89a0b 0x31860048c611011) (w 0x15ea700c117175d 0x28246fd4e038962 0x163c2c581e50c0a 0x38164b5831e9413)) (q (w 0xc325fdc39717f5 0x267a703c1cf05e2 0x1a2c194499f8582 0x382e343859a9c13) (w 0x104a706ca810b3d 0x2872707c43509ae 0x1a1c2d14a1d8d16 0x11c0ed4e118c22))) (q (q (w 0x15e42bb82771c27 0x163c14881f49c2b 0x157c4654e178b16 0x1aec21883fc9c33) (w 0x150270dc5df08f6 0xc4270ec4030286 0x1b3270fc2ef0226 0x202a710c36f0e0a)) (q (w 0x206400b801d0042 0x12a408087209c47 0x38964b5831c8e43 0xd0412f4e278242) (w 0x1b24362827f0683 0xbc38f8e0e9c53 0xc0c35f83050d7a 0x38b609983269c57)))))) (q (q (q (q (q (w 0x22e41824e2f959e 0x38c609881529173 0x15f2719c3570d7d 0x16ac70c4e358bf6) (w 0x49461481c29c33 0x1da43b2871d0e9a 0x137e26f86a29c6f 0x188a351c26b0d81)) (q (w 0xc0a71cc2a908da 0x2cfa351c3570d46 0x15c2644e3b8cee 0x159a71ec125063e) (w 0xf8c2c74e3f8bb2 0x27c52387b29c83 0xf6c2654a478132 0x39160468c6a9c87))) (q (q (w 0x68c7204e47906a 0x13445b14e41834e 0x20fc2ec8c389c93 0x2f12726c84d1c97) (w 0x391c3ff4bc5822a 0x2d2e3458b4a9c8f 0x2f8a5e2cbc50f65 0x6642a04e4f8bb2)) (q (w 0x2d5e5ab84b89ca3 0x265409b81391789 0x131a5e2c2ef10ae 0x39563738e538a32) (w 0x159a589c2071625 0x4340a84e578bae 0x68c110806f1cb3 0x396e5e288230342)))) (q (q (q (w 0x39764218e411069 0x208c72381331cb5 0x21c0a64bc5978a 0x396e33e83109c8f) (w 0x5c00e80210f65 0x3986268869a9cbf 0x398e0d281a3150d 0x399e5e28e659056)) (q (w 0x29fa734c2ad075d 0x267a735c6110d0e 0x211c0cf83a917fa 0xab41d44bfd86d2) (w 0x30064118c011cdb 0xda46c6837917fa 0x1b8a5fecbc51056 0x214a737c6050a32))) (q (q (w 0x3522725cbfd1c96 0x1bc434a4e718bae 0x88273ac5b91ce7 0x1bd434a4e7780de) (w 0xc7c5668c6a9cf3 0x2f1441581a50346 0x1be442b4acd821a 0xb6c6c683790762)) (q (w 0x1ffa5e2cbc51056 0x2b3641c8e67159a 0x28025e2cbc51046 0x15e42bd8a470882) (w 0x1ffc2d581cf021a 0x157c5668e671046 0x2ff45e2884d1c96 0x116c706484d9072))))) (q (q (q (q (w 0x18443014a018b3e 0xd7470346038df2 0x29641c28b18948f 0x20d2566cd331776) (w 0x210c2c7883907c6 0x21360d381a3109a 0x167458cc4651501 0x4d404c8150978b)) (q (w 0x27c17b87b297fb 0x8045fe8151065a 0xdf46c647b38d16 0x34ce123824117fb) (w 0x1ecc03782211045 0x4cc0d081a302a2 0x20ac3d9ce411086 0x3d439487771a66))) (q (q (w 0x4f40838835060e 0x209c0d0800b000a 0x18c2699c1a5109a 0x1bd442b4d8d8c0a) (w 0xeb41c588569c0f 0x6841818e0706a6 0x381e0d2884d104e 0x211c28985031cbd)) (q (w 0x36441d283269c97 0x5fc03482370472 0x11942008a8100de 0x12e42ce83db078e) (w 0x3646100855f1c32 0x211c6c88b57107d 0x39325abc1a70342 0x15a26c8c5af0b56)))) (q (q (q (w 0x69c0d0883f1616 0x3864232859c907f 0x392c269883f0abe 0x8046c88b570a16) (w 0x391472088231086 0x69c334849f106a 0xc1c181835301de 0x1ffc0d081a51c0e)) (q (w 0x20fe42688271a66 0x399441f868b1cb9 0x20aa41fcd330ffe 0x90441a87b317fa) (w 0x3d43948777048e 0x3bc00580050ffe 0x209c0d281a1060e 0x38646004005909a))) (q (q (w 0xf6c302858d1086 0x69c0d184c91caa 0xea2005c38b0d12 0x31ac17a8823133e) (w 0x2c08b8141136a 0x14731882b0716 0xc0c1a986b51872 0x211c0cf81a5060e)) (q (w 0x1a7442688270342 0x1641f88570cbe 0xca2005c1211c09 0xd4c4e7419f85ea) (w 0x112414085fe8343 0x6963c883ee8347 0x28aa0d3c3e3145d 0x19d425c424187c6))))))))) (q (q (q (q (q (q (q (q (w 0x1dde3528bd4848f 0x155a3c8c2c315e9 0x4e40cb47b388ba 0x208e3458b128fff) (w 0x215a413c2f516a1 0x20e400288531ac2 0x20ae04f815a800b 0xea241ac4450c01)) (q (w 0x2440448398722 0x1e961de87a48013 0x1e723ccc3bd0f31 0xef42ae479d877a) (w 0x1e7e1de879e8abb 0x22404c4491bb9 0x1bbc6e0483f9b1e 0x1bae3758e6a9087))) (q (q (w 0x39e2006c6810019 0xb7c62948478d02 0xfd634183f4909b 0x25ea429c6811af9) (w 0x171c70748578dfa 0x2186280886092f7 0x2b322f4c5c70bd1 0x1a2c6ac49cf8df2)) (q (w 0x2b361318c86945f 0x126e24e84150935 0x12762cf866d0b45 0x28ba2cfc4a9198d) (w 0x10b463745a38736 0x2c2e0dc8292945f 0xafa1bbc55b06ed 0x2c4e002835506ae)))) (q (q (q (w 0x1b3463e86751a21 0x44c1ba85150d92 0x12e40238cf296af 0x26bc63e86cd0cea) (w 0x26be28a811306ea 0x27ee57f89fb1019 0x1b340d1c1a30305 0x37c63889fc97ab)) (q (w 0xc1c1818289066a 0xb944fa831f043a 0xc0a4fec00503da 0xb944fe821d04ca) (w 0x9c18349fd83da 0xc5c07382e513fa 0x6e42ad81ed0442 0xf3a4fecbf90b92))) (q (q (w 0x30063cd8bfd8f12 0x88261cc1c1060d 0x3692635c1ef00ea 0x7b418f4c6f8dee) (w 0x1e8e3d187c298fb 0x2c72643c1ed172d 0x19bc3388b631aee 0x331e268810d0d2e)) (q (w 0x3446251811b0991 0x16e45e04d3387c6 0x317e3448c5e9ab3 0x35de19a83370635) (w 0xa2c1448a530b19 0x11c2b983d894a7 0x363e1f1858a9afb 0x127c5eb4d918ab6))))) (q (q (q (q (w 0x5226d2c4c507fa 0x244c64b4dc18242 0x3776344867e992f 0x131a703c04f03e9) (w 0x7fc11b4e0f8236 0x1ebc28f4e418132 0xf8c2644e458ece 0xf242ed85649c97)) (q (w 0xc7a72ec6631c9b 0x183a72fc12305da 0x98c0e24e638522 0x43469d8b1c838b) (w 0x4340e68cd49a77 0x1b54367867e9ccb 0x120424187f68d9f 0x278448b46d58a86))) (q (q (w 0x399e2ec8c7493c3 0x2542735c61d0dcd 0x71c66982590582 0x39e60868367062a) (w 0x39ee04c813102a1 0x399473c825f0f06 0xc3c17882f319a6 0x4341b38315038e)) (q (w 0x176450a8b269ccb 0x4c4096882e942b 0x16942e88afa9cf3 0x2fb43f54afb8d0e) (w 0x39f6240848711c6 0x39fe243848311c9 0x7400b80210045 0x1ecc2a84e818fea)))) (q (q (q (w 0x3a0e37489f68f67 0x3a16248850d0aa5 0x137626c84dd0a79 0x3a1e14382910c6d) (w 0x2d52744c3911609 0x99c2f44e8b8402 0x2bca746c6310c6e 0x9f41a04af3873e)) (q (w 0x6440be817f054a 0x1e541f7427d8326 0xd063768c5e854b 0x14fa3cac6790971) (w 0x22f262fc541085a 0x145f448bd800a 0x1c4e002871297d3 0x1c7a007c005001d))) (q (q (w 0x1438c471f800a 0x1c76002871c8e33 0x1daa3b4c0050ed1 0x143b2476b800a) (w 0x1c5e00287168ecb 0x92a3b0c0050ec1 0x145e1424b800a 0x30fe0028c3e9787)) (q (w 0xafa4d2c0051349 0x1462c42bf800a 0x31760028c5c98b3 0x1df2646c0051919) (w 0x145f7477d800a 0x33fe0028cfe97df 0x22e26b4c0051ad1 0x1471548b9800a)))))) (q (q (q (q (q (w 0x160028e369c57 0x206a71bc4d1101d 0x40c4674e8f89a2 0x1d740fb4e9181f2) (w 0x1c743b44e938e3a 0x3a5e1f3858e9d2b 0x167274cc9610659 0x3a6e2af82010b56)) (q (w 0x8c274ec0a10461 0x120c3fd4e9f83ca 0x9bc32a4ea191d2 0x1c4c3914ea384f6) (w 0x1d42752c0930e47 0x7d2753c1c30e3a 0x3a0a0fac7650eb2 0x120431b4e838d02))) (q (q (w 0x1a0434189269d53 0x5c00e882e9d57 0x104a756c9050042 0x14147114eaf8e3e) (w 0xf741fe45058a2e 0x19942c6451788e6 0xc1a759c31f1d63 0x178c4d24eb58372)) (q (w 0x1afc36086a10d3e 0x8e401c82329d6f 0xa0413f81829d73 0x292e0d58a4a9d77) (w 0x1e9e3b187a709ed 0xc0c182802f1d4d 0x35ae13f8d6a9d4f 0x266a75ec1d70afd)))) (q (q (q (w 0x146c3cd499b801e 0x7ec50f4ebf8a3a 0x1a14193832b143f 0xc9c50f8ae29d83) (w 0x2b8e4e486e6943f 0xd4245fc68b117d 0x2ca2761c6730cf6 0x2a042d24ec583ca)) (q (w 0x3b261c889369d8f 0x892765c2e51ba5 0x3b3e0468ecd8372 0x1692768c2010b49) (w 0xd544d24ed383ca 0x3a6e3458e9a9dab 0x12043fa82df1255 0x17c5404ed78906))) (q (q (w 0x3b6e2d3859c9db3 0x34dc1878d951a41 0x1ac2cd4d21821a 0x174c2e88d958b3a) (w 0x3b7e0468dc09dbb 0x2f72770c08d11c5 0x7b418d4bdd8ce2 0x6e464b4ee385ca)) (q (w 0x564072815a9dcb 0x4bc09a87829dcf 0x3bae2bc89129dd3 0x238a776c1ed0445) (w 0x6c45834eef95b2 0x173c11284051de3 0x22c1124ef38ba6 0x15f40d888e31deb))))) (q (q (q (q (w 0x3a042e985cf055a 0x106c212842105be 0x10041f18c9e9def 0x22c21284210836) (w 0x21bc77b83c711c6 0x109421082df1d02 0x1a342e04ef78836 0xbe433f4ef98b02)) (q (w 0x43408584ab1dd2 0x20640ad8ee702b2 0x24bc77786910d1e 0x1bc2bc857d1df2) (w 0x175410e82230362 0x21bc2e985cf04ba 0x56c0858ee88d1f 0x170404686911032))) (q (q (w 0x24be037886f11c6 0x11c7748ee11c45 0x108420d892f0af2 0x16042e985cf084a) (w 0x21bc0f688a5064e 0x10c774492f83ca 0x234348881902b6 0x15dc2be88e30b82)) (q (w 0x174c2e7806f125e 0x7b445283270b02 0x24da497c1e510de 0x15e42c085c10dea) (w 0x1a3c49782250362 0x3b242e985cf055a 0x1a3e43789131dee 0x174c2e785c10af1)))) (q (q (q (w 0x1a2466f88a4925f 0x24dc2e885d50dbe 0x3b24156892f0362 0x21bc4898ef70b02) (w 0x17844d24cdf8d1e 0x3b9e0f68a309dc3 0x1a0436f4eef8242 0x1a3c66f89371def)) (q (w 0x1a3e76485d10baa 0x222a66fc6f51ded 0x8740d881b9163a 0x7b40058819055a) (w 0x1a2428c88f5114a 0x21bc36f86e30ce2 0x1a3c2ea85d11d92 0x3be60f6800a9def))) (q (q (w 0x212c73ece7d0c71 0x1bbc49985d904ba 0x1bec75686f91256 0x3bdc212841b0842) (w 0x280a347c2ad0d1e 0x356c1954ef783da 0x331c34d4d5b8652 0x3bee0438222998f)) (q (w 0x36ea347c68f126d 0x18e424389050df6 0x1b1a77ec5d10bb2 0x24cc363c6ef06de) (w 0x3bf62ea85cf1dfa 0x1b1e2ea85cf0d8d 0xb6474082ad1df9 0x24ac20d84250842))))))) (q (q (q (q (q (q (w 0x3bf6764868f05b6 0x256c08681211c45 0x106c0e7831111c6 0x238a77fc4250842) (w 0x178431c4f0192b6 0xd4c7568ea7090e 0x48c09283ad0a56 0x3bfc44582e51e02)) (q (w 0x1a2428c88f5114a 0x106c36f86e30ce2 0x84c46184250842 0x3bfe2ea85d11226) (w 0x39941758ea71115 0x49427986b9134a 0x1714780853d0246 0x108475682131186))) (q (q (w 0x278a781c4250836 0x3bc4458f0586aa 0x31c04c81511672 0x3c1e2108259032e) (w 0x70c44583550605 0x4c43c1802517ba 0x19c41758f07025a 0x3afc37389a50e9a)) (q (w 0x181c78185190a36 0x18dc2ef85e10c12 0x84c46185c50c72 0x3ab424385d50ba2) (w 0x10847408eff0df6 0x5425eec41b084a 0x2ebc1158f03820e 0x23d45ee88a50266)))) (q (q (q (w 0x52c04488e28457 0x1a2447a88a50242 0x6642a085190dce 0x3ab4243822b1c46) (w 0xab477f83a70df6 0x109421082d91d02 0x1a3c16d892b0836 0x3bf42ea85d11d92)) (q (w 0x8ac36389328457 0x1a3e1f183fc8457 0x3ab2115c22b126d 0x176434b870d1cfa) (w 0x212c1568d291266 0x16b4495868304ba 0x106c21285a9192e 0x1b1e115891f0842))) (q (q (w 0x6e444583670759 0x2343638691044a 0x16a42d88c9710de 0x1094210841b055a) (w 0x238c764822b123e 0x166c76e8a808d8f 0x174c21085d10d8e 0x1b1e115891f0d06)) (q (w 0x65a5eec6870dbd 0x1fd273ec06300ce 0x100c437808905b2 0x2f7449b4edd945a) (w 0x1744764822b123e 0x1c7c1524efd8baa 0x3b5e76b88e2854b 0x2341128ef10801))))) (q (q (q (q (w 0x2347794eff8b86 0x3bfe77f88e29de7 0x3a0447184851db9 0x1094210841b05b2) (w 0x174c2e78efe9e0f 0x2bec49b4eff90de 0x79477f8f0987b6 0xab443788e315b2)) (q (w 0x174c12e884b04a6 0x3bf4115891f0c9e 0x10842128e230d8e 0x3c2478346c78836) (w 0x193c49586c7045a 0x174c12e884b04a6 0x10842128e231dfa 0x193e115891f0836))) (q (q (w 0xc3447a8a331115 0x7941138671114a 0xf6c24e859b1196 0x3a0449584851dba) (w 0x174c2e882d905b6 0x247c77e864f074e 0x10842128e230456 0x3b9444546c78836)) (q (w 0x6c44b0830d0af2 0x234111822503ca 0x174415686c710de 0x3bf41d385d30b9e) (w 0x106c21084251c46 0xc36327822b123e 0x193e18f866714e5 0x15da186c30d11c5)))) (q (q (q (w 0x3b32363c5d30b9e 0x169c4718c970116 0x28ce21284210836 0x3b760d881b91dd5) (w 0xab40458ee5844a 0x21bc16f8e810b9e 0x108421285d305b6 0x173c7724eeb8836)) (q (w 0x384c2bb4ee58ba6 0x173c1298efd8af2 0x3bac4714eff8ba6 0x79476e821c9dd7) (w 0x127411385789dbb 0x238c24283fd07b6 0x173c2e886c7078e 0x3a04115891f0ba6))) (q (q (w 0x106c212842105b2 0x3c1e34389368d8f 0x80c7838a810b35 0x17442e9822b123e) (w 0x78c11b4f078842 0x1274706805f0022 0x10842e882531e0e 0x1b1c115891f0ba6)) (q (w 0x1b1e775892b05f6 0x174c43785cf1db9 0x5440348e0c9dbb 0x174c24e806f0842) (w 0x325c58580ef0ba2 0x16743458eff114a 0x1b1c4378ee51dba 0x108420d85d1055a)))))) (q (q (q (q (q (w 0x8ac48f85d3084a 0x19a2363c2fb061a 0x28cc7404e0d8946 0x108420d82ad05be) (w 0x28ce115891f084a 0x1bc35c8ded02a1 0x3b5c51486390a7a 0x24cc75688e31a1e)) (q (w 0x349437d851907b6 0x1a1c36f86e715f6 0xab4519892b126e 0x212c2e885d504a6) (w 0x1094210841b04ba 0x8ac48f8ec90ba6 0x28ce43786c7061a 0x3b245198e2d1149))) (q (q (w 0x40c0a84a33861a 0x1e0c77489ba9bdb 0x2a41eb80488f07 0x3b5e1eb857c9377) (w 0x8740d881b91226 0x79443785d30b9e 0x165c1058783055a 0x1b1c115891f1466)) (q (w 0x3c0a76ecec9061a 0x3b74106806700ba 0x28ce18682591466 0x349276ec123098d) (w 0x24cc49b8ee58d0e 0x238c24286390bb2 0x24ac15682d91d02 0x28cc2d58c9705b6)))) (q (q (q (w 0x108420d84250d8e 0x1744764822b123e 0x1a2c099832e8837 0xc34115891f1d92) (w 0x65a197c41b1116 0x2a02212c06900ca 0x396444546c78842 0x1a402f830d0836)) (q (w 0x1a0c57b46c78d8e 0x19c02e81509467 0x16942cd822d041a 0x247c2e982590ba2) (w 0x43419786c70456 0x8ae186841b1116 0x222c115867112ad 0x2a52115c30d0836))) (q (q (w 0xc362e885d50a32 0xcbe0908c0d14e5 0x174c2e8868b1da1 0x1b1e29586e68837) (w 0x2b5a54ac5350c71 0xf40bf46f38de6 0xba45f4403d8302 0xf8c6a24af785ce)) (q (w 0x2463918090981b 0x1c8e1f681251699 0x22945a6c1ed1819 0x1b8c344851911ea) (w 0x35162e885d50dbe 0xc8272cc74d0ec9 0x2341124e8183da 0x3ba63b587d29da3))))) (q (q (q (q (w 0xb8c5434eeb8c1a 0x3c1e0d883029dff 0x366a784c6091349 0x6e463a4f0b8d0a) (w 0x132a787c5d91e1b 0x3c4624083e31c3a 0x3c4e70b871d0eb9 0x175449b8ec919bd)) (q (w 0x7b45be4ec98ba2 0x25143318d8e9e2b 0x3c6608384ba9e2f 0x251278dc69f1349) (w 0xf342b44f1d8cce 0x27bc47145698376 0x3c8627886ba9e3f 0x2f72791c09502b1))) (q (q (w 0x174437c85d50722 0x17543448a749e4b 0x69c47a4a758ba2 0x238c1c886e30a32) (w 0x2294792891f0ba2 0x206449b86f914ea 0xe241d84f259256 0x3ca60d8857c9e4f)) (q (w 0x3aba795c4f30a79 0xb9c1814f2d81e2 0x2c4e58982bf1e5f 0x1efa798cacd1d29) (w 0x4dc55847bf8e2e 0x2e52558c4a905ee 0x150a799c1ef07da 0x3cd623c84050862)))) (q (q (q (w 0x11e41e48c830a85 0x3cde23889d49907 0x3ce63b487450339 0x2c26584821518e9) (w 0x12e2779cef311c5 0x1c6279dc0ef0a16 0x252a79ec76503d6 0x173c2ea8f3f86de)) (q (w 0x12044714f419266 0x1b1e1ce86c69e87 0xde40f68bdd123d 0x4847a2ce271c0a) (w 0x1bec53a88f5114a 0x206443785d10baa 0x17547a24f47926e 0x247a7a2c1210ba2))) (q (q (w 0x22927a4c32103da 0x24127a2c8f51e8a 0x1bec3714f479e8e 0x24dc2e883791e97) (w 0x3d364828f470a32 0x3d3e34f84d70d75 0x229434381211e91 0x29d436e88f51e93)) (q (w 0x17442ea8f4d0df6 0x20647a38519126e 0x3d1236ec90510de 0x206449b86ef14ea) (w 0x25ac1834f4590de 0x3d1e1128143028a 0x6e44898f431de5 0x3bce65d888b1e8e)))))))) (q (q (q (q (q (q (q (w 0x2064792886f0dba 0x15042798bf29e87 0x1e047a18f478a7e 0x230c2e2831706f6) (w 0x3d144998f250dba 0x7b457d891e9e87 0x132c70283db03ca 0x97442582530242)) (q (w 0x3d0c4524f458ba6 0x21bc40c89371e8a 0x3bcc4524f4391ea 0x21bc36e8f431c4e) (w 0x1c7a779c8191e4a 0x3c7a7a1c11b023e 0x23d436e8f251de6 0xa5413587689de7))) (q (q (w 0xbac5f9858d0c72 0xc7c38e871f0cca 0x20403a821d1cbe 0x146c0908eed03da) (w 0x1a1c47a88a5123e 0x17541bc86e70d12 0x24dc46185c50ba2 0x3c9436e886f1032)) (q (w 0x3d2278fcef30a32 0x17541c886e70d12 0x23d47a4c5190ba2 0x206449b8ef31e3e) (w 0xfac2654ef390de 0x6dc09f80f10e32 0x32ec4458303060a 0x18bc27984130a82)))) (q (q (q (w 0xcec35e86bf0bbe 0x1dec3c08761067e 0x24cc3be837b0ef2 0x3d1445286891a4a) (w 0x24dc46185c50ba2 0xadc15886dd1032 0xde4792886f1de6 0x134c25a433b91ea)) (q (w 0x14cc35c830501de 0xdee2788ec90dba 0x18c435e84571da9 0x127c1bd88c30b8a) (w 0x131c265896b0cbe 0x13d427982b70562 0x21bc7798f410a7a 0x29f21bdc6dd1e4a))) (q (q (w 0x1d5c38c860703f2 0x18c43b08765134a 0x4fc45e86b906aa 0xdec08d811f0286) (w 0x171429e84f309ea 0x222c15b82b11186 0x22947798f411976 0x21bc40c833b1c4e)) (q (w 0x3c6a1bdcf250dba 0x18bc29d86bb0d42 0x17141bd847d08ee 0xadc15886dd1186) (w 0x3c944378ef31e82 0x1af41aa888a86f7 0x18bc4d286a11976 0x150462f84f308ee))))) (q (q (q (q (w 0x389c452837b0a7e 0x1b7440c88c30b8a 0xcec7a082b70562 0xcee792886f1de6) (w 0xdee35083550d79 0xcec47a43eb934a 0x1afc27a89a48677 0x7b418f866105d6)) (q (w 0x1a1c452891f0242 0x1df41bc86e70d12 0x175428e851b1e92 0x24dc46185c50ba2) (w 0xcec7a088f50a32 0x1b7477982b1056e 0xcee792881910de 0x1a242e885d50d8d))) (q (q (w 0x1b760348a808d8f 0x1b1e48286c7126d 0x24dc57d8f01123d 0x381426581e507b6) (w 0x1b1c4528a7d8242 0x174c12e884b04a6 0x3872363c8f51032 0xf6c47184cb0902)) (q (w 0x1b1c40c833b0836 0x99c318441b9e4a 0x1bbc53a42678c6e 0x247c78888e29a4b) (w 0x29d653a89369dab 0x206447a841b1da9 0x29f220dcf250d8e 0x174c12e884b04a6)))) (q (q (q (w 0x23d420d88a51032 0x1b1e1f287188837 0xc3253ec3e50805 0x193a186c9370d12) (w 0x3b560908051009e 0x2852779c4d31381 0x1d843ab4f018362 0x2f6e1bc8bda9e37)) (q (w 0x174449b86fb1839 0x3c7e482841b0a32 0x26661a98b271331 0x177c35d842d0c61) (w 0x33de2288cf69e8b 0xea278dcf1b03ed 0xc4251ec537147a 0x51c077830f1332))) (q (q (w 0x8ac12e8259147a 0x175437386711032 0x174420d8519126e 0xcec7a08f1f1e4a) (w 0xcee2ef863084b3 0x1e043b3899997e6 0xa342c4837d0ef2 0x197c350831f14e6)) (q (w 0x1a1c48f82590cc2 0x17442ea83790dce 0x3d0428c88c30b8a 0x146c28e89371e4a) (w 0x3c7c18688a50242 0x9623c0c8190836 0x4843c089670722 0x206420d830d114a)))))) (q (q (q (q (q (w 0x38aa12cc8f5126e 0x2b243be89e301e2 0xa3428e88c30b8a 0x484172831f03e6) (w 0x247c34488a511ea 0x14641bc86e70d0e 0x24dc2e885d50836 0x3d0440c82591116)) (q (w 0x1a8a186cf1f1e4a 0x1de43b3876109ea 0xa3418686a106fa 0x48428e851b063e) (w 0x1a2445288f505ca 0x17541bc89370dce 0x146446185c50ba2 0x3d0440c8f1f0836))) (q (q (w 0x3412186c2591116 0x23d23c0c5d10baa 0x24dc3c088a51d96 0x206412c888b061a) (w 0x247a12cc41b0a32 0x3a1a186c40307c6 0x143c6da441b890a 0x444553450f8e0e)) (q (w 0x206604a8e308f03 0x12ea51ec1e50b21 0xe446dd4e318a16 0x241437d85d11b77) (w 0x1dcc1ad4905926e 0xec3c14f1f8e2e 0x6c42be815100ba 0xc14181891301de)))) (q (q (q (w 0x9642e985cf17b2 0x27c6f645cf864e 0x21bc4db87831bdb 0xb8c1d483530b9e) (w 0x24cc5db89951116 0xe2c69281331256 0x8ac3448a750df2 0x2bea2e7c93704b2)) (q (w 0x94c0f283191c86 0x1e0e2e9825d1096 0x11fa53ac4f102fd 0xa5431b447f89ea) (w 0x8ac1c88a90976f 0x247a445c88b126e 0x104a3c1c1ed0f06 0x24bc4894a918a36))) (q (q (w 0xd4c18181b10372 0x17443778ee5075e 0x244e4378ec90456 0x242497c1250e31) (w 0x230c7548637090e 0x34964828259027a 0x1ca412c813d01e9 0x397c70281250e26)) (q (w 0x28a44714e439186 0x247c34385a507b6 0x390c0f281ed042e 0x17444f18303036e) (w 0x229417289370ba6 0x3b26482888b0b9e 0x88c10e81b71a49 0x38141588295024a))))) (q (q (q (q (w 0x17143c1877d1cbe 0x24dc2e788a51116 0xaec03e82248f07 0x1d0438e819b036e) (w 0x48c0f387610ed2 0x1e0c18e831b024a 0x1714764835506ae 0xb9412c813d1186)) (q (w 0x1f62e788a51116 0xa54692c77d1c55 0x130c2c785910cba 0x7b43918e5f063e) (w 0x1a8c343891f1dc6 0x146428e85370dce 0x17142e885d500fa 0x229444582e51186))) (q (q (w 0x1f648289370b9e 0xd5c3c1895d0ed5 0x13cc23b841306aa 0x14fc2a08c5f1d92) (w 0x229417288c30b8a 0x1e0e482888b0b9e 0x197414a8ac91a49 0xc7c261858f0b22)) (q (w 0x3b8c0f687231cbe 0x14743738687123e 0x24cc03e87830a32 0x175449583911226) (w 0xb9446185c50ba2 0x2294482888b10de 0x238a03ec9370b9e 0x1be45ee891f1a8a)))) (q (q (q (w 0x21bc2e885d50722 0x3d203ec07d126e 0x21be38987838e52 0x238c57d84870619) (w 0x1bc0508ed90fea 0x94c72181e50462 0x174c210825d1096 0x1f412c89370456)) (q (w 0xc14181802f0362 0x173c45282e5120a 0x8ac4d842539116 0x24ac537825284b3) (w 0x8ac1c882590df2 0x7cc3914253926e 0x1d3475b81c284b3 0x17144d2876509ea))) (q (q (w 0x25ea12ec9051186 0x1af435f81c30ea6 0x1632186c8c3164e 0x974210c28d052a) (w 0x84c186865d0d42 0x1be4495851b0a3a 0x247c37186ef1266 0x175428c86e70d0e)) (q (w 0xc14181802f0ba2 0x8ac12983a906a6 0x241403e89370722 0x222c2e788a505ca) (w 0x98c54a86a28b8b 0x7c412e45d384d6 0xc342e286a10636 0xc14181802f0ba6))))))) (q (q (q (q (q (q (w 0xd4c4958933123e 0xea437c86ef0d0e 0x146c1c886e30dce 0x84c12985190a3a) (w 0x229444582e500fa 0x17442ea89370b9e 0x32a203ec9050456 0x9b431c422b85c6)) (q (w 0x976240853c84a7 0x18da03ec07d11e9 0x47c0a4430d88ae 0x114431b45c580ea) (w 0x14ac1a045cf88b2 0x174622a84c88683 0x13222e9c1250e3d 0x17567a1871f07da))) (q (q (w 0x31ba391c4db0cd1 0x1bdc37147538a56 0x1fd6308852b073a 0x7e2425c39d0dd5) (w 0x222e1108225050e 0x882452c6fb0759 0x1de41be48c380ae 0x23d635086bc91c7)) (q (w 0x24a2482c75f1115 0xe2c45249138c62 0x71411148a586ce 0x58c0c741c58442) (w 0x1a2c3448926923f 0xdac5d9492b865a 0x41460a49339956 0x160e2c18668820b)))) (q (q (q (w 0x325249bc9b30ec9 0xbc112495d804e 0x25403649b3804e 0x172c3344a6f8172) (w 0x1d5c4454a958b9a 0x113c22b86309767 0x31be1578764982b 0x18d264ac3890759)) (q (w 0x18d615882230522 0x169c308855f1c15 0x32ae3cb87a49953 0xcc26a2c3dd07c6) (w 0xac43b24e438d12 0xad46374eb7856e 0xa1c0488220856b 0x2438c8765056a))) (q (q (w 0x31be1aa8f2e856b 0x245f482b50439 0x104c3af81f8856b 0x1aea764c3dd07c6) (w 0x1bec6d64f258cc2 0x3cbe031820e9b5b 0x3d060cb846d0dcd 0x60a461c0511185)) (q (w 0x1341104f498166 0x230e46184c900a6 0x2b4a7a6c4330c71 0x3d342094ad3807e) (w 0xe2c6164f4d97e6 0xbf43344c2d8d12 0x6b40d5832885fb 0x3d4e03782229ea3))))) (q (q (q (q (w 0x48c0714f5583ca 0x3d6609184c89eaf 0x3b6a7adc61117b9 0x3b6e343855f0c22) (w 0x3d76344838b0dc1 0x3d7e1f280790801 0x15da7b0c6730aed 0x48c6034f638b4e)) (q (w 0x3d962fc81da980f 0x3ca21f7c1ed07dd 0x157c7b14f298bae 0xe1603e83849ec7) (w 0x276212fc07d04bd 0x1f44be49d980fa 0x283603e8a0c92fb 0x286a3efc07d0fbd))) (q (q (w 0x1f451a4a1b80fa 0xd8e03e8362946b 0x27fa52cc07d14b1 0x1f458149ff80fa) (w 0x2c6e03e8b1a9607 0x2ee258fc07d163d 0x1f44e14bb980fa 0x272603e89c89387)) (q (w 0x2e925a1c07d1685 0x1f45df4ba580fa 0x2bb603e8aec977f 0x5a5e4c07d1791) (w 0x1f45a7401780fa 0x2bbe03e8aee969f 0x2fb24dfc07d137d 0x1f400e4bed80fa)))) (q (q (q (w 0x8603e8020803b 0x33225ccc07d1731 0x1f46734cc980fa 0x2d0603e8b4099cf) (w 0x273a668c07d19a1 0x1f469149cf80fa 0x2d1e03e8b469a47 0x28821d0c07d0741)) (q (w 0x1f46bc4a2180fa 0x357e03e8d5e9af3 0x35b26b9c07d1ae5 0x1f47144d6d80fa) (w 0x267e03e899e9c53 0x254213ec07d04f9 0x1f4301495180fa 0x3b0603e8ec08c07))) (q (q (w 0x292a571c07d15c5 0x1f450f4a4b80fa 0x18e4145860e80fb 0x4cc0a84a1f8c62) (w 0x3da641088ad1ecf 0x3dae00480df1335 0x21644278edb1089 0x18e27b6c1ab1082)) (q (w 0x3dbe318860f0562 0x356a3bac6a10ee9 0xd9c62d4f71967e 0x5c4194f73915a) (w 0x3dde09c83269eeb 0x1f627bcc6111c15 0x1c5c61e4f7b96aa 0x3df61b78bd4987b)))))) (q (q (q (q (q (w 0x3dfe00b80210fb1 0x1f6a7c0c0210f99 0x3e0e00b8021003a 0x3e1637d86f9120d) (w 0x38f2708c5af1c21 0x36dc4464f8785ca 0x3e2e1b283849f13 0x2c0a7c6c6a11879)) (q (w 0xb6c3718c530c32 0x3dd27c7c3910df2 0xe127bac021003a 0x3e461d683b3059a) (w 0x16d40e585ef0af1 0x1ce03984029f27 0x3dea7cac2b30335 0x6b400a801b0356))) (q (q (w 0xe7403e4f7b803e 0x265433b86e080fb 0x3e5e3448133073a 0x3e563a18f950ec9) (w 0x3e664be899f0751 0x26c47c88361133d 0x3e7637788291f37 0x3e7e00b80210f75)) (q (w 0x3e861c2899f0761 0xeb27cdc6ef1f35 0x3e961b78fa38722 0xecc1d68381133d) (w 0xd8c4cf8bd28703 0x36725e9c38106c2 0x31c470b4d9d873e 0x3ea633083029f4f)))) (q (q (q (w 0x3e026efc5ab1bbd 0x1afa7c0c017003a 0xf942644fab9f52 0x6b40d483109f5b) (w 0x3ec671c81969f5f 0x97c34383970dc6 0xe7c6cf4bbf977e 0x1a1c1cf8e6a9b3f)) (q (w 0x3ece30286e29cd7 0x3eb25dfcd9f177d 0x17642b54d9f824a 0x377e0e78dde9f5b) (w 0xec27dac1171329 0xdac7d04fb7870a 0x1bec7c8cf9106be 0x3ee605e80d29f43))) (q (q (w 0x20ba038c0710295 0x97a7ddc0f90206 0x97a7dec2c505a2 0x5fc0558fbf82c6) (w 0x97a7e0c3630306 0x385a7e1c3990726 0x38644934fc58ab6 0x350e1668d429f8f)) (q (w 0x2c127e2c7571f89 0x58413e4b058cee 0x2640b088329f93 0x20a40a8827d013e) (w 0x14b42978eac84fb 0x3f3617b88be9f97 0x292c735867315f5 0x747cf4fcf84be))))) (q (q (q (q (w 0x3dfe00e8f7e9f3f 0x8b611682270af5 0x232a7e8c6090c6d 0x7da7e9c8bf0cf6) (w 0x397c6038fd5851a 0x3f661008e089faf 0x5fc7ccc1631f31 0x3f761d482cd1fb7)) (q (w 0xea422382d90169 0x3e644be8fdb02f6 0x3f260968fc8888f 0xeb41d982cd12f9) (w 0xd844cf8ba49fb7 0x20ba5d2cfdb06da 0x3f227efc1370272 0x1342004fc9803e))) (q (q (w 0xc0a7f0c3e50992 0x1c3c5104fe384d6 0x3f0c51d825e9fcb 0x3fa61b78c949fcf) (w 0x3fae0d688bf1089 0x3d827e9c5af1fa5 0x3d8668e85b50bd6 0x70a7f6c7590f35)) (q (w 0x3fbe183830504d2 0xeba7f8c42d07f9 0xb045814ff399a2 0x233a1c0c3811636) (w 0x16827fac139026e 0x3fe62d88ff7978a 0x25fa7fdcb0d0b39 0x1227fec8871756)))) (q (q (q (w 0x40062bf8fff9012 0x400e013803117c9 0x2e2a802c26d1879 0x3f0c4e34b8b8a32) (w 0x402671c8194a00f 0xb4476cced90471 0xa9c586846504be 0xc9c2d889611196)) (q (w 0x1a1419682f50cf6 0x40362d88a36a017 0x233a535c1cb14d5 0x111a807c12d0262) (w 0x25361b3894d135a 0x23024d6c6150b39 0x124c460501189fe 0x289c5fd5013891a))) (q (q (w 0x4840a34bfb84be 0x405e29488c0a02b 0x30d280cc52d1181 0x16d42bc4c35812e) (w 0x17e412f501b8bd6 0x407e09687d8a03b 0x40862dc87090d35 0x251252bca57158d)) (q (w 0x2643e750238a32 0x15e42208600a04b 0x40a638c8ebea04f 0x2dc646b8b710d89) (w 0x40ae0fe82c30465 0x40b62dc86fd0d35 0x97a6f4c6831bd1 0xc3c18a82f1038e)))))))))) (q (q (q (q (q (q (w 0x30d2818ca59205f 0x1bd44934c35859e 0x3b862ef8ee0a067 0x20ca81ac1990ff9) (w 0x9dc1d95037825a 0x214e1c88852a073 0x3a4a617c605185d 0x114c319503b9d0e)) (q (w 0x1884373503d8c72 0x404628690108c43 0x40fe29185271181 0x39d280cc52f2031) (w 0x2242014e758d02 0x11947de8ed8a083 0x22fc7e982f512c2 0x3d0c2094ed98402))) (q (q (w 0x3f4e15686389f7b 0x3aba821c61b1501 0x8047fc504587ca 0x41267e18ec0a08f) (w 0x407a825c66d0af5 0x4b43e7501f8262 0x1b644b0504d8262 0x16c410088bf064e)) (q (w 0x4146027858ea09f 0x1f32108c2990421 0x5fa14cc1370272 0x37d20c3cfdd030e) (w 0xab431b4df58b56 0x41562db8698a0a7 0x350e1c48d432091 0xc7c82bc28d0ef9)))) (q (q (q (w 0x179a82dcecb20b3 0x66469647bf8f7e 0x267c1d2819e9a5b 0x28ee1cb8a3aa0bb) (w 0x155a82fc6872011 0x417c74450618922 0x378c46086ab112a 0x1b8c2a885550872)) (q (w 0x411a44ac3910a56 0x16dc5e050478d0a 0x418e2d8869aa0bf 0x419609781350fd1) (w 0x3f0a833c16502f9 0x16dc34a50698392 0x41b61ab9056a0d7 0x3afa837cb030765))) (q (q (w 0x6ac11950718eb2 0x3ae40f150738352 0x41de1ab877ca0eb 0x3aba7fcc6831ff1) (w 0x3a5283cc3ed07d2 0x39640e1507b83e6 0x41f635889909cb3 0x60a4fbc61b13ed)) (q (w 0x1ec7a1507f86a6 0xbd44d6825ea103 0x1a2c7e183310cf6 0x420e1348f1e935b) (w 0x120c2015085866a 0x42265868d62a10f 0x422e08f83ed15d5 0x4236296852f1efd))))) (q (q (q (q (w 0x406e0d4901b109d 0xeb414dc29b137d 0x118c22d8552a11f 0x423e8478b1aa123) (w 0xe12849c48316ed 0xdbc4c050959086 0x19163228b98a12f 0x2faa84cc08b1451)) (q (w 0x2fae35286df08d2 0x3ada58ccb1919b9 0x664520509b8e32 0x391e0cc8e469483) (w 0x42764208d5f0fe1 0x222c11287591d6d 0xec41b08beca13f 0x356a850c389169e))) (q (q (w 0xc9a851c3290e36 0x5844a750a58546 0xc240d0887ca14f 0x42a615186228343) (w 0x76a855c5f312f9 0x49426350ad84ee 0x15dc7b2857aa15f 0x3b9630e8ee49ecb)) (q (w 0x87a858c61d0b39 0xea419382ad03ca 0x42ce0998b8e843f 0x3527fdcffb0b41) (w 0xe1477250b5817e 0x3fca772c36306da 0x743f450b792fa 0x3d4285cc021002e)))) (q (q (q (w 0x292c85850bb8712 0x97a858c68704be 0xfd430a8613084e 0x17cc33986a70d52) (w 0x184c61550bd8be2 0x17cc12f46138c22 0x2bd61658af4a17f 0x97a74cc68b1d31)) (q (w 0x38545ae4827904e 0x1bf42f5866b0cda 0x9bc2bc4b5d8b66 0x79454b4e159dfa) (w 0x430e0f2849ca183 0x29fa6a4c5a71a91 0x2ac85a46238c46 0x29fe676825f0c4a))) (q (q (w 0x562676cfc30fbd 0x1aa480e50b58266 0x17e47e18826a03b 0x14bc85c48278d96) (w 0x1d40a550c58a5a 0x1b2480e86cc80eb 0x2fac311501d86c6 0x431e03c8a288c47)) (q (w 0x3412864ca3b04bd 0x181c78450cb8c36 0x4cc7d88d049e13 0x2b42254fb1873a) (w 0x433e0d98302a19b 0x5fc868c1311d21 0x435603c8222a1a7 0x31406082a91d8d)))))) (q (q (q (q (q (w 0x3b1e099901e8553 0x2bca80fc43118b1 0x1bec7444af38a5e 0x406e0d7901a9d13) (w 0x2b8a657c68b195d 0x240484ae38d12 0x266e004899a8123 0x3d5a152c3b90549)) (q (w 0x29645fd4f5785da 0x40be669902e97f7 0x286a85ec5ad2179 0xef46a24a1b9f5e) (w 0x3b862e38ee09a8b 0x22527d7c3b920f1 0x172478448958df6 0xaa615082a89e13))) (q (q (w 0x24ca529c1f114a5 0x1c7eb49338722 0x3f5e3778bd2800f 0x3b2276cc5af1db1) (w 0xedc7a64ec987ca 0x365c0088cf29e9b 0x1b2c33e84b90aea 0xc5428a830f0cee)) (q (w 0xf62679c3750226 0x110434d856f008a 0x1b14266866f0966 0x1bfc573866b0a12) (w 0x26be5ab89ae8d8b 0x35125abc4a31ead 0x3e47e44d458b96 0x24ce37c893281f3)))) (q (q (q (w 0x209a6cbc3b91d91 0x2ffc7a6482786c6 0x11ec0428eae97ff 0x1b3435490be9d93) (w 0x5327a6c3630d92 0x13f45b84f578112 0x19dc19844fd8d4e 0x149480b4fc98cd6)) (q (w 0x3b6423286dca02f 0x3f9a36ece9b1c32 0xf0a5bfcfc316fe 0x3b242004e9b8416) (w 0x30844cb4ec987fa 0x27de34389f69843 0x183a0d2c7610349 0x5940c950799dd2))) (q (q (w 0x435e0db8306a17f 0x4366336867b167d 0x18821bac37517e9 0x54a310c52f073e) (w 0x186c6854bf58136 0x342286dc55f0b52 0x154a684cc2b0c3e 0x405c2a950dd891a)) (q (w 0x437e37e8b36a02f 0xcaa870c9550305 0x4cc871c66d0cf6 0x439e09c87cea1cb) (w 0x6bc42c861116e5 0x19cc3644b738356 0x19ec17a90b0a1d3 0x42c610089c91c12))))) (q (q (q (q (w 0x219a81bc131206d 0x6e40d050eb9552 0xc1a876c5150343 0x46c0a350ef85d2) (w 0x43ce55488e6a1e3 0x7e287ac1371065 0x1a9c46b50f7809e 0x534046889891af)) (q (w 0x35be33a8d6ea1f3 0x3e7a2a7c48d0a9d 0x28da87dc5010a22 0x1c0434a50fd8e02) (w 0x44063808fe8a1ff 0x23ac881c38b17d5 0x68428085112172 0x2aa446e51059552))) (q (q (w 0x43e687c8701220a 0x66438090ed2139 0x42843f150eda1f2 0x1c04046814d0332) (w 0x43b4414887910fe 0x25e451b50ed8d06 0x230c84f50f98d62 0x43ae87588daa20b)) (q (w 0x20f428a836f211d 0x235c7bf508f8d8a 0x14242ab87b31bca 0x25e4847889d099a) (w 0x43b487c85ad0d62 0x1464616887691af 0x3dfe85087e092f3 0x423e412814d0112)))) (q (q (q (w 0x218c84781991efd 0x217438086c510ce 0x16a487f508f904a 0x235e341908f11ae) (w 0x26026dac5151b69 0x4404403508f9dca 0x43cc43948d791ae 0x1aa460150a1903a)) (q (w 0x14541b786c9075e 0x207485081990712 0x43b602184baa143 0x12ca879c3d7151a) (w 0x41f4850456f8ade 0x245a850c8d71152 0xb1c4df50f98342 0x116c46050ff875e))) (q (q (w 0xa7435390170b4a 0xebc36485f7040e 0xe241b7850f203a 0x1c1c284868b10a2) (w 0x22a487c855f1212 0x428448487070a12 0xa7646b888f10e6 0x143e35288d312e5)) (w 0x14fc28c8c2d11d5 0x8d39552 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,10847144930335655264275),(4,548888),(5,423386197419933721),(6,140204713124056),(7,1769950938648330244),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(26,936845489248256133),(30,120958896783493),(34,120960776290437),(56,144128933447737351),(57,360328107061813255),(58,184665178586136583),(62,9408663730893022838934),(72,21761550277852453192908804),(115,1491011),(124,122060555886739),(130,1026941673467609241),(132,972877037260972165),(195,8117414162081753784468),(207,1107989974488637606),(208,77380587498685011130130452),(209,8855504633851362640020),(210,2150187981331801415933833607741446),(211,3800452665382795665433),(225,10773348923201055662084),(226,88255274414892394825711620),(237,810742502202318980),(238,1026919682631073957),(239,1026915284316102788),(240,1026919682362613892),(241,1026919682631049348),(250,262460819745340580137078677510),(251,10847144907794660253702),(252,10847144912193109417990),(262,819750800968704134),(263,1035923583082487942),(264,1035927981732978822),(271,57430913231707798522593288),(277,9076653868809680478247),(278,8449626707038779547815),(288,34155954870289455863111705),(291,138003474841748),(293,1806001728584532012),(297,508950742452011053),(300,56630687752199),(301,1026924081684324520),(302,508960090515800137),(303,102266259734690),(307,62129789599789),(318,549711875004376705654991257652),(327,30239925592079),(329,30240126828564),(332,1135007721545826428),(333,77380587498734498214191266),(334,626467481986069718777570181140),(338,30830486416546749686530052),(340,1108012517094187151),(346,144296838845400745107508655620808259977220),(351,33853833920188962826453008),(380,837769598330101906),(382,4501446951832683716645),(390,508950743660159024),(403,104465886920854),(407,391851654649405465),(412,441397847553171511),(413,563012083210911821),(416,140204712927415),(420,139102718148761),(421,1157563659545428159),(422,1108009767241474203),(428,8412530502476195242009),(433,139100905914530),(442,626470203840285485896094089361),(443,463926291520200745),(445,68726724976693),(447,1564726),(448,140749770662050),(450,140200551743650),(464,140204712583330),(474,80273342496835),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(487,1459208065542299652),(488,1459221259950268420),(492,125358017388676),(501,20771378196846996932004104412875571244),(503,807160482324201356930176049158),(504,12027736550504854511622),(506,9187550532977523703905),(521,15053020595190753755202),(523,923326993851793540),(525,508946893221715985),(526,932334193106534532),(528,56631426015279),(529,986377388634980484),(530,122059146903687),(531,119860593524899),(547,6936750483770304528516),(575,563003284902903825),(589,131956429430928),(590,1071984270166769830),(594,1751951388109856789),(622,53332421533776),(623,1837536825943253050),(627,1144052860663341242),(629,1157563659545469103),(636,37480611536681379444654146),(638,77380587588826834210087128),(642,1139532215585275928),(647,1153061709319733421),(651,436896997912944708),(679,8302034753247350743185),(686,213861857525859),(692,454917443333464069),(695,8744806155560351891666),(705,4501505510174121058354),(719,125358822563987),(721,1153061707843035311),(738,391835709247488007),(743,62128782958640),(744,427889798859579414),(745,123615875086332472095555588),(746,1012666085185398941849200246788),(755,13429734148748914294828),(756,307042076661112988414421516332),(766,1135039063399366860),(767,1080994217999302828),(768,1135039063399170220),(769,631425591254555267487008948396),(774,1648379043718479918),(775,1648378493358686254),(777,1085498917339742412),(784,1148555360443424943),(785,633902378470275652120437309614),(786,1144046262788145326),(787,1144045712428351662),(794,4169450593401734242312),(802,9408947495606993428642),(807,3210048751038498021398),(808,9445818464106941382829),(839,463918595744276548),(849,563000534513369133),(855,1144052860663316666),(866,16980582625),(867,119989097659022580941733892),(871,9482775003198496850098),(872,137997098647612),(873,436900845800595473),(874,8855085727059414687776),(878,8892371100948290150562),(881,1153061708313116862),(882,125355601207437),(885,1148557009375518910),(889,1148554810687815905),(905,1751936540138848260),(906,122058542596243),(907,1751958533056086060),(908,1787965337157812228),(909,140750106255527),(910,1823994134176776196),(911,1842008532686258180),(912,99516138307731),(913,441403896880578610),(915,3350793),(917,3252501),(919,3350805),(921,3252503),(922,9445881522745243041965),(923,3350807),(924,3219739),(926,3350811),(930,3318049),(931,3350817),(933,3219749),(934,3252517),(935,3285285),(937,1148550411231920273),(938,3186983),(940,3252519),(941,3285287),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(954,563003834994483255),(955,140754603188412),(958,477416199211565100),(960,125908847100037),(961,1747409850968719364),(963,3219781),(964,3252549),(965,3285317),(966,3318085),(968,936844941103079560),(969,3252551),(970,124809335308436),(971,14942340130748496445506),(972,218259904036963),(973,14610298737421724516418),(974,224307217989731),(975,216060880781411),(977,2990417),(978,222108194734179),(979,32040076413534073967444034),(981,3318109),(985,1153045214430691535),(986,3187055),(987,1139534415280095428),(988,80273342496875),(989,756685010740740136),(990,1026900988382969956),(991,277331515939669825596911108140),(995,729663412976517192),(998,1134987379439861884),(999,139647775719556),(1002,1080944183911415920),(1003,80273342496854),(1004,819735405523927094),(1005,1035908187637710950),(1007,1040435979809554582),(1011,77682818935626505307496596),(1012,80273342496840),(1018,1148550411634614455),(1023,999903583162974343),(1028,138554573168781),(1029,684627416702812184),(1036,972861642084851847),(1041,8781695141208258961583),(1043,76473782494107423305220258),(1045,972870438513442949),(1047,1008886589873487968),(1049,810728206269186100),(1050,1135039063399309484),(1052,17114300592),(1055,5839020087),(1057,140204712960173),(1059,17114800360),(1061,1148557009375518903),(1062,140203907317905),(1065,140204511797470),(1067,1139547611097506012),(1072,1153060609002791128),(1079,2435078315666797805572),(1086,486444288650321940),(1093,88859811120683203371794438),(1098,9408956502255955804280),(1099,1031448572636463213),(1106,140202833535157),(1112,486444289657053225),(1114,454900949786730537),(1116,2150098844208105591415719610859524),(1117,508963389318750249),(1118,2150098844208105591415721020260358),(1119,1040432131183288470),(1120,1117012568181407864),(1121,391858250309730311),(1122,7268841412844082880644),(1123,8560329705973257527462),(1125,8560329705973257527465),(1127,1116972980930379896),(1128,16912310332),(1129,626452971813732492391206821908),(1137,215508507377710),(1146,68726724984891),(1154,123616428434603792144596998),(1161,1080924390957080656),(1167,104466155225230),(1173,824256599484973158),(1175,119989097627488584571437060),(1177,1148553161084747938),(1179,262474118076966323544475885574),(1186,463922444504809545),(1187,436896998114320454),(1188,463924093772251215),(1189,139105000063164),(1190,99517145038996),(1191,95118830026900),(1192,103365905580194),(1193,1148541614803321040),(1194,108313439240333),(1195,12148162713),(1196,463918595274473480),(1197,463922444504735766),(1198,22542538678277),(1199,131401304367238),(1200,1071984270166614182),(1201,77380587588826834210062484),(1202,328780366661992465),(1203,67624126308374),(1204,1013432525396541492),(1205,51682885394454),(1206,138003475005588),(1207,9445872506202152960148),(1208,34088551882774),(1209,1153061709319864540),(1210,84122774044758),(1211,8707854093673298853940),(1212,1139511322313744424),(1213,15053034108739421585474),(1214,12819202210),(1215,60480052568134),(1216,140204712886460),(1217,990910679371653273),(1218,17249017980),(1219,32040039506532928642973762),(1220,140198068535438),(1221,1148541614937571544),(1222,140202833838296),(1223,119307280056392),(1224,17247993976),(1225,140200014823574),(1226,140200014921878),(1227,1153061709319864508),(1228,8275532637455916043283586448203842),(1229,1992356458997280194564),(1230,135802303979668),(1231,102266461036706),(1232,16712130646),(1233,139648245604404),(1234,262470492037476332793191841836),(1235,140754200232119),(1236,12617949331),(1237,1153054008510218409),(1238,596757225156310956348273868950),(1239,17181941941),(1240,17181958320),(1241,26391030702085),(1242,1148522370866495638),(1243,12282306695),(1244,140202833264782),(1245,8449347457471455756421),(1246,55529901023268),(1247,77380587498732848208527522),(1248,139102718148756),(1249,105015844151461),(1250,8781695141206178586793),(1251,855784546259771542),(1252,1148522920622260386),(1253,8412399913481976782872),(1254,120959433859220),(1255,140203907260578),(1256,17114800344),(1257,1153061707440652496),(1258,140752589668560),(1259,8560329678483520290951),(1260,9445746394416664862917),(1261,1044934630963486856),(1262,140753663148201),(1263,17181941936),(1264,74961813094420552090353724),(1265,32989040254996),(1266,121504424476732),(1267,12617900199),(1268,454896551270432809),(1269,9371954905175142088846),(1270,68725651243059),(1271,508960090515644448),(1272,13540387581146570522690),(1273,108307264643142),(1274,34088551882790),(1275,9445881522747994783951),(1276,122058542530583),(1277,83572547723273),(1278,463926290647785513),(1279,76171182117838041390874820),(1280,71939646596776409890603142),(1281,454892702644117542),(1282,130299711848496),(1283,115461875466333),(1284,5172623582532897940802930366758982),(1285,91812912316438),(1286,76171182117838041390874757),(1287,563012082606932016),(1288,32989040255012),(1289,11990861078954968186946),(1290,563012082606768164),(1291,8892267487367984693388),(1292,8560081976655388745861),(1293,1107986125795016852),(1294,9224412492627606724791),(1295,13503525628093758308430),(1296,140753663090850),(1297,508960090381426720),(1298,633898146676441616215547707565),(1299,1148555905367113890),(1300,508960089106333704),(1301,4169401049959085973529),(1302,360328107062009881),(1303,68726255394893),(1304,30240126844950),(1305,16711999713),(1306,17181311138),(1307,140754200363239),(1308,75264709141079201391853767),(1309,140202632241302),(1310,91816603738182),(1311,1080989263283986504),(1312,436871705521209361),(1313,328801260268757017),(1314,563017029805252677),(1315,125906632220841),(1316,103366375415972),(1317,1040433780048076967),(1318,120958897053836),(1319,104466222489745),(1320,508960089106333764),(1321,56628540219439),(1322,1040423327975784488),(1323,4612194984565687418948),(1324,103915996954786),(1325,1130506872711053460),(1326,140202498285778),(1327,103366375415941),(1328,756695457309204614),(1329,99517749108884),(1330,8707709976289488437393),(1331,79172421296209),(1332,756683907134595081),(1333,9335097462319832473769),(1334,12617965744),(1335,7305658334849832984711),(1336,12751183921),(1337,391858252256043033),(1338,103364428988509),(1339,9408965512754617868478),(1340,648565628093014025),(1341,247715573369208839),(1342,391857152945356807),(1343,628946084324531489831478501512),(1344,13826056326),(1345,238708374114467845),(1346,118761349423125),(1347,391843407506751513),(1348,391851654179504150),(1349,391851654179504153),(1350,1044961022799282309),(1351,47833453846550),(1352,1010191112170186332089059213378),(1353,328785314934104086),(1354,7181320242),(1355,454892702174330888),(1356,623994319924237955880337088537),(1357,120958896734355),(1358,936845491127328910),(1359,563000534983155732),(1360,98410317651988),(1361,141303955767350),(1362,436900845800652817),(1363,1031445275443626117),(1364,328785314934104084),(1365,3726571094801937383449),(1366,1126035161940942995),(1367,121502545084448),(1368,1499283),(1369,12282151059),(1370,1148553160883421371),(1371,136905708339353),(1372,72543814246061062355009672),(1373,936832844864536709),(1374,84122572750871),(1375,8892267485169498333326),(1376,1153058410315186329),(1377,120960977436820),(1378,75321915809862),(1379,563017031214735452),(1380,563017031214342189),(1381,4899495944),(1382,68726255132717),(1383,113260906021007),(1384,9408947493956987838614),(1385,98967322140813),(1386,1153058409308528856),(1387,1153058410315186401),(1388,328789163828887577),(1389,1044961022799618212),(1390,120960775782469),(1391,1121500773102272665),(1392,59380406312996),(1393,77078245444448234050519202),(1394,9445818464106941358256),(1395,140754200477921),(1396,60480052420678),(1397,495452589698629654),(1398,1153025970359517329),(1399,1153061704957182097),(1400,508946894765039624),(1401,140201625510042),(1402,1085481871150817416),(1403,2150190453584401461496005454520324),(1404,1121523316177813670),(1405,631419243840446821342454792354),(1406,9445813961054250926224),(1407,79167588868105),(1408,140754200305847),(1409,12685000866),(1410,9445881518899301171379),(1411,1062975421308764229),(1412,4058770141607484596265),(1413,454893802491289620),(1414,1144046262788087982),(1415,990895283725705364),(1416,56630419439654),(1417,2535578531063748523536143618441232),(1418,495452588557656105),(1419,136904768413849),(1420,609138741206458775315741474950),(1421,140749770719394),(1422,99517749035161),(1423,140753663131810),(1424,9445818456959444779215),(1425,1153045214564933848),(1426,609136019573621941037767655577),(1427,563017031214735420),(1428,9076870067985174544455),(1429,77380661420841874503426226),(1430,118757524684933),(1431,972892978501812357),(1432,118760410349661),(1433,990910675210543237),(1434,136904701681880),(1435,1153058409979633880),(1436,103366241173657),(1437,508946894630821896),(1438,508946894631018513),(1439,1153056756819443887),(1440,140749636386961),(1441,140750106149009),(1442,8781505959783715618961),(1443,139104395649186),(1444,9076843046387409543207),(1445,127005875388591),(1446,3800452665382795665449),(1447,1153024870982107281),(1448,1126004373065261234),(1449,1153060608667295932),(1450,140200014921894),(1451,391843405895991315),(1452,103366240837765),(1453,120958897053844),(1454,76473745681695617137934504),(1455,131948912369735),(1456,9076843046387410083975),(1457,972892981387763865),(1458,9445881518900173889726),(1459,77380661366797577248817318),(1460,124807187701924),(1461,108307264643080),(1462,124806717800596),(1463,77380661420849018577494191),(1464,633901773896658352168423358680),(1465,132506722295971),(1466,8449626707038779580580),(1467,360328106927792145),(1468,1040432131183132807),(1469,1144046256411516969),(1470,495452589698654246),(1471,8191178622027722571921),(1472,1031423832416747653),(1473,1108016912255041711),(1474,8855121781692070961176),(1475,9445818464105330507885),(1476,1040435979809603759),(1477,9408965512751395758175),(1478,122058073038998),(1479,140749770711190),(1480,508966136420106257),(1481,990895283188695173),(1482,56631627399206),(1483,463926292795432998),(1484,9408947495607328972962),(1485,9298239956233342033961),(1486,8855473062466562695209),(1487,792725353370058887),(1488,1080943080238358569),(1489,8855464055267173736489),(1490,140754468282530),(1491,12148039833),(1492,9408970012502665863330),(1493,1035926876180766772),(1494,77380661402830222021550246),(1495,12282282134),(1496,118759537975444),(1497,118478493701241618152095750),(1498,77380661402821421431185430),(1499,508950742586228783),(1500,77380661380308377741394082),(1501,140753663074477),(1502,1130533264211607716),(1503,77380661375799826956173462),(1504,140754200363191),(1505,119989355976491107170304004),(1506,74357498236005667568926854),(1507,950367834143244420),(1508,9408924972107942928520),(1509,6752319063033396625460),(1510,216195324518277137),(1511,508929300297359377),(1512,140754602557615),(1513,1153060605110067362),(1514,77380587588826833874288788),(1515,120960373129285),(1516,4612194980714644938793),(1517,105015373389846),(1518,9445881521099197178046),(1519,68725651243067),(1520,8412706192895818137748),(1521,563009333827960868),(1522,508960089106317320),(1523,508960090381459488),(1524,2150190453584585897409895756611588),(1525,9445881522749001294014),(1526,102266460979345),(1527,14647012062339038109700),(1528,12617908287),(1529,123314603042287727034376258),(1530,7969682573058819367045),(1531,508967237811044429),(1532,495452590638030889),(1533,1148517422460141730),(1534,1787970838340345860),(1535,123314603001751481291939888),(1536,262470492037476336092465086468),(1537,1116994974048518160),(1538,465520164715451854924640624661),(1539,47832917008403),(1540,34088551653395),(1541,135252212596886),(1542,463922444504735782),(1543,999903580948406407),(1544,140204713017532),(1545,115461875015701),(1546,62129655373895),(1547,37480611545690227966836802),(1548,125358017388709),(1549,463924642386993193),(1550,140754603065566),(1551,120960776290485),(1552,9445881522749269713084),(1553,1139547059999326328),(1554,77380661434360918045065336),(1555,125359090999464),(1556,247725470047715335),(1557,139652608147660),(1558,140204712902839),(1559,131407545245776),(1560,140754602655920),(1561,792728651904958600),(1562,95119098388615),(1563,7584178256),(1564,454892702778163205),(1565,563012082607079492),(1566,3910984495093021786156),(1567,4612172457768168833068),(1568,76171477301769266433286320),(1569,2150158270771006118243477641134124),(1570,499952890321428512),(1571,81915763957768),(1572,1026941675413602445),(1573,1026941675413930165),(1574,8389484636),(1575,184668477859241989),(1576,1153061155201482924),(1577,140203907317936),(1578,486444287844851717),(1579,2271892346101135253292025345753104),(1580,2804229396311583113222),(1581,103366375415956),(1582,2435204416456364179460),(1583,53332622811168),(1584,4899495977),(1585,7181475876),(1586,30239858483222),(1587,247725470584791078),(1588,360328106927792153),(1589,463893304023654407),(1590,68725651152941),(1591,68723436593188),(1592,56631425687559),(1593,56631627227183),(1594,59380540940324),(1595,463924644064911433),(1596,59380540940356),(1597,55531578957860),(1598,463901001544704022),(1599,17249050736),(1600,17247993968),(1601,3726683708984293662752),(1602,9445881516150925017278),(1603,3800484190580187258921),(1604,563009333827764284),(1605,436892599463755784),(1606,2435204417556077133828),(1607,108312969494662),(1608,436889300592959505),(1609,74357461157846294518423702),(1610,17181409463),(1611,1026940575633997924),(1612,901258132033129809413424119852),(1613,454889953395154949),(1614,2029367050631890780169),(1615,119860593524822),(1616,90712930852872),(1617,120960373522613),(1618,139649855914000),(1619,1085481321462112396),(1620,1148550411634647238),(1621,262474119626695511910847709250),(1622,2271899778577775274351287710793772),(1623,8892375605650314944687),(1624,1148540515157377110),(1625,12617965749),(1626,9408947493957323702462),(1627,454903699236519941),(1628,56631627382820),(1629,1499317),(1630,463901000940683272),(1631,563017029805285453),(1632,1153054008510218385),(1633,76776087835070967634632872),(1634,1026939476390346884),(1635,9445854480805909561497),(1636,8412697201091672653972),(1637,436900846203641888),(1638,110620881945344067928195118),(1639,77078245480477032680317118),(1640,132503634845858),(1641,12617949347),(1642,12148048020),(1643,140749635649552),(1644,103366241173668),(1645,68726725247067),(1646,609136625549358428175966994566),(1647,1148555360645005502),(1648,633902378359608698477062373582),(1649,990904630581035153),(1650,1085481871150817420),(1651,99517749117090),(1652,792713258406576263),(1653,110620808023233943598080039),(1654,1040432130780577942),(1655,328780366661992455),(1656,563005485335814217),(1657,2072757),(1658,5369307203),(1659,52232104517700),(1660,463914747386470468),(1661,463924093235306564),(1662,2990405),(1663,144296838723706290810476723457673614475268),(1664,56631426162767),(1665,1765472634030112814),(1666,1148555359906676919),(1667,130300517253180),(1668,5152348607824586643065170434818223),(1669,9408961004756541432034),(1670,14966907014),(1671,14966907031),(1672,47833453633555),(1673,140204444491992),(1674,118757524684947),(1675,563012083211083824),(1676,756688860172288040),(1677,9335178533710866424028),(1678,9445872513900143747292),(1679,5192923331761425261500518847054021),(1680,118759873749145),(1681,1148550411634221218),(1682,11419342031400299155597152031425361172692476248070),(1683,855780146803818641),(1684,139104933036248),(1685,508966138030718993),(1686,508960090381033489),(1687,508963389319012425),(1688,8855513613009849483408),(1689,463918595274121235),(1690,1049447026616762533),(1691,118757524668551),(1692,17114734768),(1693,8412530547011920011396),(1694,8412530547011919970436),(1695,120960977502356),(1696,104466222522513),(1697,1121496923871920278),(1698,30226798351064124178899015),(1699,140754200436967),(1700,1085497268072390820),(1701,1153058410315260133),(1702,689133216293068933),(1703,84122707042437),(1704,1121526065091354820),(1705,824251100920053800),(1706,9187519006128649724039),(1707,1139547611433148645),(1708,1153058409979240617),(1709,74357424264358147099312296),(1710,508966138030923824),(1711,17181196433),(1712,2089213),(1713,1121527164602982497),(1714,423386199232012313),(1715,140754200355045),(1716,17614177713508382658974751463701684228),(1717,140753394712749),(1718,1153024871183433873),(1719,138003475005509),(1720,463918595744276488),(1721,140754602934434),(1722,1148557009912316094),(1723,33539064520742),(1724,855787295776981137),(1725,792724253858447493),(1726,128106796458149),(1727,743162665241452636),(1728,508946894630887441),(1729,17114800353),(1730,508946894765105169),(1731,125906229543045),(1732,1004423673317326988),(1733,563003285842878496),(1734,131399223705680),(1735,495452590436966473),(1736,495452590638293065),(1737,1121520017173348568),(1738,9076870068535266394247),(1739,2150158273491089243907087965470759),(1740,120958427021460),(1741,140754200477849),(1742,1153061708514443439),(1743,391858252457369607),(1744,62128917127235),(1745,140754468946140),(1746,66496380738436621734060102),(1747,1031427680908943508),(1748,9445881521099398504670),(1749,5839020054),(1750,140202833838288),(1751,1067452079008948356),(1752,9445881514501254799550),(1753,9445881516150522241214),(1754,17181941996),(1755,140754603090089),(1756,77078097838972647616594086),(1757,140754603065569),(1758,1153061708312993982),(1759,1153061708514320574),(1760,391843405828882440),(1761,761192459732680849),(1762,118761350340756),(1763,131398552535110),(1764,140752589668568),(1765,1013428677173084308),(1766,4612240016713468903485),(1767,71637304344289428509073540),(1768,6308945987),(1769,391847256133091353),(1770,391843406298685448),(1771,81917643235378),(1772,9445818463007429755049),(1773,120960775782547),(1774,9408965501757622247602),(1775,1040457421158785193),(1776,118761350267033),(1777,1153061706366836926),(1778,1153060607324987597),(1779,1135039063399170237),(1780,136904701575337),(1781,846761402274291845),(1782,92919001432197),(1783,1117020816129425449),(1784,70126147096801536703266948),(1785,14496768150),(1786,8523427186985137373320),(1787,91816133935174),(1788,9408947463717465145494),(1789,1148518522240155798),(1790,1153045214564941905),(1791,1648379043718479911),(1792,12282282007),(1793,8560320698775277699221),(1794,423386197419933718),(1795,10846928735012546469897),(1796,1040435979809603750),(1797,9408911461862038323398),(1798,549493036447842323),(1799,423386199231766547),(1800,9408924972108949561510),(1801,887308094182588581),(1802,71335183677961894102442152),(1803,88859848212345678522023942),(1804,1040457421293019305),(1805,4612235519709502054470),(1806,29319919473868721944207383),(1807,12282405028),(1808,139104396083420),(1809,981897982155882520),(1810,423386197889835030),(1811,423386197889835033),(1812,77380587633858430155210914),(1813,170161456337575601869779096912309474443270),(1814,104465886920857),(1815,7600914342913118437519),(1816,123709555245204),(1817,563017029805056045),(1818,8449626711987856973988),(1819,136903760986136),(1820,131957436235919),(1821,1153059509826412719),(1822,391858251249369095),(1823,563012082607079460),(1824,8560113501852780404871),(1825,9408695262138332397718),(1826,32040076422541273222185026),(1827,436871705521192977),(1828,1121511769090990233),(1829,463918595878494230),(1830,508962289807368265),(1831,563012082607030308),(1832,436900846270357521),(1833,122601385639958),(1834,631424986976139899957829845014),(1835,130298906689572),(1836,262473513614020486333089488900),(1837,116010624778388),(1838,508962288800735305),(1839,47832447107091),(1840,140754200363161),(1841,1648378493358686247),(1842,12148088985),(1843,563012082741321764),(1844,140750240579633),(1845,1148555359436914863),(1846,12752224305),(1847,1153061705090981983),(1848,1044962122512236653),(1849,1148554810687889640),(1850,140204444623017),(1851,75319298277412),(1852,1008890439305035872),(1853,92919001415815),(1854,122058542735495),(1855,131947905556497),(1856,463904850170945558),(1857,1148557009912447198),(1858,1153054010859307213),(1859,62127776063527),(1860,140204511772897),(1861,1148544910854865065),(1862,2515298598550835422096582739853378),(1863,1121528263174127640),(1864,1116976830227726456),(1865,252559716987521837668862312452),(1866,262463237744553761983627837444),(1867,463924642588180487),(1868,8781695141205171814550),(1869,69823251432994492172615812),(1870,6494015113553259995281),(1871,792726454156722215),(1872,1134986279256858705),(1873,8892402627796626940069),(1874,178283314408939000453610389508),(1875,2028404386586195586886435954900998),(1876,508967237542551600),(1877,16712130662),(1878,1008926177124515936),(1879,262470492037476332790507159556),(1880,60480052158502),(1881,495452587550883862),(1882,454892702778335252),(1883,14610330271413866733609),(1884,1044931881915957381),(1885,130306893258900),(1886,8707908163811694452869),(1887,119687567288493311217205314),(1888,75262642858011976906588310),(1889,1022421581635739802),(1890,9076870067985173766183),(1891,84122774044726),(1892,153825243944818340661019213899207897399302),(1893,391847256133115929),(1894,454892702644117512),(1895,3726571094802407170073),(1896,328789163828871193),(1897,9076870067985174806567),(1898,391843405828792327),(1899,1062975421308764293),(1900,8892371075658583130262),(1901,1148550411634647206),(1902,423386199232012307),(1903,3210062261837581459476),(1904,309519165997544756919495245870),(1905,463904850171043881),(1906,1148557008704086178),(1907,463901001746030614),(1908,1652879341253935148),(1909,33854018603818425759678508),(1910,463901001410486280),(1911,3800421122591875735577),(1912,1062975421307985957),(1913,9335169517164017418388),(1914,328789163828871185),(1915,3800484172986658979881),(1916,3800452665381587591193),(1917,216195324652494865),(1918,71335183677961894102401192),(1919,806192165746425881),(1920,743162665576996924),(1921,10268885128),(1922,562982392705753108),(1923,90713736257586),(1924,279808000370424893023302664236),(1925,140754199961753),(1926,486445391383273513),(1927,4612194981816908029993),(1928,34155954870293305093595161),(1929,2089330846582459044890558647549956),(1930,4058747614811375722537),(1931,495452590168531017),(1932,120960776175769),(1933,262474118076930293647676858374),(1934,463922444504735795),(1935,4575269945379467411500),(1936,121504424476780),(1937,972861642219069575),(1938,68726725247027),(1939,17181368496),(1940,1031448572636012581),(1941,563003286044237904),(1942,17614096554156082120614521895129235460),(1943,1035923583082487951),(1944,20771337619641134942900394858547036164),(1945,463926292795170823),(1946,436891499951816712),(1947,140752589668433),(1948,32040076255883895471611920),(1949,123709152591893),(1950,17613609726801645310645872814238875652),(1951,16980590828),(1952,77078245480477032680243350),(1953,15089828501747556081668),(1954,563017031214809165),(1955,1010196855158174857030877593632),(1956,990904630581239956),(1957,1148548761964495038),(1958,9445872508950931685538),(1959,68726725271643),(1960,135252682399907),(1961,75319768064038),(1962,91818415226921),(1963,328780366661976081),(1964,391858252256043027),(1965,9445881521099398504638),(1966,1153061709118423223),(1967,391853304319385607),(1968,77380587593330983257538729),(1969,1085497268072390852),(1970,626467786025566774630070681732),(1971,100615582810248),(1972,1143995678339809304),(1973,1992356458997481521156),(1974,89617714692196),(1975,110620881945344068062658601),(1976,77380329289352912462823592),(1977,139650124644406),(1978,981897982156111924),(1979,104465886920839),(1980,9408924972660920434886),(1981,17114095670),(1982,9445872508401713119380),(1983,77380587332088665871810576),(1984,1135026966690889852),(1985,1035947774888738918),(1986,141304357847136),(1987,391858251249393671),(1988,9445881482611658719284),(1989,1148522921024987298),(1990,37783470239414393355223084),(1991,1148550411030175906),(1992,140754602500258),(1993,1085493419445690537),(1994,980482667179396270340092207128),(1995,1153061707239055513),(1996,846771299288367259),(1997,140204712468642),(1998,1148557005281370164),(1999,981897982156013608),(2000,140202833420450),(2001,17181958332),(2002,17181958397),(2003,88859848212345678522023959),(2004,67623992074276),(2005,563000534983155748),(2006,563012082606833700),(2007,262474421489161483201370275844),(2008,77078245453459833969107097),(2009,1153061707239112815),(2010,140200014921751),(2011,1153061704151957666),(2012,792729751416569992),(2013,1008890439170834528),(2014,2150158273491163044391430960373764),(2015,95669055668379),(2016,9335043388883439091857),(2017,105015642783906),(2018,118478530806414892184436742),(2019,9371977422623053520998),(2020,1130507972356915350),(2021,1148541065248735328),(2022,1040432130579153043),(2023,631419243692872868752778404002),(2024,508963388110798895),(2025,97314363244624),(2026,10847144917140509089798),(2027,1148557005482696866),(2028,1040435979809603753),(2029,140750106206370),(2030,8117423179726838841492),(2031,1008906931979452512),(2032,391858252457476103),(2033,490925348289396781),(2034,132506252140706),(2035,8191178623127905386646),(2036,17181941943),(2037,824251651481321574),(2038,10884056434532395089986),(2039,88255274419400942389723140),(2040,418877101442646084),(2041,9445818437715709345954),(2042,1116993323036344440),(2043,9076843046387410321542),(2044,9187519004477435986054),(2045,628947897750361596845895303334),(2046,8486312982319238668340),(2047,623994324093648022934819766405),(2048,5111761501465224958596606862622853),(2049,508960089105932293),(2050,4021867623168180912174),(2051,6752296555481828442262),(2052,8855513642150263242906),(2053,628948804112464204020376158358),(2054,140754200354985),(2055,1116976830361927800),(2056,1117016417478754424),(2057,9150598490336890331256),(2058,391843406298685460),(2060,1148554259388268664),(2061,1139536611148849264),(2062,9445872502353861918882),(2063,3431418694817707868166),(2064,1121528813467664553),(2065,1004359347591594057),(2066,9371707181903916376196),(2067,623994323909329235073576566948),(2068,2150175607069896720337864199553028),(2069,8560329677933764706449),(2070,1139547611097399465),(2071,846776247426293908),(2072,815247201408401556),(2073,141303956160614),(2074,1143993476699136025),(2075,810732055700734004),(2076,140749300932773),(2077,2292164849161604518157858751168516),(2078,62129655373872),(2079,9408956494009484279928),(2080,360328107061878801),(2081,1148549312122773638),(2082,17614096576439607659686152916426702852),(2083,9187519004478375534726),(2084,9187302802008508219542),(2085,1112516666678870180),(2086,139648245620868),(2087,77682892871240829436764310),(2088,463924642386616327),(2089,97314363261008),(2090,1121531562515169449),(2091,477416199211548711),(2092,32038858784290777728385046),(2093,2150150837992060850795715043205142),(2094,77682560532580239504883874),(2095,1153058409173934249),(2096,9445818456959310561485),(2097,1153058409308422313),(2098,824242854582845512),(2099,120960977109132),(2100,7047480487808664354949),(2101,1153058410315161769),(2102,4612163434626599526439),(2103,140749300940962),(2104,89162190343223924555874370),(2105,127555161366691),(2106,574473093641755076055350427813),(2107,4612163434626599526446),(2108,33551602663459632861003820),(2109,17614360195764928077432756408097587204),(2110,17249050744),(2111,120956212314173),(2112,123615875086315979421130761),(2113,4575269945379467411493),(2114,4575269946479180365861),(2115,436889300727111688),(2116,628948804444721803116825395297),(2117,495452589698260999),(2118,1148540514217672758),(2119,1148557008704340130),(2120,1153045214430617799),(2121,436889300593090577),(2122,1148557008569884834),(2123,17114833116),(2124,4169401049959085973521),(2125,2292174748450383325177172637827076),(2126,140752789995536),(2127,2292174759330715724226834555011078),(2129,633899657538379061644565561512),(2130,1076464776828543126),(2131,95118829977747),(2132,1080995317645164711),(2133,1139543212782248098),(2134,851279296895164548),(2135,423386199232012295),(2136,77077581330114941900103842),(2137,140749770711193),(2138,118759537975432),(2139,9445818436616063385762),(2140,119860593524808),(2141,16510279843),(2142,76473819477679111768170593),(2143,122060489080982),(2144,752156666665181192),(2145,1071984270166769703),(2146,140202699489352),(2147,4169401049959085973511),(2148,9408839372378203242646),(2149,9408965504507206820023),(2150,8707854109071898083473),(2151,270245118056177705),(2152,1116976830362067064),(2153,74961518230260843644379256),(2154,328789163828887559),(2155,238718270792957957),(2156,140752723566767),(2157,1148554809681158351),(2158,9445746397716005118097),(2159,1139547611097522392),(2160,8117454704924431646864),(2161,124807321936022),(2162,124807321936025),(2163,1144014920800682116),(2164,1153060608063275196),(2165,8264898002537983189012),(2166,990910678431998085),(2167,29139474219027),(2168,391830761445163027),(2169,8560320698775479451781),(2170,6752319061932744146996),(2171,10847144912193109417993),(2173,1139532215585407016),(2174,139104932921575),(2175,77380587498733948458254481),(2177,9445881522749001294007),(2178,18777495628445988958152673955387047944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa441b908f11d5 0x21da469c8d309e2 0x25e429f84f1211e 0x2d0a469c8d3104a) (w 0x391c46bc7e506de 0x234e469885d105a 0xdbc7a682c9075d 0x423c87f87fc92f3)) (q (w 0x23441b501786de 0x6ac19881170292 0x1a2c1c49017035a 0x3dfa80bc1990a2a) (w 0x3dfe0cc9017104a 0x6647bf882d11ad 0x6ac19648d391a6 0x2aa447548d7835a))) (q (q (w 0x234c37788770dde 0x427c17383069eff 0x1b2c2b785a0a02f 0xcc47e489eb0cfa) (w 0x1e043ea820b0172 0x15be559868b0abe 0xc1a84fc2e30661 0x24540dc8a970456)) (q (w 0x1a2c44687f70ade 0xcc40d58e9a8457 0x12ec25981110cfa 0x134c1158be5078e) (w 0x50c28a8ab311d6 0x1a2c0cc8533022e 0xe2434686ef0e0a 0xa744698f7f06de)))) (q (q (q (w 0xa7604688ea8457 0x234c377822b0292 0x15be37788768457 0x22b2115c8d30456) (w 0x8ae469822b0dde 0xc147e18207213d 0x1a2c1a9836d06c6 0x2ace103825e91a7)) (q (w 0x3fa474dc6ef1041 0x222a115c22b100e 0x3c3aa8f7f836e 0x33b27f4c7410e7e) (w 0x60a46bc68b11ae 0xa9284fc0a90222 0xba44b584c908aa 0x2fc0cb42a58cce))) (q (q (w 0x16047f4819ca143 0x3fa644188b710ce 0x1b244df82071f91 0xa1441349bf875e) (w 0x7943ab8fc903f2 0x6e4111800f11fe 0x241c80b82bb036e 0x3fa428a89bf0e0a)) (q (w 0x234c1c490eb0286 0x22dc48181170236 0x160443385c5107a 0x236a413c22b1106) (w 0x219c4138149011a 0x6ac7e448278456 0xcc24dfc6c9137e 0x26fc46981ad0356))))) (q (q (q (q (w 0x234e08b83890d16 0x43fa7f4c7070a12 0x405e3838509106e 0x20dc46e85f91f85) (w 0xd4c5a989fb202e 0xa9418383050372 0x3fa40a4808d0102 0xa962e287070b02)) (q (w 0x45c1c4836f137d 0x21fa4dfc7070a12 0xa944df8149011a 0x1f840448862854b) (w 0x2094383850921fe 0x9ac1318638937f 0xe241b789be9fd3 0xa9442d88d30292))) (q (q (w 0xa9641387070a12 0xa6e1d6829b0765 0x1424413c70706de 0xa94416889d11a7) (w 0x42442d242a58456 0x97c71182070c3e 0x21f440985f90bee 0x1b242eb86a90d4e)) (q (w 0x200c4028b5321d2 0x142440087070d16 0xa94403836f1022 0x16c45e0422b8456) (w 0x413c7f5900a854b 0x232a383c2010b02 0x26fe2d8904700d2 0x18c27f5d0bd0d91)))) (q (q (q (w 0x1c04806500b88f6 0x411e2968f74a02f 0x413e2af81d11519 0x42f61e283c11195) (w 0x70461c83cd1379 0x128472e879a937b 0xf6272ec4c71786 0xd4c53650eb886e)) (q (w 0x417411881b10612 0x38040a4806f17a6 0x224a536c2010d16 0x3f5a536ca6d1f36) (w 0x29b25e9c68b2176 0x29b6115868b2176 0x25e2700cd611159 0x3f5e28a8db52156))) (q (q (w 0x29b470050ab8e0a 0x138439c815e94db 0xb9c1824739898e 0x201c5e988209c03) (w 0x1d5a115c22b14da 0x7dc2518b570e72 0x1dc04183351d26 0xc7c6e089e3051a)) (q (w 0xc5c07382e51d96 0x358444947398242 0x8ac2c0873914db 0x2a543b047398426) (w 0x7dc74987570946 0xa476a8269066a 0xc7c6e089e3051a 0x39c17282931d96)))))) (q (q (q (q (q (w 0x20ca5e9c121062e 0x2f4c43f50bb81fe 0x1ce42c0822b0426 0xa4c64e8bd28e73) (w 0x21fa64ec12105ca 0x370464e885b1dbe 0x8ae11585810e72 0x65239cc0ff1535)) (q (w 0x117c22e82ab1f7e 0x2fac2824a9b8932 0x1a1c282c391211e 0x327611588011042) (w 0x49418f80570995 0x8ac74d8c9c9f7f 0x7401083be8457 0x32761eb83d3084e))) (q (q (w 0x101420183c92089 0x411609b90bc9d37 0x2b2e56581411b55 0xa6a847c069064d) (w 0x2eca87cc36f0a2a 0x127c2635101801e 0x44263c283d0a20f 0x2345f284d315b9)) (q (w 0x442e215840095bb 0x33ba03ac11f00e9 0x6cc0024cef823e 0xb1c7e040058372) (w 0x44361b785150752 0x1c1e2d887071781 0x1bfc2668ad512c5 0x14547f58e20a21f)))) (q (q (q (w 0x443a7f5c6fd06de 0x1286fc4cd21be 0x1618b80e705ca 0x14544868859104d) (w 0x25ec50f510f9ac2 0x1c7c2638a230f92 0x3f840a08145001e 0x127c1e38be50a2e)) (q (w 0x120426989c10976 0x14cc07880f301de 0x235449e88eb0a2a 0x3584887822b0b02) (w 0x287e24f8ef28a2f 0x25e2779c2e51415 0x216428a870506fe 0x212e18b85171096))) (q (q (w 0x3e1a7f0c44f09f1 0x1ff250fc533143e 0x287c7498a41221a 0x3b2c18f8379051a) (w 0x2164456812105ca 0x3c407980ef0b02 0x212c073910f0456 0x212c1c886ea9097)) (q (w 0x342480e45178a2e 0x2f5435384490b52 0x36d436490e90306 0x1a0c358898506de) (w 0x3bc28b851510b2 0x437c4868feb0456 0x358411580ef0a2e 0x145e2888f748457))))) (q (q (q (q (w 0x145a375c22b14d9 0xec06a45018a02 0x1ca020c3d90082 0x12842634073890a) (w 0x212e004886e8a2f 0x21be425802f0605 0x208250fc4a31db9 0x128c2634bd58dd6)) (q (w 0x212a684c84b1ed6 0x79c4fa4edd81be 0x200437785049f0f 0x14165ea86eb0d0e) (w 0x30a2375c12f1f99 0xefc3db4c29824a 0x5c01084270786 0x1ecc4308491003a))) (q (q (w 0x1c0c26785090aae 0x2f5e0778bd690c3 0x12ea7e6c1a1116a 0x21bc4f150df81de) (w 0x17cc85b486f85ca 0x17ce36486cd0d52 0xf643db46a98a2a 0x2c1e2eb8b06a16f)) (q (w 0x27a2874c2e513d1 0x1a24881510d86a6 0xc241748c58a223 0x308c2fb897298b3) (w 0x3032889c52f2032 0x3ecc57551159cde 0x6bc68685a4a22f 0xca2686c01b0356)))) (q (q (q (w 0x131288cc66f0cfa 0x21647eb511b8cc6 0x2f5e5eb88b0a23b 0x2902354c8510d51) (w 0x26bc449511f8242 0x239a891cd612243 0x34a2892c7f90112 0x129c33f512789a2)) (q (w 0x6b40d784272253 0xe5c1ce82f8a257 0x1a941cf8e28872f 0x449c33783489c53) (w 0x7945cb434989a2 0x2112897c329225b 0x175c41288411e1a 0x3fac1b78e210be6))) (q (q (w 0xa1c15f45f38a2a 0x17cc5ae8d569fd7 0x2d7628a8da28be7 0x32726abc4d12059) (w 0x1a9e68e8f610d4e 0x1ff268eca0b0b41 0x2248434da385b2 0x331e2688cc69ec3)) (q (w 0x12e4816c3c71161 0x25e2898c6750bae 0x346a4bccf4d070e 0x27a433a86651cae) (w 0x346e0dc85091f9a 0xd4c5a991310d91 0x14240d080ef1a36 0x395e2918da89a37))))))) (q (q (q (q (q (q (w 0x249a6dfc3911b7d 0x3a4c18f4f4d87c6 0x142402290b69f9b 0x14643028f16a16f) (w 0x36f63028dbca263 0x2a2a899ce6f15d5 0xf8c545513583da 0xefc259513783da)) (q (w 0x3ec6f28427003a 0x155c27e86750216 0x14242678b7112c6 0x258e26787b289fb) (w 0x187c10483f30b49 0x34bc2508eae8413 0x12e289cce4b1a66 0xde47d9513ba20e))) (q (q (w 0x44f6090832f15d6 0x13f289fd13711cd 0x25e227ec50912c6 0xab47a94963907a) (w 0x17c433a90b692f3 0x14241b78b530d92 0x42dc6f285568be3 0x14242f88b710cea)) (q (w 0x218c786887e8be3 0x379624f894496a7 0x132a7a9c0ef0291 0x42de090913d0a32) (w 0x36d2737c3791cdd 0x358488e513d8bae 0x3f5e4148fd6a283 0x872165c2cb04bd)))) (q (q (q (w 0x30c287bc22521ee 0x11148a1c5ff04ea 0x451643b89971302 0x19d48908bd70341) (w 0x1b34364891b0bae 0xdbc8a285151302 0x35ac2ff41a1a282 0x2f5e1f18da48bff)) (q (w 0x212a890c1070971 0x30a477781ed1cbe 0x7b44f1895d05ca 0x451e50f884aa28b) (w 0x30c41568dbd0c65 0x265c4c085d721f6 0x20944388877212a 0x2dec69587fc932f))) (q (q (w 0x25f487f8dbd927a 0x216436685d70bf2 0xdbc4cb8fa50a2a 0x2eba0d0c1a12282) (w 0x39fc3fb45f98266 0x265e4d785048d9b 0x20a273fc20b1c11 0x7b47594cd399a6)) (q (w 0x43ee24088ea9f4b 0x236a8a0c10d0971 0x1ddc486514996fa 0x31220d0c1a106de) (w 0x68c0c1894b0cea 0xdbc28a81070eef 0x1b9452d894a9893 0x68e08981830346))))) (q (q (q (q (w 0x15be299856f0341 0x364252dc61b10d5 0x31ec27c514b8c0a 0x14cc38281a0a29b) (w 0x27a462c88b4a29f 0x2540a84c598372 0x454e377891aa2a3 0x455604283cd17c9)) (q (w 0x3d0a8abd14f1891 0x287c2e951598102 0x25ac7df45d39ba2 0x287c6e8871f0ba6) (w 0x45760408a82a2b7 0x25fa87dd0fb0a79 0xdd28afc60707d2 0x249c28283758226))) (q (q (w 0x15040cc87fd22be 0x11de28a882108ee 0x6e46de83751125 0x1ac427c914d0bb6) (w 0x1c4a1bac515126a 0x3f243b981e5189e 0x1774173894b06b6 0x31d43348c590bae)) (q (w 0x249c0dc855b1e22 0xdfc65d8bd51126 0x45c090811b115a 0x136c26284c700aa) (w 0x11dc1ba840b0942 0x3204410836f21f6 0x37442b791570d62 0x14cc0d086ef229e)))) (q (q (q (w 0xdbc28a81a286b7 0x6841ad91528347 0x2e43ff435b8a66 0x1ff484f87cf06eb) (w 0x4534456837f1a5a 0x224c49381b913fa 0xdbc0d1873917aa 0x235441089350a2a)) (q (w 0x147428c86b10dde 0x15bc8a791570a36 0x684358835b1902 0x14cc0d091530a66) (w 0x11de0838da486b7 0x175c2edc0ef10f9 0x1dce25184c88bbb 0x28a41fe808507a1))) (q (q (w 0x8f42f447ff8902 0x1ffc1f18f6f0c1e 0x1d8c3b387850f92 0x17a62408e8d0b92) (w 0x17a23ffc6ef11d5 0x27bc3ff45e998c2 0x14cc0d086b11902 0x32042f487fe9297)) (q (w 0x1ac44a5851d0a36 0xd6c2b085330342 0xdbc6bc494b8ade 0x1bbc42c8dbd06fe) (w 0x1d8400783331cbe 0x8641f18f6f0f92 0x3cd41fe8f5f010a 0x18a4204840d080e)))))) (q (q (q (q (q (w 0x18e415b82b10862 0x320423e8543086a 0x6844a587ff0d62 0x1f2a204c56f0a66) (w 0x2f947b780851786 0x12e42f483c7086a 0xf7424f84a10982 0x14f42788da507c6)) (q (w 0x1e7c3a0494b8902 0x313e172819b0cd2 0x2ac6278ced1159 0x249c42c813d0192) (w 0x3bc41124c4f822e 0x36f40458b770bae 0x3daa6decb7b0ffa 0x86c042830722b6))) (q (q (w 0x3dbc31c8be50fa6 0x1b2c2f485d70862 0x313c330869d09b6 0x157c4a584c71b7a) (w 0xf741f283e3124e 0x33cc0c18da51126 0x1584358836f020e 0x14f4278813d0012)) (q (w 0x157c2e044db8902 0x175c0d8857d0afe 0x2ddc31c8225078e 0x3c0a2f4c2bb0116) (w 0x136c63f46cb80de 0x1bbc2b7840906b6 0x136e29981a10e0a 0x1f2410c858f1edd)))) (q (q (q (w 0x1e4219800f0c72 0x12f451483fd010a 0x252e28e86630946 0x4c42128e7d00d9) (w 0x1f3c1c680bd012a 0x41c84f80f91f82 0x17a43fe851506de 0x146429c8c8110b2)) (q (w 0x1ac4377870509b6 0xd6c29981a10d1a 0x1d0a036c56f0812 0x1c4c3c2435b8e32) (w 0x14cc63f81a08813 0x249c0898504884b 0x14cc4108f1115ba 0x21dc240853d09e2))) (q (q (w 0x14cc34681a10dde 0x130c7a98adc89b7 0x20840468a2b0a2a 0x1bbc212887709b6) (w 0x14cc346806d0342 0x14cc3ff81a080db 0x75c2be406d80da 0xd4c09e886e8343)) (q (w 0x1b416d87050766 0xde471281252246 0xb6c3828a1f0762 0xde41d8442580da) (w 0x15be085883289b7 0x1ffe38282db13bd 0x39724efcc4900da 0x400c4254add87ba))))) (q (q (q (q (w 0x313e3828dd896ef 0x2afc3c880bf0c4d 0x2e92313c6550142 0x1e46358901b1902) (w 0x39ec39c8ded0fa9 0x1454083836f030e 0x37b43e74abfa036 0x41c0c387391cf6)) (q (w 0x278c278835310b2 0x2afc2408b770a7a 0x109450f813d1ac2 0xb947df806d13be) (w 0x1ce46f68832884b 0x334c73d8515030e 0x1094083836f1b4e 0x249a212c06d13be))) (q (q (w 0x1b255fc8ad1db2 0x22b23c8c9df0f22 0xf8c6b08c7f9f8e 0x13c40838da507b6) (w 0x277c3c884810a7a 0x1fa2212c06d084a 0x1ce441b8f99015e 0xdbc73d818302fe)) (q (w 0x1e460368515020e 0x3a740114425884a 0x5400d81a90356 0x2abc3534cd3803e) (w 0x313c329847108be 0x17ac2da870505b6 0x189e16e86268d4f 0x1962497c123125d)))) (q (q (q (w 0x3e744494aaf8c26 0x430c18f4c4f9cca 0x17246c8891c9b4f 0x171c2e489129b7b) (w 0x1d9c1488d029227 0x36f46c88b971a07 0x376667988929b7b 0x1a9e4ef86a700d9)) (q (w 0x100c1fe802b07a1 0xf8c731831e9c4b 0x1f247468e250986 0x147475f87670f12) (w 0x54272ec4810a36 0x13c4083836f030e 0x120479a854300de 0x24d449e88591cba))) (q (q (w 0x4f400486b11ac2 0x1b417286a70ac2 0x27ca0c3c9df084a 0x61c62746a787c6) (w 0x3dec5d2418780da 0x2e5c49349f38dde 0xdfc71681e50402 0x1b44f988ad1236)) (q (w 0x3afa716c187189f 0x10c473ece250f12 0x61c4f94e8d87fa 0x3a342a149f380da) (w 0x120c31387fc9d1b 0x2afc1f18e8d08e2 0x242da85eb0dba 0x216449a8561027a)))))))) (q (q (q (q (q (q (q (w 0x31fa313c8ad0266 0x24f236ec3db07c6 0x243138e8d0902 0x1b7449a8561027a) (w 0x1b40c38e2d13e6 0x24bc3b94187884a 0xf341e48ebf0e32 0x189e1f1825907fa)) (q (w 0x1c9400784a31eb1 0xff4201802b011e 0x23e00483e304b2 0x100c06584331721) (w 0x1c961f1808f07fa 0x413c083836f088d 0x249c2af85ab14d6 0x2e946408e5d0e4a))) (q (q (w 0x2403682130d62 0x24d40c38539027a 0xb942128d6110b2 0x35846ec89df0ac2) (w 0xea41e3822c8e4b 0x2ebc1b183fd21ca 0x14e462786dd06fe 0x14640998b8d10b2)) (q (w 0x1c942128d61115a 0x61e3c8818700da 0x13e2116c3e3216d 0x1c7a212c631086a) (w 0x3a3236ec0f301e2 0xf8c18b80e70c4e 0x109621285428e4b 0x1dce0c38d611041)))) (q (q (q (w 0x14fc62f84a11fc1 0x24d426584c70a82 0x25ec2c285648f23 0x150c2128ea70862) (w 0xdf423e823f066a 0xa343bc879b1902 0x3c38c871f075e 0x3c44cf831f06f2)) (q (w 0x58c49382e51d96 0x25340bf8bd51126 0x24d442c851506de 0x9c3c8851d0a36) (w 0x51c0a580ef1daa 0x84c35887730242 0xc5c073818700da 0x320488e41879ac2))) (q (q (w 0x24f23c8c6b1084b 0x2532212c6b1084a 0x216444989df8226 0x1c1421e8a9a93e7) (w 0x79487f80d901a6 0xde404b8c350172 0xb9476587cf063e 0x145439c82d9213e)) (q (w 0x21643fe89f306de 0x61c3b981210332 0x61e6b0806d0a66 0x29ae33184bd0b15) (w 0x1f523c8cd610f21 0xdbc39c8fdd0222 0x1e4442789b70712 0x13c40c3806d115a))))) (q (q (q (q (w 0xea23c8cd610a7e 0x26de3fe82d906de 0x1e442438a9b86fe 0x35840c3806d0a82) (w 0x146c28e84f88f23 0x18e41b78e6c89f3 0x1ac42a184f9086a 0x13e61bf88d5126a)) (q (w 0x109427c8487136d 0x61c0368d6106fe 0x37fc2c744258f22 0x120443f44f994d6) (w 0x26de09b90e68f23 0x29ae3fe837f149d 0x61c0368d611535 0x1b63b984250332))) (q (q (w 0x15da0c3c5051029 0x109624c843b086e 0x221c4428c8710fd 0x204a3b9c85b10f2) (w 0x290a54dc8031a36 0x358443b4abf87c6 0x1b6036910e974b 0x142435286ed16e1)) (q (w 0x29762538a5c8ddb 0x40925b8cbab216d 0x3c48784bd581f6 0x31fe0418cb6989f) (w 0x32de08f83ed0995 0x3c4a68dc4a31c1d 0x10026ecc3e31a66 0xc642c84e0f87a2)))) (q (q (q (w 0x19746c7431995d6 0x100c3ad8e069c5b 0x391428f847b0f62 0x392c33184a10b1e) (w 0x10023adc3e312b6 0x1ebc00783cb0106 0x172422c851f1c8a 0x39c57584cb0942)) (q (w 0xc5c090825914e6 0x1d6a1e5cd3307c6 0xeec2e486090c0e 0xeee1f18e4b15d6) (w 0x7e23adcadd0995 0x15d418941f98522 0xf5c4e68b808f63 0x2b760ec8ed6939b))) (q (q (w 0x245c4918f0d111d 0x1b41a488729cbb 0x3a3673088e68693 0x248a72ece5d10e5) (w 0x1b448b8873190e 0x41f40368e8d1cc2 0x1b472e4e8d80da 0x44446114e5d8bae)) (q (w 0x22a472e894112e6 0x1b483e8e8d1cc2 0x237c5a988dc92e7 0x308e643891a96a7) (w 0x16f42df86fd0be5 0x321c47f4e5d92e6 0x23ac1a48e5d1202 0x25cc2df84d1001a)))))) (q (q (q (q (q (w 0x1bf426889a70ee6 0xd264b985bf0b7a 0x269c44e85f310f1 0x16f41a486fd09a2) (w 0x20821a4c9730b7e 0x14547be45bfa26e 0x17cc4b9c0ef0ee7 0x248c48088151dbe)) (q (w 0x16fe0368d610b7e 0x2e942df913d16a5 0x16fe036907d0692 0x201443f913710b5) (w 0xd242df888716a7 0x16fe1b786a88693 0x22b2354c06d1281 0x1aa42f985bd1782))) (q (q (w 0x35841a4806d20fa 0x16f428a89628be7 0x242444e86850d2a 0xd24036907d0be6) (w 0x1a547eb85bc8be7 0x17cc44788790d0a 0xd26036907d0692 0x2a6a2f9c4790805)) (q (w 0x2502354c70310c2 0x133c37684fd0dfe 0x1b1440e44fd80da 0xd2403686a909fa) (w 0x1aa6362887289fb 0x44dc45483411281 0x1b435486c500da 0x248a1a0c34909fa)))) (q (q (q (w 0xd2403683410d8a 0xd0436288e68683 0x17c21a0c34900da 0x223c27ec6ff099a) (w 0x26bc03683490682 0x267436184b48683 0x43426886990cde 0x1b483e83408693)) (q (w 0x16fe03685be8683 0x26bc2f8cc490a09 0x17c22dfc3410b7e 0x1c140d1c3410346) (w 0x2b044cb45bf8b7e 0x17c634186fd0b5a 0x3062354c08d1ba9 0xc3c33e8b631b8a))) (q (q (w 0x1bb608684d1062a 0x12ec33e8d351639 0x1bb41b986c31306 0xdce1a484d1021a) (w 0xd042df85f10345 0x166c512825e8347 0x19cc35586ad195e 0x1be43088d2317ba)) (q (w 0x2c0c1d543418716 0x24440dc8c628b7f 0x24a424089128be3 0x1bb637a83b08d87) (w 0x24a4489848111c1 0x172c2e4858a8dfb 0x172c2e4858c8dff 0x1c0e77086bc8b1b))))) (q (q (q (q (w 0x153a430c1e71e79 0x10cc2f3454f8a52 0x3404228911a90e7 0x21845f7831e88a3) (w 0x258e17280f101e6 0x260e11c86910761 0x63c2358059018d 0x832063c14f0326)) (q (w 0x265e2ce859b00d6 0x26be335867116a1 0x35ca512c35d19a1 0xf7474d4a9b8a56) (w 0x6bc33f4ac18806 0x324c12f4c49835a 0x148c7ae4c939f86 0x2a5c14382249cbb))) (q (q (w 0x3f22746c1b9011a 0x6ac5594e9d959e 0x218a559c55f0b4a 0x29724fdca6913f6) (w 0x17647534a5d8a06 0x9c0a34a698bc2 0xfb45454ed98296 0x11fc2094a8b83e6)) (q (w 0x157c2d4859a9de3 0x1ac76d4f0d8d06 0x141c259406b9952 0xd5c8674f13993a) (w 0x34268a38d089e7b 0x3d4e0ec8b6d1519 0x15f427883531a0d 0xf5c4e68b6d062a)))) (q (q (q (w 0x13cc20949cd83b2 0x1b047c686ba9a0f 0x3df624285e89eb3 0x15ea5fbc47d17ed) (w 0x165436f4f8d8b52 0x2caa192c677064a 0x9c412f8a270686 0xe2c2d183b1075a)) (q (w 0x2cae17a8cd08687 0x3e76350869f1dc1 0xeb27e0cf090c61 0x1c2c4d34fc79606) (w 0x3f8667889a49faf 0x8dc720809f2179 0x2202375c6eb0402 0x1c2459b500380da))) (q (q (w 0x406e16d90728e13 0x9540d5908915f1 0x1a043748622a04b 0xf8c88a85908c47) (w 0x41f627a86baa0e7 0x6bc0d5801b1fed 0x422628584b29fef 0x430e25084d70989)) (q (w 0x38927f8c4311fe1 0x20a2867c5d90c5e 0x10d43d350e5963a 0x43c6355912aa1cf) (w 0x175c2be8c9d07a6 0x12ec27886c0a1f7 0x443e2858182a1ff 0x44460d781a90af1))))))) (q (q (q (q (q (q (w 0x43fe1e3856321fd 0xf6267ccd0119f1 0x17ac2be51159b8a 0x65a88dc1af0352) (w 0x7c3eb446788ce 0x421a88ec01b002a 0x370c0a8802300de 0x370e00d8015003e)) (q (w 0x1bc1e389590fd1 0x133c28581530976 0x256600d8015003e 0x7c3f483e31b85) (w 0x370e400801b002a 0xf8c58a82950ef9 0x3b8c79e91450fd2 0x256441e8dc30f76))) (q (q (w 0x7c0368855020e 0xb94424801b002a 0x13446f949599002 0x25664ac88511002) (w 0x200426889d110b1 0x128c83b8e2a9b87 0xf8c72584cb0cbe 0xc7c12c81f10fd2)) (q (w 0x233c0368855063a 0x6c00a801f1b86 0x45c17288491062 0x366a6e1d11d12b2) (w 0x3b1c19350778dea 0x7c6e187d90712 0x20040d5801b002a 0x2e9e5d388289b87)))) (q (q (q (w 0x6a40d68dc321c9 0x181c31b4dc39002 0x8c415682db109e 0xec2763c1ab0352) (w 0x181c3ea86f905be 0x3b8c58a802306f2 0x1bc76387bb0116 0x6c00a801f0806)) (q (w 0x370c41b83df08e6 0x6a40d690e51ef6 0x445a763c8591002 0x45c843c3910a56) (w 0x20ec58e883312b2 0x6a40d68f7b0df6 0xf7c4008ec7107a 0x370c41b801f002a))) (q (q (w 0x2b6a4acc8590036 0x15e430081af0352 0x6b45aa885895b7 0xf742654b1d8356) (w 0x7c58e87d89b87 0x169258ec01b002a 0x20c43ad4ec79b1a 0x3fe442850e59092)) (q (w 0x6ac00d806d0346 0x30ec42a5117835e 0xf8c1e68845222e 0x131c26590e50cc6) (w 0x436c54050e58ac2 0x6ac00d902515f2 0x40944ad87daa04b 0x6c00a801f0c52))))) (q (q (q (q (w 0x2b6a88bd0e51082 0x93e0d781a9049e 0x2142028b071edd 0x1f4412785ab0f76) (w 0x13d43cd87971786 0x1284265853d07ba 0x1ac44ad84c7108a 0x20c40d781a90c52)) (q (w 0x7c00a84811092 0x2b6e87288410036 0x233c56d806d10a9 0x6c00a801f222e) (w 0x405c81281a295b7 0x20ca5e1c06d10a2 0x1ef43dd81051616 0x409600d8015003e))) (q (q (w 0x20cc06589bd1581 0xab48128e6519a6 0x20c43de85d90c72 0x6c00f80151092) (w 0xb9435b86689583 0x20cc2608d4513c6 0x2b042b089571b4a 0x13d42798b77020e)) (q (w 0x21544f7853d09e2 0x20044ac88451786 0x2b6c09081250246 0x540d6801f0c52) (w 0x1f5c58e84810036 0x2b0600d801f002a 0x1d9c34e84f5158d 0xe4434387c90dce)))) (q (q (q (w 0x20c431388450c1e 0x3d3c28c8b1d1092 0xa2c56084590c0a 0x176424086390c62) (w 0x6c00a801f0fae 0x5400f87bd10b2 0x2a02313c8550036 0x119e28c801b08ce)) (q (w 0x2fc56dcc9d0af9 0x65c35d80230bae 0x5400f85370332 0x14640d781a90036) (w 0x150c542901496ef 0x312434e86ab16ee 0x186c2eb8ada9893 0x18144228adb8c62))) (q (q (w 0x127c25386e71c96 0x4ec0908c490cea 0x5400f880b09a6 0x14cc0d781a90036) (w 0x189c28c83170902 0x44743468ac10722 0x18c2624c855163a 0x1694236860521f6)) (q (w 0x6ac0d48467032e 0x119e28c8481035e 0x11b620f841921e1 0x6bc0d4860515b5) (w 0x128c4a5902895b7 0x100c264808500f2 0x11b456d85a507b6 0x16ac3dd8467022e)))))) (q (q (q (q (q (w 0x312409e8959108a 0x6ac00d8015003e 0x12044248831035e 0xe443148627049e) (w 0x2dda233d11d1582 0x29cc09d865f14ba 0x25641f18725027a 0x7c23386870fb6)) (q (w 0x1204424801b002a 0x2c743138855062e 0x119e560911d0722 0x1f6c3dd913712b1) (w 0x119c42885a90b6e 0x6c00a801f223a 0x18a4313824f163a 0xe44311424f90b2))) (q (q (w 0x20ec0368bc310a2 0x18a4127885904aa 0x9562798cda849f 0x30e2233c8970d75) (w 0x189e07981c115c2 0x2162127c24f106d 0x93c41e8ae70d02 0x1c96127883d0e1a)) (q (w 0xd5407980f11d29 0x284475a8f3d03d6 0x21244188e8d152e 0x20c6172808d0372) (w 0x3dea3d5c7ab09ed 0x1bec4ac83e3216e 0x2126127883d10b2 0x2b6a44bd0911501)))) (q (q (q (w 0x18c42ec884108da 0x1c94467806d10aa 0x142c44b85a50c0a 0x212442286870df6) (w 0x54127883d0fd2 0x6bc42c801f0036 0x14ac4ea41af8356 0x216437d81af08e2)) (q (w 0x109a0d7c24f107a 0x1af2127c50709f6 0x109e2eb880920fe 0x7c00a81af0fad) (w 0x177c35d41af8036 0x1c962d890bc88db 0x18923e3c1af0f8d 0xa8e2d0859b0546))) (q (q (w 0xc3a420c9631d6d 0x252e177884994b2 0xeb2560c0bd1605 0x2b6e37183b11752) (w 0x2cc2570c0ab02f5 0xaec31c4b1d81de 0x176443e4b31890e 0xd5c0df8fa896ef)) (q (w 0xe445274ba99592 0x31262788ca29787 0x3772651c113096d 0x1c3434b4cd385de) (w 0x1b3c77f880a9bbb 0x28dc3ec81e5156e 0x1a0c2d8859b0546 0xf1431487251ff2))))) (q (q (q (q (w 0x107464f83c30782 0x1b3e0d78423082e 0xf240908a8b2271 0x17642ad8565079a) (w 0xed442385b70f7a 0x202c36787db0f8e 0x105c20e8c9f1c92 0xefc1e187b90846)) (q (w 0x27fa77fc7cd035e 0x3bfc3e74f7b8b6e 0x1ba428c8ce09dff 0x3bfc3e7895b0d4a) (w 0x1b3c3ed86290242 0xefc1e18e491016 0x105c20e8c9f0f8e 0x1f62367c1af0846))) (q (q (w 0x356a367c6cf1976 0x19fc1a586af04ae 0x1a1417789a71a26 0xf142c091370fb2) (w 0x330c33f434b8f76 0x1a0c1778b351a26 0x330c76f87d89987 0x12dc077834b0fb6)) (q (w 0x1eec1e284cd0f6e 0xf0c724880b0d9e 0x107464f87c7077e 0xd2e0d78423082e) (w 0x1a445208b410045 0x1f6466e81211946 0x1b3c3dd83c1078a 0xefc1e18e491016)))) (q (q (q (w 0x10741a58ead193e 0x1a0c0d78423082e 0x2e0c55981de9947 0x387c6738a6304ae) (w 0x328c17786830226 0x2e0e0d786cf0782 0x12045c18d710fb5 0x202c046834b1d5a)) (q (w 0x327c1e183bf1c92 0x6bc2118417083a 0xd2e36787bb0f8e 0x1b3e0ed86010af9) (w 0x15f4587c277161d 0x9bc5ba4b839d76 0x2adc543880a96eb 0x1f640f282e5150f))) (q (q (w 0x327c3928ff90b62 0xd2c4198423083a 0x328e1e281af082e 0x4843ec912d1325) (w 0x3782661c1170fb6 0x330c7118de189a2 0x1a0465187db1c96 0x108c20e8c9f0786)) (q (w 0x1ac47bd87bd0f8e 0xf140d783bf082e 0x2ada651c7cf0c52 0x330e34185050b62) (w 0x1a94374902319c1 0x330c3ed86290f9e 0x105c20e8c9f0696 0x1f343e381af0846))))))))) (q (q (q (q (q (q (q (q (w 0x13343db4ca39946 0x133484447b79d5a 0xefc79084b29c3f 0x17640d7865f0786) (w 0x1dc74d4e238f9a 0x128c28e8ebf0e32 0x15941e683c90942 0xe4437645658cc6)) (q (w 0x1bb60cc802305b2 0x12042ec856512b5 0x3bfe25f85408acb 0x134440586ed0aca) (w 0x327c1da87b91c46 0x1f3c70f8ead0902 0x18a41e28f7b0f7a 0xefc1e18ca30f9a))) (q (q (w 0x6bc2118417083a 0x79454345658f8e 0x1c947fc85b10fb2 0xf142b287db0d06) (w 0x108c20b841d193e 0x15966518667035e 0x14643768eff12b5 0x1ba46cd8ce11016)) (q (w 0x12043e786810d4a 0x330c3ed8ca30c52 0x107464f834b0aca 0x1f1c0d78423082e) (w 0xefc21185650f6e 0x6bc1e18417083a 0xf0c1df8e1e8acb 0x176c41946ed835e)))) (q (q (q (w 0x1c962b287bb0696 0x1c9425c84f117c5 0x6e40d783c3077e 0x15943dd834b1066) (w 0x28ac40547258bb2 0x1f6c1f18de10f6f 0x1c9464b89ff0b52 0xefc1e286290d62)) (q (w 0x327c3768ead0786 0x105c2b287bb0f8e 0x1c960d78423083a 0x95c17c8f0b0f6d) (w 0x1f6c1f183970c46 0x1ba47b2867f0b52 0x1c943e681a30d4a 0x1bb475687cf0d02))) (q (q (w 0x18a41a585650f76 0x327c1e183bf078a 0x6bc2118417083a 0xb643dd434b8f8e) (w 0x524037808d01b6 0x8c1c88193022e 0x14f469687cf0a32 0x13c40b6817701de)) (q (w 0x134c24084b3096e 0xefc3148ead0932 0x108c20b841d0786 0x202c3e3834b035e) (w 0x1f641168bd282db 0x1f3c3dd86fb0702 0xefc28584b901de 0x105c20e8c9f0786))))) (q (q (q (q (w 0x202c3e381af0846 0x3124563417782da 0x327c03687cd0786 0x233c2118417083a) (w 0xefc6ef87bd0696 0x3fb40fb4397835e 0x29cc18f828d07ba 0x1f6409089671b3e)) (q (w 0x197c34f8cd319e2 0xe5c330869d0cba 0xf143ed8ddf0f7a 0xf0c1df83b50f72) (w 0x107464f806d0f9a 0x233c0d78423082e 0x1eec3e787c70696 0xe5e29983ca83ef))) (q (q (w 0x107464f8fb50775 0x1f1c0d78423082e 0x1f6417787d90f9e 0x5dc41981f7072e) (w 0x108c20b841d193e 0x14cc40587c7035e 0x22940b6417782da 0xe5e79d8ede83ef)) (q (w 0x1b3c1b58b75075d 0x2ddc64b86fb0716 0x20cc28584b901de 0x18a41cb87d903ee) (w 0x1f341e183bf078a 0x105c20e8c9f00da 0xd2c46781af0846 0x84c0b6880b0f8e)))) (q (q (q (w 0x170a0b6c7cf02ee 0x5de2d2859b0402 0x7de2508f4f0989 0x13cc75684cf1e31) (w 0x133c844439789e2 0x120428d853c8777 0xe5c1dd8ead0acb 0x1b43e683c3077e)) (q (w 0x108c20b841d193e 0x1f1c1a588cf035e 0x3a1c10e439782da 0xcdc3dd8ee10562) (w 0x35143ed86690b56 0x6c471283e3097a 0x3afc4ff857d0f12 0x325c2eb85df0a3a))) (q (q (w 0x2b1c35f86bb0a7a 0xed43dc83c50c52 0x327c03687cd077e 0x6bc2118417083a) (w 0x12041cb834b119e 0x13c489043978f8e 0x6bc1e183bf072e 0x133c259439782da)) (q (w 0x5b41e183971d5a 0xefc2118417083a 0xe5c756850b035e 0x6bc2118417083a) (w 0x325c783857c872f 0xf1436085d70bb2 0x1f341cb8661077e 0x327c1a588cf00da)))))) (q (q (q (q (q (w 0x6bc2118417083a 0x18e415688388777 0x12041dd83530d6a 0x1f341cb87cf0f8e) (w 0x327c1a588cf00da 0x6bc2118417083a 0x188e2678e308777 0xefc08383bb1d5a)) (q (w 0x6bc2118417083a 0xa2c7ac43bb82da 0x1ad4318863918da 0x15f40ea8bfa8d9f) (w 0x17647ce8c97050a 0x147436786c10bae 0x133c75684810a7a 0xf141dd883316c6))) (q (q (w 0xf0c1df83b50f72 0xe5c3e7816d0f8e 0xd2c467806d0f9a 0x108c20b841d193e) (w 0xf0c50383bb835e 0x20cc6eb81af077e 0xeec27886b72282 0x1f340b683970cc2)) (q (w 0x327c1a588cf00da 0xefc20e84170786 0x13220b6c1af0846 0xbbc5c0434b8cbe) (w 0x1c84254834c872f 0xeee3559128869b 0x169c2af904b0b41 0x4bc09a87d68ddb)))) (q (q (q (w 0x26c04a87d68e43 0x26404f87d68e4b 0x1f1e078800e8f6f 0x39c6038ecb18b9) (w 0x44dc4564839862e 0x229634289a11d56 0x2a1e6e28d7d096d 0x27b44f44b63862a)) (q (w 0x12342498c2a93db 0x1c8388a1e9703 0x3c40dc90ee9893 0x110468f8692992f) (w 0x12ec4b7866f0cea 0x41340ab4441896a 0x25042688349045e 0x8be0e688fd00da))) (q (q (w 0x19bc28883d91c91 0x7341178d9b0882 0x8be2688d57039e 0xd243f3857306e5) (w 0x8be268822f198e 0xd2633e8b630d31 0xdce2688b39133a 0xc2c26881091a79)) (q (w 0x34dc3e7410986e6 0x1106268830b8952 0x7b48268e7702ad 0x392469a8b17115a) (w 0x2cd40ec89270882 0x21dc26881b10212 0x3922084c37304ee 0x1a643378157a22a))))) (q (q (q (q (w 0x13440ab437389a2 0x16e471f893c82af 0x246c493855b06e6 0x4240e781cd1bd2) (w 0x268c268822f1286 0x1a9a084c8930362 0x26dc196422f8902 0x156c726913886e7)) (q (w 0x1dc6ec44418242 0x26dc82445118106 0x25c4eb469390b2 0x44d465988ac8d4f) (w 0x21dc47588fd07c6 0x25be6ea88ac8fcf 0x25ba4d1c3dd0f2d 0x23447e830f05de))) (q (q (w 0x2084089887711d6 0x275e27a854292df 0x2d845304b1788f2 0xfd46bc82a714fe) (w 0x1a44385867b05e2 0x1ff45a18113061e 0x243442c896f0332 0x1f9c7558927099a)) (q (w 0x32e449347e79042 0x249c89b88ea92df 0x2d0e33e8b6294ff 0x44c4ce8349061d) (w 0x4244f983670fce 0x250a084c9411126 0x229434c43499cce 0x268489b8eaa8fcf)))) (q (q (q (w 0x7840238e3096c7 0x23f489b89270b52 0x2d8c26682fb15ae 0x32f44934ca390ee) (w 0x328c02181e10b52 0x6c45b1870d15ae 0x328e43b808d05f6 0x782659c70d1601)) (q (w 0x22b22b9c0470ae6 0x20844758ca31966 0x32e628a89429947 0x15b412884e70cfd) (w 0xc1c0f081db05c6 0x1a6454380ef0086 0x1a1417d81b11a52 0xdfc6ad44e79282))) (q (q (w 0x7840ed85a9049a 0xca22b6c685062e 0x75c7e18d5b13ce 0x330e34288590b52) (w 0x15b46618e4f1235 0x264449e8fab06a6 0x269c7eb867d0d32 0x13c417d81b109ce)) (q (w 0x882273c9410d0a 0xd5407880f310c2 0x2347d586a3060e 0x235449a8cb905ca) (w 0x23ac27388ad09e2 0x139e41088770362 0x12ec4d3cb0f1c25 0xbec47e8edf01de))))))) (q (q (q (q (q (q (w 0x2c3e410887709ce 0x12cc021867d0ad9 0xbec3f385730976 0x2c3c456882110ee) (w 0x43b2273c4e71282 0x139c475456d808e 0x438c348857689cf 0x22b44db837f0756)) (q (w 0x9dc6a88927226e 0x7840ed826f04f6 0x23f417d80430962 0x15ce43b882111d6) (w 0x1f9e06d846101a5 0x288c49e870b1469 0x5c3f387fd0332 0x208442c85030a26))) (q (q (w 0xe413784f111d6 0xbec37281dd03c2 0x352a587cca3121a 0x1a444ff4cc38e16) (w 0x1a148718cc3075a 0x45c09088ad06fe 0x334e04683530296 0x22b4670c6851985)) (q (w 0x334c511893d1422 0x347e7d5894299a7 0x16a42af861313fd 0x58c7614d359ac6) (w 0xd4c3488d7913fe 0x229468f8cc31abe 0x34d4493913706fe 0x144c66981990ffa)))) (q (q (q (w 0x12b458785150a06 0x24340d8885909e2 0x208447588fd1946 0x1a4450648a590ee) (w 0x356c4db8cc3167e 0x44dc456837f1816 0x19f42538d35124e 0x21dc25c87950cde)) (q (w 0x269c47e88eb1042 0x17b42bb49a7921a 0xb1c5814b0f8b66 0x1ff484f80db167f) (w 0x109401c803f179e 0x24f40d888591be2 0xdfc7b84cc390ee 0x16a44939137115a))) (q (q (w 0x19f45878cc30d22 0xf4c25c87950cde 0x208443b89a7082a 0x60a4d3c8fd11d6) (w 0x269c37281dd04ee 0x22942b98ca305f6 0x24f41f18a288ae7 0x14140d18857124e)) (q (w 0x23f404688a50ae6 0x328c48684e711d6 0x21dc17d89411042 0x76c137903889cf) (w 0x39843378a870216 0x134417d85739b36 0x12dc11788ea90af 0x134447e8b35124e))))) (q (q (q (q (w 0x56a117c4d10616 0x41c117830b8072 0x134442b870b127a 0x13443868572845f) (w 0x243411781e08ae7 0xc2a117c2fb0ae6 0x1344117830b8216 0x552117c94109ce)) (q (w 0xc2c826815917aa 0x139e117894109a2 0x216450883531fb5 0x15ce34288ad0362) (w 0xca242bc1b10525 0xdce42c837320d2 0x156c24085111ae1 0x24f4475890d11fa))) (q (q (w 0x356457389271236 0x235445682a520be 0x2a2c22042a58426 0x23ac48d892711fa) (w 0x16e42db85b1127a 0x132a220c8d5126a 0x110434a48a58a3a 0x15cc152885701e6)) (q (w 0x2246ea42a59042 0x23f482e88eb115a 0x267c1d287fd135e 0x216416c8227074e) (w 0x23aa1d2c2a51042 0x3bc0c184f11446 0xdfc13c82e5060e 0x6c442c83a912fa)))) (q (q (q (w 0x1c2c49e870d121a 0x19f425b4441854a 0x11c02183731306 0x1a1434981fb0072) (w 0xe8c5818a11115a 0xe94220835304ee 0x11e15281b110b2 0x2c0c4db80bd1af5)) (q (w 0x21644568a6b1a86 0x293a1b9c7fd05b2 0x34c4be80bd1606 0xb6401c803f0392) (w 0x1f3c07f90a68747 0xd4c50843a5986a 0xe944be8a4f0883 0x6643fe83730746))) (q (q (w 0x2164386890d008e 0x139c15288210362 0x3a4a023c941045e 0x11c084422f81e2) (w 0x24f450a891a808f 0x23465e41099286 0x1dc029814a854b 0x140c3f3801686e7)) (q (w 0x140c00b43a38a26 0x34c3fe43a58a26 0x10dc32b44e79482 0x1a4e08388208ae7) (w 0x24f242bc96f1235 0xa4477543498692 0x25be2ad858f12fe 0x29ea4c1c50720c1)))))) (q (q (q (q (q (w 0x14540c149a780ee 0xd4c1ab803f1286 0x27cc4a68a1103c6 0x415c13081b110b2) (w 0x1f3a130c31d063e 0x231a4a6c9a903fe 0x139c4864a4f8abe 0x60c0bd850b030a)) (q (w 0x45c43b81dd04de 0x3f6407587ce83bb 0x72c70c8fc300d2 0x3a40bd40eb90b2) (w 0x2fb415540e581ca 0x2904103861f0ffa 0x6144868c2b04be 0x142c289850302c6))) (q (q (w 0x3f0c08b818302f6 0x7240ee40e990b2 0xa1412f81dd83ae 0x1c740bd876902c6) (w 0x2164012803f0086 0xb9c17488d5126a 0x144037830906ae 0x250c18386670992)) (q (w 0x45c0a481b100da 0x139e4db88fd1126 0x19bc28590e10971 0x89c16d905d0e22) (w 0x3f0c1c083a905b2 0xfc01c81dc8703 0x3a4635892683bb 0x3a47cc887681d3)))) (q (q (q (w 0x97c14287650e32 0x3eac1ab835503ba 0x60c0bd84f102c6 0x3c407989b7007e) (w 0x24d442c84e701de 0x1b44a181b111aa 0x407a074c89311fa 0x215c7d583ed1bb2)) (q (w 0x84c0e88fd9124e 0xc24012831711aa 0xc0c174866505c6 0x25ec35e41dd8362) (w 0x230c38f84e79f56 0x132422a81dd10ee 0x198433382e912d6 0x250c0d888d50606))) (q (q (w 0x224c08b88fd00da 0x3a413b8fc306a6 0x9442c80471976 0x175422a84e683bb) (w 0xba44b580f30992 0xc0c18486610cce 0x76c075892709cf 0xd4c13b81dd03c6)) (q (w 0x45c65d889301d2 0x1b44a181b111aa 0xea2074c04711fa 0x3ae18b82db06fe) (w 0x216429987111fb5 0x60c13c838083bb 0x72c1a4891a8703 0x7fc193892b1f86))))) (q (q (q (q (w 0x3fc18387cf05c6 0x142c1c080ef0086 0x216407581dd121a 0x23f403688930d1a) (w 0x401c58140eb8362 0x3ae42c80eb04ee 0x249c110814109cd 0x19bc1988c9303ca)) (q (w 0x13c417180ef0972 0xc0c1848fc31c26 0xd4c13b835f1f56 0x250c44988d510b2) (w 0x77643b81b100da 0x117429f80d52069 0x97c06281970a32 0x144c4868c2b02c6))) (q (q (w 0x60c27484f10a16 0x76c01c804302f6 0x35656988591f86 0x3d0c1a4ca910a7d) (w 0x29040cc847f1506 0x1c4465387fd010e 0x30ac226837f075e 0x13c42858513121a)) (q (w 0x24d44a7818309d2 0x1b44a1868d11aa 0x2f3c49e438184de 0x24341bf83af0e1e) (w 0x14c2274c8771c8e 0x35c276845d1702 0xdfc05c8197031e 0x3fc3e784e90ffa)))) (q (q (q (w 0x9bc1c080ef0086 0x21dc56981dd01aa 0x23f40d8889301d6 0xa741104043862e) (w 0x6c41bf832703ca 0x253206ac877062e 0x3f0c4e3832714b2 0x10c06a81c7039a)) (q (w 0x10e023885901d2 0xea408982c1205d 0xd9c0e3885912fa 0xc7c8368a1081ab) (w 0x35444982e51d96 0x1b44a181b1126a 0x10c45688fd0242 0xd5443040d5808e))) (q (q (w 0x3cf407880f301d3 0xb9418f82931422 0x235449a889301d7 0x48403689430362) (w 0x13ec69f41dd90ee 0x314431e849c853b 0xc7c1a983db03ca 0x1aec79286c10696)) (q (w 0x18a46528f630bae 0xd9c2858be08703 0x13a643b8a41121a 0x134c61584a7096d) (w 0x36c2308497092a 0x129c66244ed81a6 0x125c24a84d31856 0x298402c80d7091e)))))))) (q (q (q (q (q (q (w 0x306202cc6e50072 0x16406d84ed092a 0x4f437284e90ffa 0x1854338884880b3) (w 0x11c41ed86550b42 0xf1c2ba8c690802 0x13a62af85a7011a 0x134c25d84f10701)) (q (w 0x4f403689430d1a 0xe062d388fd0242 0x1c3c14e8497155d 0x17b42d387fd0702) (w 0xd9c88743819ec6 0x32452080b5121a 0x13a47b185ed0702 0x79402c81d503b2))) (q (q (w 0x249c11082ad01de 0x44dc0468ed11dbe 0x1a340d8885911d6 0x23f40ee88770242) (w 0x97c0b18d9880b3 0x19bc25487cf0412 0xa7461588590972 0x15c486642098a16)) (q (w 0x127c26483db0546 0x105428384b90cde 0x48414e8b810412 0x8262af81d903aa) (w 0xa76388836718a1 0x1e9c2508f4f098d 0x113c317847b1eb2 0x8241e38c690802)))) (q (q (q (w 0x24d40ea829d0a66 0x1ff417d868d11aa 0x250c89b8927179e 0x48463282ad00da) (w 0x16449e8ed1056e 0x7740468edf01de 0x22b406a81b110ee 0x82602388fd0086)) (q (w 0xd4c5f184f117c1 0x82448d81090bb2 0x6c44758edf01de 0x24f40ee88771286) (w 0x10c45680d500b2 0x10e02388fd00da 0x15b202cc4a9096d 0x416418e40d58a16))) (q (q (w 0xb941308a108213 0x41340e88133115a 0x41c0d88935022e 0x111a0eece651126) (w 0x22b44a78a1106a6 0x6c442c8baf02c2 0x54411480990f9e 0x224c08381dd1bda)) (q (w 0x77602188211cca 0xf1c2018f631e99 0x1ff45bd90930906 0x8943e7809511d6) (w 0x76c13d894f02c2 0x21dc0d882fb03c2 0x190c2d241e180de 0x249c3e78b6100be))))) (q (q (q (q (w 0x26a44ce867b0e22 0xd9c4ab8a3503da 0xab40f288591ee6 0x78444982250442) (w 0x1b443b868d0362 0x2084486815100de 0x23f402381dd0086 0x78401c815083c3)) (q (w 0x1a4a0f0c0431042 0x413441042098086 0x3cf408442298086 0x3da408b82e51422) (w 0x6c449a82290072 0x8240ee88770086 0x11c47e806d1286 0xeb466887108073))) (q (q (w 0x25f41b383a904b6 0x1a3442c81d3139a 0x413447e806d1286 0x10c41080391126) (w 0x8240f0804703ba 0x224c1b38d208073 0x10c4108039099e 0x76c13b910e808f)) (q (w 0x133c06a82fb15a6 0x77401c8047020e 0xf4201cc0431042 0x157c7c640438856) (w 0x35616d8232808f 0x37320e9c5030969 0x41c31141dd8cba 0x994131830883c3)))) (q (q (q (w 0x3aac51c8f0c8413 0x344c48542298abe 0xec5e34261801a 0x78469b815b096a) (w 0x396c597429d8a16 0x10e47ba430b8616 0x132a1c0c4e508ba 0x1176090800b1692)) (q (w 0x3dd2274c3d31b95 0x1b7a276c493091a 0x141c7ba456d95fa 0x15d62ec86308ae3) (w 0x2b52311c4d113a1 0x2242317c50509a2 0x3b0443c463d801a 0x2eac26581170242))) (q (q (w 0x13440d188050a0a 0x1464280850f0c7a 0x1a044148d7517d6 0x18f644088910dd2) (w 0x3a0a321c8291c51 0x190c280852f2296 0x21fc2688505110e 0x221444888810dd2)) (q (w 0x36448800d0c7a 0x1a04311906b16a5 0x2204006862f110e 0x1402317c8910dd2) (w 0x140637486812206 0x27246ba8beb208d 0x14044bb850f0bee 0x1a34006862f10f2)))))) (q (q (q (q (w 0x224437486811052 0x12447ba400d9126 0x121443f45018916 0x18be0458eec8a1f) (w 0x21e231ec2d91431 0x3e8a321c1211f6a 0x223a32ac88f0dea 0x190c54946e99b06)) (q (w 0x21fc31188050332 0xb042b6885b0cee 0x357c51a87e30c8a 0x2c0c1c786e91106) (w 0x1a0441486950caa 0x188e440888f0dea 0x3aa2321c9f11edd 0x2d941fa4645855a))) (q (q (w 0x3e7435f43f58d02 0xd4c58182850d82 0x1ba617588608cab 0xeaa424cde30aa9) (w 0x2f4483748579656 0x253634f8d689257 0x2cda4a7c2bb1df5 0x1c2c6a349778e16)) (q (w 0x271e15b863892f7 0x1a6a4e6c4810c61 0x3dd24f8c70b0b72 0xb245814a19892a) (w 0x2d3a51cca35163e 0x224a530cb1b167e 0x18bc3f146238c46 0xab469182df110e)))) (q (q (q (w 0x17b47b1462f9052 0x6640a64a6b993a 0x2a2e28984b294f7 0x2a4604180770e31) (w 0x2abe654806b1501 0xc7c18e87571fa9 0xacc15c8fe095cf 0x18e432e869f0d42)) (q (w 0x1b9a159c5d9158e 0x35e424d42b9a012 0xe440ca81631052 0x3dd422684610caa) (w 0x20a443d850b0a06 0x18a421c838109e2 0xec221cc5151122 0xe4437c86e30c8e))) (q (q (w 0x224c1c08439111a 0x334016814c8703 0x19ec076402d80f6 0x10e66a087de819b) (w 0xfc2230c0bf1ee9 0xfc61fe840500a2 0x1542323c1071cf5 0x2cca32ac5550702)) (w 0x1bec32a4afd8216 0x161f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,548888),(5,423386197419933721),(6,136901278269492),(7,1769950938648330244),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,2951623180726640427013),(26,936845489248256133),(28,2080933),(30,120958896783493),(32,8412652158497456267406),(33,1459221260285812740),(34,120960776290437),(35,1121523316177797284),(44,118760410349715),(53,1148550411634647175),(54,16979533911),(56,144128933447737351),(57,508946894765039623),(58,391835709717291015),(62,9408663730893022838934),(71,255041945181172799619350069264),(72,21761550277852453192908804),(99,65591236260552650184065161),(102,8375767650058347118739),(106,1085495064887869604),(114,103364227653772),(115,1491011),(116,170158797070203461017491916287379673071620),(117,2535563663694092707814497113546774),(124,122060555886739),(130,1026941673467609241),(132,3910984493443620110358),(171,75264044932163715499982980),(182,80273342496881),(187,5030646720749273539747878333366455),(195,9334863232799689334808),(207,1107989974488637606),(208,8707894651363544899717),(209,139103523110999),(210,2150187981331801415933833607741446),(211,3800452665382795665433),(215,1335409),(225,10773348923201055662084),(226,88255274414892394825711620),(233,120411020476564),(237,810742502202318980),(238,563017580164972605),(239,1026915284316102788),(240,15101100185),(241,1026919682631049348),(250,262460819745340580137078677510),(251,563009333156831302),(252,10847185470978571689990),(260,29140346839060),(262,819750800968704134),(263,1035923583082487942),(264,1035927981732978822),(271,57430913231707798522593288),(276,9187550532977523728486),(277,76473081297118850762317849),(278,77380660758732454326886425),(279,16948995716527066676862577939511820292),(288,34155954870289455863111705),(291,138003474841748),(293,1806001728584532012),(295,123709890871459),(297,508950742452011053),(298,68726725288027),(300,56630687752199),(301,1026924081684324520),(302,508960090515800137),(303,102266259734690),(304,1148554808673665120),(307,62129789599789),(318,549711875004376705654991257652),(327,30239925592079),(329,30240126828564),(332,1135007721545826428),(333,1153060607593250978),(334,1013428674287050900),(337,628947897750361596845895565510),(338,3800358072196287201305),(340,1108012517094187151),(345,20771479608898340252887019440151478289),(346,144296838845400745107508655620808259977220),(348,631424986976148929156377723034),(351,33853833920188962826453008),(357,8892168410377017901201),(380,837769598330101906),(382,4501446951832683716645),(389,972877035583209605),(390,508950743660159024),(396,4058747614811174461495),(402,633902378211962683342391238823),(403,104465886920854),(407,391851654649405465),(412,441397847553171511),(413,563012083210911821),(416,77078097884011944035672226),(417,9445881511752878186658),(420,8275485590898055752009130818682912),(421,67625804152854),(422,9076816000597370257555),(428,8412530502476195242009),(429,1301576577401798660),(433,139100905914530),(441,328784215422476295),(442,999903583162998919),(443,463926291520200745),(445,68726724976693),(447,1564726),(448,121510062096436),(450,140200551743650),(459,1031424932129702021),(464,140204712583330),(465,8154253593838028390533),(466,14832746629),(474,80273342496835),(477,1148553160078090418),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,3800461672582050406425),(487,1459208065542299652),(488,1459221259950268420),(492,125358017388676),(501,20771378196846996932004104412875571244),(503,807160482324201356930176049158),(504,98531217821736868141146180),(506,633902378322665666335762530401),(516,1463706163987136516),(521,15053020595190753755202),(523,923326993851793540),(525,508946893221715985),(526,932334193106534532),(528,56631426015279),(529,986377388634980484),(530,72544109497576526230200526),(531,76171182140351086490263674),(540,8523251549349388402833),(544,103907540246564),(547,6936750483770304528516),(552,463918595811434566),(558,609136625549358370994986082329),(560,8043699249427126542388),(563,69219341984054532276961372),(566,563017031214661709),(571,66496565205877358829576262),(575,563003284902903825),(589,131956429430928),(590,1071984270166769830),(594,1751951388109856789),(621,17181311039),(622,53332421533776),(623,1837536825943253050),(627,2535556242401123408411066957504534),(628,1031448024223162516),(629,1157563659545469103),(630,8302016732799110881332),(636,7423639244638767145151218621988934),(638,139104932888801),(640,8892344073304956895284),(642,1139537711398584407),(647,810710060769902609),(648,2089330851720652086720658160164873),(651,51683154124822),(679,1013430876934627473),(686,213861857525859),(690,4169401060405856100425),(692,454917443333464069),(694,633902378359595187675495465104),(695,6641516999201841528884),(696,8302030248547540434996),(697,77380144857966262630260912),(698,563012083211083856),(705,4501505510174121058354),(710,7181492262),(719,125358822563987),(721,1153061707843035311),(735,1153025970024071330),(738,391835709247488007),(743,62128782958640),(744,427889798859579414),(745,15089860038491833032708),(746,1012666085185398941849200246788),(749,671095724884533289),(750,1067435032081506345),(755,13429734148748914294828),(756,5030631862141673035567899817091089),(760,125351506649129),(761,436891499952128008),(764,12282282137),(766,1135039063399366860),(767,9445813959957289730238),(768,1135039063399170220),(769,631425591254555267487008948396),(774,1648379043718479918),(775,1648378493358686254),(777,1085498917339742412),(784,1148555360443424943),(785,12080578612),(786,1144046262788145326),(787,486444288650190853),(791,631422264457800765411678388265),(794,4169450593401734242312),(798,1044928033289543813),(801,18777536203173250342847116476131328041),(802,797199263834316873),(803,11342651527),(807,3210048751038498021398),(808,9445818464106941382829),(810,9445746397715736461364),(839,463918595744276548),(841,17046872088),(849,563000534513369133),(851,8560329678483520364679),(852,3210062261837581516825),(855,1144052860663316666),(865,131948576776265),(866,16980582625),(867,119989097659022580941733892),(869,10268885001),(870,1080943082923106385),(871,309522188459739811373667295284),(872,137997098647612),(873,436900845800595473),(874,8855085727059414687776),(878,15089733919008555704326),(881,1153061708313116862),(882,125355601207437),(884,2150098842696874520912291057254404),(885,70126220757662197494333593),(886,72846304058976641062584484),(889,1148554810687815905),(894,16107004001),(895,7181492294),(897,2535603291981519605144082547425326),(899,1121523313090568342),(900,1121528813870391512),(905,1751936540138848260),(906,122058542596243),(907,1751958533056086060),(908,1787965337157812228),(909,140750106255527),(910,1823994134176776196),(911,1842008532686258180),(912,824242854582845526),(913,441403896880578610),(914,689131017068421206),(915,3350793),(917,3252501),(919,3350805),(921,3252503),(922,9445881522745243041965),(923,3350807),(924,14765490323),(926,3350811),(930,3318049),(931,3350817),(933,3219749),(934,3252517),(935,3285285),(937,1148550411231920273),(938,3186983),(940,3252519),(941,2292174759029812583532866251702276),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(953,1153060608935755924),(954,563003834994483255),(955,9335133490566693093524),(958,477416199211565100),(960,125908847100037),(961,1747409850968719364),(963,3219781),(964,3252549),(965,3285317),(966,3318085),(968,810710061843882036),(969,3252551),(970,124809335308436),(971,14942340130748496445506),(972,218259904036963),(973,14610298737421724516418),(974,224307217989731),(975,216060880781411),(977,2990417),(978,222108194734179),(979,32040076413534073967444034),(981,1824010631885045836),(984,71637304308265030409142420),(985,1153045214430691535),(986,3187055),(987,761192459464155222),(988,80273342496875),(989,756685010740740136),(990,1026900988382969956),(991,277331515939669825596911108140),(995,118779396986059571631013892),(998,1134987379439861884),(999,139647775719556),(1002,1080944183911415920),(1003,80273342496854),(1004,819735405523927094),(1005,1035908187637710950),(1007,1040435979809554582),(1011,932341889620869256),(1012,80273342496840),(1018,1148550411634614455),(1023,16980517033),(1028,138554573168781),(1029,684627416702812184),(1036,972861642084851847),(1041,8781695141208258961583),(1043,139103322210466),(1045,972870438513442949),(1047,1008886589873487968),(1048,403606235465468022681078407193),(1049,810728206269186100),(1050,1135039063399309484),(1052,26296424220595049344319492),(1055,5839020087),(1056,153825243457990987131014245368652942745621),(1057,140204712960173),(1059,17114800360),(1060,77380661308245835498774718),(1061,108097937136992260),(1062,140203907317905),(1065,140204511797470),(1067,77380144641767090760868002),(1072,2150098843603716459575852614696964),(1079,2213857015963320467462),(1081,13429734148748914237484),(1086,486444288650321940),(1093,88859811120683203371794438),(1098,9408956502255955804280),(1099,1153045214430552198),(1106,436896997912920086),(1112,486444289657053225),(1114,454900949786730537),(1116,2150098844208105591415719610859524),(1117,508963389318750249),(1118,2150098844208105591415721020260358),(1119,1040432131183288470),(1120,1117012568181407864),(1121,391858250309730311),(1122,7268841412844082880644),(1123,8560329705973257527462),(1125,8560329705973257527465),(1127,1116972980930379896),(1128,16912310332),(1129,16980385954),(1131,127005875339414),(1137,215508507377710),(1146,68726724984891),(1154,123616428434603792144596998),(1161,16107003984),(1167,104466155225230),(1173,140754602557602),(1175,14647106643980540108804),(1177,1148553161084747938),(1179,262474118076966323544475885574),(1186,463922444504809545),(1187,436896998114320454),(1188,463924093772251215),(1189,824258249289384084),(1190,170161622491072601824710527186917111570436),(1191,508929300431577105),(1192,103365905580194),(1193,1148541614803321040),(1194,108313439240333),(1195,12148162713),(1196,10939588632),(1197,463922444504735766),(1198,22542538678277),(1199,131401304367238),(1200,1071984270166614182),(1201,65965089389670053909351535265074847765),(1202,328780366661992465),(1203,67624126308374),(1204,1013432525396541492),(1205,51682885394454),(1206,138003475005588),(1207,277330609134629154882717171756),(1208,34088551882774),(1209,1153060608935755797),(1210,84122774044758),(1211,136905372786904),(1212,97315973308454),(1213,16712081639),(1214,12819202210),(1215,60480052568134),(1216,140204712886460),(1217,1153054010859258061),(1218,17249017980),(1219,32040039506532928642973762),(1220,140198068535438),(1221,1148541614937571544),(1222,140202833838296),(1223,119307280056392),(1224,17247993976),(1225,140200014823574),(1226,140200014921878),(1227,609138438975003871658447847592),(1228,8275532637455916043283586448203842),(1229,1992356458997280194564),(1230,135802303979668),(1231,102266461036706),(1232,16712130646),(1233,1002763471676183598563062243394),(1234,262470492037476332793191841836),(1235,328793011515498503),(1236,12617949331),(1237,1153054008510218409),(1238,596757225156310956348273868950),(1239,135802438254779),(1240,17181958320),(1241,26391030702085),(1242,1148522370866495638),(1243,139650258886788),(1244,140202833264782),(1245,8449347457471455756421),(1246,454903698095767557),(1247,9187519004478375534743),(1248,139102718148756),(1249,105015844151461),(1250,8781695141206178586793),(1251,508966136889843753),(1252,1148522920622260386),(1253,8412399913481976782872),(1254,508967238280945737),(1255,140203907260578),(1256,17114800344),(1257,1153061707440652496),(1258,140752589668560),(1259,563003285104599072),(1260,9445746394416664862917),(1261,1044934630963486856),(1262,140753663148201),(1263,12148088994),(1264,74961813094420552090353724),(1265,32989040254996),(1266,121504424476732),(1267,12617900199),(1268,454896551270432809),(1269,9371954905175142088846),(1270,4612140932571314167849),(1271,508960090515644448),(1272,136905372663977),(1273,17047035956),(1274,34088551882790),(1275,9445881522747994783951),(1276,122058542530583),(1277,756688309945835529),(1278,463926290647785513),(1279,76171182117838041390874820),(1280,71939646596776409890603142),(1281,454892702644117542),(1282,130299711848496),(1283,115461875466333),(1284,5172623582532897940802930366758982),(1285,91812912316438),(1286,76171182117838041390874757),(1287,563012082606932016),(1288,32989040255012),(1289,11990861078954968186946),(1290,563012082606768164),(1291,8892267487367984693388),(1292,72845824353563129039429684),(1293,1107986125795016852),(1294,9224412492627606724791),(1295,51682885427219),(1296,140753663090850),(1297,508960090381426720),(1298,1085471426193268898),(1299,1148555905367113890),(1300,508960089106333704),(1301,4169401049959085973529),(1302,360328107062009881),(1303,68726255394893),(1304,30240126844950),(1305,16711999713),(1306,17181311138),(1307,140754200363239),(1308,17181843618),(1309,140202632241302),(1310,91816603738182),(1311,1080989263283986504),(1312,436871705521209361),(1313,328801260268757017),(1314,563017029805252677),(1315,125906632220841),(1316,103366375415972),(1317,1040433780048076967),(1318,120958897053836),(1319,8560329707622524969126),(1320,508960089106333764),(1321,56628540219439),(1322,1040423327975784488),(1323,4612194984565687418948),(1324,103915996954786),(1325,9408915951713541472296),(1326,2089179),(1327,103366375415941),(1328,140749770604689),(1329,99517749108884),(1330,8707709976289488437393),(1331,79172421296209),(1332,20771479616315401206964439781539463174),(1333,8892371100950639263949),(1334,16980017204),(1335,7305658334849832984711),(1336,12751183921),(1337,391858252256043033),(1338,103364428988509),(1339,9408965512754617868478),(1340,648565628093014025),(1341,436862909092601864),(1342,391857152945356807),(1343,9371981865191194566681),(1344,13826056326),(1345,238708374114467845),(1346,118761349423125),(1347,1049457474527338644),(1348,391851654179504150),(1349,118761350340804),(1350,1044961022799282309),(1351,47833453846550),(1352,14647043593583743614985),(1353,328785314934104086),(1354,7181320242),(1355,454892702174330888),(1356,623994319924237955880337088537),(1357,140754602959010),(1358,936845491127328910),(1359,563000534983155732),(1360,98410317651988),(1361,141303955767350),(1362,436900845800652817),(1363,1031445275443626117),(1364,328785314934104084),(1365,3726571094801937383449),(1366,1126035161940942995),(1367,1148550411634647246),(1368,1499283),(1369,609138438938101360918879723692),(1370,1148553160883421371),(1371,136905708339353),(1372,72543814246061062355009672),(1373,936832844864536709),(1374,84122572750871),(1375,3800421132488487018521),(1376,103914721648783),(1377,120960977436820),(1378,75321915809862),(1379,563017031214735452),(1380,563017031214342189),(1381,391853304252145685),(1382,68726255132717),(1383,113260906021007),(1384,9408947493956987838614),(1385,98967322140813),(1386,1153058409308528856),(1387,1153058410315186401),(1388,328789163828887577),(1389,9445881521647878914210),(1390,1062975421308903557),(1391,1121500773102272665),(1392,846771848037433489),(1393,77078245444448234050519202),(1394,9445818464106941358256),(1395,118478493705750165850341382),(1396,60480052420678),(1397,495452589698629654),(1398,1153025970359517329),(1399,1153061704957182097),(1400,508946894765039624),(1401,140201625510042),(1402,1085481871150817416),(1403,2150190453584401461496005454520324),(1404,1121523316177813670),(1405,631419243840446821342454792354),(1406,990910675546087557),(1407,79167588868105),(1408,140754200305847),(1409,12685000866),(1410,9445881518899301171379),(1411,1031448570488528965),(1412,4058770141607484596265),(1413,454893802491289620),(1414,1144046262788087982),(1415,9408852909568317358132),(1416,56630419439654),(1417,2535578531063748523536143618441232),(1418,495452588557656105),(1419,563003284903239712),(1420,609138741206458775315741474950),(1421,140749770719394),(1422,118760409899029),(1423,140753663131810),(1424,9445818456959444779215),(1425,1153045214564933848),(1426,609136019573621941037767655577),(1427,563017031214735420),(1428,9076870067985174544455),(1429,1085468127524167842),(1430,118757524684933),(1431,972892978501812357),(1432,508966138030661649),(1434,136904701681880),(1436,103366241173657),(1437,508946894630821896),(1438,508946894631018513),(1440,140749636386961),(1441,8597155619234404262036),(1442,8781505959783715618961),(1443,139104395649186),(1445,127005875388591),(1446,3800452665382795665449),(1447,1153024870982107281),(1448,1126004373065261234),(1450,140200014921894),(1451,391843405895991315),(1452,103366240837765),(1453,120958897053844),(1454,17181942010),(1455,131948912369735),(1456,9076843046387410083975),(1457,9187590977951182954521),(1459,77380661366797577248817318),(1460,124807187701924),(1461,108307264643080),(1462,124806717800596),(1463,77380661420849018577494191),(1464,5192928277474739092097001933144089),(1465,132506722295971),(1466,1031448572636569773),(1467,4612194980714175078420),(1468,1040432131183132807),(1469,1144046256411516969),(1470,495452589698654246),(1471,8191178622027722571921),(1473,8449626720234194182292),(1474,8855121781692070961176),(1475,9445818464105330507885),(1476,1040435979809603759),(1477,9408965512751395758175),(1478,122058073038998),(1479,140749770711190),(1480,508966136420106257),(1481,990895283188695173),(1482,56631627399206),(1483,463926292795432998),(1484,9408947495607328972962),(1485,9298239956233342033961),(1486,8855473062466562695209),(1487,792725353370058887),(1488,1080943080238358569),(1489,8855464055267173736489),(1490,16979918888),(1491,10939998260),(1492,563012082606710829),(1493,1035926876180766772),(1494,77380661402830222021550246),(1496,118759537975444),(1497,118478493701241618152095750),(1498,77380661402821421431185430),(1499,508950742586228783),(1500,77380661380308377741394082),(1501,140753663074477),(1502,1130533264211607716),(1503,77380661375799826956173462),(1504,140754200363191),(1505,140200350392465),(1506,74357498236005667568926854),(1508,9408924972107942928520),(1509,6752319063033396625460),(1510,216195324518277137),(1511,508929300297359377),(1513,30830818381368988665061396),(1515,66496380778972867140911177),(1516,4612194980714644938793),(1517,105015373389846),(1518,9445881521099197178046),(1519,68725651243067),(1520,8412706192895818137748),(1521,563009333827960868),(1522,508960089106317320),(1523,508960090381459488),(1524,2150190453584585897409895756611588),(1526,102266460979345),(1527,14647012062339038109700),(1528,12617908287),(1529,123314603042287727034376258),(1530,7969682573058819367045),(1531,508967237811183693),(1532,495452590638030889),(1533,1148517422460141730),(1534,1787970838340345860),(1535,123314603001751481291939888),(1536,262470492037476336092465086468),(1537,1116994974048518160),(1538,465520164715451854924640624661),(1539,47832917008403),(1540,34088551653395),(1541,135252212596886),(1542,463922444504735782),(1543,999903580948406407),(1544,140204713017532),(1545,115461875015701),(1546,62129655373895),(1547,37480611545690227966836802),(1549,463924642386993193),(1550,140754603065566),(1551,120960776290485),(1552,9445881522749269713084),(1553,76775201724745159423746089),(1554,77380661434360918045065336),(1555,125359090999464),(1556,391843407506776071),(1558,140204712902839),(1559,131407545245776),(1560,140754602655920),(1561,792728651904958600),(1563,7584178256),(1564,454892702778163205),(1565,563012082607079492),(1566,3910984495093021786156),(1567,4612172457768168833068),(1568,76171477301769266433286320),(1569,2150158270771006118243477641134124),(1570,499952890321428512),(1571,81915763957768),(1572,2150187987074752483947930261454867),(1573,1026941675413930165),(1574,8389484636),(1575,391842306787057683),(1576,1153061155201482924),(1577,140203907317936),(1578,486444287844851717),(1579,2271892346101135253292025345753104),(1580,30528181174660752589791238),(1581,103366375415956),(1582,2435204416456364179460),(1583,53332622811168),(1584,4899495977),(1585,7181475876),(1586,30239858483222),(1587,247725470584791078),(1588,360328106927792153),(1589,463893304023654407),(1590,68725651152941),(1591,68723436593188),(1592,56631425687559),(1593,56631627227183),(1594,59380540940324),(1595,463924644064911433),(1596,59380540940356),(1597,55531578957860),(1598,463901001544704022),(1599,454903699236659205),(1600,17247993968),(1601,3726683708984293662752),(1602,9445881516150925017278),(1603,3800484190580187258921),(1604,563009333827764284),(1605,436892599463755784),(1606,2435204417556077133828),(1607,108312969494662),(1608,436889300592959505),(1610,17181409463),(1611,454892702174224403),(1612,901258132033129809413424119852),(1613,454889953395154949),(1614,125908712800453),(1615,119860593524822),(1616,90712930852872),(1618,139649855914000),(1620,1148550411634647238),(1621,262474119626695511910847709250),(1622,2271899778577775274351287710793772),(1623,8892375605650314944687),(1624,1148540515157377110),(1625,16711950519),(1626,9408947493957323702462),(1627,463922444504342535),(1628,17047462012),(1629,1499317),(1631,563017029805285453),(1632,1153054008510218385),(1634,1026939476390346884),(1635,1153058405952585881),(1636,8412697201091672653972),(1637,436900846203641888),(1638,110620881945344067928195118),(1639,77078245480477032680317118),(1640,132503634845858),(1642,12148048020),(1643,140749635649552),(1644,103366241173668),(1645,68726725247067),(1646,609136625549358428175966994566),(1647,1148555360645005502),(1648,136905372770487),(1649,990904630581035153),(1650,1085481871150817420),(1651,99517749117090),(1652,792713258406576263),(1653,110620808023233943598080039),(1654,1040432130780577942),(1655,391853301903335431),(1656,563005485335814217),(1657,2072757),(1658,5369307203),(1659,52232104517700),(1660,463924642991120452),(1661,463924093235306564),(1662,2990405),(1663,144296838723706290810476723457673614475268),(1664,56631426162767),(1665,277332120402534598015944507431),(1666,1148555359906676919),(1667,1010196854899879905402200621122),(1668,3468379712220525805572),(1669,9408961004756541432034),(1670,1108016365720821923),(1671,14966907031),(1672,47833453633555),(1674,118757524684947),(1675,563012083211083824),(1676,756688860172288040),(1677,51682885181459),(1678,609136625549358428167443202070),(1681,1148550411634221218),(1682,11419342031400299155597152031425361172692476248070),(1683,855780146803818641),(1684,139104933036248),(1685,508966138030718993),(1686,508960090381033489),(1687,508963389319012425),(1688,8855513613009849483408),(1689,463918595274121235),(1691,118757524668551),(1692,17114734768),(1693,8412530547011920011396),(1698,30226798351064124178899015),(1699,140754200436967),(1700,1085497268072390820),(1702,689133216293068933),(1703,84122707042437),(1704,1121526065091354820),(1705,824251100920053800),(1706,9187519006128649724039),(1710,508966138030923824),(1711,17181196433),(1712,2089213),(1713,1121527164602982497),(1714,423386199232012313),(1715,140754200355045),(1716,17614177713508382658974751463701684228),(1717,140753394712749),(1718,1153024871183433873),(1719,138003475005509),(1720,463918595744276488),(1721,140754602934434),(1723,33539064520742),(1724,855787295776981137),(1727,743162665241452636),(1728,508946894630887441),(1729,17114800353),(1730,508946894765105169),(1731,125906229543045),(1732,1004423673317326988),(1733,563003285842878496),(1734,131399223705680),(1735,495452590436966473),(1736,495452590638293065),(1737,1121520017173348568),(1738,9076870068535266394247),(1739,2150158273491089243907087965470759),(1740,120958427021460),(1741,140754200477849),(1742,1153061708514443439),(1743,391858252457369607),(1744,62128917127235),(1745,139649856380944),(1746,66496380738436621734060102),(1747,71939646596761006392098838),(1748,9445881521099398504670),(1749,5839020054),(1750,140202833838288),(1751,1067452079008948356),(1752,9445881514501254799550),(1753,9445881516150522241214),(1754,17181941996),(1755,140754603090089),(1756,77078097838972647616594086),(1757,140754603065569),(1758,38217576763738117123611330412439740482),(1759,140754603090127),(1760,391843405828882440),(1761,423386199030833174),(1763,131398552535110),(1764,140752589668568),(1767,71637304344289428509073540),(1768,6308945987),(1769,391847256133091353),(1770,391843406298685448),(1773,120960775782547),(1774,136905708282072),(1777,1153061706366836926),(1778,950316152532951113),(1779,1135039063399170237),(1780,136904701575337),(1781,846761402274291845),(1783,1117020816129425449),(1785,14496768150),(1786,8523427186985137373320),(1787,91816133935174),(1788,9408947463717465145494),(1789,1148518522240155798),(1790,1153045214564941905),(1791,1648379043718479911),(1792,32989308690452),(1793,8560320698775277699221),(1794,423386197419933718),(1795,10846928735012546469897),(1796,1040435979809603750),(1797,9408911461862038323398),(1798,549493036447842323),(1799,97926681079913413613780996),(1800,9408924972108949561510),(1802,71335183677961894102442152),(1803,88859848212345678522023942),(1804,1040457421293019305),(1805,4612235519709502054470),(1806,29319919473868721944207383),(1808,139104396083420),(1810,11953940563712092479558),(1811,423386197889835033),(1813,170161456337575601869779096912309474443270),(1814,554003234219024457),(1815,7600914342913118437519),(1817,563017029805056045),(1818,8449626711987856973988),(1819,136903760986136),(1820,131957436235919),(1821,1153059509826412719),(1822,391858251249369095),(1824,8560113501852780404871),(1825,9408695262138332397718),(1826,32040076422541273222185026),(1827,436871705521192977),(1829,463918595878494230),(1831,563012082607030308),(1832,436900846270357521),(1833,122601385639958),(1834,631424986976139899957829845014),(1835,77380661420846272550281435),(1836,262473513614020486333089488900),(1838,9445881521098324664503),(1839,47832447107091),(1840,140754200363161),(1841,1648378493358686247),(1842,12148088985),(1844,140750240579633),(1845,1148555359436914863),(1846,12752224305),(1847,1153061699789250623),(1848,1044962122512236653),(1849,1148554810687889640),(1850,140204444623017),(1852,1008890439305035872),(1854,17614299425299583302691257629165535298),(1855,1040435979809603719),(1856,463904850170945558),(1858,1153054010859307213),(1859,62127776063527),(1860,140204511772897),(1861,1148544910854865065),(1862,3726571094802340061209),(1863,1121528263174127640),(1864,1116976830227726456),(1865,252559716987521837668862312452),(1866,262463237744553761983627837444),(1867,463924642588180487),(1868,8781695141205171814550),(1869,144296506903556983148246651605430898327556),(1870,75867696095160893629923471),(1871,792726454156722215),(1872,1134986279256858705),(1873,8892402627796626940069),(1874,178283314408939000453610389508),(1875,2028404386586195586886435954900998),(1876,508967237542551600),(1879,262470492037476332790507159556),(1880,60480052158502),(1881,495452587550883862),(1882,454892702778335252),(1883,14610330271413866733609),(1884,1044931881915957381),(1885,130306893258900),(1886,8707908163811694452869),(1887,119687567288493311217205314),(1889,1022421581635739802),(1890,9076870067985173766183),(1891,609136323133309965395194380368),(1892,153825243944818340661019213899207897399302),(1893,391847256133115929),(1894,454892702644117512),(1895,3726571094802407170073),(1896,328789163828871193),(1897,9076870067985174806567),(1898,391843405828792327),(1899,1062975421308764293),(1900,17593863946245),(1901,1148550411634647206),(1902,108099036849946628),(1903,3210062261837581459476),(1904,309519165997544756919495245870),(1905,463904850171043881),(1906,1148557008704086178),(1907,463901001746030614),(1908,1652879341253935148),(1910,463901001410486280),(1911,3800421122591875735577),(1912,8275532635339816171544027934752785),(1913,91812912341014),(1914,328789163828871185),(1915,3800484172986658979881),(1916,3800452665381587591193),(1918,71335183677961894102401192),(1920,743162665576996924),(1921,10268885128),(1922,562982392705753108),(1924,279808000370424893023302664236),(1925,140754199961753),(1927,4612194981816908029993),(1928,34155954870293305093595161),(1929,69219305189674169667272909),(1930,4058747614811375722537),(1931,495452590168531017),(1933,262474118076930293647676858374),(1934,463922444504735795),(1935,4575269945379467411500),(1937,972861642219069575),(1938,68726725247027),(1939,17181368496),(1940,1031448572636012581),(1941,563003286044237904),(1942,17614096554156082120614521895129235460),(1943,1035923583082487951),(1944,20771337619641134942900394858547036164),(1945,463926292795170823),(1946,436891499951816712),(1947,140752589668433),(1948,32040076255883895471611920),(1950,562979093835259945),(1951,16980590828),(1952,77078245480477032680243350),(1953,15089828501747556081668),(1954,563017031214809165),(1955,1010196855158174857030877593632),(1956,990904630581239956),(1957,1148548761964495038),(1958,1144040755028369479),(1959,68726725271643),(1960,135252682399907),(1961,1044961019779252357),(1962,91818415226921),(1963,328780366661976081),(1965,9445881521099398504638),(1966,1153061709118423223),(1967,391853304319385607),(1968,436889300727177233),(1971,100615582810248),(1973,1992356458997481521156),(1974,89617714692196),(1975,110620881945344068062658601),(1978,981897982156111924),(1979,104465886920839),(1980,9408924972660920434886),(1982,614090803484090946724127121425),(1983,727939572700690847966047551493),(1984,1135026966690889852),(1985,1035947774888738918),(1986,141304357847136),(1987,279253417023889449),(1988,9445881482611658719284),(1989,1148522921024987298),(1991,1148550411030175906),(1992,140754602500258),(1993,1085493419445690537),(1994,980482667179396270340092207128),(1995,1153061707239055513),(1997,140204712468642),(1998,37783470270965980770877486),(1999,981897982156013608),(2000,140202833420450),(2001,17181958332),(2002,495452587550908438),(2003,88859848212345678522023959),(2005,563000534983155748),(2006,563012082606833700),(2007,262474421489161483201370275844),(2008,77078245453459833969107097),(2009,1153061707239112815),(2010,140200014921751),(2011,1153061704151957666),(2012,792729751416569992),(2013,1008890439170834528),(2014,2150158273491163044391430960373764),(2015,423386197420032007),(2016,2292179711394285029385142635282476),(2017,105015642783906),(2018,118478530806414892184436742),(2019,140750240465058),(2020,1130507972356915350),(2021,1148541065248735328),(2022,16948995721480035981189144502956244996),(2023,631419243692872868752778404002),(2024,508963388110798895),(2025,97314363244624),(2026,10847144917140509089798),(2027,136905372663991),(2028,1040435979809603753),(2029,140750106206370),(2030,8117423179726838841492),(2031,1008906931979452512),(2033,490925348289396781),(2034,132506252140706),(2035,8191178623127905386646),(2036,62127776047141),(2037,33853833920188962692194320),(2038,10884056434532395089986),(2039,88255274419400942389723140),(2040,51132458672198),(2041,9445818437715709345954),(2042,1116993323036344440),(2043,135255501365411),(2044,9187519004477435986054),(2045,628947897750361596845895303334),(2046,8486312982319238668340),(2047,623994324093648022934819766405),(2048,5111761501465224958596606862622853),(2049,139100301500468),(2050,4021867623168180912174),(2053,508967238280781897),(2054,140754200354985),(2055,1116976830361927800),(2056,1117016417478754424),(2057,9150598490336890331256),(2058,391843406298685460),(2059,139104932913321),(2060,1148554259388268664),(2061,132506721788067),(2062,9445872502353861918882),(2063,3431418694817707868166),(2064,1121528813467664553),(2065,1004359347591594057),(2067,623994323909329235073576566948),(2068,2150175607069896720337864199553028),(2069,8560329677933764706449),(2070,887268506998317097),(2072,815247201408401556),(2073,141303956160614),(2075,810732055700734004),(2077,2292164849161604518157858751168516),(2078,62129655373872),(2079,9408956494009484279928),(2080,360328107061878801),(2081,1148549312122773638),(2082,574474000446768720773330813060),(2086,139648245620868),(2087,1044962122512277637),(2088,463924642386616327),(2089,97314363261008),(2090,1121531562515169449),(2091,477416199211548711),(2092,32038858784290777728385046),(2093,2150150837992060850795715043205142),(2094,77682560532580239504883874),(2097,1153058409308422313),(2098,824242854582845512),(2099,120960977109132),(2103,140749300940962),(2105,77380661150554418940813350),(2106,574473093641755076055350427813),(2107,140204444663961),(2108,33551602663459632861003820),(2109,17614360195764928077432756408097587204),(2110,563017030879158349),(2112,123615875086315979421130761),(2113,4575269945379467411493),(2114,4575269946479180365861),(2115,77380661308180405898756118),(2117,495452589698260999),(2118,1148540514217672758),(2119,896320791733649543),(2121,436889300593090577),(2122,1148557008569884834),(2123,17114833116),(2124,4169401049959085973521),(2125,2292174748450383325177172637827076),(2126,140752789995536),(2127,120958896709765),(2128,999912929481638033),(2129,633899657538379061644565561512),(2130,1076464776828543126),(2132,1080995317645164711),(2133,16980517026),(2134,851279296895164548),(2135,423386199232012295),(2136,77077581330114941900103842),(2137,140749770711193),(2138,118759537975432),(2140,119860593524808),(2141,810729855536627764),(2143,122060489080982),(2144,752156666665181192),(2145,51133398310982),(2146,140202699489352),(2147,4169401049959085973511),(2148,9408839372378203242646),(2149,9408965504507206820023),(2150,8707854109071898083473),(2151,802222928558244470100425490481),(2152,1116976830362067064),(2153,74961518230260843644379256),(2154,328789163828887559),(2155,238718270792957957),(2156,140752723566767),(2157,1148554809681158351),(2158,9445746397716005118097),(2159,120960776175637),(2161,124807321936022),(2163,32947139726638968994381890),(2164,454896551404675113),(2165,125358352932996),(2167,29139474219027),(2169,8560320698775479451781),(2170,6752319061932744146996),(2171,88859811120687052333850660),(2172,17181941922),(2174,139104932921575),(2175,65287455058441276850929701),(2176,2068969203979667413389927084244996),(2178,18777495628445988958152673955387047944),(2179,116004785676310),(2180,1747451636101980164),(2181,364833905914200072),(2182,851235858467405865),(2184,129757943210147),(2185,77380661434360919588855928),(2188,116011228913830),(2189,1139543212245418147),(2191,3579060193706555678737),(2193,17181941812),(2194,1116971880478351369),(2195,139104933036185),(2199,609123930057148818479163039817),(2200,1076482913400971337),(2201,633902376145341804362129260566),(2202,3800421130838347161625),(2203,3800421132487614603289),(2205,8117450179329336729622),(2207,74957828498603293190463513),(2209,77380661375808077051822268),(2212,8264636797612181872678),(2216,689133216293068935),(2218,4169419077551936315397),(2220,123615875086324775648419849),(2222,238713322386694149),(2223,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42ea599c68d0c45 0x9a42b54b378222 0x2d2616f80da967f 0x419a5a9c70f1305) (w 0x6644b24b658a06 0x2e0658183a892cb 0x60c5d7cce51605 0x2cde4148b37015a)) (q (w 0x2cdc5e3c0b901ad 0x2cde27882df015a 0xb1c5f68b031499 0xe446c686e6949b) (w 0x2f5637c8c8497a3 0x3dd25f5c49b0895 0x2a443cd4c1994ba 0x15c627d85709857))) (q (q (w 0x2f0e7ed8bc30e21 0xca23e3c0f30f8d 0x1a243738c358cee 0x113e2278450990b) (w 0x114625084a31d91 0x2a0c07980290525 0x2fb41c1891e9507 0x247e567818e8707)) (q (w 0x2b3e17a81630662 0x1d8a4fdc9fb0291 0x10c2eb878503ee 0xf1c0d880330afe) (w 0x328e0fb87a69927 0x158c4398cfd0085 0x36f22b1c03304d6 0x198c7d34ca78b02)))) (q (q (q (w 0x333a65ec4cb098a 0x52a661ca8108c6 0x333e08d8d1b0a6e 0x208c669c2a70661) (w 0x316a411c68b040e 0x12a433f83470202 0x316e177855f0d16 0x15e413f81010625)) (q (w 0x157c103825f03aa 0x316e62d801f05de 0x7542bc827f0625 0x316c5e288c684ff) (w 0x2f162af868b0032 0x316e2bd8a8d077d 0x157c65782ef19cd 0x316a672c68b1fee))) (q (q (w 0x166c10583c103b2 0x3fdc5e2855f0b3a 0x5b43ea4ce78d16 0x316e62d81d90fab) (w 0x75413f84ab0af5 0x2c3436d89c90cfe 0x231c03488230662 0xbbc2af8c5b0416)) (q (w 0x339c3458ff7178a 0x6bc427427f99ca 0x213e09b83c09047 0x7547e1833100d2) (w 0xd2a463c2ef03b2 0xe641944bc5822e 0x9fc2cc868b05de 0x9fc2d3882314b2))))) (q (q (q (q (w 0xbbc4638cd88733 0x9fc2d388230b32 0x334a1ccc3990d16 0x1a2c12f8ab3040e) (w 0x9fc2d3882305de 0xdc418948c78732 0xbbc1a688c703aa 0x4dc2af868b0202)) (q (w 0x231e3568afa869b 0x316e357841f0c49 0x3f0c52c81d51491 0x16942d38823054e) (w 0xe642af868b0416 0xe661778e7f04fe 0xeee30d83bb0039 0xe643ea8115072d))) (q (q (w 0x9fe1a6827f0b4e 0x15346fd839d1609 0x2be426985070896 0x15f4569820b0d16) (w 0xd3670c827f0abe 0xcc21cbc38b0751 0x721ccc67f0db6 0x29bc24d467f8a26)) (q (w 0xd34267867f0896 0x9fc64e857d15a6 0x82c2af8e19003a 0x39fa1a6c7d50272) (w 0x17ec12f89c905ea 0x1a2c2d2861d069a 0x1f5400e820b0abe 0x32742bb434d9046)))) (q (q (q (w 0x97c36dc5fb0cff 0x1b7c17a85930c3a 0xe2c37d8fc90662 0x74034855f0d16) (w 0x1f541a688230416 0x11c6d78d5094df 0x29bc2698707193a 0x1f541a6806904fe)) (q (w 0x144c55c8bea94df 0x2b4c0ed826f0bf6 0x19402f801d04fe 0x133c64e87d5069a) (w 0x27243ef406594de 0x3274032857d0bf6 0x1a4411801d0abe 0x3902032c7d5069a))) (q (q (w 0x1942d5807d0396 0x208c1a6806914de 0x19f454540658faa 0x1a2c64e8df9069b) (w 0x1a4032801d0416 0xfcc6dc40658faa 0x11a545c20b0d16 0x157c64e867f1b9e)) (q (w 0x42c20e4b058b52 0xbd44e14beb81f6 0x334e19a90049387 0xa3432f86bb0d7e) (w 0x484713800b098e 0x1440278a8899b3 0xdf419e8b56809f 0x150c3ac81450ef6)))))) (q (q (q (q (q (w 0xa3469983f91faa 0x8a219ece5f180e 0x4c48a842298b52 0xc3c179816c9513) (w 0x367a5abc31503b2 0xfdc7634ce58cce 0x198c2ac84c907b6 0x25fa2b5c56b0ace)) (q (w 0x20e2673cb951bfe 0x40541908ed900ae 0xc7a67ec121065e 0x1b9a689c31d1faa) (w 0x347e34e865d1b8e 0x652594c5591651 0x6bc7b64d2182c6 0x2dce5b98822835f))) (q (q (w 0x36fa69ad11b1045 0x16ac8274d3d8df2 0x35062958fca9a7f 0x8a26a1d01b1045) (w 0x4547a942298b02 0x355e3558e5c9a97 0xd02605c6851815 0x165c19243418d12)) (q (w 0x165e3458ab2864b 0x231a4ddc1111375 0x171c66948c78ce6 0x2efe4118bbe9567) (w 0x22920abc10d02ad 0x3c487748a587ba 0x5de345817699a7 0x14424fdc13d13f5)))) (q (q (q (w 0x37443ad4511811a 0x1b3e61b86ce8eb7 0x395a61bc2131ef9 0x67a6acc6f70d56) (w 0x1bec2a9419f9392 0x35d600b87d49ab7 0x2a5654a8cab0cd1 0x1afa655c70b0d29)) (q (w 0x8726bdc69f09ae 0xcd418e4c6798ce 0x124c85c4d7d866e 0x2ac0c04daf891a) (w 0x6061c6897d1606 0x11b21c6c0ff1bb5 0x3e4c12f4db98862 0xea26dec67b05ea))) (q (q (w 0x97c4aa82c7858e 0x60c0ea84b90722 0x41418a867d05e2 0x44c1b389571cca) (w 0x9b42ef8c42820b 0x310e35f86bb1afa 0x36fe14682950b21 0x371620180430801)) (q (w 0x2c8a6e3c52d217d 0x9844a14b238a4a 0x289a130c533099a 0x3b3448c4dcb8c3a) (w 0x4e45bc4dcd8116 0xa8e54082a296f3 0x13ba6e7c1171815 0x1fea277c16509fe))))) (q (q (q (q (w 0xcfc26f44ff8332 0x8e44ed8a4a89bf 0x292e6618afa93b7 0x2b7a6ebc6770cf6) (w 0x9bc5fd4dd985ee 0x2a0403489ea9bb7 0x2c3423282a9054e 0x33765408cdc93d7)) (q (w 0xae635581650571 0x9c42b68e3b05c1 0x15b61c583b1075a 0xfd256fc38915bd) (w 0x1b826efc6f10c22 0x1c7a6f0c6ab0a5a 0x1340274ded836e 0x26c04a87cc809f))) (q (q (w 0x55c33e8d3a9be3 0x115460b4157966a 0x376c1d44d3b9e6a 0x140c7c083910c42) (w 0x19c442a81050a26 0xd9c18a89570cee 0x1cd24abc943021a 0x45640a6436d86da)) (q (w 0x2fcc4eb4735828e 0x3d1c28e851b0826 0x19545a9896893af 0x25a61c88bd48cab) (w 0x1e5c3e88ce71959 0x14f45c5863696a7 0x2ad4030895e9717 0xe444d781950326)))) (q (q (q (w 0x1464449816306be 0x1f8c24381990a82 0xab4754887e9bb7 0x1cbc07b85c49bf3) (w 0x326c31c8bf30e3e 0x21ec44485d904aa 0x18e40d88b0681ef 0x21fc2408ed118d2)) (q (w 0x346c07b88850abe 0xe1434386e70a32 0x400c44888290d5a 0x224c311888104a2) (w 0xb6442d8df90c0a 0x3de40282ad1bb6 0x47c08d89b318b9 0x216c3f18a411c8e))) (q (q (w 0x201407b899f17da 0xab4440887b1052 0x18e43c8888c81ef 0x1f443064623911a) (w 0x113c24084790f2e 0x12846c7829108ee 0x22244a28c0d0cc6 0x13e2397c3e310f6)) (q (w 0x1a7468244f98cc6 0x10cc49786bb10f2 0x11e420183fd0056 0x1f243e5876709ea) (w 0x147428c887b1112 0x3cba3c8c8930a36 0x289c7e481971f26 0x2c1e08b839d1a0a))))))) (q (q (q (q (q (q (w 0x1f0475f887320f9 0xac5838879125e 0x2224414840307fa 0x146444383e310f6) (w 0x1f06442888d1126 0x11e429a8b530d75 0x19742ac87c18f82 0xa1411e82910b1e)) (q (w 0x18143c88ce70c1a 0x14741f1887b1112 0x2242583c8870a36 0x21ec44490030f82) (w 0xf8c2c0851b0a3a 0x156432e823d050a 0x1bc46cd423d8ab6 0x8f4378c88f0d02))) (q (q (w 0x223211ec88d1126 0x363a378c8930de2 0x1bc48018891160e 0x1b8a11ec581047a) (w 0x29cc43c839d0df2 0x224c28c823d100a 0x8f672583e3111a 0x22141988dbd10b5)) (q (w 0x16446c881e503d2 0x20a4142823d0c0a 0x224c34483e3111a 0x3f2437c86e0847b) (w 0x1464302859103ca 0x1a241ce8e4b022e 0x20141f18a7310f2 0x28f47e446f19126)))) (q (q (q (w 0x1bc43c88d050c1a 0x21e408b839d047a 0x22444468a731c96 0x146440283e32006) (w 0x17ca11ec8930a3a 0x1f243e587671522 0x147428d823d09f2 0x34cc1f1887b1112)) (q (w 0x11e4681423d900a 0x128470e858b089e 0x25142658c0d0cc6 0x201443d8889047a) (w 0x442c201423d87c6 0x1f243e587671522 0x2c3c44144f98c1a 0x34801888e8be7))) (q (q (w 0x30040ee400d9122 0x2b1c36081bb0d3e 0x3232378c5d917c6 0x176462a887b00ea) (w 0x21fc554808d0296 0x3a6a3c8c881001a 0x18d41ee8c3f199e 0x12045159155138e)) (q (w 0x95443d8889011a 0x13123e0c00d0bb2 0x1f0443f4a3d982a 0x253437847c19102) (w 0x1d740fc494d958e 0x50c090871d0446 0x13640fb84c700aa 0x28bc229894d0f4e))))) (q (q (q (q (w 0x222464d8d170c72 0x346c3e085d910f6 0x1563c88881001a 0xd4c593869d1d11) (w 0x20a434386fb15de 0x7e615d87e31126 0x220c006888700aa 0x221a02ac8050f82)) (q (w 0x1f04441800d03f2 0x398c56c41f9900a 0x1e9c37847919a2e 0x28bc3cb87d10f22) (w 0x3d3c0fc86390b9e 0x222440287c100aa 0x15600685d910f6 0x220c26785f31125))) (q (q (w 0x120429a86f083f3 0x21ec444851903f2 0x7e60068a2f00aa 0x197c0ee83f70989) (w 0x176456386c10de2 0x254c44941dd945e 0x220c26781dd09e2 0x114c23881f90c46)) (q (w 0x21ec4448d170c72 0x15400685d90c52 0x24bc18f41dd9102 0xd4c1cb8eb710f2) (w 0x6ec10a88930d42 0x2f8c5638f250d82 0xab42ec887b1112 0x7e6006888103ba)))) (q (q (q (w 0x86c60a8a2910fd 0x19743508567134a 0xadc158887b1112 0x13d42ec825503ba) (w 0x2d121fbc00d03f2 0xe1418d861d03ca 0x224c414839710f2 0xcd419b80ab04be)) (q (w 0xd4c61e81830666 0x20a408383f7164e 0xac415688871112 0x77415d87e3056e) (w 0x7e4278800d00aa 0x262c29184ec866b 0x133c449833792a6 0x7e427883351106))) (q (q (w 0x1540ee82bb0fc6 0x776267833680ab 0xf8c5cb82171451 0x774441888110fe) (w 0x176463a889309e2 0x345a0eec00d00aa 0x21fa0fcc5d91612 0x1a7c3508f090792)) (q (w 0x31e443d81dd158e 0x7e42ec8c75036a 0x18e20eec00d00aa 0x7743f182bb0a1e) (w 0x3aba0eec00d0bb2 0x3ccc1f18d3303ee 0x21ec44483c91102 0x6ec63c81dd100a)))))) (q (q (q (q (q (w 0x7e430385d918ea 0x3643f8055001a 0x15630286111ff9 0x6ee1e48a2f0809) (w 0xc720eec3dd1915 0xf5425d41f9951e 0xb2e16b82ca866b 0x306a19bd0230aa5)) (q (w 0xde471343d58cca 0x114e677871e87ef 0x285a287c51d1995 0x82c41945f38156) (w 0x16ac0e586ea8c47 0x8044c988928dd7 0x28c01d8ebc8de3 0x8cc6fa82cf04ea))) (q (q (w 0x1a485881cb0dd6 0x28e1008e190b56 0x13c42b88d2d1105 0xf6c0bb84b90c36) (w 0x121459988930806 0x1bc4051887f111a 0x3a2c33e867b1052 0xb3411985af1126)) (q (w 0xec01b88050fc6 0x804037809f013a 0x804166823084eb 0x16c13a90f48dd7) (w 0x43d213ac6f10dd6 0x176444846eb80b6 0x223c44090030ad6 0x1bac5e4888d1666)))) (q (q (q (w 0x1a2c13a81b10392 0x21fc44281170402 0x20a444986f10146 0x187468786e68147) (w 0x19ec17a825f15f6 0x28c4e48fd90cee 0x804449868b1052 0x187415540a38de2)) (q (w 0x224c414892a84eb 0x223430886f91732 0x224c3458829001a 0xd022b5c0a310b6) (w 0x11ec64946eb8b4e 0x28b4521822108ea 0xf6c0f2887f011a 0x21ec4448e0b0b3a))) (q (q (w 0x157c42d88930d16 0x22148018891111a 0x220444788050ad6 0x355a378c0a31666) (w 0x220c03287918df6 0x2a0451580190022 0x2234051885b07b6 0x21fc41488930dd6)) (q (w 0x20cc3558aac80cb 0x6c42bd8a8d193a 0x293c0f2820b0442 0x186c43f808d00ca) (w 0x157c42d868b0de2 0x221441488930dd6 0x1bc605188050ad6 0xbdc25481370731))))) (q (q (q (q (w 0x224c2af868b1066 0x3dd41a68e7e8733 0x644498a6f193a 0x1f0429683748f83) (w 0x1f8c2ca861b0732 0x2234378887f186e 0x2ccc41488930dd6 0x28c42d856b110a)) (q (w 0x327471a8f748733 0x1f0640487e68a5b 0x220c37d852713a9 0xf1c6348be508e2) (w 0x289c29687c10afa 0x6c41568aad0d56 0x88456c8833014e 0x16940f282070416))) (q (q (w 0x2342af868b0732 0x223443f8c370fc6 0x1bac44788052006 0x221459988291126) (w 0xe66051885b0ad6 0x1f0427880370305 0x20246f386a10d76 0x1d242be87170bae)) (q (w 0x6c415682b1056e 0x7941108ad9038a 0x222420a861b0b4a 0x234448888d0abe) (w 0x1f0644283d7004a 0x12e426986751d11 0xdc06d494d8976 0x1bec5b34037929a)))) (q (q (q (w 0x18cc44181e50c0a 0xdc15680f715b2 0x2ccc2eb84450876 0x441201bc80510fe) (w 0x2bec50e8333093e 0x75c11081e5118e 0x157c2c083170362 0x202401b8c1881ef)) (q (w 0xf5c3e080f70afa 0x157c34588890732 0x21fc61b87e3011a 0x223c4029003111a) (w 0x20a444986eb1102 0x216c2b588851666 0x3d2c44140378146 0x164c0328a2b08c6))) (q (q (w 0x1bc443f803707b6 0x223440280a310b6 0x224c2b588850dd6 0x289c50e40379052) (w 0x3a8c2bc406584be 0x330c22d8a270bde 0x169c6548aaf040e 0x157c3458edb00d6)) (q (w 0x1324042899a81ef 0x3747af84510802 0x28344ff8833078e 0x82c5408415089a) (w 0x2224705859d07b6 0x216c449868b10f6 0x223405183170abe 0x223c440887f2006)))))))) (q (q (q (q (q (q (q (w 0x118c64240a39666 0xdc09e80a30b32 0x20a42b5888501ee 0x4d44c943999126) (w 0x28c2cc83991502 0x4f4414889301ee 0x28e2b58885006e 0x20cc07bc2f71329)) (q (w 0x224c01b83999796 0x1a2c05185a50416 0x11462b588850abe 0x289c22dc1d70a59) (w 0x3952231c8290d56 0x19417a849f1f6a 0x20a4440845b0b2e 0x1694103845108c6))) (q (q (w 0x22142af868b0146 0x12e222dc8930ad6 0x1b9c22d84a709ca 0x114408583d708c6) (w 0x169410380371126 0x22142af868b0146 0x13c423344518ad6 0x1a7451384b903ae)) (q (w 0xf5c29786e70cea 0x11445f583991052 0x28c2d282070416 0x2244449868b1052) (w 0x223c01b855f2006 0x28e2b588851666 0x2ab435586db1ee9 0x1a2c10585951066)))) (q (q (q (w 0x264c449861b0abe 0x22142af882900ca 0x224c051861d0ad6 0xcc21ccc0371796) (w 0xe6433e84a90c46 0xe6601b868b1796 0x43cc24084cf1105 0x15dc2eb84450c62)) (q (w 0x16545aa445187ae 0x19f42538f7508a2 0x184444686050abe 0x15ac442803710fe) (w 0x224c051861b0732 0x220c2eb89cc88a3 0x12dc0eb84cf0afa 0x42c1eb845100ca))) (q (q (w 0x1874308888d0732 0xdc43f80a30c0a 0x20a42b588850abe 0x41c0c140379126) (w 0xe7401b40a3900a 0x40c5fa40379126 0x14c25181268207 0x104c60689450e6e)) (q (w 0x104a093c4790a72 0x2eac4404399889e 0xa1c145859088a3 0x118e3448a0888b7) (w 0x224c08b81e51325 0x13d465f853c88cf 0x13c4397887e89cb 0x381a296c037110e))))) (q (q (q (q (w 0x346c88b970522 0x1a244998e25111a 0x100c44987590f12 0x20a428c85351d7e) (w 0x3fc418b887b1112 0x15ae01b88871756 0x15ac4f7852d0479 0x223c01b88871102)) (q (w 0x1be47cb452d9666 0x2ccc447823d1126 0x223428c8037110e 0x150c24088810ad7) (w 0x8f2296c52d0a7e 0x12042508127027a 0x14f44a2895b089e 0x221c18b887b1112))) (q (q (w 0x223c440852d006e 0x36e473e41279666 0x224c3448d1f158e 0x146429c856b07fa) (w 0x400c5d58891024e 0xe2443d88891102 0xdc4438b33111e 0x119c26541278a5a)) (q (w 0xdc4438bab181a 0x220429681270a6e 0xab4768412790fe 0x16440f28b54847b) (w 0x3d7422886050cee 0xdc443838b0dc6 0x220c449852b0df6 0x29842b64037824e)))) (q (q (q (w 0x1702093c6fb1f42 0x11462bb857d03a2 0x1c640f580790389 0xdc43c887b0e9a) (w 0x7162f089c680f3 0x1f4471283e30c1d 0x146c75f87970f12 0x33ac6bb44678a3a)) (q (w 0x26943cb88f50fa2 0x28ac23b88048a5b 0x13c4279852d07ba 0x18c414584670a7a) (w 0x71443d88890c72 0x11de01b88790902 0x13c0428a1f0811 0xf740ee851d1c4a))) (q (q (w 0x2b4c85680a28813 0xf1c018857d1b82 0x2145d58be50abe 0x1e2403c8e25004a) (w 0x14f427884f30f36 0x10244428889143e 0xdc43c885b0902 0xa54190407990f6)) (q (w 0x3b8415881e71d52 0x12f46a284c30eea 0x146c75f87891c4a 0x11dc2eb840900f2) (w 0x216c43c887b1112 0x1b0203cc481006e 0x177c35d80a38d9e 0x1e6240807909ea)))))) (q (q (q (q (q (w 0x221c5d586051629 0x34f41c88aaf0dc6 0x220401b88790a32 0x32a45d544098df2) (w 0x34f4557447787b6 0x198c60d88870a5b 0x22342048477098a 0xdc42d887900f2)) (q (w 0x21fc44288811126 0x175c2b984b880f3 0x1afc35e810709e2 0x102637c8c3106a6) (w 0x134c76f80ef1991 0x19d434e8409100a 0xe446f08bdd1eea 0x18bc37c88811a7a))) (q (q (w 0x2ccc42d887910fe 0x321c4438687006e 0x34446887f00aa 0x220c44080790ac2) (w 0x224c01b885b10f2 0xaf2006ca6d1122 0x123c50c40558196 0x102637c89dc80f3)) (q (w 0x14f223bc6f91f11 0x1bc0ee456b8a3a 0xf74265811702a2 0x220c28e810710fe) (w 0x132c1ee887e8ae7 0x14742b988050242 0x15ce441803710f2 0x8fc29d82bd0c6d)))) (q (q (q (w 0x16240cc837d19b2 0x1dfc38f8fd51db2 0x1e5c209876d0eba 0x197c25084e50ec6) (w 0x132c263828d00ae 0x22247028e27143e 0x15cc006821310f6 0x21e444188050242)) (q (w 0x223c8018891006e 0x3e7433445919666 0x16242c3828d0c62 0x1c72f82ed1a22) (w 0x1d740278c5d0946 0x33f40a581471db2 0x13d429b85350f2e 0x34109887b1112))) (q (q (w 0x21e440281210ae6 0x223c8018891006e 0x220c2c8851b1666 0xa347ce80a28b27) (w 0x310c3308967063e 0x4842b9887b1112 0x224401b8879100a 0x146c599888f2006)) (q (w 0x28e2c988830b22 0x3b64393804f0125 0x120429c8bf30296 0x146c2c98d2d0146) (w 0x84c43d88890b22 0x220c4028121001a 0x3442051c03710f2 0x1c9c38f8093067a))))) (q (q (q (q (w 0x4840a5804f1db2 0x104c23c887e8127 0x84c43d88890126 0x20146c58573001a) (w 0x224401b88791106 0x24e599888f2006 0x220c049848310fd 0x24c29c8cd88127)) (q (w 0x21e444188051112 0x223c8018891006e 0x14647c740939666 0x20a4049853d067b) (w 0x22344418893001a 0x2cdc7ba40938146 0x6643f18d3d00f2 0x224c52e88051106))) (q (q (w 0x34441f1887e80f3 0x3b640278c5d1892 0x13d403c814b028e 0x484051888d0126) (w 0x21e443d8889100a 0x22440068213006e 0x220c599888f2006 0x128c7258c4880f3)) (q (w 0x100a049c92f0e3e 0xcf2051c3e5009e 0xcf6449800d1052 0x36c06c80ad08c1) (w 0x120c3f182dd0142 0x1504006888308e2 0x224c52e833d10fe 0x24a19ec88300f2)))) (q (q (q (w 0x2c9c71240a38146 0x3f3c5d544618696 0xd7c08b846107b6 0x3f7413e835306d6) (w 0x12044f785190722 0x20a419e888d10fe 0x41c2788893001a 0x13d43b1878500f2)) (q (w 0x220c279888910f6 0x2ccc44790031122 0x25ac689433d8ae6 0x1e5c3ae800d0426) (w 0xcf429b803710f2 0x224444184f309ea 0x2224599888f2006 0x292a230c87b0ae6))) (q (q (w 0x12a40b081fd019a 0xdac581835f09d6 0xe447ee827d1066 0x3441486471f22) (w 0x223c801810709e2 0x224c34380791666 0x1c7c0128461022e 0x104c5d583e507c6)) (q (w 0x15cc43d84f309ea 0x400c4488a1f1112 0xdc43c8b33111e 0x336441833d0a6e) (w 0xff4201802b0ba5 0xdc43c80cd0996 0x224427984f50826 0x2224599888f2006))))))) (q (q (q (q (q (q (w 0x14ec29b857310f6 0x33643f8883067a 0x18a444984770019 0x54407d856e84fb) (w 0x14f4261840300de 0x45c446887f0902 0x191c13e80cd1106 0x20ca19ec00d00f2)) (q (w 0x119a230d0370e2a 0x1a3c1a586091b72 0x34fc4438bab15d6 0x2224159888508c2) (w 0x1e4323857310f6 0xe4428c833d001a 0x33480188910a7a 0x223c13e888d0902))) (q (q (w 0xace44988831666 0x2e2c74382890645 0x1b04330869d1f3a 0x221c1a986870d7e) (w 0xacc3f1808f1786 0x20a4240833d0722 0x224c01b887910f6 0x2ccc44790031122)) (q (w 0x33409e85731106 0x34109827d111a 0x36440887f00f2 0x2dc443c4079899e) (w 0x15c2066c887006e 0x154a13ec00d1a7a 0xace387848b0a4e 0x17d47db4323801a)))) (q (q (q (w 0x18442808f750cae 0x20a40668d231ab2 0x9f4191800d0e1e 0x195213ec8931102) (w 0x2014006870f00f2 0x2634006407984fa 0x142c4a9427d8702 0x275213ec27d001a)) (q (w 0x9f4006854b0a8a 0xc8e449800d1b5a 0x104c15d875f1a25 0x13b47a286370fc6) (w 0x1b8437186ab0c0a 0xde41f283dd0942 0x389c265896b098e 0x11c4006887b1112))) (q (q (w 0x48403c888d176a 0x391219ec03710f2 0xde437186051e8a 0x34299887b1112) (w 0x3ba21c0c079111a 0x18c431c8e6304ca 0x3a1c1758ee10d7a 0x22241c08321063a)) (q (w 0x4845da847110f6 0x3342c08687067a 0x151c01b8879111a 0x21fc03c83230a9a) (w 0x9f400684cf100a 0x2ccc44790031122 0x3f321c0c8931102 0x3194333804f0106))))) (q (q (q (q (w 0x13246888a2d0806 0x118609083dd0b9e 0x15dc61b85ab10b5 0x22146c0855f078e) (w 0x13b456385d70fc6 0xe0426a84d71e9e 0x1a1c5da833d08c2 0x15342a380cd0b02)) (q (w 0x21fc090832308e2 0x224413e84cf100a 0x223c43d88812006 0x3401b88791666) (w 0x364498079111a 0xde0bd81631af1 0x1c2c1d68a250761 0x3360f38c6680f3))) (q (q (w 0x3213ec5271641 0x2cac5924323939e 0x29e4776433d8762 0x2d721c0c2ad05be) (w 0x291c0064461848e 0xda61b4800c88cf 0x2c0a23bc4311489 0x21544ef44eb9076)) (q (w 0x32ec45544ed80da 0x2154531897c8a03 0x374c47d45458226 0xb8c1bc8957103e) (w 0x1fea280c5010a8a 0x33445f6893b179e 0x255c40f88550752 0xc3c18a82f10362)))) (q (q (q (w 0x21d428083670226 0x15164ae8c5c8a03 0xd961b282d3075d 0x151e34386ab0dc1) (w 0xc522a5cce51851 0x137a2a6cb691c06 0x342219fc33f0ed6 0x29347dc44df9f7e)) (q (w 0x140c561456f9606 0x15ce06783828ae3 0x16460b78d271605 0x2fb4169897d1a41) (w 0x165628383348b27 0x3c2a2cbc2ed0dd1 0x27d22ccc8e50e16 0x43a41a983ab06f2))) (q (q (w 0x218c0f68ef7055a 0x174c663800c8ba7 0x23742dc897711be 0x2264385869b0b66) (w 0x166626888e50b32 0x1c2c5dd897d00f1 0x1e600688e5106e 0x174e08880ff0fa9)) (q (w 0x29041128f3d1625 0x20dc3858a208beb 0x18be3208e148c47 0x337c6f186ab2171) (w 0x196457285ef070a 0x20dc3858b990ca6 0x2c0a320c5b30d02 0x19ec5a84647906e)))))) (q (q (q (q (q (w 0xb54668862f144e 0x186441b82fb075e 0x190430c86470722 0x23ac38588dd0b66) (w 0xe4488683ae8c5f 0x190638582df05ca 0x1faa323d11f11b1 0x18bc47586470c82)) (q (w 0x2394311889910c6 0x39d4475462380f2 0x166440688e50c46 0x1c2463e88de8c47) (w 0x408443182e50242 0x188c40688db099a 0x236403c88e50b32 0x1e4580889880f3))) (q (q (w 0x2394385862311b6 0x13be29284ee80f3 0x1dfc0798f0506f9 0xfa427287971f5e) (w 0x346c265865f0942 0xc7c0f88ecb098e 0x2f7a272c2e50242 0xdf427a862386aa)) (q (w 0x1afc351877c8c5f 0x3ae0dc80ea8c83 0xc746be828d2105 0x40b425d4647863e) (w 0x41ea32ac4f10d72 0xb944b8831f051a 0x1a6e5c78fc68cb3 0x11ae0c9846b031d)))) (q (q (q (w 0x428a367c2e91c19 0x16c19346db90ae 0x20dc7f246e980ba 0xd4c55046eb91ca) (w 0x1c9e0888b5a8de3 0x4cc46b82d50751 0xd0c1a0472f8712 0x1cde65d800c8683)) (q (w 0x2d6a135c26b0611 0x1d361648cd11606 0x10bc24487a30bcd 0x23ec27685008ebb) (w 0x14064ab881e89db 0x23b23b6c06d11e1 0x1b4477477f80da 0x1f060d982208f47))) (q (q (w 0x189638586f50c49 0x16a42af9027008d 0x43f23f1c1db0fa3 0x3cc79648058b52) (w 0x22b42d488469053 0x82c8478d549067 0xc140788ea6906f 0x1c1e4df870690af)) (q (w 0x1aac86d8b050041 0x157c3418aad18b6 0x9fc3f18251049a 0x18063008efc8d57) (w 0x1c1a22fc45f0931 0x1aac20e44998abe 0x2c3420a8d55141a 0x208c2d4855f0c4a))))) (q (q (q (q (w 0x18966b386f50e02 0xa9c57c88371501 0x189631282070c3e 0x76c20a80110545) (w 0x354402389ff04f6 0xa8e2d4855f0d06 0x107c12886af1559 0x82c54086010faa)) (q (w 0x16742cd83d307ae 0x157c34186250546 0x1c04670827f0b52 0x242a151cd670dea) (w 0x148c2a3426184c2 0x1f5417b89b4883f 0x20ca2a3c823118a 0xa8e41984990546))) (q (q (w 0x1266194867b0e0d 0x2f0410086830db2 0x1a0c24c46018b62 0x1a0c82e44998402) (w 0x16c45e082011046 0x8e402d90448c4b 0x80441186251d72 0x2c34465867b117e)) (q (w 0x16c43008499054e 0x189475c884e80b7 0x1a42d882011046 0x80402d89c51d32) (w 0x1ce40b6405b8b62 0x41d481542a7a13e 0xa9c1b58b0303fa 0x16c441182d90d4e)))) (q (q (q (w 0x180637a900c8933 0x114e07980f108a5 0x2a8c34a4625828e 0x16e02d86830b62) (w 0x2f8c43e80ef0ca9 0x10f422f46558372 0x1a9e32a8bd8887b 0x22b2355cb2f1989)) (q (w 0x1f9236cc4d113a2 0x2f645e7835315de 0x281a383c85d0372 0x66459e8543078e) (w 0xd9c12d8d6d0fca 0x1bd4383800d0226 0x227c42e8481115a 0x146442988ac84b7))) (q (q (w 0x6646af87e48e0f 0x19d43838aa30a82 0x226c0d188ab04b6 0x227424086d9100e) (w 0xa8c453805b1046 0x1a9a12dca331132 0x31ec3d346d98bb2 0x26a45bc87d48e0f)) (q (w 0x208c5a58a5914be 0xe6c5c4483385de 0x58c0888dea906f 0x2ac473f8d790faa) (w 0x2c0c0cc87f70712 0x2340a58b4b1046 0x28cc48388e51b9e 0x213e02d887104b6))))))))) (q (q (q (q (q (q (q (q (w 0x96c4278adf1035 0x104c2298734909f 0x150462f84f308e6 0x214c49e44538a7e) (w 0x1b4c3fb44738a32 0xe2418183531af2 0x21c40dc84731046 0x19f408386aa88e7)) (q (w 0x11cc40d8e8f0d57 0x19dc171891511ca 0x34483884f05ea 0x16c12d8a331066) (w 0x77474d44738546 0x216e38f89d6909f 0xdb224ec4690939 0xc9451b436d8716))) (q (q (w 0x1bd41c589b5064e 0x21e61ac800c864b 0xbbc52f8b4b14b1 0xa1c02b893690f7) (w 0x2342018aab044a 0x246a143c1b90902 0x2a4c0cc909d0dea 0xc9448d487f8546)) (q (w 0x96c46e887f022e 0xd5c14343258546 0x16044898bd906aa 0x2eca143c4730902) (w 0x6e451583e50f8e 0x160467a8149011a 0x52243fc08d0902 0x23ec3808973011a)))) (q (q (q (w 0x11cc192828710fe 0x1c043b942878546 0x87a3b9c0ef11f6 0x208c676838906d6) (w 0x96c1438117011a 0x23aa10fc3250372 0x2f3c3f58a610dea 0x208c19281b9043e)) (q (w 0x23aa10fc47304b6 0xa1e40684d113a2 0x34dc097809b02d9 0x23ea192c15502b6) (w 0x203c71b91270db2 0x13443558ade90ff 0x1bd45a7856c8d57 0xd4c41186ab1042))) (q (q (w 0x82c0b646ab97b2 0x4cc6ec8b2d064e 0xe24355881f09a2 0x1aae341887f0346) (w 0xb8243fc3891eed 0xea484f818304e6 0xb8608888231606 0x1a0c37a83430d29)) (q (w 0x96c10f86aa8687 0x1aae23982a300b6 0x204c48d86f51e15 0x96c151821f0d56) (w 0x3eb423b83ce843f 0x208c1a18876879f 0x87e02d821f04b6 0x4040b6820b10fd))))) (q (q (q (q (w 0x87c419800c8687 0x21ec1a1421f84b6 0x208c1778b4b1296 0x1aae37a890c8687) (w 0x87c519825b1e16 0x302c1708fde9067 0x12e433e8b4b0712 0x219c0dc8fad078e)) (q (w 0x2f8c43e84f101de 0xd0c00688670372 0x11cc2ec805b04b6 0x28cc151821f11fe) (w 0x242c28288ec80b7 0x96c1a1883300b6 0x25ec519821f08e6 0x14340588d8880b7))) (q (q (w 0x87e27780171d0a 0x32aa12dc70d20c5 0x33cc00642a38b5a 0x11ce28d85168687) (w 0x15e2277c5d91161 0x157c2d48229185e 0xe44a184ef1236 0x1a0c69488eb0902)) (q (w 0x309a114ca33121a 0x8a40068b350426 0x31a44104229927a 0x2434240822909a2) (w 0x24f41e388eb1466 0x15e475d87d08453 0x12c480b85b10abe 0x12643fe44ef9bd2)))) (q (q (q (w 0x2adc410893d0332 0x126648686830b62 0x1bc0448da30475 0x52c27784988a0b) (w 0x2084282900d0e1a 0x2adc17d803911d6 0x8ca277c6830b62 0x40c4286c1fd0582)) (q (w 0x48425884ef001a 0x16c455b88211bd2 0x16c341822910ee 0x17d2114c03910b2) (w 0x2340dc82e5019a 0xa8c11444b18242 0x295a114c8fd0d06 0x13c41e382a38bb2))) (q (q (w 0x13be65c893d0452 0x145e11484ad12ed 0x1a3448d82a31321 0x24f411484f1078e) (w 0x8a42568b350a2e 0x246c28b84ee8beb 0x8a425685f515aa 0x2f3c6af87fc8453)) (q (w 0x208466a800d0372 0x1a0c34b8d9b095e 0x246c806887710b2 0x12b601c8229008e) (w 0x3142277c6830d2d 0x5fc055816317da 0xd4c07787fd0306 0x6e45ec8edf179e)))))) (q (q (q (q (q (w 0x44c66a417f90b2 0x5fc2fac00d0a2f 0x250c27784d11042 0x16c25688fd0346) (w 0x8a4023891b11d6 0x5fe80688770072 0x5fe0bf8d471279 0x176428b86a70019)) (q (w 0x1c2c6f4893d10ee 0x11c48d868d1322 0x12b60bf80390452 0xd540788861152d) (w 0x189c5ec8edf06ae 0x24f42ec8517001a 0x24d418b80e70e16 0x21dc0d18943011a))) (q (q (w 0x11c48d88eb00b6 0x5fc47e80390452 0x13be25684d11042 0x111a3e8c2fb13e5) (w 0x144c58185fd14ca 0x18f481582d9095e 0x37540cc87fd0932 0x16c47e88590fa2)) (q (w 0x134441085050e02 0x133448684ef0d22 0x5fc38588eb095a 0x11e01c8229008e) (w 0x57c0718a91109d 0x147475f84130e7a 0xc041e4865f098e 0xdec12a8ac70d82)))) (q (q (q (w 0x17643138be30546 0x48418b80e70902 0x11720afc05b05ca 0x35a20bfc05b0d06) (w 0x176431382299b86 0x5c1d283348547 0x111e05f8c32866b 0x132a22ec601008d)) (q (w 0x3d224cc12507ca 0x177c36044ad800e 0x2b241f544af89ea 0x13be3868ad687d7) (w 0x14162778ab71021 0x17f64838e8f1bb9 0x18f62ec86a710cd 0x340ab810d0615))) (q (q (w 0x204447f84d10c7a 0x16b42d485fd1466 0x55e22e86830a0a 0x204428285a909f9) (w 0x1a0c0ab8261224e 0xc2e089800c82af 0x3a227ec61b1b61 0x3a618b80e706ae)) (q (w 0x3e2c57645058606 0x1a0c83b45fd95de 0x2d0c187463d808e 0x11a353c3670226) (w 0x1064582473d93a2 0x94417c83bb8776 0x20ce42380468fa3 0xe446ef484f8b52))))) (q (q (q (q (w 0xe446c683f490f7 0x12042ec80470dea 0x207c0ab897b1036 0x18f442788130346) (w 0x3e8c02343f588ba 0x1a4440d8bd906a6 0x1cf400683f50b5a 0x11740d1881f1006)) (q (w 0xfd631e884f1026 0x18e239ecadb10a5 0x120440085fd170a 0x11c37a881b0bb2) (w 0x68c40f83f512f6 0x1174401884f1026 0x18f440781570c7a 0x74a0abc63d101a))) (q (q (w 0x43fc50a41a3894e 0x342a0e9c5d91912 0x16c18b86831632 0x436086800c87eb) (w 0x65231ecc170a81 0x2b82440c0bd073e 0x5844408bfb14b2 0x12ac3d8488381fa)) (q (w 0xaec11244ab8cfa 0x221600e8d748f63 0x3434186a70d31 0x221601088848d4f) (w 0x199c1768d9f18b9 0x265a176c31701ce 0x3472443c59d13ce 0xc5c4ef888713d6)))) (q (q (q (w 0x211c1b381211046 0x16c0ab897b0d06 0xd9c187867b05c6 0x1fba443c00d0226) (w 0x1a444338d6d179e 0x208c0ab88870b62 0x6c4353897b120e 0xd9c18782f10a2e)) (q (w 0x1f5228bc00d0226 0x3fec08a81010406 0x29645b488232062 0x23b2080c8230a1a) (w 0x6d476841158a2e 0x133408a41b5856e 0x213c1ac41158d4e 0x2194006811502ae))) (q (q (w 0x19ec5b089da822b 0xc3c3ea82570582 0xd9c08989a92062 0x180408081cd1046) (w 0x454341897b0b62 0xde418e4101801a 0x44c18782e3075a 0x484419869106ce)) (q (w 0x340ab805b0202 0x146c79541018d4e 0xb943b98eb48227 0x219402d88ef0d62) (w 0x40417d822b202e 0x20ec8558157027a 0x4f408082fb0456 0x34fc66e411582ae))))))) (q (q (q (q (q (q (w 0x4520e6c55f0022 0x3cc75a4115900a 0xb94282831e86b3 0x145e3858a388a0b) (w 0x1432353cbef12e1 0x9340fe82c120ea 0x43ac2ed84ba8a1b 0xcd22edc8ef0a16)) (q (w 0x176c0228111094e 0x219447b88ef0bb2 0x1c2456a85570f66 0x40428584cd1bd2) (w 0x116386811511f6 0x37840088b05193d 0x1bd430083911632 0x16c18b868321b6))) (q (q (w 0x16a42af810105f6 0x11c02288ed1ac6 0x176e41d8516894f 0x1c2602d8a310201) (w 0x120414a8c450c1d 0xc5c0738bef0f96 0x27d431885d90c4e 0x23ec2ec85810e12)) (q (w 0x120425388ef022a 0x11447685db11ee 0x16c0ab810111b2 0x2aa40da88408e13) (w 0x8220dac31701ce 0x6d478d8e9301e2 0x6d64d3831701ce 0xd54874822f13c5)))) (q (q (q (w 0x269c18b80e7036a 0x160438486391d0e 0x1764313848111e6 0x129c477811511f6) (w 0x4042ed88f700b6 0x23640ab804511da 0x1fb437a8d5e836b 0x23b441d81b50332)) (q (w 0x1160238157008a 0x1dc0dac7c715cd 0xc5c073814b028e 0x1604354812105ca) (w 0x40402d8157008a 0x96e266825a845f 0xb941ac8c970a09 0x1952253c1b90242))) (q (q (w 0x129c43145db899a 0x40411788e108ba 0x8be022815700b6 0x16a4313c68309dd) (w 0x3fec23283ba8cab 0x94417c824d15f2 0xbec08a80110fc6 0x16a458c80190202)) (q (w 0x16c18b86830abe 0x358c17cca0b04a3 0x84c32a88db0777 0x114090810105ca) (w 0x2374314805b02ae 0x11744314465845e 0x21a2232c4650e13 0x404172845d0776))))) (q (q (q (q (w 0x8bc314805b0242 0x219a1ddc157008a 0x51a3b9c8690caa 0x12c68987570f8e) (w 0x160418f81e51ff2 0x404172831701ce 0x16c0ab80450242 0x8bc1dd87730abe)) (q (w 0x96e12d88fe900b 0x8bc1dd8773100a 0x1d944b18ede845f 0xc7c0f3831701ce) (w 0x240a1ddc2e50242 0x2a4c11747738caa 0x55c022812108ca 0x10cc1e8422f80b6))) (q (q (w 0xaec2428b3d0c72 0xcec3cd4465833a 0x119424081dd0c1e 0x1e943c287750942) (w 0x1c7438987410f92 0x39c61487c70e32 0x3c404682e5062e 0x90e1218edf01e6)) (q (w 0xeea19dc7632211 0x90e1728f3d0486 0x172448889cd0ee5 0x16c2c082430b8e) (w 0x8bc080804502ae 0x19c1c180d88487 0x9445b080b9084a 0x11741fa90db0fc2)))) (q (q (q (w 0x157c2d48d63008e 0x18a412188230d06 0x55c11781990a66 0xfd422e886887eb) (w 0x96c43443f58486 0x219a12dc3f50486 0x1bd43008ad5099a 0x90c1fa825b008e)) (q (w 0x14345058ffa8487 0xb9417d86830c02 0x18a402d81210202 0x90c2b08157008a) (w 0x5fc29b815e84b7 0x96c436862710ce 0x8bc02281570202 0x13d4151417f8486))) (q (q (w 0x11c429815f0a32 0xc5c07384810226 0x114080805b0242 0x5fc339824302ae) (w 0x13bc433415f90da 0x57e22e868302be 0x22120bfc5231109 0x155c3d984bb086e)) (q (w 0x96e077850b1646 0x1ecc442849313f5 0x4842858b230aae 0x1c34266825b0c52) (w 0x55c022862900b6 0xeba12dc15f0b62 0x1af41a982a39fa6 0x214a1fac5d90902)))))) (q (q (q (q (q (w 0x48434e865f1ca6 0xfd402d8157008a 0x219c02386f50722 0x57c2d8824304b6) (w 0x96e27b8c4c82bf 0xd540788c6310c1 0x2aac79e83591d6a 0x90c0af81b917b2)) (q (w 0x55c172831701ce 0x4020afc10100b6 0x198c85742438bb6 0x159c0788537203e) (w 0x236c43e8be31162 0x16c0ab80450486 0x17645ec81010372 0x90e0af8101045e))) (q (q (w 0x19c3f183831865 0x9440088b610172 0x6646b187eb1632 0x157c2d4865511b6) (w 0x1a0c109824311ba 0x16c08082fb062e 0x18a4411811502ae 0x57c384815f045e)) (q (w 0x1544249817e8023 0x3c4282415f8aae 0x5fe75a83590372 0x33743f180190fa1) (w 0xbe200cd0db039a 0x48408082e50426 0x1140ab862900b6 0x45400882611ac6)))) (q (q (q (w 0x73422e8874839b 0x3a6a0e6c1150022 0x120418b80e708e6 0xd4c618422f83ba) (w 0xd64078822e8487 0x117443a808d1d6a 0x23a449881cd1232 0x404172801104c2)) (q (w 0x55c0228121022a 0x25ec49d401180b6 0x21c20e6c011022a 0x8be00885ad0b62) (w 0x9461ab8fe30d79 0xbe61728f3d0775 0x3cf44f189630ec9 0xd66172831701ce))) (q (q (w 0x8bc494817f1229 0x40417285ad0b52 0x734008805b0242 0x12c20bfc157008a) (w 0x40422e88711252 0x734022815700b6 0x646b140458022 0x1a0c02289150abe)) (q (w 0x4408a82fb062e 0x117402d810102fe 0x5fc023887b008e 0x25ec37989068033) (w 0x44341817f0032 0x460088079008e 0x353a00cc0ad1f3d 0xd9c00640458266))))) (q (q (q (q (w 0x16e1a386ae808f 0x13346e4852b10ed 0x177c71241018e1a 0x357c3f041158bb2) (w 0x21dc37a88250da6 0x219c43184d11006 0x14646b941018202 0x21dc37a88250202)) (q (w 0x21c2080c87713a2 0x14dc3f08c43109a 0x2ce44018cfd0332 0x146c28e886d10be) (w 0xd9c18e82e312ce 0x358443a8971001a 0x310c5ea887082af 0xc7c75982e510d6))) (q (q (w 0x9b43be828d052a 0x21b442f86bf0d76 0x2eda0bfc8770722 0x161c3ba41cd98ca) (w 0x200c3658402845f 0xd1e08b81210986 0x1b0431c8c6d0ef9 0x55c0e6817f1f3a)) (q (w 0x217c4388481068e 0x21dc6b0887510da 0x146c28e851910c6 0x3344629415790ca) (w 0x19c45818b5102ff 0x1be44998d9d0cd6 0xe44412851902ae 0x18645c3415790ee)))) (q (q (q (w 0xb7c1a98b030d82 0x21c43f086f9109a 0x14f423884810906 0x358443a882502ae) (w 0x28e20abc86310ee 0x27d21a3c8250df2 0x3c241458f1b0efa 0xd541ab86310c72)) (q (w 0x414006886f0d72 0x3fb2082c4f1027a 0x132c4b58d1307ba 0x41440181211e22) (w 0x12641a388710902 0x2094436885f143e 0x13d4279886310ca 0x21dc6b0887502ae))) (q (q (w 0x52c0278092820b 0x28a027c1211db2 0x3d247cf40a38002 0x3040618b0304be) (w 0x1eec68c81971476 0x3e40518093004a 0x104c0278803020e 0x147429a85371d7e)) (q (w 0x13d452e81050a32 0x218c0ab84f109e6 0x358443a88650722 0x21dc412886d10be) (w 0x38bc0168802809f 0x2dc05c80c30fc2 0x943dd8d53032e 0x24e7a18624805b)))))))) (q (q (q (q (q (q (w 0xb8402e8d790149 0x2e340a88a3b1606 0x200c08381331326 0x24cc558802d0126) (w 0x21b442f851d0826 0x13c41c58689104a 0x135c29b853510c6 0x21d465d800d09ea)) (q (w 0x219442e8519185a 0x175c34e86bc805b 0x2c0c30c86570dbe 0x1be44128cc106a6) (w 0x11c4240887105be 0x4e42b98a4c8127 0x1642051c2a71862 0x2f406b80351aa6))) (q (q (w 0x2de4128b03074e 0xe0c06b852f0031 0xa9c09c80b9032e 0x29741c58825016e) (w 0x2e41c183968033 0x2de41282a70272 0x1f7c0b58bd710d5 0x8a2061c36b031e)) (q (w 0x4cc6a98803004a 0x3e6436885f022e 0x209458180bd0185 0x21c2061c85d0716) (w 0x24c061884d016e 0x3e4278838b0d12 0x2e9443a84f309ea 0x24e42e8863005a)))) (q (q (q (w 0x19f4052803b0971 0x264c4ca815100ba 0x1f843698803020e 0xb427880f90126) (w 0x13d4279886310ba 0xb64328ba510ea 0x14641f18a5b0dcd 0x120c1d2853d0806)) (q (w 0x353c01d87e10972 0x1bc02e88630f76 0x54433b867d05ee 0x41c09989951326) (w 0x21741c586891006 0x3d02049c865005a 0x14bc85040a58a5e 0x33040568bae816f))) (q (q (w 0x14f40cc84710fc2 0x34f428c8f9f0a7e 0x30e41286f91266 0x28a07cc48110c5) (w 0x293400c80d71582 0x662898825015a 0x4443dd8d53181d 0x6421b84d30976)) (q (w 0x144c07c853d0a32 0x2ac4080838b0a66 0x28e33a84b68033 0x35e22f803b0dce) (w 0x2a401a80d309a6 0x2dc2c98d530222 0x647cf852f017e 0x30c4388d2d0fc2))))) (q (q (q (q (w 0xb4049813d14ba 0x13c42e86890716 0x21dc08088250a66 0x20c07981488033) (w 0x181482983b0805b 0x14ac37d83910dc6 0x3cdc43b801910ce 0x6443386fb0a56)) (q (w 0xd1c43b401990ee 0x2d200cc01910e2 0x10642b88b6506d6 0x24e35086ce809f) (w 0x3205acd331855 0x13cc29f40c385e6 0x4066998a9081f3 0x416267810b0b29))) (q (q (w 0x24c20abc39d1bc1 0x62c0c0416b80da 0x6064be82d3153a 0x62e23b847b0809) (w 0x32114c97502a9 0x71c00642e186e2 0xbce188800c838f 0x32187c30f0019)) (q (w 0xc4c006431186ba 0xc5618a800c8627 0x32087c10f0019 0xbbc00640fd81fa) (w 0xbc6178800c85df 0x320e7c1cf0019 0x76400641d583aa 0x76e17d81da83b3)))) (q (q (q (w 0x320f1c2fb03c5 0x286c00643479492 0xd9e5ac800c86bb 0x321b8cb6d0019) (w 0x312c00643a7980a 0xfd62cf800c8777 0x32212cb410019 0x2f84006445d99ae)) (q (w 0x11966cc800c88bf 0x32258cd870019 0x26a400644ef9cca 0x14364ce800c8a0b) (w 0x32291c2fb1df9 0xbec11545739672 0x61e17d81868457 0x3217dcadd0019))) (q (q (w 0x9fc00645919a96 0x16565ab800c84ff 0x32280c5010019 0xd9400644ed89da) (w 0x15362a6800c86cb 0x322cfc5fd0019 0x12ac00645a99106 0x3660f800c8957)) (q (w 0x38625280e10f05 0x12961d8897902a1 0x33b41b58b750751 0x1a3461b45ad8abe) (w 0x3b1420145b18c52 0x6cc18445db8446 0x4e409b87d68bfb 0x23dc41d8fe4826f)))))) (q (q (q (w 0x1c3c41d8a388c03 0x144c442461991ee 0x1e542be46258a06 0x19566ae88ec8c4f) (w 0x2b6232bc2ad15b1 0x3cc86b46839d6e 0x1b4e37a88fc8d97 0xec41d9838f09d5)) (q (w 0x1b4c46c88fd0cae 0x195e00888f103da 0x149c1c586fb1091 0x1c8403e856c8a4f) (w 0x2214283810502be 0xeb41d88d5704e2 0x1a241c586fb0a4e 0x180431488fd099e))) (q (w 0x35fa03ec83b11da 0x41622f831509e2 0x176408283531429 0x2e40b08416820b) (w 0x2dc0cb81931182 0x1a241ce8ff50572 0x15f9046 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(4,548888),(5,423386197419933721),(6,120960776290356),(7,1769950938648330244),(8,2040039),(11,119860593524869),(12,1376296),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,328791911534084101),(26,936845489248256133),(27,7010609513809950417036),(28,2080933),(30,120958896783493),(32,8412652158497456267406),(33,1459221260285812740),(34,100615582785669),(35,1548340),(39,120406456533124),(42,91880170278820815613206537),(44,118760410349715),(45,1144052860663316669),(50,631419243840500862888850063522),(53,1148550411634647175),(54,16979533911),(56,144128933447737351),(57,508946894765039623),(58,391835709717291015),(60,16711024712),(62,100615582384214),(71,255041945181172799619350069264),(72,21761550277852453192908804),(73,4612127419023585878035),(81,138003206406292),(82,9408965512752537256086),(90,17614360255194815524008566988963258377),(91,1148531717184864401),(97,12013690932),(99,65591236260552650184065161),(102,247725470450524196),(106,1085495064887869604),(107,2843679890543088337003213350291448573390299269),(112,3431481752909273800708),(114,103364227653772),(115,1491011),(116,2535563662182935433296210846433284),(117,2535563674272599466825920662413334),(123,140200014692499),(124,563003286044237856),(126,10000425012),(128,119989688017884433942257673),(129,972861642219069573),(130,564551438259356477679972286500),(132,3910984493443620110358),(134,10268876852),(135,10000310324),(137,563003285842878544),(138,97927603583770077184991302),(147,9408947495056700792994),(155,100615448461398),(171,1153061708849963191),(175,5172628539734697185774288241721464),(181,68177841971287),(182,80273342496881),(187,614090803816416130059610931383),(191,1148550408748613794),(192,990906280049918097),(195,9334737104521325355032),(197,4612235519709502054408),(207,77078097640790622163222690),(208,8707894651363544899717),(209,14698610836),(210,2150187981331801415933833607741446),(211,3800452665382795665433),(215,10939580516),(218,16948995721480942823127809714049687558),(221,563005483926495240),(225,10773348923201055662084),(226,563012081197359145),(227,95119098552372),(230,4169324483266855952406),(231,125905424130100),(233,7969660041314437996604),(234,125905692565556),(236,125905155432500),(237,774711505958502453),(238,436896997912944648),(239,1026915284316102788),(240,15101100185),(241,1026915284114505781),(250,262460819745340580137078677510),(251,563009333156831302),(252,391851654649405462),(260,29140346839060),(262,819750800968704134),(263,1035923583082487942),(264,1035927981732978822),(271,5192915901400552931151704545722501),(276,972861642084745302),(277,9335092916379678318617),(278,77380660758732454326886425),(279,37782732261570551944241191),(286,797177268970749977),(288,34155954870289455863111705),(289,140754602557501),(291,138003474841748),(293,1806001728584532012),(295,123709890871459),(296,563017027187785773),(297,508950742452011053),(298,68726725288027),(300,56630687752199),(301,12839496884085584511052),(302,508960090515800137),(303,102266259734690),(304,138555176222816),(307,62129789599789),(309,490925348289355796),(314,77077544251975361669415054),(318,9445881516150522314959),(319,127008962437172),(323,16710696984),(327,30239925592079),(329,30240126828564),(332,1135007721545826428),(333,1153060607593250978),(334,1013428674287050900),(337,9445588753030168019024),(338,3800358072196287201305),(339,990895281846403185),(340,1108012517094187151),(345,1148550411231920335),(346,144296838845400745107508655620808259977220),(351,33853833920188962826453008),(355,104466222538897),(357,1085469776657268881),(368,12684992564),(374,26296830048979516374818820),(375,12282388532),(376,12550823988),(377,97867541938228),(380,2535563670041617366103649683841049),(381,1062975421308510260),(382,4501446951832683716645),(389,1220660),(390,508950743660159024),(391,103366039601204),(392,12685107252),(393,846774597487591476),(394,103365100077108),(396,4058747614811174461495),(401,140203907104820),(402,7969817682696907923569),(403,104465886920854),(407,391851654649405465),(410,981903479848206469),(411,633893310308972221424812572745),(412,441397847553171511),(413,262473514794756239832709087236),(414,5192905997880423025465606658080921),(415,37481238784529428497416236),(416,9445881516150924697762),(417,2072628),(419,103366375276596),(420,8275485590898055752009130818682912),(421,67625804152854),(422,118761014722739),(428,2535563661880814667870792604524569),(429,1301576577401798660),(430,1107986123714625588),(433,139100905914530),(434,1153025969822507060),(435,103363288014900),(436,16980090932),(438,1153061709319430317),(440,124805576818740),(441,328784215422476295),(442,999903583162998919),(443,463926291520200745),(445,68726724976693),(447,1564726),(448,72844311243101545267798041),(449,797226204553945230),(450,140200551743650),(454,14765719699),(459,140200350507184),(460,1010191112391524742975638306882),(464,140204712583330),(465,8154253593838028390533),(466,14832746629),(467,465515023017551174867240558613),(474,80273342496835),(477,1026941675413930036),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,3800461672582050406425),(487,802222928890303891569534861316),(488,1459221259950268420),(490,463909248217538601),(492,125358017388676),(501,170161456479584663999728471862468642512942),(503,807160482324201356930176049158),(504,98531217821736868141146180),(506,125358822285364),(507,860239211713191961),(516,140203907334313),(521,15053020595190753755202),(523,923326993851793540),(525,508946893221715985),(526,932334193106534532),(527,9445881510652964200638),(528,56631426015279),(529,986377388634980484),(530,140748361179188),(531,76171182140351086490263674),(540,8523251549349388402833),(542,1080995317242536077),(544,103907540246564),(547,932341891499958408),(551,56630687965263),(552,614090803742624650714901151877),(553,170158797699039872445431060293658591100953),(557,56629546852399),(558,140742320619536),(560,1153060607593316500),(561,631416522429119541329473060934),(562,120956615032884),(563,125906632122420),(565,113812205420694),(566,563017031214661709),(569,53332421566486),(571,68727664648261),(575,563003284902903825),(588,423386198628032519),(589,131956429430928),(590,8560329704324594188454),(594,77378262907217493103026214),(595,309517050082199002694948298777),(597,8744788131264694026292),(598,5963711797206095015914076960366596),(599,563012082338471996),(600,125906027847732),(621,17181311039),(622,53332421533776),(623,28412966742138079974432772),(626,20771337624602265603480650424774991897),(627,2535556242401123408411066957504534),(628,1031448024223162516),(629,12685000790),(630,138546787590196),(631,11342651444),(636,152464945569180218110223820248575415361554),(638,9445881510652964102334),(639,9297807599672186118169),(640,138546787024920),(642,12617670708),(646,135802303709236),(647,436896997912944672),(648,255045269985431162929767718921),(651,16712081570),(657,71335183677961893565497397),(662,140203907670245),(674,19949194669693524028571654),(675,631421962853593767535382151300),(677,391853303446970375),(678,8560320693825529217076),(679,1013430876934627473),(686,213861857525859),(689,504463087085592613),(690,4169401060405856100425),(692,454917443333464069),(693,436899747228942415),(695,8117418661831949516936),(696,14698381460),(697,103366039642164),(698,563012083211083856),(705,4501505510174121058354),(710,7181492262),(712,127558717841460),(713,999896434928132238),(714,8449455543861774262324),(715,262463237633895815541051154436),(716,136899466231880),(719,1153061703212212276),(721,1153061707843035311),(724,9408839365779455615028),(726,69823915574340586665427094),(728,8449153783441192722449),(735,1153025970024071330),(738,391835709247488007),(743,62128782958640),(744,427889798859579414),(745,16107348102),(746,1012666085185398941849200246788),(749,4990062091780815136696132941717512),(750,1067435032081506345),(755,13429734148748914294828),(756,5030631862141673035567899817091089),(760,125351506649129),(761,1085481871016599694),(762,1343540),(764,12282282137),(766,270245117720600596),(767,9445813959957289730238),(769,631425591254555267487008948396),(774,1648379043718479918),(775,1648378493358686254),(777,1085498917339742412),(780,15100411990),(784,1148555360443424943),(785,68725651234869),(786,16107937998),(787,8707894648065009942676),(791,96114214782272946057945134),(794,4169450593401734242312),(798,2515281263461018213571061480964128),(800,309521885969967424344926076974),(801,18777536203173250342847116476131328041),(802,797199263834316873),(803,37480611392546948035944470),(807,3210048751038498021398),(808,9445818464106941382829),(810,8264650311159171850288),(811,1121443589906571289),(812,17614360195764928077464281604348329988),(831,8707908163813708087502),(833,980482667179463829282103803929),(839,463918595744276548),(841,17046872088),(845,1153025970493735062),(849,563000534513369133),(851,119988322846223092274110468),(852,3210062261837581516825),(853,141303956111456),(855,1144052860663316666),(865,131948576776265),(866,16980582625),(867,119989097659022580941733892),(869,238718270792998917),(870,1080943082923106385),(871,549493036447866899),(872,137997098647612),(873,17249017942),(874,8855085727059414687776),(876,7969556451925133008937),(877,5192905997880423025468356443832482),(878,15089733919008555704326),(881,1153061708313116862),(882,125355601207437),(884,104465886683271),(885,123707339964488),(886,72846304058976641062584484),(888,103915861745684),(894,16107004001),(895,7181492294),(897,2535603291981519605144082547425326),(899,262473817247639634066113314852),(905,1751936540138848260),(906,122058542596243),(907,1751958533056086060),(908,1787965337157812228),(909,140750106255527),(910,1823994134176776196),(911,1842008532686258180),(912,824242854582845526),(913,441403896880578610),(914,689131017068421206),(915,120958897053829),(917,3252501),(919,1085494516407263385),(921,3252503),(922,123615875086324776118198292),(923,1499188),(924,14765490323),(926,9445881520548367286434),(930,3318049),(931,3350817),(933,3219749),(934,1085488468354941076),(935,3285285),(937,1148550411231920273),(938,3186983),(940,3252519),(941,279806489139381418888288976900),(942,277331515718223329419927584784),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,139103656943718),(954,563003834994483255),(955,9335133490566693093524),(958,477416199211565100),(959,139103254290528),(960,125908847100037),(963,3219781),(964,3252549),(965,3285317),(966,3318085),(968,140202833830071),(969,3252551),(970,124809335308436),(971,14942340130748496445506),(972,218259904036963),(973,14610298737421724516418),(974,224307217989731),(975,216060880781411),(977,139103522725988),(979,32040076413534073967444034),(981,1824010631885045836),(984,508929300297293832),(986,3187055),(987,761192459464155222),(988,80273342496875),(990,1026900988382969956),(991,277331515939669825596911108140),(992,238715522014035976),(995,14499438108649850052614),(998,1134987379439861884),(999,139647775719556),(1002,131951194325124),(1003,80273342496854),(1004,819735405523927094),(1005,1035908187637710950),(1007,1040435979809554582),(1011,932341889620869256),(1012,80273342496840),(1018,1148550411634614455),(1023,16980517033),(1028,138554573168781),(1029,684627416702812184),(1036,972861642084851847),(1041,1966243),(1043,139103322210466),(1044,2150158270771006118239077379776518),(1045,972870438513442949),(1047,1008886589873487968),(1048,403606235465468022681078407193),(1050,1135039063399309484),(1051,1148544910854865071),(1052,26296424220595049344319492),(1055,5839020087),(1057,140204712960173),(1059,17114800360),(1061,108097937136992260),(1062,140203907317905),(1067,2028404386586195586886435954958342),(1069,20771479608897131142536888386639151108),(1079,2213857015963320467462),(1081,13429734148748914237484),(1084,8412152194057900466201),(1086,486444288650321940),(1087,12282282119),(1088,1148539962515472529),(1090,131956026753228),(1093,88859811120683203371794438),(1098,9408956502255955804280),(1099,1153045214430552198),(1106,436896997912944662),(1114,454900949786730537),(1116,2150098844208105591415719610859524),(1117,508963389318750249),(1118,2150098844208105591415721020260358),(1120,1117012568181407864),(1121,391858250309730311),(1122,7268841412844082880644),(1127,1116972980930379896),(1128,16912310332),(1129,16980385954),(1137,215508507377710),(1146,68726724984891),(1154,123616428434603792144596998),(1167,7600914334117092573328),(1173,140754602557602),(1175,14647106643980540108804),(1177,1148553161084747938),(1179,262474118076966323544475885574),(1186,463922444504809545),(1187,436896998114320454),(1188,463924093772251215),(1191,508929300431577105),(1192,103365905580194),(1194,108313439240333),(1196,10939588632),(1197,463922444504735766),(1198,22542538678277),(1199,131401304367238),(1200,1071984270166614182),(1202,436889297707253777),(1204,140203907670238),(1205,51682885394454),(1206,138003475005588),(1207,277330609134629154882717171756),(1208,34088551882774),(1210,84122774044758),(1214,12819202210),(1215,60480052568134),(1216,140204712886460),(1217,1153054010859258061),(1218,17249017980),(1219,32040039506532928642973762),(1220,140198068535438),(1223,119307280056392),(1224,17247993976),(1225,140200014823574),(1226,140200014921878),(1228,8275532637455916043283586448203842),(1231,102266461036706),(1232,16712130646),(1233,1002763471676183598563062243394),(1234,262470492037476332793191841836),(1235,328793011515498503),(1237,1153054008510218409),(1238,596757225156310956348273868950),(1239,135802438254779),(1240,17181958320),(1241,26391030702085),(1242,1148522370866495638),(1243,139650258886788),(1244,140202833264782),(1245,1031414484353220741),(1246,454903698095767557),(1248,139102718148756),(1249,860288146155643045),(1252,1148522920622260386),(1253,8412399913481976782872),(1256,17114800344),(1257,1153061707440652496),(1259,1010196855158174857030407831584),(1260,9445746394416664862917),(1264,74961813094420552090353724),(1265,32989040254996),(1266,121504424476732),(1268,454896551270432809),(1270,4612140932571314167849),(1271,508960090515644448),(1272,136905372663977),(1274,34088551882790),(1275,9445881522747994783951),(1276,122058542530583),(1278,463926290647785513),(1280,71939646596776409890603142),(1281,454892702644117542),(1282,130299711848496),(1287,563012082606932016),(1288,32989040255012),(1289,11990861078954968186946),(1290,563012082606768164),(1295,51682885427219),(1296,140753663090850),(1297,508960090381426720),(1299,1148555905367113890),(1300,508960089106333704),(1301,4169401049959085973529),(1302,360328107062009881),(1304,30240126844950),(1306,17181311138),(1308,17181843618),(1309,140202632241302),(1310,4169450601101000327247),(1311,1080989263283986504),(1312,436871705521209361),(1313,328801260268757017),(1318,990889235673391244),(1319,8560329707622524969126),(1320,508960089106333764),(1321,56628540219439),(1322,1040423327975784488),(1326,2089179),(1328,140749770604689),(1331,79172421296209),(1332,20771479616315401206964439781539463174),(1333,8892371100950639263949),(1336,12751183921),(1337,391858252256043033),(1338,103364428988509),(1339,9408965512754617868478),(1341,436862909092601864),(1342,391857152945356807),(1343,9371981865191194566681),(1344,13826056326),(1345,247727118711201797),(1346,118761349423125),(1347,1049457474527338644),(1348,84122572824711),(1349,9408879933364500881543),(1350,1044961022799282309),(1352,14647043593583743614985),(1353,328785314934104086),(1354,2474706541639984282934696663859250),(1356,623994319924237955880337088537),(1357,140754602959010),(1359,563000534983155732),(1362,436900845800652817),(1363,1031445275443626117),(1364,328785314934104084),(1365,3726571094801937383449),(1366,1126035161940942995),(1367,1148550411634647246),(1368,1499283),(1369,490926998093725742),(1370,1148553160883421371),(1372,72543814246061062355009672),(1373,936832844864536709),(1374,84122572750871),(1375,3800421132488487018521),(1378,75321915809862),(1379,563017031214735452),(1380,563017031214342189),(1381,391853304252145685),(1382,68726255132717),(1383,74356538820644808399437968),(1384,9408947493956987838614),(1388,328789163828887577),(1393,77078245444448234050519202),(1396,60480052420678),(1397,495452589698629654),(1400,508946894765039624),(1401,140201625510042),(1402,1085481871150817416),(1403,2150190453584401461496005454520324),(1405,631419243840446821342454792354),(1406,990910675546087557),(1407,79167588868105),(1409,12685000866),(1413,454893802491289620),(1416,56630419439654),(1418,495452588557656105),(1419,563003284903239712),(1421,140749770719394),(1422,118760409899029),(1423,140753663131810),(1425,140752589643992),(1427,563017031214735420),(1428,9076870067981147463751),(1430,118757524684933),(1432,508966138030661649),(1437,508946894630821896),(1438,508946894631018513),(1439,486444289657118765),(1443,139104395649186),(1444,1085481869137510536),(1445,127005875388591),(1446,3800452665382795665449),(1448,1126004373065261234),(1450,140200014921894),(1454,17181942010),(1455,131948912369735),(1457,9187590977951182954521),(1458,14698053772),(1461,108307264643080),(1463,77380661420849018577494191),(1465,15571148963),(1467,4612194980714175078420),(1469,1144046256411516969),(1470,495452589698654246),(1471,8191178622027722571921),(1472,104465417224354),(1473,8449626720234194182292),(1477,5172633493306766826251792895574064),(1478,122058073038998),(1480,508966136420106257),(1481,990895283188695173),(1482,56631627399206),(1483,463926292795432998),(1485,9298239956233342033961),(1486,8855473062466562695209),(1487,792725353370058887),(1488,1080943080238358569),(1489,8855464055267173736489),(1491,10939998260),(1492,563012082606710829),(1494,77380661402830222021550246),(1496,118759537975444),(1500,77380661380308377741394082),(1502,1130533264211607716),(1503,9445881515600564813974),(1506,83021383000134),(1507,936845489248239751),(1510,216195324518277137),(1512,77078245480477026371338320),(1513,30830818381368988665061396),(1514,1148550411634589886),(1516,4612194980714644938793),(1517,105015373389846),(1521,563009333827960868),(1522,508960089106317320),(1523,508960090381459488),(1524,2150190453584585897409895756611588),(1526,102266460979345),(1527,14647012062339038109700),(1528,12617908287),(1531,508967237811183693),(1532,495452590638030889),(1534,1787970838340345860),(1535,123314603001751481291939888),(1536,262470492037476336092465086468),(1537,1116994974048518160),(1539,47832917008403),(1540,34088551653395),(1542,463922444504735782),(1544,140204713017532),(1545,115461875015701),(1546,62129655373895),(1549,463924642386993193),(1550,140754603065566),(1552,9445881522749269713084),(1553,76775201724745159423746089),(1554,77380661434360918045065336),(1556,391843407506776071),(1562,1130538759152394406),(1563,74962256284648831390654481),(1564,454892702778163205),(1565,563012082607079492),(1567,4612172457768168833068),(1568,76171477301769266433286320),(1571,81915763957768),(1574,8389484636),(1575,391842306787057683),(1577,140203907317936),(1578,486444287844851717),(1579,2271892346101135253292025345753104),(1580,30528181174660752589791238),(1582,2435204416456364179460),(1584,4899495977),(1588,360328106927792153),(1589,463893304023654407),(1590,68725651152941),(1591,68723436593188),(1592,56631425687559),(1593,56631627227183),(1594,59380540940324),(1595,463924644064911433),(1597,55531578957860),(1598,463901001544704022),(1599,454903699236659205),(1600,17247993968),(1601,3726683708984293662752),(1602,9408911456361728368806),(1603,3800484190580187258921),(1604,563009333827764284),(1607,108312969494662),(1608,436889300592959505),(1610,17181409463),(1612,901258132033129809413424119852),(1614,125908712800453),(1616,90712930852872),(1617,20771378196848810874185394762438721602),(1618,139649855914000),(1619,2271884921785777626877429379833922),(1620,1148550411634647238),(1622,2271899778577775274351287710793772),(1623,8892375605650314944687),(1624,1148540515157377110),(1625,16711950519),(1626,9408947493957323702462),(1627,463922444504342535),(1630,88859848194340626935234600),(1632,1153054008510218385),(1633,9408965512752000385158),(1638,110620881945344067928195118),(1640,132503634845858),(1641,29139474259987),(1645,68726725247067),(1647,1148555360645005502),(1649,990904630581035153),(1651,13503521121745284743238),(1652,792713258406576263),(1656,563005485335814217),(1659,52232104517700),(1660,463924642991120452),(1661,463924093235306564),(1663,144296838723706290810476723457673614475268),(1664,56631426162767),(1666,1148555359906676919),(1667,1010196854899879905402200621122),(1668,3468379712220525805572),(1670,1108016365720821923),(1671,14966907031),(1672,47833453633555),(1674,118757524684947),(1675,563012083211083824),(1677,51682885181459),(1679,77078097798420454123036742),(1680,122058542899342),(1681,1148550411634221218),(1682,11419342031400299155597152031425361172692476248070),(1685,508966138030718993),(1686,508960090381033489),(1687,508963389319012425),(1688,8855513613009849483408),(1689,463918595274121235),(1690,139103590449315),(1692,17114734768),(1693,20605184110273266148076768136177909768),(1694,17114734799),(1696,140202699489376),(1697,15570641059),(1698,30226798351064124178899015),(1700,1085497268072390820),(1702,689133216293068933),(1703,84122707042437),(1709,1148541614937571536),(1711,17181196433),(1712,2089213),(1714,423386199232012313),(1716,17614177713508382658974751463701684228),(1717,140753394712749),(1719,138003475005509),(1720,463918595744276488),(1721,140754602934434),(1723,33539064520742),(1724,855787295776981137),(1725,68725852823612),(1729,17114800353),(1730,508946894765105169),(1732,1004423673317326988),(1733,563003285842878496),(1735,495452590436966473),(1737,1121520017173348568),(1738,9076870068535266394247),(1739,2150158273491089243907087965470759),(1741,140754200477849),(1743,391858252457369607),(1744,62128917127235),(1746,66496380738436621734060102),(1747,71939646596761006392098838),(1748,9445881521099398504670),(1749,5839020054),(1750,140202833838288),(1751,1013429776952729672),(1753,9445881516150522241214),(1754,17181941996),(1755,140754603090089),(1757,140754603065569),(1759,56629546967087),(1760,391843405828882440),(1761,423386199030833174),(1762,11953940559863398596612),(1763,140202430939286),(1764,140752589668568),(1765,9408970012505484394658),(1766,623990693146671014605163405329),(1768,6308945987),(1770,391843406298685448),(1771,42374132410392420749005557281840185478),(1772,1121500773102067859),(1776,1153061708849963198),(1778,950316152532951113),(1779,1135039063399170237),(1782,123615100264526885496700934),(1783,1117020816129425449),(1784,9297848144166682435708),(1785,14496768150),(1787,91816133935174),(1789,1148518522240155798),(1790,1153045214564941905),(1792,32989308690452),(1796,1040435979809603750),(1799,97926681079913413613780996),(1800,9408924972108949561510),(1803,88859848212345678522023942),(1805,4612235519709502054470),(1808,139104396083420),(1810,11953940563712092479558),(1813,170161456337575601869779096912309474443270),(1814,554003234219024457),(1815,7600914342913118437519),(1817,563017029805056045),(1820,131957436235919),(1822,391858251249369095),(1825,9408695262138332397718),(1826,32040076422541273222185026),(1829,463918595878494230),(1831,563012082607030308),(1832,436900846270357521),(1836,262473513614020486333089488900),(1839,47832447107091),(1840,140754200363161),(1841,1648378493358686247),(1844,140750240579633),(1845,1148555359436914863),(1846,12752224305),(1847,1153061699789250623),(1848,1044962122512236653),(1849,1148554810687889640),(1852,1008890439305035872),(1854,17614299425299583302691257629165535298),(1855,1040435979809603719),(1856,463904850170945558),(1858,1153054010859307213),(1859,62127776063527),(1860,140204511772897),(1862,3726571094802340061209),(1863,1121528263174127640),(1864,1116976830227726456),(1865,252559716987521837668862312452),(1866,262463237744553761983627837444),(1867,463924642588180487),(1868,8781695141205171814550),(1870,75867696095160893629923471),(1871,792726454156722215),(1872,1134986279256858705),(1874,178283314408939000453610389508),(1875,2028404386586195586886435954900998),(1876,508967237542551600),(1880,60480052158502),(1882,454892702778335252),(1883,14610330271413866733609),(1887,119687567288493311217205314),(1889,1022421581635739802),(1890,9076870067985173766183),(1892,153825243944818340661019213899207897399302),(1893,391847256133115929),(1894,454892702644117512),(1895,3726571094802407170073),(1896,328789163828871193),(1897,9076870067985174806567),(1898,391843405828792327),(1899,1062975421308764293),(1900,17593863946245),(1901,1148550411634647206),(1902,108099036849946628),(1903,3210062261837581459476),(1904,309519165997544756919495245870),(1905,463904850171043881),(1906,1148557008704086178),(1907,463901001746030614),(1910,463901001410486280),(1911,3800421122591875735577),(1912,8275532635339816171544027934752785),(1913,91812912341014),(1914,328789163828871185),(1916,3800452665381587591193),(1920,743162665576996924),(1921,10268885128),(1924,279808000370424893023302664236),(1927,4612194981816908029993),(1928,34155954870293305093595161),(1929,69219305189674169667272909),(1930,4058747614811375722537),(1931,495452590168531017),(1933,262474118076930293647676858374),(1934,463922444504735795),(1935,4575269945379467411500),(1937,972861642219069575),(1938,68726725247027),(1939,17181368496),(1940,1031448572636012581),(1941,563003286044237904),(1944,20771337619641134942900394858547036164),(1948,32040076255883895471611920),(1950,562979093835259945),(1951,16980590828),(1953,15089828501747556081668),(1954,563017031214809165),(1958,1144040755028369479),(1959,68726725271643),(1960,135252682399907),(1962,91818415226921),(1963,328780366661976081),(1965,9445881521099398504638),(1966,1153061709118423223),(1967,391853304319385607),(1968,436889300727177233),(1971,100615582810248),(1973,1992356458997481521156),(1975,110620881945344068062658601),(1980,9408924972660920434886),(1983,727939572700690847966047551493),(1985,1035947774888738918),(1986,141304357847136),(1987,279253417023889449),(1994,980482667179396270340092207128),(1995,1153061707239055513),(1997,140204712468642),(1998,37783470270965980770877486),(2002,495452587550908438),(2003,88859848212345678522023959),(2005,563000534983155748),(2006,563012082606833700),(2007,262474421489161483201370275844),(2008,77078245453459833969107097),(2009,1153061707239112815),(2010,140200014921751),(2012,792729751416569992),(2013,1008890439170834528),(2014,2150158273491163044391430960373764),(2015,423386197420032007),(2016,2292179711394285029385142635282476),(2017,105015642783906),(2018,118478530806414892184436742),(2019,140750240465058),(2020,1130507972356915350),(2024,508963388110798895),(2027,136905372663991),(2034,132506252140706),(2035,8191178623127905386646),(2036,62127776047141),(2037,33853833920188962692194320),(2039,88255274419400942389723140),(2040,51132458672198),(2041,9445818437715709345954),(2042,1116993323036344440),(2045,628947897750361596845895303334),(2047,623994324093648022934819766405),(2048,5111761501465224958596606862622853),(2053,508967238280781897),(2055,1116976830361927800),(2056,1117016417478754424),(2057,9150598490336890331256),(2058,391843406298685460),(2060,1148554259388268664),(2062,9445872502353861918882),(2063,3431418694817707868166),(2068,2150175607069896720337864199553028),(2073,141303956160614),(2077,2292164849161604518157858751168516),(2078,62129655373872),(2079,9408956494009484279928),(2080,360328107061878801),(2081,1148549312122773638),(2086,139648245620868),(2088,463924642386616327),(2090,1121531562515169449),(2091,477416199211548711),(2092,32038858784290777728385046),(2093,2150150837992060850795715043205142),(2098,824242854582845512),(2103,140749300940962),(2105,77380661150554418940813350),(2108,33551602663459632861003820),(2112,123615875086315979421130761),(2114,4575269946479180365861),(2115,77380661308180405898756118),(2117,495452589698260999),(2118,1148540514217672758),(2121,436889300593090577),(2122,1148557008569884834),(2123,17114833116),(2124,4169401049959085973521),(2125,2292174748450383325177172637827076),(2127,120958896709765),(2130,1076464776828543126),(2132,1080995317645164711),(2133,16980517026),(2137,140749770711193),(2138,118759537975432),(2144,752156666665181192),(2145,51133398310982),(2146,140202699489352),(2147,4169401049959085973511),(2148,9408839372378203242646),(2149,9408965504507206820023),(2150,8707854109071898083473),(2151,802222928558244470100425490481),(2152,1116976830362067064),(2153,74961518230260843644379256),(2154,328789163828887559),(2156,140752723566767),(2158,9445746397716005118097),(2159,120960776175637),(2161,124807321936022),(2163,32947139726638968994381890),(2164,454896551404675113),(2165,125358352932996),(2171,88859811120687052333850660),(2172,17181941922),(2176,2068969203979667413389927084244996),(2179,116004785676310),(2184,129757943210147),(2185,77380661434360919588855928),(2188,116011228913830),(2191,3579060193706555678737),(2193,17181941812),(2194,1116971880478351369),(2199,609123930057148818479163039817),(2200,1076482913400971337),(2201,633902376145341804362129260566),(2202,3800421130838347161625),(2203,3800421132487614603289),(2205,8117450179329336729622),(2207,74957828498603293190463513),(2209,77380661375808077051822268),(2212,8264636797612181872678),(2218,4169419077551936315397),(2222,238713322386694149),(2223,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c617883110625 0xa7215cc3710af5 0x42c553429d899e 0xf561ea831a8623) (w 0xf5222fc67105e5 0x3ecc58a43d583da 0xdb2293c3d506f2 0x29c4874436d8dde)) (q (w 0x30dc47b456d9d9a 0x1be447e46018d1a 0x1804379c83b1472 0x15b61bc856d11de) (w 0x2362384c4350bcd 0x25423b9c2bb1dea 0x20ec3b988f70592 0x1dce08683150362))) (q (q (w 0x97c3b98a890fd9 0x7640ea82f10fae 0x20ec18a830f0a0a 0x11c2778865021a) (w 0x25c42b687ec83b3 0x219408b806f0e4a 0x226c415815502b6 0x76400988d91762)) (q (w 0x274447e40138452 0x23e2009c01311f2 0x268447c8d9b0da6 0xa544fa41d991f2) (w 0x13742c142298522 0x115c3cb90791f3a 0x4542f087690bbe 0x8a422bc7690f1a)))) (q (q (q (w 0x23bc31b846705ca 0x23cc5c885d90bc2 0x236424383331166 0xb644cf88ed0fda) (w 0xeb41d486fb055a 0xe4420488f709d6 0x23f441d8f9b11f6 0x1a842ec8e5888cf)) (q (w 0x137635f86a30d82 0x37c3db8e9f1461 0x2c9c0e1450581ba 0x38922b6c7170d42) (w 0x1e2c1f0856d037e 0x1ca439687630e9e 0x13d4282886f01ea 0x6c401784dd09e6))) (q (q (w 0x23cc17289e30606 0xd4c109813d1166 0x23ec46c88ed0902 0xec41d486fb09de) (w 0x3e6c23382850582 0xe4420488f71076 0x86c51441bf91fa 0x18da1f0c5cf08aa)) (q (w 0x148a233c2b10452 0x19a42c085590b82 0x13cc070836b152a 0x4f44598f9d0d7e) (w 0x6dc47786290d1a 0x21940ec83530606 0xc3226ec5df0bae 0xf1c5f283fd0436))))) (q (q (q (q (w 0x1acc33485590afa 0x13741f0853d01c2 0x278c477813d0bae 0xd4c18181b70362) (w 0x2364240846705ca 0xf445f240e190ca 0x1da410d84f50f1a 0x38447a86390d82)) (q (w 0x6dc46c848108ce 0x1bec1a988ed0606 0xe4447983b10752 0x38643282e51e7a) (w 0x1fb45f6833308ad 0x22cc41d88f30c02 0xab431c86370c52 0x12041728f3d08ce))) (q (q (w 0x4c46c84cf11da 0x23f447780e1020e 0x4e0ec81bf10ca 0x1bec1568655079d) (w 0x19741d683a90f1a 0x159c1a98c550ed2 0x3ad42ec80cd18de 0x3cf400981b917b2)) (q (w 0x219447e839111e6 0x1292009c2e5037e 0x7b40778a31022e 0xd4c070c8f113c6) (w 0x1be41d883ad1a46 0xc3643283911076 0xeb41a98ee501c1 0x23dc00988fb0dde)))) (q (q (q (w 0x23f41c8883b061a 0x2bea009c1bf10ca 0x157c034830f05e2 0x41447740e18b2a) (w 0x7b40a888f101c2 0x89410e806f03ca 0xab40d8826f11f6 0xeb41d483150dde)) (q (w 0x20ec19188f70722 0x4c086804710ca 0x1c22009c1bf11fa 0x8fc637837b0372) (w 0x1a241a0833c81c3 0xe4420480131136 0x41647b86f91076 0xeba0dfc9ab0db5))) (q (q (w 0xc3637c839109d6 0xcf647b86f91b6d 0x20ec691838111e1 0x203c69c88651136) (w 0x41608288f7067a 0xbd435684eb16a1 0xe2c41d830d19a2 0x1be441d8b1a861b)) (q (w 0x41447b830d0592 0x15f41408048820b 0x198435e428183ae 0xc3677388a88593) (w 0x6dc33288bb1171 0xcf618483050366 0x207a1a0c2b11fa1 0x6643f6438189fe)))))) (q (q (q (q (q (w 0xf3e1c0806d101e 0x8a1f0c66d1969 0x1b7a204c80b14f6 0x175c31344579392) (w 0x1cd403a86dc894b 0x1312275c9d709bb 0x147430383e915d2 0x13fe76c885a898b)) (q (w 0x1c7a282c6f71b65 0x754189405180a2 0x15b62898ce28a47 0x4a2006c50b0019) (w 0x11d431840df81be 0x27d402989708253 0x165633086a28b07 0x4372136c26d167d))) (q (q (w 0x20ec46946018a52 0x239c4ad88f88cab 0x23040088f828db7 0x1b1442890aa8e13) (w 0x1b1403686188d8b 0x208c41346198c52 0x392a284c5090c32 0x1a342f446198946)) (q (w 0x2a1435f45e98426 0xcf45f48e968d8b 0x199417382e9036e 0x14219ec3050612) (w 0x14620283fd004e 0x1da2394ca271715 0x410c2d0472d86f6 0x11ac48f47358b3a)))) (q (q (q (w 0x1c0441d90f88e9f 0x236424082a28ee7 0x414377883b212a 0x30442eb865511da) (w 0x304422286ef2286 0x414314836f1302 0x29dc65886e68547 0x8ee11d8018888b)) (q (w 0x21120e7c1cf0031 0x299c366478392b2 0x1e2e01c83148d9b 0xeaa3d2c677061d) (w 0xeae1c2825f16de 0xc8e18a81a90645 0xd9c0bd818902a1 0x12e20bdc1df0dca))) (q (q (w 0x9bc0bd8625193a 0x13bc1d48a770a5e 0x1e9428683910dce 0xc8c2b9867d062a) (w 0x35e41378d3082f7 0x6a427783910752 0xc8c2b982f1062a 0x415400c417b82f6)) (q (w 0x11c0bd878a84df 0x2e442ec88fe82f7 0x6218ac2bb0b62 0x4340bd43238132) (w 0x5ee37a873c821b 0xd9e1728c7d0031 0x278a277c70d0d55 0x3c4c384450d8d8a))))) (q (q (q (q (w 0xa76083829c8ae7 0x22b400c85b31845 0x1c2c7eb89f11cc2 0x444938599127a) (w 0x1f3a2ccc4d113a2 0x42d46ec8b2d0dd2 0x2744456837f0266 0x3c8c5bd45b389a2)) (q (w 0x1bc07d82230f9e 0x18a40ac8b2d02aa 0x249c2d981ed0b32 0x6426889d10022) (w 0x166408b83668b33 0x27440868011124e 0x41321b3c5b309a2 0x27440ad81590216))) (q (q (w 0x413468a459989a2 0x166404c809f0f9e 0x76426889d106ce 0x8dc00c40998d1a) (w 0x10c2608ec8846f 0x119c3c28a3108ea 0x6e4002871301d2 0x128c1728c29036e)) (q (w 0x1002021c3550942 0x214018818b1346 0xa4c066884b0ed2 0x128443783550086) (w 0x30a4004865f0946 0x1e5a021c2e51e7a 0xf7423d86690d3e 0x10042028fad0f3a)))) (q (q (q (w 0x2144ae803103da 0x1e5c23d8f6e810b 0x1c1a074c69f0d6a 0x1e742ec8ac71e9e) (w 0x392c22a80e90cd2 0x1c644978a1f0992 0x1da43b587d3010a 0x3345088c6f0eca)) (q (w 0xb9479e8c290526 0x19a47ce8ccc810b 0x397c3cc87d3042a 0xb9400287650ed6) (w 0x3512074c1b9036e 0x1afc68485df09ae 0x1a841bd877513c6 0xd9e1728c2906aa))) (q (q (w 0x79c15883f90445 0xf8c1b380e908ce 0x10c1728f3d0012 0x26c21b3c1b9036e) (w 0x166637c883d1a46 0x16741ed81e50c9d 0xa0a2d9c1210b36 0xbc76e464f85aa)) (q (w 0x1b1646281e08d57 0x22ba0c7c0b9031d 0x1a9461046e598c2 0x1c1e036889a8d4b) (w 0x6ba384c4cf1645 0x20c4179473d8ac2 0x3b7c077873d0f7a 0x323c00c87e9226e))))))) (q (q (q (q (q (q (w 0x1cf63eb83bf035a 0x1e0c3ed8abf0031 0x10dc6d688588eeb 0xffa21fc3bf087e) (w 0x1e0c3ed808907c6 0xf14888863f1402 0x1f5c1df81ab078e 0x10fc1ec87e908e2)) (q (w 0xffe3ea84970046 0x125e2da85a70ee9 0x1f543f483d907fe 0x10fc3eb83bf078e) (w 0xf1c24b87d487ff 0x293c4224497877e 0x20b452183db07c6 0x6ac1e380190e7a))) (q (q (w 0x14243e68497077e 0x6ac64780d50fae 0x1fa424b87d5077e 0x127412740d58fae) (w 0x133c2ab855513b2 0x125c06a88010f06 0x1f5c1df81ab0fd2 0xf641ff87d50e1e)) (q (w 0x16bc6a140d5887e 0x15b4011424f8f06 0xd4c3f483d92126 0x35441788b5020e) (w 0x1ef43ea824f0032 0xefc4008ba7078e 0x32445a48022849f 0xf6487580a70886)))) (q (q (q (w 0xf1c3ea82130fd2 0x93c09e80d5105e 0x211470887ce87ff 0x36c037840107c6) (w 0x6416d83bf0356 0x110c87587d507fe 0xf1c3f48c910046 0x2a0406a882f049e)) (q (w 0x93e3eb83d9082a 0x45c0908e431059 0x6ba1ffc1ab035a 0x10fe2b081af92b2) (w 0xefc3ea85a716e5 0xd4c4264497849e 0x31c40a5449d8faa 0x14438f8a910a76))) (q (q (w 0x13d427984130f36 0x1af432e86c119f2 0x8c07880f3093a 0x1f6c2eb88591922) (w 0x93c3f4843f092e 0xed41e380d5105e 0x6b417983bf0f72 0x14664783bf01de)) (q (w 0xefc0d68c8f05e5 0x1a7c7198c98835b 0x1c7c3e2841309e6 0x11e40d680f101e6) (w 0x290c63483df07ce 0x14488885b50032 0x3bc21f84970fb6 0xed43dc816d0faa))))) (q (q (q (q (w 0x35441787e9078e 0x1461df824f0ac2 0x8c54f849d0f9d 0x20bc1e387e91922) (w 0x14ec554443f81aa 0x14ec202449798d2 0xb7411a806f029a 0x10fc24b80190b6a)) (q (w 0x8c0d58c8f0faa 0x93c1df87e91922 0x35606a882f078e 0x6bc06a830b0359) (w 0x93c1df856100a2 0x17ac28a8e2080a3 0xefc3ea805110aa 0x1ffc3ea4051849e))) (q (q (w 0x177423040d58f9a 0x1ef428a91231b6a 0x1f5438280511a6a 0x42ac3e680d50032) (w 0x40ca06ac7cd0faa 0x4f411541ad8022 0x55e3448156835f 0xcd2115c5cd067d)) (q (w 0x105453542358222 0xb7637d8a9a849f 0x115a19ac5c920f1 0x171c3df433f8d12) (w 0x5de0088176877f 0x300221fc5c71959 0x2a41d143b7876e 0x115e00f85a88747)))) (q (q (q (w 0x2b3a230c6870e69 0x6dc00243938726 0x125e2ef90ce800b 0x62213c6b1084d) (w 0xb3400c449d8b72 0xb3e1678018859b 0x62168c2d10031 0x71c00c41c98392)) (q (w 0xb061608018838f 0x6216cc2d90031 0x16dc00c42db85b6 0x16d62da80188b53) (w 0x622d5c5ab0031 0x89c00c45af8b5e 0xb161628018844f 0x62161c2c30031))) (q (q (w 0x27c00c40a18142 0x27604e8018813f 0x6204bc0970031 0x7f400c41fb83f6) (w 0x80e101801883fb 0x62100c2010031 0x74400c41cb8396 0x7fe0ff801883a3)) (q (w 0x62119c2330031 0x8e400c42318462 0x836109820c8033 0x77a107c213041d) (w 0x84c0ed41df8426 0x8e610985c283b7 0x16f22dbc2130b81 0x84c05345b98426)))))) (q (q (q (q (q (w 0x84e3148c36814f 0x17a227cc5c909f1 0x73c2bd45bd8c52 0x15ec13d81da8b83) (w 0x8042d0427b8aee 0x171e2da857a8b87 0x6ac3c185af0465 0x2e022eec13d0352)) (q (w 0x2e5c3eb45e99f86 0x17ae0f287bd0fd2 0x78c31fcca90f9d 0x6a41e087d5021a) (w 0x1c165f889f483c7 0x17ac3ed82010fb2 0x7940e58277038e 0x78e0f18277844e))) (q (q (w 0x17aa382c4410e09 0x78c3ed8705039e 0x78e11381e50362 0x78c3ec81fb0bd1) (w 0x78e0d4822704ee 0x6fa113c35312a1 0x1b3a0dfc38b0df2 0x2bdc5f483030d6a)) (q (w 0x31bc2f287d7172e 0xed40dc856918ea 0x156c3f480d50f72 0x1f541a981be84ef) (w 0xe2c5d641bf8d12 0x278a2f2c6890df2 0x24aa2f4ca110d56 0x9dc3ea86f905b6)))) (q (q (q (w 0x14746924277821a 0x3cf432e8e5f0452 0x7b458a8b4d1dc6 0xb9412c83e31836) (w 0x1af45e283268bd7 0x19fc0f185d70722 0x1443ea85b50b8e 0xc220f1c0d5078a)) (q (w 0xcfa35acfab1826 0x18ec2f786bd0d3a 0x6c42be85d70c92 0xf8c0f1827b0d6a) (w 0x6fc3de87e90fae 0xf1402887d504ee 0x108c1e1858101aa 0x1f3c09e8959083a))) (q (q (w 0x89c36080d4837f 0xb6c08384b909e2 0x6a40e585d70786 0x1f542da85c70aee) (w 0x1f6a0f1c3c500a2 0xf143ea82771ef2 0x78c3de87cf0782 0x1f6c13b87ce844f)) (q (w 0x89a0f1c1e30f7a 0x78e3ea81e30b5e 0x20ba113c2db0bb9 0x89c0f1427783c2) (w 0x230c42541e38faa 0x199c1748031044f 0x6e44f488b50612 0x17ac3ec433f827a))))) (q (q (q (q (w 0x1f6c3dc83b5037e 0xf14028827b0b4e 0x3540f187d50fd2 0x9de02882770fae) (w 0x1ef44fe81bf0fb1 0x8320dfc1e304ee 0xebc1cb820d853e 0x1be43438d230b4a)) (q (w 0xf143ea87cf0c26 0xa7e21184170782 0x1a1c3088d0d1839 0x1f6c3e7829f0df2) (w 0x1f5419f8353037e 0x78c13b87bd0fae 0x16d42e041bf821a 0x9de34585c283c7))) (q (q (w 0x18445b983c10b35 0xa7e3e783c50faa 0x3b3463780531e61 0x2340dc8aab1d1a) (w 0x105e1008326867f 0xc2433286b90acd 0x4fc075441d860e 0x2b347f540eb9616)) (q (w 0xa7a112c2250442 0xec22bbc7d50b5e 0x6e41c4859b85b6 0x1f544f183090fb2) (w 0xe2476587d88b87 0x1f5c0df880b06f2 0xab476782da8b8f 0x1f542e18353075e)))) (q (q (q (w 0x170e2e381bf1016 0x9ec0ed864d0af9 0x1f3a16ac2db05aa 0x15ec2be864b1b5a) (w 0xebc1a983090362 0x171c2e187bd05aa 0x1f5438783c500a2 0x1d4c3e742d58fd2)) (q (w 0x3b3416d45dd8faa 0x1c3c1d845eb855a 0x8c04485eb0faa 0x1fa43de85c70bba) (w 0x17760df880b0faa 0x1bb432583370fb5 0x6a40d5857b0afa 0x177425c849f0786))) (q (q (w 0x1443ea870f112e 0x3bc3f487d7078a 0x10220d5c50b05aa 0x330416d8023010e) (w 0x1f5454f8353075e 0x3540df880b0b8e 0xb6c5e68022810f 0xc041d78cc1055a)) (q (w 0x202c2e387d506a6 0x6ac4178087037e 0x1ef44f6859a8047 0x1b040d885d70afa) (w 0x1f542e380231f56 0x8e06a83c500a2 0x127c1e183ff1c95 0x1fa426984b30fb6)))))))) (q (q (q (q (q (q (q (w 0x202c02887d5155e 0x6ac34687d7037e 0x134c86f85c2810f 0x6ac34680510fd2) (w 0xb6c62941ab837e 0x316433388c285ab 0x6ac3de43378606 0x13c42e38d3d010e)) (q (w 0x1f3c3ea86f90046 0x1c2c24e86948047 0xdfc7a88516810f 0x1a0404391370fb2) (w 0x4403c87db0f9e 0x1f540b68023119e 0x8e3eb81bf1016 0x15da043c6811ce5))) (q (q (w 0x21c3e741ab8d0e 0x1fa2043c7d5093a 0x6fc4058087226e 0x1cda043c0110fb6) (w 0x21c3ec83ff8046 0x10263eb88cf010f 0x329a0d5c1ab0f9d 0x29cc26584a118ee)) (q (w 0x12762ad83e30242 0x339c25085d50fa5 0x127e69983e3194e 0x144420185779a02) (w 0xf8c6788c7f093a 0x1f6c2ad816d076a 0x3540df880b0356 0x28b20d5c7e90fae)))) (q (q (q (w 0xf8c67885690aee 0xa7c3ed855b0fd2 0x6fc405816d076a 0x1ef40d587d701aa) (w 0x3563ec87cf0d12 0x1f540ee87f5105d 0x6fc405808d0fae 0xf0c6868d0482db)) (q (w 0x134c18584b70146 0x1f546f786110fea 0x6fc011868d00a2 0x1a243de81ab0812) (w 0x3563ec80d50f9e 0x2fe477c8e6f0641 0x134a14fc12103da 0x36a405182470a16))) (q (q (w 0x102434680510faa 0x3b4a1dac0ef037e 0x1464686800b0782 0x1a1c3f48edf076a) (w 0x1f5414f87db0c22 0x202c3eb81ab078a 0x1f3c3ea86f9037e 0x18fa06ac7bd01aa)) (q (w 0x169c2bd81a90782 0xffc3ec91370fb6 0x1f5c06a81e30fd2 0xf140df880b0046) (w 0x91a028c7d500a2 0x356077814516d6 0x15c1f1802d1d25 0x52401483068353))))) (q (q (q (q (w 0x8044c941ab81e6 0x4404c881483c7 0xb44162825e853f 0xb4615d8ecc858b) (w 0x8045aa43b58116 0x2a0403487de8783 0x196a1e2c2771f86 0xffe16d870f0b6a)) (q (w 0x239c3fc912515e1 0x12766d689408813 0x15a626685070926 0xffe24885ed07fd) (w 0x239c49183e30811 0x23e41ff89390ad2 0xffe26684cf103a 0x12722b4ca4d178d))) (q (q (w 0x15de283843b099a 0x170e01f81db0e6d 0x5d40b48ec31fe5 0x3f0c2e1857d0f2a) (w 0x124422580b30e1e 0xf8c42884091272 0x20741ff91371152 0x23e449188e7099e)) (q (w 0x15dc266850707a6 0x5a424990cc82d3 0x5a628383d30aee 0x4a20bac78f1b89) (w 0x375445441298c0e 0x23447c816904fe 0x1334267881d11ce 0x1b8c6e586e087ff)))) (q (q (q (w 0x2346ea88f88923 0x2a4c40e4577903a 0x170e26684cf11ce 0x3a244dc90131d39) (w 0xe2c2e181171b5a 0x22a43458419082a 0x141c26788e70aee 0x2b622e1c169099a)) (q (w 0x64c0f285491cd2 0x16c357834f1f92 0xccc341405b8712 0x17ec0d0434f925a) (w 0x9438c834f04be 0x794105820700a2 0x24e4466885107a6 0x1a2c5568419049e))) (q (q (w 0x311c25c41a18abe 0x16c0d083310cfa 0x45c08f811b0712 0x15dc454868b011a) (w 0x20741ff81af11ce 0x141c1e988f9099e 0x52c266841902d2 0x2074473808d0b86)) (q (w 0x60a02dc4cd099e 0x22a414980ef0882 0x20242fd81b1078a 0x19fc2e0857b0bee) (w 0x214420a805b0b56 0x93c266850707a6 0x16e0b4855f0832 0x16843c783db1c1d)))))) (q (q (q (q (q (w 0xf0c02582030e3e 0x3c425c866f0952 0xc1c077814501e6 0x239c466885105ca) (w 0x12c1e288a88097 0x15ec2fd81b103a2 0x10542d5867f0b82 0x21441e985610852)) (q (w 0x142025c55f0832 0x15f20d0cab10ad2 0x32820d7c449007e 0x10ec3fc857d0576) (w 0xd3e04684192026 0x112c13c803f03b5 0xd3c24e403f8afa 0x106412789390abe))) (q (q (w 0xf4c0b4805b0096 0x133c40e88e70a0e 0x256c44c404b899a 0x28c202dc89b1142) (w 0x198c0908a730b0e 0x56c01d86c482d3 0x133c0f081071be6 0x93e2de891a83b7)) (q (w 0x1c6423d84750f35 0x12ec1e38f5f080a 0x2340a480ef01e2 0x2c44725434f805a) (w 0x109c31343ff87c6 0x3c3c1a583c71236 0xe449e83e3157e 0x10ee036881e8833)))) (q (q (q (w 0x31bc182802f0385 0x1d2c3b0835505ce 0x44407f80508883 0x7260e4823081ff) (w 0xba457b80532201 0x6e475a89bd0292 0x142224caab011a 0x118a225c131025a)) (q (w 0x12ea24ec5850b12 0x1a622a4c51307a6 0x264a2bbc5a90d02 0x26c22c3c13503fe) (w 0x16f637c85a185b6 0x84611d8211046d 0xc9c19689c30031 0x170e0e882368b83))) (q (q (w 0x6610085af0031 0x2314193820b0a8d 0x2dc26a8c9c8b8f 0x397c5188ec9022e) (w 0x15f41eb85c7113a 0xfec1fc87ef0362 0x43540458475043a 0x16ac2af88db0446)) (q (w 0x18dc2eb85d911fe 0x22dc2cc89070c66 0x1dfc4858903107a 0xa241bc810d121a) (w 0x2644848295051a 0x17768a489008b8f 0x171e14a828d0b8e 0x177614a828d0bb9))))) (q (q (q (q (w 0x12143f782d91701 0x241c41e88db0c6e 0x6c473845eb8b32 0x280c10e863311fe) (w 0x17742cc89070bd6 0xa2414682950b8e 0x434142890d06f2 0x345c1488a02852b)) (q (w 0x75c02845c78562 0x446409a812f00ca 0x7940f3889d1326 0xa1441e81b1043a) (w 0x157c2cc89070562 0x175c76b805083af 0x264c3198135025e 0x264a2eec1e50522))) (q (q (w 0x3ffc2be45eb8266 0x544097805107ae 0x1bc2f5820b1f76 0x157c15885dd0446) (w 0x242c2e388ff03ae 0x75e0868599120e 0xe440eb8f871139 0x242414a890d0efe)) (q (w 0x26520ebc10d0132 0x1b7c1078677026a 0x18244838f850bca 0x1a241c591490c0a) (w 0x24040f489f5113a 0x434142890d03ae 0xb6c83741d7852a 0x20f430489071f0a)))) (q (q (q (w 0xf8c46d45dd850a 0x7944c9811715d6 0x75c48685dd2292 0x7c44fa45dd9202) (w 0x22722f2c901021a 0x177614a85e50bba 0x144166809f0391 0x19ec33e82f700ca)) (q (w 0x7261e085870402 0x28446d841b0fdd 0x27d44b881171e06 0x166448381c9113a) (w 0x43414a81d70bba 0x75e486883d050a 0xa5601980310525 0x99c318877d14d1))) (q (q (w 0x3a4c3e489f50c1e 0xf741f28295001e 0x121459d80dd0806 0x28446d882f0fde) (w 0x22dc0378323013e 0x241c2c081d71206 0x1dfc48582e50b32 0x264484810d121a)) (q (w 0x3c08b8f02801f 0x17763b088e2890b 0x17962ec8ba906f6 0x179447f85ab0b85) (w 0x241c4818f031cf2 0x24343bf890b0b32 0x121418e8909021a 0x26408682e503ae))))))) (q (q (q (q (q (q (w 0x3eec0a84485801e 0x7941018a31022e 0x3e086800f090a 0x212242c77d0bd1) (w 0x263c35585c38086 0x240c45b80ef02a6 0x30a43bf890b027a 0x45c17280991212)) (q (w 0x278c1aa80048bd3 0x189415340058526 0x1fbc1a980b7012a 0x1aac03787b11422) (w 0x48c1c880050bd2 0x75c09e8903022e 0xb943bf890b1852 0x1664483800f021a))) (q (q (w 0x17a604c8909121a 0x240c45b85c311b5 0x24243bf890b027a 0x6dc42545eb8132) (w 0xb94614813d0bd6 0x240c1b388da8bd7 0x24243bf890b027a 0x2140d245ed8132)) (q (w 0x132422a85ed18de 0x22dc2f58a1f0946 0x3cf461481d71206 0x264484877f1216) (w 0x173c074408585ca 0x8541aa8a1f0946 0x21414989e3000a 0x3c79e85e91462)))) (q (q (q (w 0x75c48188b705ca 0x1dfc4858581021a 0x166448380991212 0x402c46d400f921a) (w 0x1dac19a8ee10826 0x131c1aa845509c2 0x38c79e83050992 0x240c45b82e90946)) (q (w 0x24243bf890b03ae 0x3e7417e40858132 0x345c31990f70f3a 0x4341a98397055a) (w 0x35ec330870281c7 0x1d6407140e9860a 0x1dac3b2833501c7 0x240c45b80e906ae))) (q (q (w 0x3a6086889d121a 0x131a0d2c3551c01 0x241c2c081d701d2 0x24340d2800f0b32) (w 0x24243bf890b021a 0xcd47a240e98132 0x128479e89a505fb 0x22dc07486670cbe)) (q (w 0x241c2c081d71206 0x43448681a50b32 0x264484877f1216 0xf447af88da81d3) (w 0x1da40db878f0e3a 0x3cf475a83070ed6 0x6940eb8903116e 0x264484877f1216))))) (q (q (q (q (w 0x199c2e8896a89c3 0x214074840709c2 0x4342cc89070b02 0x11542634085921a) (w 0x26c0b640e98992 0xbdc3f7805d131e 0xaec4c9815502a2 0x22742e78133132a)) (q (w 0x24342cc8907001e 0x132c1ee88da82db 0x21604280ef02da 0x177c6378ded0825) (w 0xbf41f5416d9dc2 0x3cf41f2816d06f6 0x132c32f84a30942 0x18c217ec4c712d6))) (q (q (w 0x1f0222ac1c5066a 0x11ec1fc89a51b2e 0xfe61bd8f4f08aa 0x1d9419a80e31af5) (w 0x240c45b8ee10ed6 0x38e2f0889d121a 0xd541738d7b1529 0x3e742ec85df01c6)) (q (w 0x240c45b84bd07f2 0x236c007858103ae 0x4344868599120e 0x264484877f1216) (w 0x3d7c3c483d081c7 0x177c0b6879b0002 0x3fc41f5416d8bb2 0x128c250816d0d76)))) (q (q (q (w 0xbf407184c90696 0x240c45b808511b6 0x242c2c0810d03ae 0x241c04c89090efe) (w 0x375a042c90d0b32 0x161c100824d04ae 0xe2c34381c90782 0x20bc7dd8d4c81c7)) (q (w 0x264c3f782f70416 0x236c08b8315132a 0x3c44e80e3010a 0x242c41e8599120e) (w 0x243404c89090efe 0x146460688da801f 0x7948a486050dce 0xe2c4ca89930cee))) (q (q (w 0x3c480890d0d12 0x30a479e8484810b 0x21444e82e51dc6 0x75c09e8903022e) (w 0x242c0078901021a 0x21604c89090efe 0x3c48083ff11b5 0x1814642416d810a)) (q (w 0xf8c2658aeb0a32 0x5b40f282e791b6 0x214773889d0716 0x3c480810d121a) (w 0x264c08b82e6810b 0x3c480890d0716 0xb9e70d8e4482db 0x146422c86e31f0a)))))) (q (q (q (q (q (w 0x132c1a584a10c0a 0xc741bc8e4b0632 0x1dfc4858903116e 0x26448482e5121a) (w 0x3c48083e3021a 0x1ebc351844085fb 0x391428f8ff119e2 0x22dc25f86690d3e)) (q (w 0x24243bf890b1206 0x21408681d70132 0xc66007890107c6 0xfac784835514d1) (w 0x197c25082511c36 0x22dc3038319128a 0x24243bf890b1206 0x21408681d70132))) (q (q (w 0xc66007890107c6 0xc764838f850b41 0x7cc17285850631 0xc74091810d1202) (w 0x227400788db05fa 0x243404281e502da 0xb3416090c88633 0x94475383530752)) (q (w 0x162c78b865d0a32 0x48c1c8831912fe 0x236c1f182fd022e 0x5b444e82e503e6) (w 0x1dfc485883d116e 0x43448680991212 0x794042800f1202 0x3de09780f682db)))) (q (q (q (w 0x21448686290639 0x367c3be8ea685fb 0x240c45b89f51cbe 0x19945ca808503ae) (w 0x198c086865d1592 0x236c0b683e30b1e 0x264484877f1216 0x2b42042c00f1202)) (q (w 0x45c042889d0d12 0x198c4a28e4b0a32 0x24348a4858f0c0a 0x240446d83e302da) (w 0xbf4483400f801e 0x1a240cf400f801e 0x8042d58a4e810b 0x67e04b8ce882db))) (q (q (w 0x8da0ebc2cf0156 0x14645a642fd8b82 0xc761f185270633 0x31fc201844f093d) (w 0x156c1f1851119e2 0x1874166825e87f3 0x1b8437183af0d5a 0x249489b88aa87ff)) (q (w 0x35623880d4890b 0x12fe27e841f1109 0x14ac2a980d50dc1 0x35634384bf0a0e) (w 0xf04270c6771d11 0x74011451f8d0e 0x9f4293c0170042 0x203213ec9830e12))))) (q (q (q (q (w 0x1422a9c8151e2a 0x5e010801d002e 0x1ab46868cd10761 0x1a1c3088bd51eb6) (w 0x862678554803b 0x7c00a801b0045 0x122c27d80168aab 0x133c01089830aa2)) (q (w 0x12843658d688043 0x5a27dc9450cce 0x260c2a8cb230a52 0x87a010c4cf0042) (w 0x19e401183310222 0x31406086730cf6 0x185410382ab0552 0x1a2c2aa8ab10b7e))) (q (q (w 0xde41d340c18712 0x27c011421f875e 0xbde17b809f8646 0x94a007c00f11d9) (w 0x1364391425384ca 0x2b405d888484cb 0x257a05dcbc701b2 0x378400b43238262)) (q (w 0x7d2198c6f70a0a 0x79411943a78522 0xb3416087288aab 0xa4a2c2c3a9055a) (w 0xa545f28029004e 0x13d435c8fc0804f 0xe447e3459989e6 0x168637d892b0582)))) (q (q (q (w 0x1a3c20184770169 0x2d61f18481098a 0x371c2dfc0b7002d 0x173e16c83a88b83) (w 0x33fc7848a530c65 0xc0c07983570d72 0xb941498cd318de 0x51c840814c8ba3)) (q (w 0x6941ab8e588bd3 0x33fa2f5c9e30526 0x17642f2837b1812 0x3c40845ed85ca) (w 0x27c16280188bef 0x3a64704812f072a 0x18442d7820112c2 0x9c240903a8033))) (q (q (w 0x9da162c31701ce 0x19213bc3c10cf6 0x168c88c867b06da 0x1bbc1c582010782) (w 0x9dc034846086db 0x19ec100838b064e 0x4b404f42778782 0x16cc44e439582b6)) (q (w 0x2ca213fc55f04fe 0x2fdc7f88c830c0a 0xb3e16784468b47 0x2ea4318828b0579) (w 0xfc41e885d9141e 0x1e5c3c487930ee2 0x1ca145c4810f36 0x1c38c407387ca))))))))) (q (q (q (q (q (q (q (q (w 0x3afc4f743f18eb2 0x3e545074447962e 0x6943a882690386 0x342438e829313c6) (w 0x17942f545fb943e 0x1c4b880f5039a 0x3d63958759125e 0x118402f806905f9)) (q (w 0x1a1c2af85ab149e 0xb0c15544618402 0x18740fe839f017a 0xe6c8528ae2873f) (w 0xf9c863439b849a 0xa86150820e8bd7 0x415c3be82b10439 0x189e10b82928c1f))) (q (q (w 0xc4a31dc2530ef9 0x3102087c10f1726 0xb84291463f855a 0x6c411e83ae85c3) (w 0x8f602383130722 0x272a248c3910921 0x148e15d8b910b62 0x2f9a2d8c1170b81)) (q (w 0x2c0c1cb464989ea 0x19dc17a839b17da 0x30541f5439b932a 0x365a1f5c5c70bb2) (w 0x44e2408e870226 0x1c5c2ae80930e25 0xac40db83d10f0a 0x44c5558ad90442)))) (q (q (q (w 0xf8c24081c5011a 0x18d422a409387ca 0x24c2ef837b0443 0x28ac63481dd07c6) (w 0x12049c481011a 0x15761728c291096 0x24231ac2151421 0x14dc2364091836e)) (q (w 0x20427f8faf0cc2 0x44d40058e5f063e 0x11cc0f682591dda 0x128c54a446d8242) (w 0x79c2cb84331f3a 0x18e44d98c5d03ba 0x2b6463481c5141e 0x120476f808d0a96))) (q (q (w 0x177227fc12108e6 0xbae190831f05d6 0x3ec47e480630541 0x3702031c133032e) (w 0x2882150c0811366 0x43440345978df2 0x22c0cd85428c97 0xe7445543fb87f6)) (q (w 0x3b6c035820c8c9b 0x8361728f3c80d7 0x8a32dc10d1025 0x2e40b080db0136) (w 0x64c05984950596 0x170451d819716fe 0x6e419b40238266 0x2340ee84fa8167))))) (q (q (q (q (w 0x25c04e87d481b7 0xcde3c68e248597 0x1420cfc0ad033d 0x5600f80150036) (w 0x166200dc69d0a19 0xb1200fc9e3034a 0x143660489f50b06 0x1dbc4f780550805)) (q (w 0xcd43b08459182a 0x283c1bd86310452 0xaf202ac4810bb2 0x215c3b7811d12ca) (w 0x18dc144863b0882 0x1b9c2f085d90c0a 0xde424082e517a2 0x1bc118411d8a1a))) (q (q (w 0xcd631e8542857b 0x8fe11f843f06f5 0x6fa220c1cd0bb9 0x58c3a741bf8216) (w 0x18f60b1846a8bc3 0x19a61829085060d 0x19e64738aa50ff1 0xcaa33fc5a90d29)) (q (w 0x547e1825f05ea 0x123424980168d07 0x1a662e984b48927 0xacc37b8e85002d) (w 0x1abe1618fb88567 0xe1c364871b1869 0x1c041b78387a03a 0x1c041c346b5802a)))) (q (q (q (w 0xd5c4d24387802a 0x17f2362c9e3034a 0x425c45645fd86ae 0x19dc85486de8d93) (w 0x1b8a376c9b5064e 0x66433c47039c72 0x1c1601983d08cf3 0x28e2384c60502ed)) (q (w 0x2742b74717802a 0x1c6e00a909f0152 0x5424a80ad0ad1 0x15a633c87f8892b) (w 0x49a33cce510ff1 0x547f24127802a 0x1ca651188e68e47 0x5a39acd2d0ff1))) (q (q (w 0x1d92281c5130a06 0x293239ec35506ae 0xe0c06780bf0c4a 0x72c141474b802a) (w 0xa0e00a83848397 0x25f212fc01504bd 0x5451a4385802a 0x1d4e00a8a268e9f)) (q (w 0x2c0a1b1c01506c5 0x5458f476f802a 0x1dd600a8bb88ee3 0x2fb23c1c0151391) (w 0x541e14785802a 0x108e00a84228787 0x348a3c5c01519a1 0x545a347b3802a)))))) (q (q (q (q (q (w 0xe8600a83a08f6f 0x357a3dcc0151af1 0x546b947bb802a 0x1efe00a8afa8f7b) (w 0x3f0a3e0c0151265 0x547f347cd802a 0x1f4600a89ac8f9f 0x2dfa3ebc0151dc9)) (q (w 0x5414d47d9802a 0xb7600a82dc8537 0xe0a3edc01514c1 0x540324383802a) (w 0xde00a803680cb 0x15ba3a6c0150e99 0x542c9456f802a 0x60600a81808b27))) (q (q (w 0x109228bc0150a2d 0x540bf4425802a 0xa7600a829c82ff 0x16b234dc0150d35) (w 0x540bd45ad802a 0xeae00a83aa82f7 0x1682071c01501c5 0x5400c45a1802a)) (q (w 0x72600a81c88033 0x76a1e2c0150789 0x542c241db802a 0xffe00a83fe8b0b) (w 0x6823f0c0151441 0x541b641a1802a 0x167e00a859e86db 0x1242042c0150109)))) (q (q (q (w 0x541cd4491802a 0x165e00a85968737 0x193a00ac0150045 0x3ec04f40238bde) (w 0x1f8e1c283ac8c9f 0x5560ac864f02a9 0x1dba327c6050bb5 0x157c2d3872f195e)) (q (w 0x561ce80148e5f 0x1f8e3a782cd0fc5 0x46608c90591811 0x12da33fc6f50cfd) (w 0x11f478440418082 0x15fc2eb86390c66 0x5a3f4c1b10366 0x187c1e247f5869a))) (q (q (w 0x8047fd859d049a 0x9362af85ab0d16 0xf16218842d18d1 0x3fd2216c0ad0341) (w 0xb343e7825f0e4e 0x16761c4876f0752 0x2302393c16304bd 0x22f22b9c5730096)) (q (w 0x67426e47cf8b8a 0x200656389168fff 0x200e4a08d61127d 0x3c436e8a9114f9) (w 0x229475f90150826 0x201609084810a6e 0xffc371861d0edd 0x20121ffc6870df6))))) (q (q (q (q (w 0x239c49c892d119a 0x2f641ff480b91f2 0x1b8433a8573122e 0x242437d84fd083e) (w 0x24e476583791016 0x23e445489230d0e 0xe441ff441f8a32 0x13d41e289091017)) (q (w 0x248c4738519083e 0x1b744528412878b 0x107e09089e30932 0x22a4473892d119a) (w 0x1e9a411c8f9103a 0x48449688cd1b86 0x239c41188f91152 0xfdc25f4823903a))) (q (q (w 0x10a427a89090df6 0x200c4a083c51046 0x23e440e88a91246 0x484172905a878b) (w 0x24b4411c35707ef 0x2096454881d11f2 0x32121e2c803078a 0xe2c100859d0c3a)) (q (w 0x14dc28e841309ba 0x23e449688cd09ea 0x14642788941103a 0x15d403487088b3b) (w 0xc9c25a89170ba6 0x9dc33d867d0b56 0xe2c49c82010782 0x230464e834c80d3)))) (q (q (q (w 0x2ac43ea8a8b1cfe 0x245c2af878114ba 0x1204269806917b2 0x13c447389390a66) (w 0x2252034c9410716 0x147c5ec89170096 0x1a448486fb097e 0x25041c588031272)) (q (w 0xe2c2e7867880d3 0x1b5c02f85a484ef 0x2dc33d83af1572 0x82c73f8383032e) (w 0x427c15380b91fea 0x17e1c586871272 0x9dc02f8b310ff1 0x24e429984810b3a))) (q (q (w 0x13c440e88e71282 0x1e9a13bc6b906a6 0xebc21482ad207a 0x9dc48486fb097e) (w 0xe2c03483530d72 0x24e449688cd078a 0x1a64a089231006 0x9de47c8d651151)) (q (w 0x10dc73f85d3048d 0x1a1c7448dad0cee 0xe0e37d838b097e 0x2340a483011da1) (w 0x24241c18276878b 0x1a427984d709b2 0x25044918803103a 0x129c48b406989e2))))))) (q (q (q (q (q (q (w 0xe4425f83ff0096 0x9de47c892d1b92 0x404c48b82d10ff1 0x24e444a8dad0096) (w 0x13a2168c8e7011a 0x110c46044298096 0x1b9c3b7861b0306 0x1a1c25d896d1cd6)) (q (w 0x6a221ca5d0722 0x189430d86e70cea 0x22a434380ef0886 0x14f454f83910a32) (w 0x24e448484d30902 0x248c40188e71282 0x10a44f0401b80d2 0x9dc81f8a9f01de))) (q (q (w 0x250449c801b0df6 0x22a403489231006 0x2094401401b903a 0x1dbc2e7401b8036) (w 0x245a13bc38b073e 0xf044678bd907ae 0xf8433b80a31516 0x110c312861b0dce)) (q (w 0x134c54f80ef1562 0x25041c586871272 0x15cc48b44298a32 0x147c7ae8bd90cea) (w 0x10a437d879109fa 0x25041c589231272 0x2ad43dc44298a32 0x1a1c02f86250c36)))) (q (q (q (w 0x24e448487350716 0xd4c28c881d1282 0x12c34e880080bf 0x1bec25f8dc91eba) (w 0x24e428c842900be 0x12e4a0838b1246 0xb4202fc25d1271 0x13f425f851f2022)) (q (w 0x17c48486fb0f22 0x25041c5881d11ce 0x200c00d89230096 0x13d4402401b80d2) (w 0x514201404b8a36 0x23e41f1872913c6 0x12c41188e70902 0x239c47c892d119a))) (q (q (w 0x4841f190868097 0x6c473881d1152 0x250448486fb11f2 0x200c00d88a90096) (w 0x48436d881d1272 0x6c40e88a911f2 0x34c06b80348097 0x2a420a80bf0b26)) (q (w 0xe2c0af82350222 0x102402fca5d0d12 0x24e447383e30b02 0x37ea034c8f90a32) (w 0x2e7c21b80d3869a 0x8d405687d50342 0x14bc80c874b0c4a 0x297436d805f022e))))) (q (q (q (q (w 0x134c2c089411562 0x1a440e89090ad2 0x17e4a0881d09a6 0x17c034c689024d) (w 0x6e02589410036 0x1c5a025c30117c5 0x6c4a0805f8df2 0x2b638787168037)) (q (w 0xaa206bc76f0751 0x11ac1c941278cf6 0xe2416f878b02c6 0x1c60cc807082bf) (w 0x185410389611695 0x80411941a18ede 0xd361eb80a285a3 0xace2858a5d0565))) (q (q (w 0x1a241ce8e850661 0xd8c1d643938dee 0x1bbc4d883910582 0x102649f894106c7) (w 0x26441c887d70759 0xb9463e89231282 0x2502204c409127e 0x24fc20488a90742)) (q (w 0x564868815a8743 0x1f8c160876e82b3 0x1026388815b8e9e 0x5e40b8835104bd) (w 0x19b433d87950c42 0x2c45de84511182 0xf5c0248809015e 0x842024ca5d03a2)))) (q (q (q (w 0x12448b85bb1e02 0x41c0a8900f0262 0x12649c86b10036 0x23e41f184811589) (w 0x24e4491804911ce 0xb040fe82748093 0x5c6166825e815f 0x6140b180af01ae)) (q (w 0x19cc15440af8722 0x97a0bcc6871cd6 0x173c166895f156a 0x6540bc876f01ae) (w 0x41c0a88131015e 0x1a1c1c8801b0a32 0x4b438a41319282 0x124098801b013e))) (q (q (w 0xe844a083910a32 0xcac33b8fb08093 0x12434480e30266 0x6c4a085190722) (w 0x4543038a128093 0x248a08ac6390c6e 0x4b647c88e712b6 0x1dbc0588af31181)) (q (w 0x2bc807803d02fa 0x262409380ec815f 0x12a439c81610ede 0x29740578151013e) (w 0x13c400d81070d0e 0x239c49c812d04ba 0x2552024c0491282 0x1ce425c817d06d6)))))) (q (q (q (q (q (w 0x2502057c1610952 0x124076c2db1a72 0x49e1e9913a8093 0x1a1c096c6d10dcd) (w 0x3254859876e8263 0x248c031830c830b 0x29471740638036 0x1dbc5a8825e832b)) (q (w 0x12e4123867d1cd6 0x186c09841d18722 0xa040e884f10c4a 0x41c0a8900f07ae) (w 0x24e45ec89170abe 0x250400d839100c6 0x97c13981828263 0x28ec0bc876f01ae))) (q (q (w 0xe44221814f032e 0x186c0964211820e 0xe4410884f10c4a 0x18c098812d8d0e) (w 0x25041c8801b0a32 0x403a123c3a10092 0x54480c8d890162 0x2c600d89410262)) (q (w 0xe4400d812d00c5 0x49c48b41319282 0x4c480c88f917b2 0x97427881070162) (w 0x24e4473801b048e 0x2c61d080491282 0x49e28c89691281 0x248c37c8f970619)))) (q (q (q (w 0x6c28c81271282 0x4c66068922824f 0x34e436d87b31245 0x12405881271282) (w 0x2c61b1893e8093 0x1ce4093c09f02a1 0x6c1b78515020e 0x91e024893f022e)) (q (w 0x9d635885330811 0x64c0b0809f1e05 0x9d41c8801b0a32 0x27c05080ae84eb) (w 0x6c278810702a2 0x239c13a825c8503 0x45c12389390502 0xf0a076c0ed0092))) (q (q (w 0x2efa123c0950136 0x9d637788432226 0x4262154cb4d1245 0x59c64e430d8986) (w 0x6c4546857b0faa 0x16dc71c83e11422 0x59e49c8bd9122e 0x245c1b083b51805)) (q (w 0xe4413a89b1075a 0x12408b89411322 0x24fc49c88e701da 0xaec502803e8657) (w 0x12a412387f90936 0x84480c83d30972 0x1bc6b889230abe 0x45c278810702a2))))) (q (q (q (q (w 0x6c47384810a66 0x23e449c8bd9122e 0x2e405b8166807f 0xc340c981970ff2) (w 0x239c08b825d0a32 0x9720b3c8f91272 0x54409682118a32 0x239c08b8167020e)) (q (w 0xfc1c8801b1272 0xcac07680491282 0x4b63888184807f 0x59e35885330036) (w 0x12e4374803b0a8d 0xe2c278810702a2 0x3ec20c2c9950cfa 0x91e49c88e70422))) (q (q (w 0x54401d83a50971 0x91c10587d50216 0x1a244c980f7014a 0x265433e86770716) (w 0xfc4548167030a 0x12408b801b0656 0x248c18c81928077 0x1dc43c587b3068a)) (q (w 0x250437c8d390722 0xfe47c88e7022e 0x1b847ad85190261 0x1a241c5867703ca) (w 0x250437c89951326 0x239c01d803f1152 0x3b4024811711f2 0xfe1298f1e8077)))) (q (q (q (w 0x12605587cd0751 0x17843c540a585be 0x4cc19383a905be 0x45c03140ed8712) (w 0x40642ff89f704ea 0x304435280b10722 0xec1a98991184a 0x309469e8941127e)) (q (w 0xec1a9893f1322 0x434c14040b19282 0x6c01d835309e2 0x1b9c1918d208217) (w 0x26bc08582111476 0xb343a9825f02c6 0xe441d485cf0582 0xec4a088e706a6))) (q (q (w 0x176a085c9390036 0x742098c08b0576 0x59e0c1827312aa 0x59c281861b0261) (w 0xed448b855f020e 0xea449c84810ff2 0xe44031868706a6 0x42c473801b0076)) (q (w 0xda031c9410a32 0x28ec03080cf1d22 0xe441d487b90b26 0x239c1868062806f) (w 0xdc3fc810b1272 0xd4c4a0851911f2 0x18e201bc01b0076 0xec058825d0d72)))))))) (q (q (q (q (q (q (w 0xdc49c88e70902 0xd4c1c883a9055a 0x1f0201bc03b1282 0x14641c8817f135e) (w 0x314c3d982a880c3 0x16f43f088a900c2 0x239c4a080370df2 0xde01d835311f2)) (q (w 0x314c69e85030e99 0xbf2030c1070077 0x16bc100832d05ee 0x3ec0df40638d16) (w 0x4cc55881268163 0x58402840cf820e 0x6c2678df281f7 0x562085c0371212))) (q (q (w 0x6c267850b15fa 0x6c80780371212 0x14ac1c9401b8216 0x132c08b86ec806f) (w 0x19dc7ae8cdf08d2 0xf8c3408011225e 0x2082085c38b0dea 0x26440f41318132)) (q (w 0x59e04c881282b3 0x1c0a0bfc1d9101d 0x45c4dc852b0722 0x64e04c881a830b) (w 0x56a0dfc77311f5 0x26140ad41d18e02 0x1c0414d41d98036 0x44492836f0a2a)))) (q (q (q (w 0x44dc36442118036 0x16e434a424791d6 0x19ac123838704e7 0x14543808b5d1ac2) (w 0x23a2123c01106de 0x6fc12382610482 0x766108801b03b2 0x7640ac8d610261)) (q (w 0x1ad413941598036 0x19ac0e89137114e 0x24ec28a870116ba 0x56449088e50326) (w 0x56600d81bf0022 0x1abc05d843d0555 0xa0c690825f0586 0x55205dc1d70172))) (q (q (w 0x1bd40ad4193872a 0x75e00d88fd03a3 0x2e3406b82cd0d05 0x7fc43f41d98712) (w 0xe8a0ffcab100a2 0x84616c871b0596 0x7fa123c71b03fd 0x56a108cab10422)) (q (w 0xe341654261835a 0xb6411982310d22 0x9ce37a80390ffa 0xb2c1ec85d300b1) (w 0x1a442d48097013a 0x144c16c82330462 0x1bd413980390ffa 0xc7c0f2904102b6))))) (q (q (q (q (w 0x23aa02cc12107c6 0x120402c409783a2 0x6c13082e5012e 0x41043fe405983ae) (w 0x6c0bd88ad0422 0x98404b837f07c6 0x1640eb85190036 0x164240809680b3)) (q (w 0x8443fe40598036 0x56c37a809d915a 0x1640d389ef0332 0x25c00d81d704c2) (w 0x13bc0ad40598036 0x14202cc01b00b2 0x74449e40978272 0x1ef202cc0590036))) (q (q (w 0x6c47e81a78dea 0x236424085410a32 0x1fb436987ba83af 0x75e00d81d70332) (w 0x146449381ad0f79 0x98624085410022 0x6643f981ad0f75 0x6c00888df04c2)) (q (w 0x5ee1c4817a835b 0x69a130ceef1131 0x90447582738a32 0x3e46278fae84eb) (w 0x1faa07cd15d095e 0x1bd407c81990f76 0x3ef207cc8e111d6 0x3cac262915d095e)))) (q (q (q (w 0x1fac36681991482 0x3e489a88990fb6 0x22bc47088eb0dea 0x104a07cc2750482) (w 0x19246c583e909ba 0x83a13ac8af11c2 0xbd43a583290272 0xe243dc83a904ae)) (q (w 0x984107c0110d0a 0x90413a81990fd6 0xd0212bc0f906a6 0x19243ed89a50d9a) (w 0x362c26288eb0dea 0x44d444c88af11c2 0x66410787ea84c3 0x95c89a889904c2))) (q (q (w 0x3e41a9835506ae 0x56400d81ad0482 0x1fba07cc05903ae 0xf8c27787db15e2) (w 0x236c89b889d011a 0x3e447680111202 0x410207cc0590036 0x1bd43ed87f70d9a)) (q (w 0x239489a88a7127a 0x24845af80111242 0x241c47b801b0022 0x4c202cc05901f2) (w 0x16428c801b034e 0x69e0e8882081f3 0x6b602c801b09a2 0x30ec1e38de5096d)))))) (q (q (q (q (q (w 0x41c2bb81670ab6 0xa1c14f81a70262 0x1640ac817f0036 0x27e207cc1ad01f2) (w 0x43640d741679c72 0x32742e9808702fa 0x6243b78625002e 0x1a6c1d6852f0272)) (q (w 0x2d344038ab102f6 0x9cc37a8a5d0722 0x21e00888151042 0x21c403810b1025) (w 0x20544108273169a 0x1640bf880d0022 0x6c04c801b01f2 0x41c7478192810f))) (q (q (w 0x164043801b1036 0x40c07d81908133 0x14bc3668819017e 0x152403780171ae2) (w 0x24f408b891502a6 0x41c1728c7d190e 0x229a07cc8e51036 0x248404c80f91762)) (q (w 0x68c2fb817f0022 0x21c747881b020e 0x364a02cc0590036 0x164285801b099a) (w 0x164386815a810f 0x195c00d40998036 0x3bc1e289e281f3 0x154424984e9173a)))) (q (q (q (w 0x243c09080870a4a 0x3e448e88df094e 0x1c342ab809902b2 0x6c266850b0022) (w 0x26407c8eef00b2 0x2666c188ac810f 0x21c00d80591966 0x3e66c18130810f)) (q (w 0x16602c801b010e 0x3eba043c6810cfd 0x3ee27a85371a36 0x40e5f183010d81) (w 0x6e00d851700b1 0x127202ccf4302e9 0x163a085c1170a32 0x19443c141538522))) (q (q (w 0x64a0acc5050c2e 0x7bc606415b820e 0x5ee29a8e7c82eb 0x2a4418f80571b89) (w 0x1d943c4871917de 0x5f618b80e70dfa 0x3aa20bfc06d11f9 0x10220c4c22914a6)) (q (w 0xaf40a641918d62 0x100a0c9c3070362 0x6b61f381a780ee 0x5fe00d817f1285) (w 0x64600d868d0322 0xb6419682e30325 0x51c7ab87ef022e 0x39fa0c9c2010d16))))) (q (w 0x34ec51141af8cfa 0x28ac04686e513de 0x1ff4766824e83a3 0x1c443a787bb055a) (w 0x234346817f0d62 0x5fe240801b0322 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2535563670040953260794049395326994),(3,10847144930335655264275),(4,548888),(5,423386197419933721),(6,123709555359796),(7,15033639008),(8,2040039),(9,10268360759),(10,77077913330975870750433333),(11,14631420108),(12,77077913371508267396014120),(13,983093),(14,1153061708514517182),(15,170159960895238071322612569790245251678228),(16,140753663434905),(17,8892362071208375910540),(19,4169401049958079438853),(22,328791911534084101),(26,936845489248256133),(27,140203907621047),(28,2080933),(29,140203907317908),(30,120958896783493),(31,37480869849639707835056174),(32,564565947656961967170058854542),(33,20771479608894108680445437068150382616),(34,100615582785669),(35,1548340),(36,846777347071942797),(37,37782916814591226966089749),(39,120406456533124),(40,9798992004),(42,170159960956097681952439294917797862539304),(44,2028456383997481747951180197199876),(45,1035927976162017302),(47,2089201),(48,140203907317913),(49,72846303851786316103983144),(50,77077544414123640489361580),(52,140203840512183),(53,77077913371533558714646569),(54,16979533911),(56,436862909226819591),(57,508954591547760647),(58,391835709717291015),(60,16711024712),(62,100615582384214),(66,1148520721599004838),(67,140204444524584),(71,255041945181172799619350069264),(72,1460464725499939339041032682676230),(73,170159960956085298319920597222561553915929),(75,100615448576132),(76,136904298643510),(78,1144046250371645456),(79,689131016530862120),(80,84122371432488),(81,138003206406292),(82,1085470876571410573),(83,684622468900487209),(86,1974497),(87,120956212371600),(88,10268876934),(89,30528587021051370249035817),(90,170161456479579711333135274096672410976281),(91,1148531717184864401),(93,42374010698613310876077665859977404456),(96,77380144826435016448147509),(97,12013690932),(99,65591236260552650184065161),(102,247725470450524196),(103,100615582031912),(105,77076990917218140446572694),(106,42540468473847281733835766497355702293),(107,12752126126),(109,144296839352550129878872963197983881764889),(111,10256777027746147770374),(112,110016861775403971802210345),(113,1148544910854660136),(114,103364227653772),(115,1491011),(116,47834259382294),(117,2535563674272599466825920662478873),(118,132503769112729),(122,36264903326673181010104816835183760598399377932292),(123,140200014717075),(124,16711950360),(125,170158797820741759521592808424928622878724),(126,10000425012),(127,1220742),(128,119989688017884433942257673),(129,4612172462718655569941),(130,17113677910),(132,3910984493443620110358),(133,631406850763983922251910406167),(134,1253428),(135,990895284060987444),(137,20771479608897131142581946926458388519),(138,170159960956100154507344685960306933383216),(140,32038784970290135944077331),(142,1563332546365848217938674261999948561886745321763139551257),(147,5645379307872887152680),(148,508966138433626185),(150,76776087821566766224957593),(152,17047691288),(155,100615448461398),(169,499956190064197679),(170,972861642218315816),(171,140754602909879),(172,633902378027490735708811419831),(173,118757523890216),(175,1108018011766661270),(179,8855513642150263242775),(180,3800475183379724541977),(181,68177841971287),(182,1040457421293019176),(184,102266461077544),(186,3800452665382795550727),(187,72544330867513709645316279),(188,1148544913472086159),(189,17614299425299583524083711711071748162),(190,2676225552888813360780512205465795027443793924),(191,628946083770800362510222794777),(192,120960239263889),(194,9445881515601102118935),(195,9334737104521325355032),(196,34155954870281758073856047),(197,4612235519709502054408),(199,855768601663250567),(201,38386002091155735095855672297380847636),(202,5172633493306767141534557029925007),(207,923334690366087208),(208,1085495069048807607),(209,14698610836),(210,68723436593172),(211,360328107061878791),(212,118430394334162628607013271436267014504466),(213,238718269719232517),(214,463914746983424007),(215,1040447525151498375),(218,16948995721480942823127809714049687558),(221,563005483926495240),(223,16711123030),(225,10773348923201055662084),(226,563012081197359145),(227,95118829191208),(228,9408879909722786045992),(229,71335072812822378862182440),(230,4169324483266855952406),(231,125905154768936),(232,307043285808325054374374277145),(233,7969660041314437996604),(234,125905692565556),(236,1108007566405976104),(237,15100993689),(238,436896997912944648),(239,1026915284114505769),(240,15101100185),(241,1148544910854635560),(250,262460819745340580137078677510),(251,563009333156831302),(252,391851654649405462),(253,100617059360808),(254,127005338427432),(255,12282003496),(256,127005875298344),(257,127004801294376),(260,29140346839060),(262,562980193548214313),(264,131953677443112),(265,9150616447001911697425),(271,5192762377188385774340287842426901),(272,2535581007550097924652413114195976),(274,2535578531065519451496867065626632),(275,215426351327753424556846628868),(276,61026586763311),(277,4575346525265165926444),(278,77380660758732454326886425),(279,37782732261570551944241191),(280,792724804889280552),(281,1044931881714614312),(282,119861264629893),(283,1044926384022028328),(284,1117024664621449257),(285,1044931881580167208),(286,633902375702822596479354740761),(287,2535578529251724983796537707946037),(289,140754602557501),(291,120958561165352),(293,1806001728584532012),(294,9372026980363983577128),(296,563017027187785773),(297,62127776178221),(298,68726725288027),(300,56630687752199),(301,12839496884085584511052),(302,508960090515800137),(303,12483674284),(306,53882311630898),(307,62129789599789),(309,490925348289355796),(310,55529901105197),(311,1121531562515169320),(312,102815344263220),(315,1148544910854594600),(317,70126147164355527891656745),(318,77380661380305078803701813),(319,40878588658345834333469803795362250777),(323,16710696984),(325,766332336755259663265279925601538223272820721115522531332),(327,30239925592079),(329,30240126828564),(330,37936842579973),(332,1135007721545826428),(334,1843353),(335,16710942744),(336,3209981193195998093317),(337,17114832982),(338,3800358072196287201305),(339,990895281846403185),(345,140203907621086),(346,144296838845400745107508655620808259977220),(348,8560320682279046381620),(351,33853833920188962826453008),(352,11879702568),(354,18777414486423941722101818540110790662),(355,104466222538897),(356,68726724984883),(357,1080944184649654312),(358,11879686184),(359,932340240353394728),(360,8560329682332280979496),(362,140203907317800),(364,11879456808),(365,16174686248),(366,2089185),(368,1031422182813761588),(371,170161456479579709217441302789828714741826),(373,3910957466897650860054),(374,26296830048979516374818820),(375,12282388532),(376,12550823988),(377,97867541938228),(380,2535563670041617366103649683841049),(381,1062975421308510260),(389,1220660),(391,103366039601204),(392,1031445275443667077),(393,846774597487591476),(394,554634920996334345693578993681),(398,77380660758732454326886441),(402,7969817682696907923569),(403,104465886920854),(407,391851654649405465),(408,9408947495606456778942),(410,307041169856022777004009472032),(411,14942313103653039841350),(412,441397847553171511),(413,262473514794756239832709087236),(414,18777495630917637206067979594068467732),(415,170158797780117511030789220672765228630020),(416,508963388110790697),(417,2072628),(419,103366375276596),(420,8275485590898055752009130818682912),(421,67625804152854),(422,1130529415048102021),(423,2453375994580883835136789048950323091691741206),(428,2535563661880814667870792604524569),(429,1301576577401798660),(430,1107986123714625588),(434,1153025969822507060),(435,1393950400152047917457832493078084165705179160),(436,16980090932),(438,1148557008704036904),(440,124805576818740),(441,328784215422476295),(442,999903583162998919),(443,463926291520200745),(445,68726724976693),(447,1564726),(448,9297843639466133823521),(449,9408920468511134548151),(450,1564844),(454,14765719699),(459,140200350507184),(460,1010191112391524742975638306882),(461,1148539963052310673),(463,1148544910317723688),(465,995392284404023429),(467,274854727395639739822861770758),(469,77380661420849018443350188),(475,32039854985043498058162180),(477,1026941675413930036),(479,33853944789819433645621292),(480,1148544910854864936),(485,3800461672582050406425),(487,5608458784931886932001),(488,1459221259950268420),(490,463909248687333417),(496,1148548762098712766),(501,170161456479579710728414046813134543822889),(503,807160482324201356930176049158),(504,982955222011022847953982242820),(506,125358822285364),(507,32039744228006315988189209),(508,2535578530158825217407878577963033),(509,713082782474034403370640539657),(511,9408879932815751757864),(521,15053020595190753755202),(523,1040435979809374248),(524,2832521347842405230122630883589320923741888534),(525,508946893221715985),(526,4612140933120600080404),(527,1182071540700742933386846134506686009601073177),(528,56631426015279),(529,120406322233476),(530,17181057076),(531,8855504629448483774586),(534,8117504253866919731332),(540,8523251549349388402833),(541,684615321202122776),(543,277331515718263861816842534956),(544,279806488364478540259912941590),(546,77078245480485828571938902),(547,8032143722211948383705734410944544),(548,17614319648279299138864498670638931988),(549,10268893316),(551,56630687965263),(553,170158797699039872445431060293658591100953),(554,2535581007550097924652413114236969),(555,1148539960636350516),(557,56629546852399),(558,140742320619536),(559,135800693096500),(560,1148544913941913640),(561,631416522429119541329473060934),(562,120956615032884),(563,4169324478868675223593),(566,170159960956100156623223079657046567886873),(569,53332421566486),(571,68727664648261),(575,563003284902903825),(578,623991299749632836744430034969),(584,9445881518899704086700),(585,123709689569425),(586,1085488470233849991),(587,97927603583770076715204657),(588,423386198628032519),(591,18611281279268183292964788331954249732),(594,8449599685440142737517),(597,8744788131264694026292),(598,5963711797206095015914076960366596),(600,125906027847732),(610,508963389251969103),(621,17181311039),(623,28412966742138079974432772),(624,140204243165363),(626,20771337624602265603480650424774991897),(627,2535556242401123408411066957504534),(629,20771479608897131142536899933054959641),(630,138546787590196),(636,18611443511307611374461214762048102418),(637,144296839291685567187284862469377897078809),(638,9445881510652964102334),(639,11419241678048069227707105895907836016573307756569),(640,138546787024920),(641,1810638),(644,2072801),(646,2292164854299797605025054921654297),(647,436896997912944672),(648,255045269985431162929767718921),(651,2040049),(655,1148544913673478184),(657,376371555339239573461573763089),(659,119860593524789),(662,140203907670245),(674,19949194669693524028571654),(675,631421962853593767535382151300),(676,125908578574484),(677,391853303446970375),(678,8560320693825529217076),(679,1013430876934627473),(681,69518842933483376707182616),(682,1044931881579380775),(686,20771337584975489112424852646787170308),(689,504463087085592613),(690,4169401060405856100425),(693,436899747228942415),(694,112712559526033),(695,990895831602266248),(696,14698381460),(705,34088551882759),(706,5172623572861417281628490418487336),(707,1148518520562180136),(710,7181492262),(712,127558717841460),(713,122057670140046),(714,563017579560869933),(715,17114734775),(716,20771479601469491128248604711125991468),(717,140753663148072),(719,140754602303540),(720,17114603560),(721,40878446518034855551489566645005393952),(724,136904835899432),(726,8523427194133372395670),(727,132506789404712),(728,1148530067917381655),(729,609138438975003871652071530521),(730,132506789388328),(731,1117024664621465641),(732,1080992019110461481),(734,17114734632),(735,9408821374473576038545),(736,1148530067917422737),(737,1393950400152230481427185880781303902055464984),(738,391835709247488007),(739,4612194980714175127593),(743,104466222293032),(744,1393950400152372473154830217616619176005500953),(745,16107348102),(746,1012666085185398941849200246788),(750,477416199010238508),(754,37783101304554910135001134),(755,13429734148748914294828),(756,123615875086319827846070289),(757,4169428084751191056391),(758,1393950400152372492954616516443212959979872260),(760,125351506649129),(761,1085481871016599694),(762,1343540),(763,15033171992),(764,12282282137),(765,2427566483159394510532037649158625337444080081986612412420),(766,562979093499682836),(768,1153045214430617745),(769,631425591254555267487008948396),(774,1648379043718479918),(775,34156065397617215192506404),(777,1085498917339742412),(780,463918595274096659),(784,1148555360443424943),(785,68725651234869),(786,16107937998),(787,2029380561430907093001),(791,96114214782272946057945134),(794,2213857015964998377511),(797,4169441586203553407022),(798,113812205691030),(799,76171477301769266433286193),(800,309521885969967424344926076974),(801,18777536203173250342847116476131328041),(802,797199263834316873),(803,37480611392546948035944470),(804,563012082338471968),(805,100059182432280),(806,1148556456263385142),(807,4990044759104865115717044688723976),(810,16980385878),(812,17614360195764928077464281604348329988),(813,125351036878872),(820,37480611401553047779131412),(831,1148554810687791144),(839,463918595744276548),(841,17046872088),(844,1080984871345209478),(849,563000534513369133),(851,119988322846223092274110468),(852,3210062261837581516825),(853,166646381895917574),(865,131948576776265),(866,20771337592410081520240225495651041300),(867,119989097659022580941733892),(869,238718270792998917),(870,131951059804241),(871,549493036447866899),(874,8855085727059414687776),(876,7969556451925133008937),(878,15089733919008555704326),(881,1153061708313116862),(882,548905),(885,123707339964488),(888,103915861745684),(889,1974358),(894,16107004001),(895,7181492294),(898,1459221259950268453),(899,139100435718198),(905,1751936540138848260),(907,2097393),(908,1787965337157812228),(910,1823994134176776196),(911,1842008532686258180),(912,824242854582845526),(913,16175079607),(914,689131017068421206),(915,11678351515),(917,3252501),(918,122106119953543011462660140),(919,1085494519158726809),(921,3252503),(923,1499188),(924,14765490323),(926,14610384314609596538926),(930,3318049),(931,3350817),(934,132505916547220),(937,140204578291884),(938,3186983),(940,3252519),(941,279806489139381418888288976900),(942,277331515718223329419927584784),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(950,139103656943718),(951,1548462),(954,9445881516150925017260),(955,9335133490566693093524),(958,477416199211565100),(959,139103254290528),(960,125908847100037),(962,12483698833),(963,3219781),(964,3252549),(965,16174760113),(966,3318085),(969,3252551),(970,124809335308436),(971,14942340130748496445506),(972,218259904036963),(973,14610298737421724516418),(974,224307217989731),(975,216060880781411),(977,139103522725988),(978,138001326964788),(979,32040076413534073967444034),(981,1824010631885045836),(984,508929300297293832),(986,3187055),(987,16980517047),(991,77077544414117043620905126),(995,14499438108649850052614),(998,12819292332),(999,17614035677211874039828804271960432660),(1000,72846340961463739788607638),(1004,999899734134145169),(1005,17181368465),(1007,1040435979809554582),(1008,17181843639),(1011,932341889620869256),(1012,21194327443423477171087729953128370748338265727013),(1018,981903479848599731),(1023,8296218610373591283919408542720016),(1026,10323037385190368817101043867524807974871722532889),(1028,138554573168781),(1029,1148544913673797672),(1036,972861642084851847),(1041,37782842964547494511812633),(1044,2150158270771006118239077379776518),(1050,1135039063399309484),(1051,1148544910854865071),(1052,26296424220595049344319492),(1055,5839020087),(1059,17114800360),(1061,108097937136992260),(1067,2028404386586195586886435954958342),(1079,2213857015963320467462),(1081,13429734148748914237484),(1084,8412152194057900466201),(1086,486444288650321940),(1087,12282282119),(1088,1148539962515472529),(1093,88859811120683203371794438),(1114,454900949786730537),(1117,508963389318750249),(1128,16912310332),(1137,215508507377710),(1154,123616428434603792144596998),(1175,14647106643980540108804),(1179,262474118076966323544475885574),(1186,463922444504809545),(1187,436896998114320454),(1188,463924093772251215),(1191,508929300431577105),(1197,463922444504735766),(1202,436889297707253777),(1205,51682885394454),(1206,138003475005588),(1207,277330609134629154882717171756),(1208,34088551882774),(1210,84122774044758),(1215,60480052568134),(1219,32040039506532928642973762),(1226,140200014921878),(1228,8275532637455916043283586448203842),(1232,16712130646),(1234,262470492037476332793191841836),(1235,328793011515498503),(1241,26391030702085),(1242,1148522370866495638),(1243,139650258886788),(1245,1031414484353220741),(1248,139102718148756),(1257,1153061707440652496),(1259,1010196855158174857030407831584),(1265,32989040254996),(1266,121504424476732),(1268,454896551270432809),(1270,4612140932571314167849),(1271,508960090515644448),(1274,34088551882790),(1281,454892702644117542),(1287,563012082606932016),(1288,32989040255012),(1290,563012082606768164),(1297,508960090381426720),(1300,508960089106333704),(1301,4169401049959085973529),(1302,360328107062009881),(1304,30240126844950),(1310,4169450601101000327247),(1311,1080989263283986504),(1313,328801260268757017),(1320,508960089106333764),(1321,56628540219439),(1322,1040423327975784488),(1326,2089179),(1337,391858252256043033),(1338,103364428988509),(1343,9371981865191194566681),(1345,247727118711201797),(1347,1049457474527338644),(1349,9408879933364500881543),(1350,1044961022799282309),(1354,2474706541639984282934696663859250),(1356,623994319924237955880337088537),(1359,563000534983155732),(1364,328785314934104084),(1367,1148550411634647246),(1368,1499283),(1369,490926998093725742),(1372,72543814246061062355009672),(1373,936832844864536709),(1374,84122572750871),(1375,3800421132488487018521),(1380,563017031214342189),(1381,391853304252145685),(1382,68726255132717),(1388,328789163828887577),(1397,495452589698629654),(1402,1085481871150817416),(1403,2150190453584401461496005454520324),(1407,79167588868105),(1413,454893802491289620),(1419,563003284903239712),(1422,118760409899029),(1425,140752589643992),(1427,563017031214735420),(1438,508946894631018513),(1446,3800452665382795665449),(1455,131948912369735),(1457,9187590977951182954521),(1458,14698053772),(1467,4612194980714175078420),(1470,495452589698654246),(1473,8449626720234194182292),(1477,5172633493306766826251792895574064),(1483,463926292795432998),(1485,9298239956233342033961),(1488,1080943080238358569),(1489,8855464055267173736489),(1492,563012082606710829),(1513,30830818381368988665061396),(1516,4612194980714644938793),(1517,105015373389846),(1521,563009333827960868),(1522,508960089106317320),(1524,2150190453584585897409895756611588),(1531,508967237811183693),(1534,1787970838340345860),(1535,123314603001751481291939888),(1539,47832917008403),(1542,463922444504735782),(1549,463924642386993193),(1556,391843407506776071),(1564,454892702778163205),(1565,563012082607079492),(1567,4612172457768168833068),(1568,76171477301769266433286320),(1574,8389484636),(1577,140203907317936),(1578,486444287844851717),(1579,2271892346101135253292025345753104),(1588,360328106927792153),(1589,463893304023654407),(1590,68725651152941),(1591,68723436593188),(1592,56631425687559),(1593,56631627227183),(1595,463924644064911433),(1597,55531578957860),(1600,17247993968),(1602,9408911456361728368806),(1604,563009333827764284),(1614,125908712800453),(1617,20771378196848810874185394762438721602),(1618,139649855914000),(1627,463922444504342535),(1630,88859848194340626935234600),(1633,9408965512752000385158),(1641,29139474259987),(1645,68726725247067),(1656,563005485335814217),(1659,52232104517700),(1661,463924093235306564),(1663,144296838723706290810476723457673614475268),(1664,56631426162767),(1666,1148555359906676919),(1667,1010196854899879905402200621122),(1668,3468379712220525805572),(1671,14966907031),(1672,47833453633555),(1677,51682885181459),(1679,77078097798420454123036742),(1685,508966138030718993),(1687,508963389319012425),(1689,463918595274121235),(1694,17114734799),(1696,140202699489376),(1700,1085497268072390820),(1703,84122707042437),(1709,1148541614937571536),(1712,2089213),(1716,17614177713508382658974751463701684228),(1717,140753394712749),(1719,138003475005509),(1723,33539064520742),(1730,508946894765105169),(1735,495452590436966473),(1738,9076870068535266394247),(1744,62128917127235),(1746,66496380738436621734060102),(1747,71939646596761006392098838),(1749,5839020054),(1751,1013429776952729672),(1757,140754603065569),(1759,56629546967087),(1760,391843405828882440),(1762,11953940559863398596612),(1766,623990693146671014605163405329),(1768,6308945987),(1779,1135039063399170237),(1784,9297848144166682435708),(1787,91816133935174),(1790,1153045214564941905),(1803,88859848212345678522023942),(1805,4612235519709502054470),(1810,11953940563712092479558),(1813,170161456337575601869779096912309474443270),(1814,554003234219024457),(1817,563017029805056045),(1822,391858251249369095),(1826,32040076422541273222185026),(1829,463918595878494230),(1831,563012082607030308),(1839,47832447107091),(1841,1648378493358686247),(1845,1148555359436914863),(1846,12752224305),(1847,1153061699789250623),(1854,17614299425299583302691257629165535298),(1855,1040435979809603719),(1856,463904850170945558),(1859,62127776063527),(1860,140204511772897),(1862,3726571094802340061209),(1865,252559716987521837668862312452),(1866,262463237744553761983627837444),(1872,1134986279256858705),(1874,178283314408939000453610389508),(1876,508967237542551600),(1880,60480052158502),(1883,14610330271413866733609),(1887,119687567288493311217205314),(1890,9076870067985173766183),(1893,391847256133115929),(1896,328789163828871193),(1898,391843405828792327),(1903,3210062261837581459476),(1904,309519165997544756919495245870),(1905,463904850171043881),(1907,463901001746030614),(1910,463901001410486280),(1912,8275532635339816171544027934752785),(1913,91812912341014),(1927,4612194981816908029993),(1928,34155954870293305093595161),(1931,495452590168531017),(1933,262474118076930293647676858374),(1934,463922444504735795),(1938,68726725247027),(1939,17181368496),(1940,1031448572636012581),(1948,32040076255883895471611920),(1950,562979093835259945),(1951,16980590828),(1953,15089828501747556081668),(1958,1144040755028369479),(1959,68726725271643),(1962,91818415226921),(1966,1153061709118423223),(1968,436889300727177233),(1971,100615582810248),(1973,1992356458997481521156),(1975,110620881945344068062658601),(1983,727939572700690847966047551493),(1986,141304357847136),(1994,980482667179396270340092207128),(2002,495452587550908438),(2003,88859848212345678522023959),(2005,563000534983155748),(2006,563012082606833700),(2007,262474421489161483201370275844),(2010,140200014921751),(2015,423386197420032007),(2018,118478530806414892184436742),(2020,1130507972356915350),(2036,62127776047141),(2039,88255274419400942389723140),(2040,51132458672198),(2048,5111761501465224958596606862622853),(2058,391843406298685460),(2060,1148554259388268664),(2063,3431418694817707868166),(2068,2150175607069896720337864199553028),(2078,62129655373872),(2088,463924642386616327),(2098,824242854582845512),(2105,77380661150554418940813350),(2117,495452589698260999),(2118,1148540514217672758),(2121,436889300593090577),(2124,4169401049959085973521),(2125,2292174748450383325177172637827076),(2144,752156666665181192),(2145,51133398310982),(2146,140202699489352),(2149,9408965504507206820023),(2161,124807321936022),(2163,32947139726638968994381890),(2164,454896551404675113),(2179,116004785676310),(2188,116011228913830),(2191,3579060193706555678737),(2200,1076482913400971337),(2201,633902376145341804362129260566),(2203,3800421132487614603289),(2207,74957828498603293190463513),(2218,4169419077551936315397),(2222,238713322386694149),(2223,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64649d806d11ed 0x2084486817f1279 0xb140d481a682ff 0x484078831f039a) (w 0x23ec172850d17a6 0x12046d08d611156 0x69c1b6876c834f 0x5b448c41d78036)) (q (w 0xcd47f885a307b6 0x12046d08a230a1e 0x9dc1e7416d8402 0x75c49288fb02da) (w 0x1bf40bf81a70d12 0x35bc08e416d8036 0x226c4c3868719ee 0x2c5c37e8da111e2))) (q (q (w 0x13cc27889ef0a32 0x368440241a79446 0x288c27989ef162e 0x25942618f6083af) (w 0xb2c10180ba83df 0x1dbc05dc739054e 0x29740f787e5073e 0x134c0d381d71142)) (q (w 0x5fc346816d0dfa 0x288c27889ef0a32 0x175c0e541a78036 0x15435d80ab11de) (w 0x474351869d0ea6 0x1a1c6d085190a6e 0x1fb416c82e511e2 0x2ae202ac76f0332)))) (q (q (q (w 0xa2c16580b9089a 0x13d42798739054e 0x1dbc02a825d09e2 0x1fb4013839f05b2) (w 0x1bf46d088f11136 0x1a8c22040558332 0x1204172850d0242 0x297405d40b98c46)) (q (w 0x2ac07282ca8177 0x2dc3738753059e 0x1dbc05d86250c36 0x1f941c88687073e) (w 0x146429b80b91142 0x69c02a81990dfa 0x107a05cc17f02da 0x13cc27a8da11046))) (q (q (w 0x67c84640e584ba 0xe7c3b780bb054e 0x39445087e505b2 0x15405c825d09e2) (w 0x6640bf816d0dfa 0x4dc0694055834e 0x33dc11a8017078e 0x261c1008a5d089a)) (q (w 0x91c3f940b991e2 0x4e433e86988177 0x2ec069c1e30782 0x5fc26980b903de) (w 0x15437e8da10d1a 0x13cc27889ef162e 0x2e60b6801b1446 0x1dba05dc2110fe5))))) (q (q (q (q (w 0xf0433b85851cd6 0x146429b839d0d12 0x97427880d281cb 0x5fc26980bb01ca) (w 0x15400d84810d1a 0x190202ac0b90332 0x12641b9834b0a6e 0x3c41468e930352)) (q (w 0x484765831f01e6 0x1b5205cc2e517a6 0x134c13b80d309e2 0x229c00d817f0d1a) (w 0x66413b87f68177 0x24ec05c88a70176 0x232449488f700da 0x6c0bf80551242))) (q (q (w 0x2ee3b6892480ab 0x11cc31d863517fd 0x3b2c6e086dd063e 0x77417284670242) (w 0x1b9447d88ab0a96 0x3960468be50902 0x47600d806d0545 0x3bc30d80a31a09)) (q (w 0x130c1a781490c4a 0x1bf437285190a36 0x2345f283c71452 0x39fc05b87f4826f) (w 0x13c425d85d30272 0xe7452e813704ba 0x2ec08e88fb01ca 0x5fc26981d1079e)))) (q (q (q (w 0x2f941e386fd0d1a 0x39600d8055011a 0x1bf41ac811902f9 0x2c74311411985ca) (w 0x9c08c411d834a 0x46624081c508ce 0x1b9408c80931135 0x6bc2e941378dfa)) (q (w 0x28a0b6c4bb0966 0x186c5458d050ba6 0x157c0b686250a5e 0x24c47888ef073a) (w 0x1b6408e8137062e 0x134c5f283c701ca 0x234372868d02fe 0x24e00d80550dfa))) (q (q (w 0x1d422980f12051 0x1b948ae8aa9162e 0x188c21a823e80eb 0x48417c847306f6) (w 0x2340ee86e501d6 0x6dc48240e580ea 0x100c6b4841307ca 0x14dc29d84f509e6)) (q (w 0x1d404681dd0dca 0x28c865862481d7 0x130c0a480ef0976 0x14e46348403078e) (w 0x36209bc08d0a32 0x4e42c98035014e 0xe4429780b7017e 0x8d42168016806b)))))) (q (q (q (q (q (w 0x14f423880350a06 0x39445380eb026e 0x297403a81990fee 0x248447b806d1276) (w 0x134c02a86fd0126 0x15600d868d02fe 0xcd2049cd6111f5 0x36841f184c51fe2)) (q (w 0x5fc0498a230902 0x19a2053c0550dfa 0x36fc20182e5028a 0x1b41f188ab065e) (w 0xf3c108801b0126 0x1bf40bf8481014e 0x6c0c8801b00aa 0x199435c8856814f))) (q (q (w 0x34bc094826712fe 0x13cc4c383df0c0e 0x1bf458b89ef1446 0x1a9a06cc481035a) (w 0x188c35187650bba 0xc0442b40e585ca 0x17447f4801f0bda 0x9c07284f509e6)) (q (w 0x84444d82e50312 0x6b406c81990fda 0x1bf447b88b30902 0x111c0a1834a803f) (w 0x100c28d8101016a 0xf8c6d084811e22 0x108428e84f8816b 0x13940b4847315d6)))) (q (q (q (w 0x84445381211d96 0x3d8405a88c90fee 0x29c00f83e31a66 0x2a6200fc0550dfa) (w 0x6c049806d07c6 0xc095802c8127 0x13d4290825c8007 0x1e3c00183d10816)) (q (w 0x1d843b587310f5e 0xf7c1e3811d0232 0x1b642f58be50682 0x23dc2408a2b038a) (w 0x36a001c6fd011a 0x1d451684790a72 0x1b94049800307c6 0x134c02a86fd003e))) (q (q (w 0xe00d868d02fe 0x2f4c09089a70369 0x13c4025401f85ca 0x3bc25a85d903a6) (w 0xe2c0c9911911fe 0x6c3bf890b08c2 0x22dc00f889d0402 0x12e480890711da)) (q (w 0x11d423d84a11c89 0x6a42018a730996 0x3c40a28a31051a 0x1565e981211d96) (w 0x1874319876f1cd9 0x1d6c28c8c850c0a 0x23fc08b85d9005a 0x240c230838b064e))))) (q (q (q (q (w 0x6c3bf890b11da 0x12c02a889d0402 0x240c483868d09a6 0x6c0bf88ed116e) (w 0x16fa025c0031202 0x45c0d185490722 0x234554814b01de 0x242c36c88ff0fde)) (q (w 0x672049c01b0efe 0x152c36580f106b6 0x28b2053c2e51dbe 0x222a05ac3dd08ea) (w 0x3dbc1f285df0e0a 0x1e1c0468c69145a 0x1cfc3da87550e82 0x140c64e816c81b3))) (q (q (w 0x364238803501b7 0x2404483819d14ba 0x22741c587ef11fe 0x24c36c88b7014e) (w 0x134c3bf890b062a 0x23b402580b50d1a 0x6c001890702fe 0x128470d84128097)) (q (w 0x29cc36e834b1a5e 0x269c090901502d2 0x84444e409387c6 0x242c45b89030126) (w 0xf8c6c287ef0efe 0x24e00d890711da 0xd2c69784a105cd 0x4840b48a7312b6)))) (q (q (q (w 0x3ed472540a787c6 0x1af206cc2e30cce 0x2bac1a584030c56 0x364182813f028a) (w 0x1a3416c8c4106a6 0x22741f18d850fde 0x23b43bf890b014e 0x6c4838903116e)) (q (w 0xf8c899895a81b3 0x12c06c80928203 0xcea049c00302fe 0x3660168e4b0942) (w 0x156401a823504f5 0x45c52e838b08c6 0x11ec27d851901b2 0x28b41e388ff08e2))) (q (q (w 0x16dc55f86d9016a 0x1fbc053889d0126 0x12c2c083e31b0a 0x22dc476877f1216) (w 0x134c00189071206 0xe00d868d02fe 0x34c403802701e9 0x3afc40a868d09a6)) (q (w 0x13c440b8009162e 0x206c240854313de 0x6c0bf880f0876 0x18e201ac0031022) (w 0x188c35185df1f2a 0x1cc2fd85371d7e 0x9c07a87430336 0x12e240800905ca))))))) (q (q (q (q (q (q (w 0x18140bb8d0f1909 0x204c33d85d90c62 0x80423083c1082e 0x205c1c8804b100e) (w 0x10ec408881b0902 0x205400d817f101e 0x201a01ac003006a 0x2a5443782e31cfe)) (q (w 0x1ae435980510d9e 0x1f247b78781071a 0x13c43cc83e5097a 0x111c28d8e7d0ece) (w 0x2c5c4f7850f0a86 0x205424088170012 0x6c21d86d91026 0x4241b38a108127))) (q (q (w 0x10c09180e90992 0xb9401384670aba 0x1592021c481038a 0x177c3b340d389e6) (w 0x1cfc3da87411ede 0x101c1ee8e2481b3 0x3663a0878701b2 0x148c1c8819b0125)) (q (w 0x10ec06986d901b2 0x2440b880f0902 0x1a3426980350036 0xc0bf88111036) (w 0x2b3439640358036 0xcec3c48c73092e 0xac3cd8797022a 0x23c0fa402b8806)))) (q (q (q (w 0x163c0298219011f 0xd2c3048c6d0196 0x188c31886390cba 0x13d42ef86491c36) (w 0xf8c34784030056 0x10ec0698035098a 0x205c408880f0902 0x6c00180091036)) (q (w 0xd632a88fa8007 0x23f2049c52b1015 0x1c6208ac00305ba 0x250a08cc7591efe) (w 0x6c08a811d80da 0xbd416081708253 0x4ae1c483290752 0xe2409586f10651))) (q (q (w 0x22b409bc68b0402 0x4aa0b6cbd3124e 0x106c56c417186a6 0x1d0c3b28eb7033a) (w 0x1034208825a82ef 0x46c08c87a902ee 0x17f476f85c50292 0x5b4372808d1552)) (q (w 0x29a08cc1a50a66 0xf8c37f81211b56 0xf8c6c2809c814f 0x2762998119014e) (w 0x15ec79c85591175 0x16dc01c891b078e 0x2afc7878aa90bfa 0xf8c37f8d85013a))))) (q (q (q (q (w 0x4a40d281190b02 0x45400185330d1a 0x1b1c200409d8036 0x62c08cc33b0f36) (w 0x7e02a801e82db 0x15634f8171164d 0x1e9c1ee84750805 0xb643fe41718376)) (q (w 0x5c403780890462 0x246c2ec810300aa 0x22b43458201049a 0xe449a8acb003e) (w 0x177c110401f924e 0x5b408c86a108f6 0x35a02ac0b5011a 0xf6c23785930c3e))) (q (q (w 0x327452180bf0a52 0x109c0c0857d078e 0x15426a869f0926 0x246c2af82130ffa) (w 0x3c407980ef0d1a 0x249c01c89351596 0x4a400f801b0a16 0xc2998115013a)) (q (w 0x269426b875a80ab 0xcfc0dd835517c6 0x6e42ec8e8d1752 0x23405a805517b2) (w 0x2b2c07880f3003e 0x14cc08a8129126a 0x22b200fc09d0006 0x1ff429980a70422)))) (q (q (q (w 0x40a02ac3e31b0a 0x17648af8cf11946 0x2261f186ff0ab6 0x15404680590831) (w 0x7c1f1850b0112 0x3bc07981291596 0x4540018533013a 0x15637d8dba803f)) (q (w 0xa9a044c2c90609 0x142c295839d06ea 0xb74001409d86a6 0x50402c401f803e) (w 0x2f4c09b88a680b3 0xffc49e40a79242 0xa340d484cb0a32 0x4847658a3106f2))) (q (q (w 0x29c07889211192 0x229c28f893c814f 0x23dc0018921014e 0x1f1407040a7803e) (w 0x152c17c86dd0c46 0xe0c49e40d79dbe 0x35c45389210a16 0x24a400d806d1276)) (q (w 0xc47b80a71192 0x7c47b40a7803e 0x8b403488a68233 0xc08c893d0df6) (w 0x207a00fc0a7003e 0x24c41040a78a12 0x24e00f88150006 0x29e00f80a70005)))))) (q (q (q (q (q (w 0x1bec1c881850201 0x45404985810006 0x3daa049c01f1042 0x100c5758031009a) (w 0x391423a860719ee 0x3692026c3e30012 0x1360268f170c56 0x46600483010b85)) (q (w 0x1ab41d887850fb9 0xe4474486fb0a46 0x24c40d88210d0e 0x207c00d8003102a) (w 0x4a600f8115030e 0x144a281191c55 0x397c303865d0cc6 0x7b42a98c1b1b7e))) (q (q (w 0x14cc1728ee30a96 0x24c40b80090006 0x7c40d80a70b02 0x466094811507c6) (w 0x3bc27890c30099 0x27419e86bf0d7a 0x14ac68f8ac91c36 0x1f741f180030a66)) (q (w 0x1a3478788130426 0x45441086890712 0x205c0498129014e 0x201c004801b1036) (w 0x23f2001c01f0232 0xa8c47e401f820a 0x18a46408716809b 0x439c31140938006)))) (q (q (q (w 0x3c6c18d409d86f6 0x1bcc00140a78efa 0x22b401c82d0820b 0x24d446a89270172) (w 0x22b426d8eca8173 0x2e4486870f0e46 0x2e649385af05b6 0xc05c85bd0005)) (q (w 0xaca05cc1050126 0x125402841158a56 0x140c11a8ab10fe6 0x22840cc8157002e) (w 0x35c03a86f91a7a 0x18a448e89271202 0x6e411241198dca 0x14410587d08253))) (q (q (w 0x352454685ef136e 0x4a448d855f0b4e 0x22b40cc86231562 0xe406b807501d6) (w 0x1b943148935121a 0x9144714075811a 0x3b7c76587c70492 0x35e372854b01ae)) (q (w 0x134c08c805f00e9 0x2e4082801b0d1a 0x228203ac0030126 0x26da075c927006e) (w 0x3043a6815f0222 0x22b4387868b0a16 0x30430880548183 0x18a406b807501d6))))) (q (q (q (q (w 0x41405c80930006 0x24e2aa831a80eb 0x14ec36285e719b5 0x1f1467d840508f2) (w 0x2a0c14a80831872 0xb940d28cff0ed6 0x2e64f1829304d2 0x22aa060c06d1215)) (q (w 0x1d447f740d78e0e 0x144438e86650ab6 0x51c0a6811f0106 0x278a075cd33202a) (w 0xb9409082930c8e 0x4441bf859a8223 0x2e2088c6291902 0x1bfc6998ecb1b7e))) (q (q (w 0x14dc78e40b987c6 0xc1a08cca9f060a 0x100c01985391e3a 0x4a61f180830802) (w 0x1c4c3c680771b89 0xe9a03bc7490ea2 0x363c2c78e4b00a6 0x70c18386650cce)) (q (w 0xd5c029c3e30dfe 0xfe408c812900ee 0x18a408881a50172 0x3ac1f186ff1a66) (w 0xb413486588173 0x34cc090829313c6 0xb60d283e30dfe 0x19946c783a70b1d)))) (q (q (q (w 0xcc184830706ae 0x1bfc00080830802 0x222000c1a507c6 0x14c019c35704d6) (w 0xb41fc800100ee 0x669983e3034a 0xf2c08e803701ad 0x18a400080b90182)) (q (w 0x31dc27c40018036 0x256c5758dbf0942 0x484765816914e6 0x13e2016cd3307c6) (w 0x198c250845902a6 0xf8c4ad8e4b15d6 0x1f1c7e240379a66 0xb401b811f00b2))) (q (q (w 0xf8c314800101e6 0x1d7c3e9860c8003 0x363c2c78fa70522 0x103c1de883f1b56) (w 0x18a408283e30002 0x3b42000c0750006 0xcc2016c1b30412 0x1a2403685070c9a)) (q (w 0x35c640811d1bfa 0x1ffa029c6290182 0x6941df8747055e 0x21cc2b187c51da2) (w 0x1b94314805303ee 0x3914016842b0036 0x2aa401685390892 0x10ac27d8519226e)))))))) (q (q (q (q (q (q (q (w 0x1bfc516844f157e 0x162016c6e507c6 0xdc01680f3093e 0x2afc516844f0856) (w 0x4372810507c6 0x6001862900ea 0xb64f182690525 0xe443298d6b0c05)) (q (w 0x16bc308852d0df2 0x440a82db030e 0x441081050006 0x48c121886e806f) (w 0x412c83910202 0x1be416d8037020a 0x18145be40538006 0xc9c33b81e50dbe))) (q (q (w 0x1a240808117136a 0x1be402988070712 0xdc08280031042 0x6f442540378002) (w 0x9640168a110246 0x10cc360402d86ae 0x14e23c84f507fa 0xb94016834b04a1)) (q (w 0xe4400e402d87c6 0x205441080030df2 0x564035401d8002 0x2abc2d3848b09fa) (w 0x7dc1cc40598dee 0x1e3c1f183bf1c4a 0xfec201406b8ed6 0x1ac23c84f507fa)))) (q (q (q (w 0xf8c00487690e8a 0x5ec0ba86aa80eb 0x6943118c6f09ea 0xcda03bc3e30012) (w 0x38421f87c3089e 0x188c1bd8ff12186 0x44c436f408387c6 0x201c3448fc91eba)) (q (w 0x45c83981e503da 0xc37c83910202 0x7401b81050002 0x1afc3068e2c8007) (w 0x1dac2038ff10fa6 0x761f1808300d6 0x2e5c4f483cd15ed 0x208200ec01d06ee))) (q (q (w 0x23b2000c0010006 0x189c6e04003806a 0x236201ac1211462 0x6c03680378002) (w 0x20e0b588f280d7 0x23a205cc06d0005 0x392035c00100d6 0x3efc0a58537189a)) (q (w 0x28c41468e931daa 0x3b2c09080f301e2 0x3861728bd3107e 0x4ac33b86210edd) (w 0x1a1c1e08a5d046a 0x23ac52a889903fe 0x1b72075c8df09a6 0x3aa082c5e900e2))))) (q (q (q (q (w 0x6c346853301c2 0x386000806b006e 0x1b3c1be87190ef5 0x4052075c5cd0492) (w 0x147429b84f51052 0x20fc07584e501ca 0x6ac23981691d96 0x28c40f881f305ca)) (q (w 0x45c08240eb8242 0x14bc0cc81d913ae 0x297434482350fd6 0x23ac44c81ff0422) (w 0x6c299868d09a6 0x1ac070803701d6 0x341a082c6290002 0x346c0ae411189ea))) (q (q (w 0x146c250869f09c6 0x3a1c75883048233 0x18240d2853b0b32 0xfb43319050823b) (w 0x3d0c36e85d50296 0x4a607880f313ae 0x11cc29b80fb0995 0x1b744cc8fae81f7)) (q (w 0x3c4079908b15d6 0x4a6094813f08e6 0x162c2c7839d0215 0xef446a8dd11b56) (w 0xdc08283b901ce 0x113c2a0410581c2 0x199470b410b8a3a 0xa42a083070986)))) (q (q (q (w 0x17a47a187a10912 0x13cc08887630ebe 0x51c08f814d09ea 0x3c9418341378216) (w 0xa603d80290eba 0xa47a18ef11d49 0x150c28d84c312de 0x69408581370a7e)) (q (w 0x51c08d811f029a 0x2241a982d48053 0xa6075802880f7 0x2394475843f00f5) (w 0x1ec0e0841c80f7 0x13cc27a81110e3e 0x162c305876080f7 0x252465e86630eae))) (q (q (w 0x32dc68d807b07d2 0xa40d280eb0a6e 0xb5447540298066 0x47e680856a80f7) (w 0x2a7c09bc35300f5 0x1c2014c8e50052 0x1c607986dd1e86 0x1c40a0c1110691)) (q (w 0x41440a5407188fe 0x1b742ea8f430cc6 0x13d427981111f5e 0x51e08580f101e6) (w 0x315c21781370d81 0x51c29f85430a36 0xa4472810b00e2 0xd2c1f6885680e3)))))) (q (q (q (q (q (w 0xd4c27386bf05fe 0x178c7d7407b80f6 0x239403d896f0206 0x42e31180f101e6) (w 0x42a09bc5951c65 0x4dc03d855b023e 0x1c409f847301f6 0x22bc472802901e6)) (q (w 0xdc000806b020a 0xb34393402981c2 0x7fc1d481fb007a 0x13c41a986890256) (w 0x2344451893506fe 0x3ac3588029189a 0xa603580e1006e 0x237c475851f1131))) (q (q (w 0x1c65e9803d91b6 0x1ee46d86eb1131 0x70c2ef87ab0ea1 0x2b241fb8a110d7a) (w 0x39471e84d90cbe 0x28c41468e930bca 0xb9441f8ecb0242 0x1c407880f3007a)) (q (w 0x40358029006e 0x239405688da807b 0xf60148001007a 0xce01983f713c5) (w 0xdf427b84070139 0x1f1c36e87790f5a 0x7c407282650066 0x5a40d58a3103e6)))) (q (q (q (w 0xb9441f8ecb0242 0x23ac03488988067 0x1ec019862911b6 0x401b803d0066) (w 0x4470802900d6 0x13c40d884a48053 0xce3118c6f06f6 0xf600080ad11c9)) (q (w 0x40c079843117f9 0x17645bb8fad0e7a 0x1a65ec81b90b8e 0x1c679e86611591) (w 0x1ee1848f290111 0x36bc3028ba10c6d 0x29746ad805508e2 0xf4314852b0a16))) (q (q (w 0xf600088eb0052 0x6e44f68c7b0165 0x23ac02f88e48113 0x25aa056c001013b) (w 0xc0c7d5813f0a6e 0x18b436040b38612 0x1f3c09f812901f6 0x2cc0db80710562)) (q (w 0x4743e740e189d6 0x3962758071153e 0x1c40708be90445 0x38627580b3036e) (w 0x1cec35d81191dc1 0x22ec3b5824b0222 0x131403886610cca 0x2fa475b822281d7))))) (q (q (q (q (w 0x17140a4811b0e32 0x334c84d821c81e7 0x2ac473f80508207 0x1ec44c82e307ae) (w 0xd62af8035060a 0x1b9c34e89e512d9 0x152486280170c36 0x2974343803501de)) (q (w 0x3ec31180e0806b 0x394078813f028a 0x2cc0db803511be 0x1a446e88af09d6) (w 0x14201ac8e10722 0x2a2c37385d3069a 0x157c06d861b0a5e 0x1ee558868914ba))) (q (q (w 0x14464e8139016d 0x6c44dd84730fd2 0xc1c03781430436 0x1b2c5588a5d01e6) (w 0x2fa463581028167 0x1b2c05980f10602 0x1ec46f85b701d6 0xd41aa83f71132)) (q (w 0x23740cc87eb0722 0x236c269806909d6 0x1c447088af11d6 0xdc01e80ad0c52) (w 0x6c346806b0052 0x440640298002 0xa614e80018052 0x3a010c70f0041)))) (q (q (q (w 0x56a014c0010052 0x27c11b4035899e 0x640318039025e 0x662d780010402) (w 0x226a01bc1550001 0x201ec001019e 0x1aac1824063819e 0x1a6000813d0606)) (q (w 0x3bca035c0130001 0xb640a88231022e 0x191203dc0010142 0xe4405383a90452) (w 0xa41728109024a 0xd4c4a1801b02d6 0x2fdc3cf86ce8143 0x73473187570456))) (q (q (w 0x1f2c72f8c07000e 0x212c034851d1d7e 0x1fec0398d0907e2 0xc140d88fe900f6) (w 0x12040b582e50606 0x409e8009004e 0x35da003c01b0052 0x2840918125058a)) (q (w 0x120400382530212 0x23a408385bd1276 0xb94000816b1286 0x1604014806b00da) (w 0x3d422340078036 0x4f400484810096 0x12b2025c0290002 0x1a2039c72b0eb2))))))) (q (q (q (q (q (q (w 0x137a050c2e5024a 0xc0c0178001027a 0x3afa056c2e5060a 0x28c414680ad0c5e) (w 0x1cc3bd80a112e2 0xc0c18288d1005e 0xb94000813d0012 0x9c025402f8052)) (q (w 0x1fc202404b8052 0xe404940738906 0xecc1d486f906f2 0x31a03fc5af05b6) (w 0x27c142809382c2 0x56c0a880a70b9e 0x42408b81250722 0x41c49e835305ca))) (q (q (w 0x24c04f40b38002 0x41c1c881510b9e 0xa14059804b11d6 0x45c0928037014e) (w 0xd4c172810900fe 0x1b4017835506ae 0x1c2c0806b0036 0x16f436140078002)) (q (w 0xa400388e1126a 0x642de88ac800f 0x58c53a8b8a8033 0x97c3a98687114e) (w 0xb3438886cd0392 0xeb42e782ad0582 0x6c346837f0752 0x6400080290a66)))) (q (q (q (w 0x1b40008007020e 0x2bc093402f8036 0x3140bc8503031a 0xaac0008107073e) (w 0x187416081fd071e 0x22b43888f26806f 0xbc3b782c1006e 0xa4299868d0032)) (q (w 0x6600d806d000e 0x6444d80e311f9 0xa5a003c001000e 0xa3c52982291b7e) (w 0x248200cc2e503e2 0x249c46f804b0b7a 0xbe0038925123a 0xb6414a86cd07f9))) (q (q (w 0xeb41d4892f0df2 0x241a9873d0212 0xde00082e5027a 0x4f4050861910dd) (w 0xda025c2590002 0x1cc3fe40378722 0xe4349829500f6 0x1cf40848037125e)) (q (w 0x1bfc00c802d0096 0x409e800907c6 0x6c036802f05ca 0x97c0b180c6805b) (w 0x45c16082cd02a2 0xd4c08483a90b9e 0x132411785dc806f 0x25c451884a3051a))))) (q (q (q (q (w 0x56c01b80a110de 0x2384172813d0722 0x44758259020e 0x6c036802f005a) (w 0x284429a8fe8806f 0xdc3518357015a 0xb447585bd11ca 0xccc74a402d85ca)) (q (w 0xb34640825f004e 0xea41d681230582 0x4f400483530212 0x964025800105ca) (w 0x250c1f183910032 0x320475082528033 0xd4c1d483ad05b2 0x23a41c880190096))) (q (q (w 0xbc01680831286 0x3a00cc01b00da 0x4c0008019006a 0x31c404740138002) (w 0xd2c065845b0b1e 0xdec31c8c6d0cba 0x10cc27a8b171c36 0x1314528802b0806)) (q (w 0x16f445380d30902 0x228c000813d0012 0x6600388a107c6 0x226400c85a1001d) (w 0x18c0008013115a 0x18146fb8c848033 0x392c57585190cc6 0x2af2015c3e312b6)))) (q (q (q (w 0x3dc01580b1013e 0x250c47485870c9a 0x1c00c80bb01ae 0x400d806d0026) (w 0x1c009803c800f 0x5440228720800f 0x14643ba4013820e 0xd4c1b580bb015a)) (q (w 0x24ec474803b063a 0x23ec4a180071902 0x66000801b020e 0x85c19c84c11451) (w 0x1c7c1498b0b0f3a 0x27d44b88c071096 0x2431d803f1dc6 0x30a40418001027a))) (q (q (w 0x1204233802705ca 0x193a013c01b000e 0x2ec2af8ea90d0e 0x28c448c8215042e) (w 0x2848748a110096 0x644748481004e 0x250c00d88fb000e 0x13200cc01b01ae)) (q (w 0x6600d801900da 0x3741eb84231939 0xd4c874886f1232 0x1fec40c854f054e) (w 0x142c47483c7167a 0x133c09e810703c2 0x1c1728c290002 0x400780211276)))))) (q (q (q (q (q (w 0x6400d80030172 0x89a001c01b01ae 0xc2433382e9079a 0x4f40dc89e9116a) (w 0x16c200cc0070002 0xb941a981090ada 0x25c42c180688043 0x25d42e0402785ca)) (q (w 0x177401983d707a6 0x84c3f68021004e 0x41c479820d0d1a 0x7c46c88fd0002) (w 0x37a015c01b000e 0x1cf408485830e66 0x23bc8748b0b0bca 0x236424084670056))) (q (q (w 0x23cc47e801f0722 0x8341728001027a 0xd4c050402b800e 0x237c083803b1dce) (w 0x237400080070a5a 0x314c475402d91d6 0x42449789b3055a 0x2c2c06683530e7a)) (q (w 0x2401681b921d2 0x8341728001027a 0xb6472802b000e 0xa544d98073057d) (w 0x424091892f000a 0x4f400483550e7a 0x1c10682e50002 0x188c27a823e805f)))) (q (q (q (w 0x2b423985dd0a3a 0x2401780a1004e 0x1c1068001027a 0x2c5c2878140806b) (w 0x1cfc111808b0336 0x6dc38f87130512 0x79c0668e5f13ea 0x409e8009006a)) (q (w 0xd600382e51852 0x6e487480cd005d 0xb401a82e5000e 0xe44010402d8056) (w 0x3bc4d988eb1742 0x4244978123000a 0x83417280090e7a 0x1c01680430c52))) (q (q (w 0x160158001027a 0x1a8431184f51529 0x11cc2ee84a30a3a 0x9c43780ad1dce) (w 0x4f400480050142 0xb94614820d0002 0x242002c02b000e 0x33411184871cbe)) (q (w 0x4f4158846703ce 0x1c1728c290002 0x1794603901e8043 0x6e45858fad1c9e) (w 0xb40218021000a 0xb946148001027a 0x2472002c02b000e 0x238437e8d8f0a5a))))) (q (q (q (q (w 0x17242e589350be2 0xa4003802b000a 0x41c2a440058006 0x199c79e80748043) (w 0x9e606829100ee 0x4f478b805b128a 0x226c4518003000e 0x14b44508899001e)) (q (w 0x229c000889f115a 0x199479e4029800a 0x1dc30280751b1e 0x41cc08086e303d2) (w 0x2284014851906fe 0x4f444f88990a5a 0x226c4518003000e 0x3c45388ad0df2))) (q (q (w 0x182014c0050002 0x1c044802b86a6 0x22b4453889b0006 0xb601480050002) (w 0xb400c802b0001 0x22b4453889b0052 0x133c13e4029800a 0x229c45686f90052)) (q (w 0x1d9a014c0050002 0x66c3a080d9098a 0x2412e89ef09ea 0x12040038001027a) (w 0xe8c188402b81a6 0x2fc22585930136 0x297401085270b82 0x164c1d440218002)))) (q (q (q (w 0x41c2b68527017e 0x15ba016ca5d0002 0x65c0b9816f029e 0xb43b780bd1102) (w 0xdfc01585190042 0x226410987e5115a 0xc003868d113e 0x3c014889b1146)) (q (w 0x8600080050036 0xfac33189471349 0x9542b383c90d6e 0x3eb47278c6f1132) (w 0x6e45ec85d90b8e 0x4f4004800f0042 0x1444d88a30002 0x1c001802900e2))) (q (q (w 0x274c59184928043 0x84c3f288ad0df6 0x133c36c889f1132 0xc00280290042) (w 0x6c003868d0002 0x23dc47d87b70007 0x60c0688048800b 0x84c3f6836f0026)) (q (w 0x1c001868d11b2 0x145400081070036 0xdbc3bb401391f6 0x408385150026) (w 0x16002862911f6 0x1c4407b87251ecd 0x14358868d0fb6 0xc00d81070c52))))))))) (q (q (q (q (q (q (q (w 0xcc49b40138002 0x1624477829100ae 0x283c7548223078e 0xaec04590932132) (w 0x120403880130fda 0xc5c003810711b2 0x3c00288f30006 0x1f2002c01f0002)) (q (w 0x400180050a66 0x1f3431e825e800b 0x4e05f848f0be6 0x862b8856d002d) (w 0x2a43e6818f00a1 0x2ac40b28b650156 0x1f643ca8b828053 0x140c0148531193a))) (q (q (w 0x2aec04a80508053 0x123c00980bf15ea 0x41c0998ab10052 0x32043f040138002) (w 0x1403680031276 0x1be447540298036 0xc47287e1005b 0x1cbc7a68402805f)) (q (w 0x43fe84830116 0x165c00280070006 0x16b449040358006 0x22c20183c716be) (w 0x1b341bf81332126 0xc18b80350fee 0x3c0178001000e 0x8c3e640358002)))) (q (q (q (w 0x3cf2011c3a9014a 0x2400e89450cce 0x1c0028001027a 0x249c2d381a08013) (w 0xd4c3b782850012 0xc01c8ca50046 0x9c78b40098192 0x409e895b128a)) (q (w 0x2200ec005000e 0x192004c0030b2e 0xb1c1698117220e 0xe2c00283970872) (w 0x330c3df40238006 0x20dc10381350cee 0xdac3b7835f0fbe 0x1a241c5855f0046))) (q (q (w 0x74004893d1242 0x2600085610006 0x2449a85971251 0x5400040098006) (w 0x4cc1cd40138026 0x1464009893d002b 0xa401a802f0012 0x26000800f0006)) (q (w 0x1a3447482130ff5 0x6c002806d000e 0x17e47aa81508027 0x1c0018ba10266) (w 0x763148001020e 0x1a2433b8195032d 0xac3fe89950a32 0x7410983890266))))) (q (q (q (q (w 0x1584001868d0026 0x1c00286290dfa 0x9ea009c0010036 0x353c87180950a8e) (w 0x76000800702a2 0x128c01981b10569 0x941eb900107da 0x41940a784cb098e)) (q (w 0x16042db801d022e 0x41c001813d0d1a 0x447480070dfa 0x7600d800500da) (w 0xdac3ef804520c9 0x7446f855f0046 0x1f6c388838b001e 0x14036868d0002))) (q (q (w 0x5200ec0030036 0x1c4400e80238a32 0x23a43ed832500e2 0x1b400380030d1a) (w 0x4083801b000a 0x37c47b3401d8c52 0x1a343ed871101ee 0x6c002806d0006)) (q (w 0x2012c001020e 0x5400d868d025a 0x74012802b0a32 0x18a437e80130192) (w 0x1b400185610012 0x400d8005001e 0x3b41a980188013 0x1f8437c891b0027)))) (q (q (q (w 0x560008003000a 0x1fdc04590c10bf1 0x40178015122a 0x1f6a00ac0070006) (w 0x7600188e5005a 0xb5c0c187e70a05 0x4c48c40258156 0x6c002806d1276)) (q (w 0xc0008015003a 0x1bc01287cc8027 0x31bc1a982250752 0x1be448d81b90032) (w 0x142f8810705be 0x43ed80c9000e 0x79404240258006 0x1e14169821d004f))) (q (q (w 0x641a98c41055a 0x9448a893d0372 0x1a3400a801d0026 0x14004806d0006) (w 0x2ff2009c0070036 0x21f462a873d09ea 0x2f642e38fad1c9e 0x23a446e8a3f0372)) (q (w 0x6c00285f100da 0x1fea00ac629000e 0x760038b9b1b9a 0x22c2ef81130445) (w 0x1fc45d18d2b2132 0x18a42f88003062e 0x18fa012c007000a 0x945ec8a0f06a6)))))) (q (q (q (q (q (w 0x1c001868d003a 0x3c24086290036 0x9c501401d8002 0x3104156878505a6) (w 0x1f6c00c871106a6 0x1c001868d1232 0x28f200cc01b000a 0x159c22a86630a3a)) (q (w 0x17642e38f0f18de 0x120400280070372 0x1c44011802a804b 0x32400c80250fb6) (w 0x4c3148015003a 0xc34680090be2 0x4007806d000e 0xa002c01b000a))) (q (q (w 0x6000800503b6 0x12c414c4003821a 0x1600082ef132a 0x1e00081cf0be9) (w 0x142c023874d075d 0x427640098002 0xe441b28490801f 0x3a009c6fb0a56)) (q (w 0x2032007c0010686 0x12ac25d40158006 0xc2c1b489c11e7e 0xc2c4b680010a2a) (w 0x142426980010a2a 0x3e0078003127e 0x6600780871285 0x6fc47480050909)))) (q (q (q (w 0x3c0088003103e 0x41a189430032 0x4086880e800b 0x1c3c1858008801f) (w 0x11c01040098002 0x2acc35d40198002 0x1f243b384f500a6 0x306c6df865d0c1a)) (q (w 0x2df428e851b07aa 0x39c0f68b4d07c6 0xc8200dc001062e 0x205200ec1f91d8a) (w 0x205c314801b0a5a 0x11da00dc821101e 0x1a3c60d8e7d0cba 0xc5c07383e3169a))) (q (q (w 0x25b437340238902 0x150c297861b09e2 0x1a1c185819b0032 0x205406c80010722) (w 0x34c10987dd0046 0x134c00d881b0902 0x39c2b08811002a 0x203c0028817062e)) (q (w 0x6e00380031042 0x16437b831d1029 0x181402a4023901e 0x9640785810aa6) (w 0x9e00086fb0b3d 0x9440a86870025 0x8c40d82130fba 0x2084003801b101a))))) (q (q (q (q (w 0xbca00dc0010006 0x17d2011c0c301fa 0x20d43ca40258002 0x14358830b05c2) (w 0x8a014c0010cf6 0x3a41f740238002 0x1c642518e5f1a22 0x48418b80e70f26)) (q (w 0x1a1c308827e8057 0xb600085a7121a 0x2ac237861f04bd 0x123405f816307e6) (w 0x119415381830a52 0xc2c023850b0032 0xa42bf402f8002 0x18a45f283c70af6))) (q (q (w 0x15429581668053 0xa447682eb0722 0x3bb40d882630562 0x16dc47881ed054a) (w 0x23f4479808d0c52 0x6c003801f11b2 0x6430d84448053 0x11c2b680a30722)) (q (w 0x2f9426983c70616 0x1a1c046813d0a66 0x23b2019c00111fa 0xa434380330026) (w 0x236410988fd0fda 0x4003801b003e 0x87c0ea83848027 0x24285874d0e1e)))) (q (q (q (w 0x3bc4908901008e 0x39bc00540098002 0x237c0f68e811f4a 0x2394475852d0df2) (w 0x11c01d400b8242 0x7e0008921124e 0x19c4343803905e5 0x15240d186130b66)) (q (w 0xa600085a70abe 0x19d433b8a870625 0xd62d980338dce 0x1a1c00c861b0a5e) (w 0x24f43fb80470722 0x134c00f855f0052 0x44dc09e8533223e 0x1c0058edf01de))) (q (q (w 0x7e000801b0026 0x2604680090295 0x1c3c023878b043d 0xb402c803904e2) (w 0x352014c00101de 0x241c7c2823d17b6 0x52c0778029127a 0x44dc76f8009011a)) (q (w 0x7c00081210016 0x2600d8013000e 0x182423682b705d5 0x39c0f68fa50b1a) (w 0xd2005c121062e 0x641c890c50c36 0x134c3f586870a92 0x4f4185804711d6))))))) (q (q (q (q (q (q (w 0x447c00588df0abe 0x1400d8013000e 0x2e00080090a66 0x1d0a00fc0010a89) (w 0x524040819d0056 0x397c4a7801f202a 0xc5c07381ed04b2 0x13f464e401f8242)) (q (w 0x6c402783910afa 0x2bfc40487b105f6 0x9c02381830fd6 0x23ac37d830b0a16) (w 0x7c46f855f11b6 0x431480050d62 0x2400d80130016 0x177c61f400b800e))) (q (q (w 0x12ec158833b09e2 0x71427f83c70062 0x12043618be509a6 0xc5c073853308e6) (w 0x2343148121027a 0x3b7c07780b5226e 0x3504019401f8002 0x186c00e827f06f2)) (q (w 0x11c2a481a3002e 0x240426986870abe 0x48489b813d121a 0x2c00f8edf01de) (w 0x6c00380130012 0x760008561000a 0x142c37d86010031 0x1ff2014c9270fe6)))) (q (q (q (w 0x138411e402b805e 0xac00086fb0d0e 0x84c89b801d0052 0x240058edf01de) (w 0x2600d80070026 0x1cda005c0010c96 0x2e00580138002 0x169200dc0091135)) (q (w 0x1a1c30d813b00ce 0x228405b84570abe 0xf6c1f187e506fe 0x34f44538a2b0426) (w 0x29742a4908d002e 0x4f426988ad0616 0x227400d80071132 0x2e00080090016))) (q (q (w 0x8cc2c8805d00a1 0x45445640178476 0x1f9401388ac8037 0x226400d88a70426) (w 0x1cdc003800b0012 0xb6c00b40098002 0x40e780230b6a 0x9bc185845e8017)) (q (w 0x5e0008009039e 0xdc41e98de70af1 0x400286b10572 0x145c00440058616) (w 0x1e9417883aa8037 0x17d402381d5061e 0x400486f50616 0x2447e89a1003b))))) (q (q (q (q (w 0x19bc000800c8047 0x240438130801b 0xa61438008804f 0x4c437a839120e5) (w 0xa7c01381ed0052 0x1fca013c0090046 0x44dc3858965084a 0x44314800b00f2)) (q (w 0x8c01381210012 0x142a6400b8002 0x240e785a9002e 0x1172002c0010016) (w 0x239453f86f5129e 0x24008913703da 0x140058023004e 0x74493400b8002))) (q (q (w 0x1400588df16c6 0x160048011004e 0x2e00480f90bed 0x1334386800d0d2d) (w 0x2489b88db001b 0x1400380230016 0x1c0068900800f 0x160048011000a)) (q (w 0x22b43408a2b0cfd 0x6c453889907c6 0x192c00888a10046 0x1e0008009000a) (w 0x1400380991139 0x25c1ae40058012 0xbbc258830b1562 0x400280090d0a)))) (q (q (q (w 0x1e00082f2800b 0xc4a004c001061d 0x4185400b8002 0x5e00082ee801b) (w 0xd1a00dc00105e1 0x41dd401d8002 0x9e00083f48047 0x21e2014c001008d)) (q (w 0x461f402b8002 0xbe0008500805b 0x71a018c00105d9 0x432d40338002) (w 0x6000810e806b 0x2201bd13f11f1 0xe141d4403b8052 0x6c12f82c10052))) (q (q (w 0x9401480330012 0x3401d4009801a 0xce00988a68037 0x1448b87a31231) (w 0xf633e80228077 0x4005827903bd 0x6002800d0306 0x201fc0031039)) (q (w 0x142c000c0230cfa 0x6a011c0050052 0x14014850b007a 0xf67a78e448037) (w 0x30ec13686650211 0x92021c5d91912 0x1dbc01040258072 0x2fc33e8040808b)))))) (q (q (q (q (q (w 0x842b6800b091e 0x66400680290ffa 0x29fc00884d30296 0x2084046802b0242) (w 0x243401c88ad0006 0x21fa005c009000a 0x1c3b780ff040a 0xe40058017003a)) (q (w 0x140004007813a 0x17c00340018012 0x2489b802a800f 0x1874022400b800a) (w 0xf842d940178c36 0x3bc00c80170a5e 0x6641c88edf0fee 0x4434382390296))) (q (q (w 0xac00581211242 0x24f4001881b011a 0x2404e8007120e 0x6c0038033000a) (w 0x1401588ec8007 0xa400040078012 0xac40e2802d09e2 0xc2ec8481141e)) (q (w 0x17dc01a806d005e 0x1400a803f001e 0x23a2000c01b0012 0x239c000800700da) (w 0xa8423e83b68017 0xc2ec8a0f207a 0x315441c400f8012 0x8546e08a150c1e)))) (q (q (q (w 0xac417581eb0432 0x1764021800f056e 0x24001812108e6 0x2c46e88e111b6) (w 0x22640028001000e 0x3e88f80088017 0x369a005c0130015 0x3bc01883db002e)) (q (w 0x370451591550702 0x250c24286a90242 0x4f4455803b0182 0x1b43148239011a) (w 0xc000800b000e 0x227a00ac0050012 0x240008003003e 0x6ec321401b800a))) (q (q (w 0x1b0c1f1801b0bb2 0x18a406984811456 0x405a80e7011a 0x1d6a00dc0090006) (w 0x4846e08c55007a 0x240c44e85d90376 0x2d400a801b11fe 0x1c073808d0006)) (q (w 0x1400480010016 0xf846ca813a8017 0x6400b9019016e 0x1fe400680290ada) (w 0x248c3438391001e 0x250448488a9006e 0x1c26980270016 0x18a411c8001027a))))) (q (w 0x4c00280090006 0x211a000c0090046 0x4400186290b72 0x9400480050002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h63 h64 h78 h79 h92 h96 h100 h106 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3921,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2803⟩,⟨⟨Z155,(R Z4040 u107 107),Z155,Z155⟩,(R u85 Z1112 85),Z2028,(R u121 Z3026 121)⟩,⟨⟨(R u106 Z495 106),Z4134,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1305,(R u106 Z2361 106),(R u96 Z3303 96)⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 Z1580 96),Z2594,Z3612⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3939 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2852⟩,⟨⟨Z184,Z4058,Z184,Z184⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1634 96),Z2644,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1049 21),(R u101 Z1937 101),Z2889⟩,⟨⟨(R u79 Z343 79),Z4090,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1213 96),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z567,(R Z4166 u63 63),Z567,Z567⟩,(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R Z2698 u100 100),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4021,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z415 1),(R Z4108 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1231,(R u37 Z2291 37),Z3260⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 Z1530 96),Z2541,Z3517⟩,⟨Z933,Z1772,Z2768,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3926,(R u1 Z11 1),(R u1 Z11 1)⟩,Z981,(R u37 Z1874 37),Z2813⟩,⟨⟨Z159,Z4044,Z159,Z159⟩,(R u21 Z1131 21),Z2034,(R u121 Z3038 121)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3307⟩,⟨(R u79 Z763 79),(R u96 (R u79 Z1585 79) 96),Z2613,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,Z1905,Z2859⟩,⟨⟨(R u78 Z284 78),Z4062,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3138 121)⟩,⟨⟨(R Z534 u15 15),Z4154,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1389 u92 92),(R u79 Z2417 79),Z3412⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2675,Z3745⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,(R u21 Z1057 21),(R u101 Z1941 101),Z2896⟩,⟨⟨Z353,Z4095,Z353,Z353⟩,(R u96 Z1217 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2467,Z3488⟩,⟨Z921,Z1724,(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),(R Z4112 u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3291⟩,⟨(R u78 Z702 78),(R u96 Z1539 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3524⟩,⟨Z943,Z1782,Z2778,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,(R u37 Z1885 37),Z2837⟩,⟨⟨Z163,Z4048,Z163,Z163⟩,(R u21 Z1142 21),Z2051,Z3095⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4142,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2372 106),Z3311⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),(R u37 Z1910 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z291 78),(R Z4080 u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1189,(R u106 Z2158 106),Z3158⟩,⟨⟨(R u79 Z543 79),Z4158,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1393,(R Z2429 u107 107),Z3424⟩,⟨Z883,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2682,Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2906⟩,⟨⟨Z391,Z4099,Z391,Z391⟩,Z1221,(R u106 Z2265 106),Z3240⟩,⟨(R (R Z612 u80 80) u92 92),Z1496,(R Z2484 u80 80),Z3495⟩,⟨Z925,(R Z1737 u42 42),(R u101 (R u85 Z2742 85) 101),Z3824⟩⟩,⟨⟨⟨Z146,Z4030,Z146,Z146⟩,(R u85 Z1104 85),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z462,(R Z4126 u107 107),Z462,Z462⟩,(R u121 Z1268 121),Z2329,Z3295⟩,⟨(R u78 Z706 78),(R u78 Z1543 78),Z2580,Z3550⟩,⟨Z954,Z1791,Z2793,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u101 Z1891 101),Z2841⟩,⟨⟨Z175,(R Z4053 u100 100),Z175,Z175⟩,(R u85 Z1156 85),(R Z2058 u100 100),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1358,Z2382,Z3321⟩,⟨Z795,(R u79 Z1596 79),Z2630,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3997 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u101 Z1933 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4086,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1198,(R (R u106 Z2168 106) u122 122),Z3178⟩,⟨⟨(R u79 Z555 79),Z4162,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1456 21),Z2444,Z3443⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),Z2691,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4016 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z2910⟩,⟨⟨(R Z404 u80 80),(R (R Z4104 u100 100) u107 107),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1225 96),(R u37 Z2281 37),Z3246⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z1521 u14 14) u32 32),Z2488,Z3501⟩,⟨Z929,(R Z1761 u100 100),Z2764,Z3868⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,(R u85 Z1108 85),Z2022,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z486 78),(R Z4130 u107 107),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1282,(R (R Z2354 u14 14) u42 42),(R u96 Z3299 96)⟩,⟨(R u78 Z717 78),Z1553,(R Z2589 u122 122),Z3608⟩,⟨Z962,Z1825,Z2797,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2804⟩,⟨⟨Z156,Z4041,Z156,Z156⟩,Z1128,Z2029,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z496 78),Z4135,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2362 78) 106),Z3304⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 (R u79 Z1582 79) 96),Z2606,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z2855⟩,⟨⟨(R Z189 u100 100),Z4059,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R Z3129 u63 63)⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,(R (R Z1367 u59 59) u155 155),Z2411,Z3351⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1636 96),Z2645,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),(R u101 Z1938 101),Z2890⟩,⟨⟨(R u79 Z344 79),Z4092,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,Z2188,Z3200⟩,⟨⟨Z570,(R Z4167 u63 63),Z570,Z570⟩,(R u85 Z1478 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3471⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R Z2699 u100 100),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4022 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨(R Z429 u137 137),(R Z4109 u100 100),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1235,(R Z2299 u173 173),Z3261⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1536 78),Z2560,Z3519⟩,⟨Z934,Z1773,Z2770,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3927,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,(R u37 Z1875 37),Z2825⟩,⟨⟨Z160,Z4045,Z160,Z160⟩,(R u21 Z1133 21),Z2045,(R u121 Z3040 121)⟩,⟨⟨(R u106 Z500 106),Z4139,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1319,(R u106 (R u78 Z2368 78) 106),(R u96 Z3308 96)⟩,⟨(R u79 Z764 79),(R u96 Z1586 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u37 Z1906 37),Z2862⟩,⟨⟨(R u78 Z287 78),Z4063,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1180,(R u106 Z2152 106),(R u121 Z3143 121)⟩,⟨⟨(R Z538 u15 15),Z4155,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1390 u92 92),(R u79 Z2418 79),Z3415⟩,⟨(R u85 (R u65 Z868 65) 85),(R u96 (R Z1654 u92 92) 96),Z2677,Z3747⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),Z1957,Z2897⟩,⟨⟨Z370,Z4096,Z370,Z370⟩,Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2473,Z3489⟩,⟨Z922,Z1725,(R u37 (R u21 Z2719 21) 37),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),(R (R Z4113 u63 63) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3292⟩,⟨(R u78 Z703 78),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3525⟩,⟨Z944,Z1783,Z2790,(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z164,(R Z4049 u63 63),Z164,Z164⟩,(R u21 Z1143 21),Z2052,(R Z3099 u122 122)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4143,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R Z1339 u122 122),(R u106 (R u78 Z2373 78) 106),Z3317⟩,⟨(R (R u79 Z773 79) u80 80),(R u79 Z1591 79),Z2626,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z293 78),(R Z4083 u107 107),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1192,(R (R u106 Z2164 106) u122 122),Z3166⟩,⟨⟨(R u79 Z544 79),Z4159,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1447,Z2435,Z3425⟩,⟨Z894,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2684,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z2907⟩,⟨⟨(R Z400 u80 80),Z4100,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1222 96),(R (R Z2274 u100 100) u107 107),Z3241⟩,⟨(R Z613 u80 80),Z1500,(R Z2485 u80 80),Z3496⟩,⟨Z926,(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101),Z3825⟩⟩,⟨⟨⟨Z148,Z4031,Z148,Z148⟩,(R u85 Z1105 85),Z2016,(R u121 Z2939 121)⟩,⟨⟨Z473,(R Z4127 u107 107),Z473,Z473⟩,(R u121 Z1271 121),Z2332,Z3296⟩,⟨(R u78 Z707 78),Z1544,Z2583,Z3598⟩,⟨Z956,Z1810,Z2794,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u101 Z1892 101),Z2849⟩,⟨⟨Z178,(R Z4055 u107 107),Z178,Z178⟩,(R u85 Z1157 85),(R Z2062 u100 100),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z516,(R Z4147 u63 63),Z516,Z516⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3322⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1597,Z2641,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),Z2886⟩,⟨⟨Z333,Z4087,Z333,Z333⟩,Z1201,(R (R u106 Z2169 106) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z562 u107 107),Z4163,(R Z562 u107 107),(R Z562 u107 107)⟩,(R u21 Z1458 21),Z2450,Z3446⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u101 Z1985 101),Z2911⟩,⟨⟨(R Z405 u80 80),(R Z4105 u100 100),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1226 96),(R u37 Z2284 37),Z3252⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1524 u14 14) u32 32),(R u57 Z2490 57),Z3503⟩,⟨Z930,Z1765,Z2765,Z3872⟩⟩,⟨⟨⟨Z152,Z4036,Z152,Z152⟩,(R u85 Z1109 85),Z2023,(R u121 Z2943 121)⟩,⟨⟨(R u106 Z489 106),(R Z4131 u107 107),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1288,(R u106 Z2356 106),(R u96 Z3300 96)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R Z1576 u15 15) u32 32) u63 63),(R Z2591 u122 122),Z3609⟩,⟨Z967,Z1831,Z2798,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3923,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806⟩,⟨⟨Z157,Z4042,Z157,Z157⟩,Z1129,Z2030,(R u121 Z3029 121)⟩,⟨⟨(R u78 Z497 78),Z4136,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),(R u96 Z3305 96)⟩,⟨(R u79 Z761 79),(R u96 Z1583 96),Z2607,Z3632⟩⟩,⟨⟨⟨Z35,Z3982,Z35,Z35⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1901 101),Z2856⟩,⟨⟨(R Z190 u100 100),Z4060,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1169 85),(R Z2086 u42 42),(R u121 Z3132 121)⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,Z1378,(R u79 Z2412 79),Z3352⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1641 96),Z2646,Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1052 21),(R u101 Z1939 101),Z2892⟩,⟨⟨(R u79 Z346 79),Z4093,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z576,(R u85 Z1481 85),Z2462,Z3473⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),Z2700,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z434 65),(R Z4110 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3262⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 Z1537 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3521⟩,⟨Z936,Z1774,Z2771,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3928 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,Z983,(R u37 Z1876 37),(R Z2830 u63 63)⟩,⟨⟨Z161,Z4046,Z161,Z161⟩,(R u21 Z1140 21),Z2046,Z3052⟩,⟨⟨(R u106 Z501 106),(R Z4140 u63 63),(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1336 u92 92) u122 122),(R u78 Z2370 78),(R u96 Z3309 96)⟩,⟨(R u79 Z768 79),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1022,(R u37 Z1907 37),Z2863⟩,⟨⟨(R u78 Z288 78),(R Z4064 u63 63),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1182,(R u106 Z2154 106),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z539 79),Z4156,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1391 u92 92),(R u79 Z2424 79),Z3417⟩,⟨(R u85 (R u65 Z873 65) 85),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2678,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4009,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z1958,Z2898⟩,⟨⟨(R Z375 u136 136),Z4097,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1219 96),(R u106 Z2261 106),(R Z3210 u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2478,Z3491⟩,⟨Z923,Z1728,(R u37 (R u21 Z2720 21) 37),Z3822⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨Z455,(R Z4124 u107 107),Z455,Z455⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3293⟩,⟨(R u78 Z704 78),(R u96 Z1541 96),Z2571,Z3545⟩,⟨Z945,Z1785,Z2791,(R Z3908 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R u101 Z1889 101),Z2839⟩,⟨⟨Z172,Z4051,Z172,Z172⟩,(R u21 Z1144 21),Z2053,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u106 Z505 106),Z4144,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1340 u92 92) u122 122),(R u106 (R u78 Z2374 78) 106),Z3318⟩,⟨(R (R u79 Z774 79) u80 80),Z1592,Z2627,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3993 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u37 Z1913 37),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R Z296 u69 69),(R Z4084 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R (R u106 Z2166 106) u122 122),Z3167⟩,⟨⟨Z546,(R Z4160 u63 63),Z546,Z546⟩,(R u21 Z1449 21),Z2437,Z3427⟩,⟨Z896,Z1659,Z2686,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z2908⟩,⟨⟨(R Z401 u80 80),(R Z4101 u63 63),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1223 96),Z2276,Z3242⟩,⟨(R (R Z614 u80 80) u92 92),Z1507,(R Z2486 u80 80),Z3498⟩,⟨Z927,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,(R u85 Z1106 85),Z2017,(R u121 Z2940 121)⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4128 u107 107),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R u121 Z1274 121),Z2343,(R u96 Z3297 96)⟩,⟨(R u78 Z714 78),(R u78 Z1545 78),Z2586,Z3604⟩,⟨Z957,(R (R Z1813 u100 100) u107 107),Z2795,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2850⟩,⟨⟨Z179,Z4056,Z179,Z179⟩,(R u85 Z1159 85),(R Z2063 u100 100),Z3105⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3325⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u79 Z1598 79),Z2642,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),(R u101 Z1935 101),Z2887⟩,⟨⟨(R u79 Z334 79),Z4088,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1203 u32 32),Z2181,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z565,(R Z4164 u63 63),Z565,Z565⟩,(R u21 Z1461 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨Z900,(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨Z406,(R Z4106 u100 100),Z406,Z406⟩,Z1227,(R u37 Z2287 37),Z3258⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1527 96),Z2511,Z3505⟩,⟨Z931,Z1770,Z2766,Z3895⟩⟩,⟨⟨⟨Z153,Z4037,Z153,Z153⟩,(R u85 Z1110 85),Z2025,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z491 78),(R (R Z4132 u63 63) u107 107),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1293,Z2358,Z3301⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z1577 u15 15) u32 32) u63 63),(R Z2592 u122 122),Z3610⟩,⟨Z969,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2800,(R Z3917 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3924,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,(R u37 Z1873 37),Z2812⟩,⟨⟨Z158,Z4043,Z158,Z158⟩,(R u21 Z1130 21),Z2031,(R u121 Z3036 121)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4137,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2366 106),(R u96 Z3306 96)⟩,⟨(R u79 Z762 79),(R u96 Z1584 96),Z2610,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R Z191 u100 100),Z4061,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121)⟩,⟨⟨(R Z533 u15 15),(R Z4153 u63 63),(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1388 u92 92),Z2416,Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 Z1647 96),Z2674,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1053 21),(R u101 Z1940 101),Z2895⟩,⟨⟨(R Z349 u69 69),Z4094,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2466,Z3475⟩,⟨Z920,Z1712,(R u37 (R u21 Z2710 21) 37),Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z437 65),(R Z4111 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u101 Z2310 101),Z3263⟩,⟨(R u79 Z657 79),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3522⟩,⟨Z941,Z1775,Z2776,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3930 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u37 Z1878 37),(R Z2832 u63 63)⟩,⟨⟨Z162,Z4047,Z162,Z162⟩,(R u21 Z1141 21),Z2047,Z3083⟩,⟨⟨(R u78 Z502 78),Z4141,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R Z1337 u92 92) u122 122),(R u78 Z2371 78),(R u96 Z3310 96)⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 Z1588 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1031,(R u37 Z1908 37),Z2875⟩,⟨⟨(R u78 Z290 78),(R Z4079 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1188,(R u106 Z2156 106),Z3155⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,(R Z1392 u92 92),(R u79 Z2428 79),Z3420⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 (R Z1656 u80 80) 96),Z2680,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),(R u37 Z1959 37),Z2903⟩,⟨⟨Z382,Z4098,Z382,Z382⟩,Z1220,(R u106 Z2262 106),Z3239⟩,⟨Z600,(R u85 Z1493 85),(R Z2483 u80 80),Z3493⟩,⟨Z924,(R Z1734 u42 42),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u85 Z1103 85),Z2009,(R u121 Z2937 121)⟩,⟨⟨Z459,(R Z4125 u107 107),Z459,Z459⟩,(R u121 Z1265 121),Z2325,(R u96 Z3294 96)⟩,⟨(R u78 Z705 78),(R u96 (R u78 Z1542 78) 96),Z2579,Z3546⟩,⟨Z946,Z1788,Z2792,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u101 Z1890 101),Z2840⟩,⟨⟨Z173,Z4052,Z173,Z173⟩,(R Z1154 u151 151),Z2057,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1341,(R u78 Z2375 78),Z3319⟩,⟨(R (R u79 Z775 79) u80 80),(R u79 Z1595 79),Z2629,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z300,Z4085,Z300,Z300⟩,Z1195,(R (R u106 Z2167 106) u122 122),Z3168⟩,⟨⟨(R u79 Z550 79),(R Z4161 u63 63),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1452 21),Z2439,Z3430⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2688,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4015 u63 63),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2909⟩,⟨⟨(R Z403 u80 80),(R Z4102 u63 63),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1224,(R u37 Z2278 37),Z3245⟩,⟨(R Z615 u92 92),Z1518,(R Z2487 u80 80),Z3500⟩,⟨Z928,(R u106 Z1758 106),Z2753,Z3866⟩⟩,⟨⟨⟨Z150,(R Z4033 u63 63),Z150,Z150⟩,(R u85 Z1107 85),Z2019,(R u121 Z2941 121)⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4129 u107 107),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R u121 Z1277 121),(R (R Z2351 u14 14) u42 42),Z3298⟩,⟨(R u78 Z715 78),(R u78 Z1546 78),(R Z2588 u122 122),Z3606⟩,⟨Z959,Z1819,Z2796,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1012 u52 52) u148 148),(R u101 Z1895 101),Z2851⟩,⟨⟨Z181,Z4057,Z181,Z181⟩,(R u85 Z1166 85),Z2064,(R u57 Z3111 57)⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u63 63),Z3327⟩,⟨Z830,(R u79 Z1599 79),Z2643,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1936 101),Z2888⟩,⟨⟨(R u79 Z335 79),Z4089,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1206 u32 32),Z2183,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z566,Z4165,Z566,Z566⟩,(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3469⟩,⟨Z901,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),(R Z4107 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1228 96),(R u37 Z2290 37),Z3259⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u78 Z1529 78) 96),(R u121 Z2516 121),Z3506⟩,⟨Z932,Z1771,Z2767,Z3899⟩⟩,⟨⟨⟨Z154,(R Z4038 u100 100),Z154,Z154⟩,(R u85 Z1111 85),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4133,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,Z1296,(R u78 Z2359 78),Z3302⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z2593 u122 122),Z3611⟩,⟨Z970,(R (R Z1840 u44 44) u164 164),Z2802,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

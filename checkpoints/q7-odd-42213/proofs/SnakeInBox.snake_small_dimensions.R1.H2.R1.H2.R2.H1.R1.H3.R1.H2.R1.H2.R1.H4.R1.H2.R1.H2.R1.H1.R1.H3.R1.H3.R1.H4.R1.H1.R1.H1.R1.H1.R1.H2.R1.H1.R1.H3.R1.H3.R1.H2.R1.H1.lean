import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2544077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 5436448781) (lf 141304359002361)) (node (node (lf 92919001391241) (lf 16644923512) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 1794139) (lf 3244331)) (node (lf 47830433718291) (lf 101717107974313) (lf 15637979301) (lf 3375473)) (node (lf 10478020865789331144716) (lf 105015642808479) (lf 1144045712696983758) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 14027448519) (lf 3416479)) (node (lf 113810124972175) (lf 401455) (lf 69825498701915) (lf 3277117)) (node (lf 118208171548823) (lf 4094124059) (lf 1071984270166999238) (lf 3383707)) (node (lf 8191210140627843072142) (lf 1630403) (lf 1859795) (lf 13423067166))) (node (node (node (lf 2617434119) (lf 16643981379) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 123709085573321) (lf 3391763)) (node (lf 14161191059) (lf 12550824083) (lf 123710025162911) (lf 3162443)) (node (lf 153933305790484) (lf 4094074909) (lf 16712016073) (lf 13422952464)) (node (lf 1351843) (lf 118211393167559) (lf 16980599003) (lf 1335363))) (node (node (node (lf 22541666164741) (lf 14362173526) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 14094467220) (lf 3522847)) (node (lf 10268876947) (lf 1499191) (lf 1843297) (lf 3408225)) (node (lf 1269787) (lf 1135011022429847708) (lf 16980484269) (lf 13087473688)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 210015244632158) (lf 16912449571)))) (node (node (node (node (lf 1106053) (lf 13423247412) (lf 1106053) (lf 1106053)) (lf 100617059360903) (lf 15906513101) (lf 141304291885280)) (node (node (lf 7379454313395251101828) (lf 17047576702) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 14967070875) (lf 3522863)) (node (lf 30238247673863) (lf 136901614297257) (lf 127558517031076) (lf 3252619)) (node (lf 88521223397525) (lf 1144019321196298414) (lf 7449944145) (lf 123155772080156))) (node (node (node (lf 78582687194285503361908741) (lf 136351656640566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101716168335497) (lf 14966972615) (lf 3522821)) (node (lf 10035389090457605750796) (lf 401449) (lf 53332690001951) (lf 3350935)) (node (lf 100615985488019) (lf 12685107355) (lf 1071983720075411622) (lf 3506559)) (node (lf 123705863954589) (lf 13758963909) (lf 1024121) (lf 10604077086))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 114912724066449) (lf 3375385)) (node (lf 14161240211) (lf 1387141674136010772) (lf 140202699612375) (lf 3293515)) (node (lf 101715094462613) (lf 8389107741) (lf 893035) (lf 9664552976)) (node (lf 1351717) (lf 118210990497927) (lf 9372081034554964132026) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 139652339056726) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 52232641372183) (lf 3211559)) (node (lf 99516339658901) (lf 170428463505430) (lf 193520556802128) (lf 3514795)) (node (lf 102815008792731) (lf 8523341883) (lf 1957999) (lf 126454038577176)) (node (lf 56628003282983) (lf 647245) (lf 1720444884026638398) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 15906480269) (lf 3187075)) (node (lf 112710479126669) (lf 12819226767) (lf 68725987057755) (lf 3506485)) (node (lf 47832446984211) (lf 136901614280857) (lf 61029808136231) (lf 3473785)) (node (lf 846764701413228692) (lf 21475344444) (lf 1657385143260479568) (lf 138548935098396))) (node (node (node (lf 11074117765) (lf 1638595) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 16040714383) (lf 3211529)) (node (lf 7674638256168252850312) (lf 97318390276241) (lf 52232909938719) (lf 3473729)) (node (lf 118208171532423) (lf 16845856923) (lf 66527500754985) (lf 86871082516496)) (node (lf 88521223381137) (lf 1679557) (lf 25233924200) (lf 11274616867))) (node (node (node (lf 13355901063) (lf 15436677222) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 1761491) (lf 3490073)) (node (lf 29138736029715) (lf 103916265447573) (lf 122609976598687) (lf 3424599)) (node (lf 101715631349909) (lf 139100906021045) (lf 1925347) (lf 85772107743256)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 139105067180221) (lf 15435874339))) (node (node (node (lf 110511187370119) (lf 136354475212896) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3375401)) (node (lf 12147957909) (lf 105015777091751) (lf 140752589668560) (lf 3457383)) (node (lf 981871590655615122) (lf 4228243487) (lf 8523735119) (lf 138548666662936)) (node (lf 30239724199943) (lf 1679555) (lf 141304358756543) (lf 13423149096)))) (node (node (node (node (lf 1597587) (lf 139650057355316) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 6376005711) (lf 3260675)) (node (lf 9961593105864873598982) (lf 1450033) (lf 68725987057693) (lf 3473719)) (node (lf 100615582834835) (lf 1116994424628740248) (lf 13208364209916567142438) (lf 3219847)) (node (lf 10551960982613777399830) (lf 1597507) (lf 1657384043480219696) (lf 92369580261406))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 6510223437) (lf 3211535)) (node (lf 1234000593027235859) (lf 12550840499) (lf 140202833862875) (lf 3195205)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 15638257833) (lf 98965710602256)) (node (lf 725166411895472272) (lf 56630687948871) (lf 17181909176) (lf 12214255651))) (node (node (node (lf 13745036271623) (lf 16913072252) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 14430134419) (lf 3391773)) (node (lf 10182728842672787832836) (lf 846777897163571348) (lf 9371954918371161194654) (lf 3277149)) (node (lf 828750302635278484) (lf 139100905971869) (lf 8389500973) (lf 92369177608216)) (node (lf 99517145063557) (lf 114912455614661) (lf 140754468946108) (lf 1335403))) (node (node (node (lf 110510650499205) (lf 136354877866086) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 122060220809366) (lf 3506473)) (node (lf 6641530511650192507012) (lf 855785096552530070) (lf 140752589553824) (lf 3309933)) (node (lf 33537050976269) (lf 96114251522628260181950494) (lf 140203773452495) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1153061709118554302) (lf 11275165736))))) (node (node (node (node (node (lf 155653) (lf 100067638165556) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 7315628109) (lf 141304359002337)) (node (node (lf 110511187435657) (lf 16912449643) (lf 110511187435657) (lf 110511187435657)) (lf 91277957943850287122137102) (lf 6376104027) (lf 3260715)) (node (lf 17044108140551) (lf 101717107974297) (lf 15906414757) (lf 3457393)) (node (lf 10478164998020038606868) (lf 140200551833775) (lf 1076488969238724782) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 14966989007) (lf 3449251)) (node (lf 96217938911367) (lf 3288703017) (lf 53332690034719) (lf 3211583)) (node (lf 100615582834823) (lf 4228341787) (lf 1071984270166999206) (lf 3408255)) (node (lf 8191210140077751713934) (lf 1728707) (lf 1859763) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 16644595832) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 114912858284177) (lf 3178773)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 140202833862863) (lf 3195211)) (node (lf 1261021641035644936) (lf 8389107765) (lf 16712016041) (lf 117657408552976)) (node (lf 1368227) (lf 127007486189767) (lf 16980598971) (lf 1597603))) (node (node (node (lf 22541666230281) (lf 15772336214) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 14094467220) (lf 3178789)) (node (lf 10537312403) (lf 34638307581975) (lf 53332690051153) (lf 3440993)) (node (lf 10404369013426501156891) (lf 1564735) (lf 15906480301) (lf 13423018008)) (node (lf 6641602578041397330052) (lf 1044945627757707400) (lf 210015244632126) (lf 16912769148)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 14027432077) (lf 141304291852512)) (node (node (lf 9887797121270329483268) (lf 138555109113976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 14698569883) (lf 3375413)) (node (lf 47830433718279) (lf 136901614297241) (lf 129757540286628) (lf 3375481)) (node (lf 103914654638229) (lf 1144019321196232862) (lf 7449747505) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 16040714439) (lf 3547567)) (node (lf 10035389090457605734408) (lf 3288670225) (lf 69825498701903) (lf 3375425)) (node (lf 118208171532435) (lf 16845873339) (lf 1908841) (lf 3539327)) (node (lf 88521357598865) (lf 1646789) (lf 991285) (lf 136350046027806))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 123709085556881) (lf 3408153)) (node (lf 7748434236364146507923) (lf 101716973740181) (lf 122610245099679) (lf 3342667)) (node (lf 88520954929289) (lf 33538661785629) (lf 909419) (lf 136349106503696)) (node (lf 29140078370853) (lf 127007083520135) (lf 2072701) (lf 14362632278))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 188022797295686) (lf 3227943)) (node (lf 10537345173) (lf 170427993604118) (lf 141302345490641) (lf 3539297)) (node (lf 120407194837147) (lf 4228309039) (lf 8523735143) (lf 10201423896)) (node (lf 30239321546759) (lf 745549) (lf 141304358985967) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1062963875027648652) (lf 3195139)) (node (lf 112710479093893) (lf 16040583343) (lf 53332555816989) (lf 3522869)) (node (lf 47832447049751) (lf 136901614182553) (lf 1612349146718330950) (lf 3506553)) (node (lf 846764701413228684) (lf 175926021685296) (lf 1657385143260479536) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 3227913)) (node (lf 7674638256168252833928) (lf 97318457409704) (lf 69825364418591) (lf 3506497)) (node (lf 118209782210711) (lf 9224227824150620029082) (lf 8121032745) (lf 9663963152)) (node (lf 123705863938201) (lf 13758931077) (lf 141303956185273) (lf 11275624488))) (node (node (node (lf 13356032135) (lf 1638507) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 1794259) (lf 3522841)) (node (lf 15944596496389) (lf 101716973625493) (lf 140202699579551) (lf 3473751)) (node (lf 101715094446217) (lf 139100906021021) (lf 2056427) (lf 86871619387416)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 141304224653501) (lf 15436374118))) (node (node (node (lf 110512261111943) (lf 138553498501216) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 1540282755446259734) (lf 3408169)) (node (lf 10537312389) (lf 101717107859607) (lf 123709957996704) (lf 3506535)) (node (lf 981886983818403986) (lf 8523341871) (lf 8523735087) (lf 139648178307096)) (node (lf 56628540203047) (lf 1794253) (lf 140204578824415) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112224777) (lf 7449747535) (lf 3293443)) (node (lf 87420906365063) (lf 3288719401) (lf 12839492372788972978204) (lf 3506487)) (node (lf 118207768879251) (lf 1116994424628641944) (lf 128108608413863) (lf 3391869)) (node (lf 7010483411371519295630) (lf 565315) (lf 2056419) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 53331750395921) (lf 3293455)) (node (lf 10134659219) (lf 12148170899) (lf 123710025195679) (lf 3227975)) (node (lf 1253401) (lf 8389107771) (lf 136904835915977) (lf 100065222246416)) (node (lf 1335331) (lf 56630687883271) (lf 16712007864) (lf 12215148598))) (node (node (node (lf 22541129293831) (lf 17047289982) (lf 22541129293831) (lf 22541129293831)) (lf 7315234853) (lf 14161584277) (lf 3490077)) (node (lf 10182836931262867980292) (lf 828761849185206420) (lf 9371954918371161129118) (lf 3211615)) (node (lf 828746454143238280) (lf 139100905906333) (lf 7315497005) (lf 98966247473176)) (node (lf 12148088997) (lf 110514274869385) (lf 139105000063164) (lf 1925283))) (node (node (node (lf 92919001325701) (lf 138553901154406) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 118211594469526) (lf 3522857)) (node (lf 1237015) (lf 828762948696850582) (lf 1892579) (lf 3342701)) (node (lf 51129237020685) (lf 105015911309471) (lf 140203773452463) (lf 92369446043676)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 1153061709118423230) (lf 15771959336))))) (node (node (node (node (node (lf 155655) (lf 12080144436) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 6241755149) (lf 141304358969569)) (node (node (lf 110512261177481) (lf 16913358972) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 6241869851) (lf 3309867)) (node (lf 30238650343447) (lf 136901614297269) (lf 129757943185604) (lf 3482023)) (node (lf 10478164998020038606860) (lf 140200551833759) (lf 1144045712696787118) (lf 13423050780))) (node (node (node (lf 2483134469) (lf 126456051843126) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331913224) (lf 16040730831) (lf 3482023)) (node (lf 113810124955783) (lf 401453) (lf 53332690001999) (lf 3277119)) (node (lf 118207768879239) (lf 1414164371881811994) (lf 1044962122311188646) (lf 3441023)) (node (lf 88521357631641) (lf 178125984538690) (lf 1728691) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 123709085573265) (lf 3227925)) (node (lf 14161207443) (lf 1482805) (lf 123710025097375) (lf 3244363)) (node (lf 153933305790472) (lf 4094009373) (lf 15638012073) (lf 123154966773776)) (node (lf 1466531) (lf 113812943986823) (lf 17114816731) (lf 1638435))) (node (node (node (lf 9739988966106397196292) (lf 136353804124246) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684992677) (lf 1605780) (lf 3227941)) (node (lf 12147925139) (lf 1396149973036613654) (lf 193520556818524) (lf 3473761)) (node (lf 10404369013426501148690) (lf 4228341815) (lf 139104127393965) (lf 117657945423896)) (node (lf 1368103) (lf 1044949476249747592) (lf 210015244501054) (lf 17046683683)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 127005338427527) (lf 15906480325) (lf 141304157634784)) (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 16846119067) (lf 3391797)) (node (lf 47832447000599) (lf 101716973658265) (lf 129757942939812) (lf 3424633)) (node (lf 6936696433977169445004) (lf 175926021685296) (lf 7315529777) (lf 10469859356))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 13893165199) (lf 3383707)) (node (lf 7674566190327676371080) (lf 401425) (lf 69825498701855) (lf 3408193)) (node (lf 118209782145171) (lf 12819325083) (lf 8121032807) (lf 83572547584016)) (node (lf 123705863954585) (lf 13490495621) (lf 1024053) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 14362935382) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 123709085524113) (lf 3424537)) (node (lf 1220629) (lf 99517816152213) (lf 140202699612319) (lf 3211601)) (node (lf 101715631349911) (lf 95509714816837451367415836) (lf 1941739) (lf 138548129792016)) (node (lf 29139809902597) (lf 127008023109831) (lf 1711436585126035516) (lf 15033172003))) (node (node (node (lf 110510650499207) (lf 15033262176) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 188022797295638) (lf 3309863)) (node (lf 99516071190661) (lf 1396149973036613654) (lf 123710025113761) (lf 3359079)) (node (lf 102815008776339) (lf 4228309023) (lf 7449927759) (lf 15771828248)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 141304358985951) (lf 11274838056)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 8486322024707295297670) (lf 1695823) (lf 3227907)) (node (lf 918828892453707908) (lf 16040452239) (lf 68725987057741) (lf 3359031)) (node (lf 47832446984199) (lf 833265998702641304) (lf 1612349146718330918) (lf 3539321)) (node (lf 846764701413179532) (lf 21475344432) (lf 1657385143260282928) (lf 10603487262))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 1712209) (lf 3326217)) (node (lf 1204243) (lf 97318457409680) (lf 105785658223678075989245982) (lf 3522881)) (node (lf 118209782145159) (lf 1548349) (lf 16712016103) (lf 10939924496)) (node (lf 123705863938193) (lf 1613957) (lf 17181909224) (lf 12080021539))) (node (node (node (lf 7305658333200028598407) (lf 1925320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 1728659) (lf 3293467)) (node (lf 29139004497941) (lf 103915996881045) (lf 140202699514015) (lf 3490135)) (node (lf 6789122479188201341064) (lf 103915996946589) (lf 1941613) (lf 10200834072)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 140754468946156) (lf 876579))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 122609976631495) (lf 3424553)) (node (lf 12147990677) (lf 105015642742935) (lf 140752589668512) (lf 3539303)) (node (lf 981886983952621714) (lf 8523341855) (lf 69826438291503) (lf 86871887822876)) (node (lf 56628540137479) (lf 1695939) (lf 140204578824383) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 6375989319) (lf 3326211)) (node (lf 113809185431687) (lf 3288719401) (lf 1826911) (lf 3522871)) (node (lf 87421443301511) (lf 1116994424494424216) (lf 127008828350631) (lf 3416479)) (node (lf 8191075032088930599054) (lf 581699) (lf 2056403) (lf 100066161770526))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 6510223377) (lf 3457297)) (node (lf 10403094675) (lf 12550856883) (lf 123710025162959) (lf 3293511)) (node (lf 13745439023113) (lf 33539064504349) (lf 136904835915945) (lf 9664225296)) (node (lf 303139) (lf 12027664488512300269574) (lf 140754200363192) (lf 548899))) (node (node (node (lf 22541666164743) (lf 123159664394326) (lf 22541666164743) (lf 22541666164743)) (lf 4094009357) (lf 1720516) (lf 3522845)) (node (lf 86321931657363) (lf 846776247694688404) (lf 9371954918370892693662) (lf 3318163)) (node (lf 828750302635278472) (lf 851282596235411612) (lf 13429788191944845393964) (lf 100065759117336)) (node (lf 11342749829) (lf 1044949476249747652) (lf 140754468831420) (lf 16643981347))) (node (node (node (lf 110511187370117) (lf 139653412798566) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 122060220711062) (lf 3162411)) (node (lf 17044108140563) (lf 855785096552431766) (lf 15906709701) (lf 3285391)) (node (lf 51131384569877) (lf 140200551866551) (lf 131407143362735) (lf 98966515908636)) (node (lf 100617059377319) (lf 6241787981) (lf 1153061708313116862) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 14027432133) (lf 141304224751841)) (node (node (lf 110512261243017) (lf 17046683755) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 16846151899) (lf 3326251)) (node (lf 47830836387863) (lf 101717107875993) (lf 129757943185572) (lf 3539313)) (node (lf 10478164998020038557708) (lf 140200551768223) (lf 7449976913) (lf 117658213859356))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 101716168335525) (lf 14027448463) (lf 3514795)) (node (lf 44533509398537) (lf 3288670225) (lf 69825498701911) (lf 3326271)) (node (lf 118209782161559) (lf 12819341499) (lf 1071984270166769830) (lf 3473791)) (node (lf 88521357631633) (lf 13758963909) (lf 137454121795762) (lf 126454441230366))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 123709085556937) (lf 3277077)) (node (lf 12013756563) (lf 33538661720085) (lf 140202833862815) (lf 3260747)) (node (lf 153933305774088) (lf 8389107757) (lf 136904835670185) (lf 126453501706256)) (node (lf 1859747) (lf 127008023060679) (lf 17114816699) (lf 1638563))) (node (node (node (lf 9740061023700435124228) (lf 138552827412566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11611185293) (lf 1761367) (lf 3309861)) (node (lf 86321931657349) (lf 170428463505446) (lf 193520556818512) (lf 3490145)) (node (lf 87421711769747) (lf 4228341791) (lf 1135037413930401964) (lf 123155503644696)) (node (lf 30239724216359) (lf 1044949476249731208) (lf 1720444884026638398) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 13758931085) (lf 3162371)) (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 1126021967331868826) (lf 3424565)) (node (lf 47830836371475) (lf 136901614280873) (lf 1892455) (lf 3449251)) (node (lf 720662262378037388) (lf 175926021685296) (lf 7047094321) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 1638467) (lf 13221568645) (lf 13221568645)) (lf 128105521160357) (lf 16040845519) (lf 3178761)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 69825364451415) (lf 3440961)) (node (lf 100615985488007) (lf 12550824091) (lf 7047274537) (lf 85771570872336)) (node (lf 123705863954577) (lf 13490495621) (lf 2039929) (lf 139648580960286))) (node (node (node (lf 11208417415) (lf 15034024032) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 941365585509941392) (lf 3473689)) (node (lf 15944596496403) (lf 103916265447589) (lf 140202699579599) (lf 3359063)) (node (lf 101715094462601) (lf 103916399665309) (lf 1958123) (lf 139647641436176)) (node (lf 10773096719422698307588) (lf 127007486173319) (lf 141304224768237) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 188022327394326) (lf 3326247)) (node (lf 10268876933) (lf 101717107957927) (lf 141302345375905) (lf 3424615)) (node (lf 837756402579759250) (lf 8523341879) (lf 7449927727) (lf 136349643374616)) (node (lf 56627600613383) (lf 1695949) (lf 141304358887647) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 5436465223) (lf 3252619)) (node (lf 9961593097067841052678) (lf 8781505959783715618958) (lf 53332555702301) (lf 3424567)) (node (lf 87421443301523) (lf 1116994424628740264) (lf 1612345848116068390) (lf 3187075)) (node (lf 1302559) (lf 21475328048) (lf 1657385142991847472) (lf 10940039198))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 6510223439) (lf 3178765)) (node (lf 1543675923) (lf 12282405043) (lf 123710025195735) (lf 3547567)) (node (lf 7895918115861830975622) (lf 4094124085) (lf 15638257865) (lf 92368640737296)) (node (lf 123705863905425) (lf 1630279) (lf 140754200363192) (lf 12080930868))) (node (node (node (lf 1122313) (lf 16644636792) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14698602707) (lf 3326235)) (node (lf 29138736029701) (lf 846777897163571364) (lf 9371954918371161194702) (lf 3539287)) (node (lf 720660063086346376) (lf 139100905971885) (lf 8389501005) (lf 10939990040)) (node (lf 11611218085) (lf 8486466157489704943750) (lf 1153060609606910140) (lf 1925155))) (node (node (node (lf 92918464454789) (lf 15435915366) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 122060220809414) (lf 3457321)) (node (lf 12147925125) (lf 855785096552530086) (lf 1153045214564843680) (lf 3178861)) (node (lf 1286173) (lf 69823216672799) (lf 110621361574202983892762670) (lf 10469269532)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 1153061709118554334) (lf 126455112319016)))) (node (node (node (node (lf 872488965) (lf 13423263798) (lf 872488965) (lf 872488965)) (lf 10920940892388331929636) (lf 7449862223) (lf 3350935)) (node (lf 96217938927759) (lf 3288719377) (lf 53332690034775) (lf 3440955)) (node (lf 100615985504407) (lf 4228358203) (lf 131407143297191) (lf 3359103)) (node (lf 8191210140627843104918) (lf 1614019) (lf 2056371) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 3522833)) (node (lf 12013707411) (lf 12282388627) (lf 140202833862871) (lf 3342663)) (node (lf 1261021641035644936) (lf 4094074925) (lf 128108608430249) (lf 13087408144)) (node (lf 319523) (lf 12027736546106338197510) (lf 17114833147) (lf 1597475))) (node (node (node (lf 13745036271621) (lf 126458199326806) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 1720468) (lf 3490079)) (node (lf 99516071190675) (lf 846777897163456660) (lf 9371950412022486253726) (lf 3375457)) (node (lf 828750302635262088) (lf 1135011022429913260) (lf 16980484301) (lf 10201096216)) (node (lf 12148121765) (lf 936859236700815496) (lf 2089087) (lf 16644333688))) (node (node (node (lf 110512261111941) (lf 16643981419) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 999917328870719638) (lf 3195179)) (node (lf 30238247673875) (lf 855784546461073558) (lf 15906709669) (lf 3309935)) (node (lf 51131384569869) (lf 140200551866527) (lf 140203773255855) (lf 100066027552796)) (node (lf 96218610196615) (lf 7315529805) (lf 1148555359906676926) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa448c36d0721 0x2092449c3b9094a 0xcd42ed48958a5a 0x193438786e2912f) (w 0x226e15b82f89133 0x63244ec3770bc9 0x11c244fc26504ce 0x133c23b48a18952)) (q (w 0x229639086ce9147 0x1b4c31286f10a2d 0x229e39086948c4b 0x504454c2e90c92) (w 0x22b6256889c9157 0x148a457c71d0e35 0x15ac2f148b18b46 0x116c0ed82dc9167))) (q (q (w 0x27405748b58b4a 0x17da04ac3f9012a 0x2f40b7409d8b3a 0xca40ba40af8312) (w 0x19220b7c18f032a 0x22e623688b7914a 0x1b4431187250bc9 0x1d2c15387fc8c47)) (q (w 0xfe245dc06900de 0x6a45ec4c50976 0x117422f803701c6 0x23062ce845e917f) (w 0x44c17448c38baa 0x231e2df85d4918b 0x1c7a464c12108f1 0xeb423048cb8e42)))) (q (q (q (w 0x41c45048cd81ee 0x233e30088c69143 0x572468c30f0b75 0x1c7432c48d3835a) (w 0x117a370c6e10cb3 0x1c7435648d581e2 0x236638c86c291af 0x1b7a46dc5bf0bb1)) (q (w 0x237e38f88dd8e42 0x14ec2dd48e189ce 0xc3418887fc91c7 0x239e30085b491cb) (w 0xbe2347c70f0d1d 0x15043b748e9870a 0xeac1f148eb8ec6 0x23be2a2850491db))) (q (q (w 0x149246ec8dd0d9d 0x1ba437348f1840a 0x139c47ac6b311e7 0x23e646b868c91ef) (w 0x1ca247dc4c108f1 0xe9c22e48fd8c4e 0x1fa4189881491ff 0x16fc2eb48e591ca)) (q (w 0x240e15b88e89203 0x1792482c3c908f9 0x1c84355490786de 0x242e30188da9213) (w 0xb9c486c8a70d55 0xc4c3bd490f872a 0x3c43be49118f1e 0x24561d384649227))))) (q (q (q (q (w 0x176a48bc1a50339 0x3c43f449198aaa 0x247607888089237 0x1bb448fc7210e01) (w 0x248e07888029243 0xe52492c5470b75 0x189c32d4927921a 0x24a607888168cb7)) (q (w 0x139a495c0f11031 0x1b74364492d8dbe 0x24be11f83ed0d0a 0x24c607282bb05b1) (w 0x1a1a499c0e50035 0x55a343c23f0c3e 0x114422f493581d6 0x24e610182fc926f))) (q (q (w 0xe5249dc3590bb1 0x134c464493d86c6 0x244e07589129193 0x200a49fc8f50729) (w 0x1faa4a0c7e9060e 0x25064a0830d0606 0x250e3bd83070efd 0x25161f1840707c9)) (q (w 0x6a4a3c71d0d19 0x11ea421c7df1086 0x38c23249498792 0x25361ac82d89297) (w 0x25324a7c1fd05f9 0xdf4127494d856e 0x2426484871e86fb 0x16942314951872a)))) (q (q (q (w 0x76c1d582dd12a7 0x255e30085b692ab 0x1e924acc5a508f5 0x8da4adc1b3034a) (w 0x1c324aec1c10386 0x13d2386c6af0e1e 0x131c0d0495f835a 0x1bb639086ec92c3)) (q (w 0x123a4b1c5a505f5 0x196c0c049658b82 0x8fa4b3c2c90d22 0x131c27b46858d0a) (w 0x247c38f4969835a 0x247e48488b28e3f 0x25ae31686cf08d9 0x25be273896d8dbe))) (q (q (w 0x70c0e282fb0f75 0x25be253896e92e3 0x25ce1e683c31099 0x6a4bac90d0721) (w 0x1a541754977876a 0x3dc49949798c5a 0x25ee01a84649267 0x1424113826903c6)) (q (w 0x16ec0e183ab0a0a 0x114c48a83f892fb 0x24cc4c0c45f12ff 0x218c0e1897d1307) (w 0xe9c079846492fb 0x114c22a83f90036 0x25fc45f4985917e 0xeac230497f81d6)))))) (q (q (q (q (q (w 0x26061d08980930f 0x262607780e10035 0x243a4c0c3a11302 0x1804434836f0552) (w 0x10d402b83e69317 0x263e1da8460931b 0x117a4c8c45108f1 0x3dc4c749899312)) (q (w 0xb9648682e4931f 0x17fa4c4c4511311 0xc143ae49938b3a 0xc4440149958eb6) (w 0x26224cac9950616 0x16b43b849978386 0x266e24e89069333 0x11724cec36f121d))) (q (q (w 0xdbc173499f8762 0xdbc4ba82e69343 0x1c6e46b871a9347 0x19ce346871d0ce5) (w 0x66c214848909ad 0xf0c4bf48d78342 0x11cc31586d692ff 0xf0c4c049a58d3a)) (q (w 0x14224c0c0530386 0x114c1fc49a78756 0x119401a89a69353 0x260a4d6c3a71357) (w 0x115422e49838386 0xe9c4d6801b135f 0x26b602981c30742 0x261a4ccc5c11331)))) (q (q (q (w 0xeb422e49b188a6 0x169c4d880bf0036 0x26b41fc84531332 0xe841e189830eb6) (w 0x147428d80530386 0xaa41cb476d8eda 0x26b631686ab1333 0x18840e4868d0591)) (q (w 0xdc05d801a8c43 0x26c622e845f08f2 0x267a3b6c76d0ec5 0x114445f49b388a2) (w 0x14c0e183a107a6 0x26de18a85ba936b 0x1a6c31386d508d5 0x189e1b784a705ce))) (q (q (w 0xe5a4dcc6ab0721 0x1c3c36849bb8692 0x11aa4dec7250da3 0x270631689bf8d9e) (w 0x1a5a4e1c5bf0bed 0xb9c34bc7250e1e 0x1c2430a49c58bca 0x26fa4e3c0070d02)) (q (w 0x9a42b349bf894e 0x93a4e4c5050a12 0x254c16d49cb86ae 0x19d6387867492a7) (w 0x139a4e5c3511395 0xadc16d49cd91e6 0x2746253846a939f 0x14124e9c16b091d))))) (q (q (q (q (w 0xdbc1ca49d58abe 0x27662af850693af 0x93a4edc1a70341 0x17924eec35306b6) (w 0xcb41c449df91be 0x18721c4c1a1033a 0xaec065461d8c3e 0x278637486d48c3f)) (q (w 0xd8c2f249e38d36 0x279e15e824e93cb 0x169a4f4c36f1389 0xddc4e249eb8b82) (w 0x146c2da49ed895a 0x27c62e3824e93df 0x11c44f1c9e305d5 0x69c3c049f3821a))) (q (q (w 0x18ac32949f58e7a 0x27de21e84e68ca7 0x185630b8615000d 0x51230bc169033d) (w 0x3ec0a049f980c6 0x82c4f382f893f7 0xadc16b49fd8386 0x19ee315867a93ff)) (q (w 0x93a34ec62b0d39 0x18ac3494a018402 0x271e4e3823e8d27 0x8fa501c1df13fd) (w 0xd8c2ff46818d02 0x1b1636283ec940b 0xd3e1aa834f049d 0x1b94381c7050e05)))) (q (q (q (w 0x28262748599140f 0x282e2e284cd13a5 0x192a506c2b1049d 0x1c1a346c68d0e3a) (w 0x18ae35a85990c56 0xb0a507c26505b1 0x1a544d040c7818e 0x284e21e87409423)) (q (w 0x141a50ac3051135 0x183c0034a178ac2 0x1c1433b460f8c22 0x178233bc64f0c23) (w 0x11ba36ac6d511fa 0x278e08688fd93c6 0x5124f8c55313e1 0x5ac1fc4a198212))) (q (q (w 0x1936387864c82d7 0x28760a08a1b8d5e 0xbb250fc0cd0281 0x16fc2fc4a2186da) (w 0x2896083879c9447 0xd043d089db0f09 0xaa41ca839706ea 0xf0c21487f10e82)) (q (w 0x1aac1cb49db885a 0x28a6253884c944f 0x28ae0a080cd08bd 0x70c1d084511361) (w 0xf0c4be49b180a6 0x14c1d089b11452 0x129c24e851d0a36 0x25cc4be884c9453))))))) (q (q (q (q (q (q (w 0x147428d80530742 0x16ec179899112e7 0x18b44df497d8a36 0xd8c21e89da937f) (w 0x1aac36f839509ce 0xedc1548809137e 0xe8423383d30fe2 0x17044cf83f893b7)) (q (w 0x10a423a85a70aa6 0xe844ed897d109a 0x814514851d00a6 0x146c2dd82ef05e6) (w 0x25f647f83f888eb 0x139a4cfc5a70b82 0x11940668147131a 0x267a4c6c6df0c92))) (q (q (w 0xeac4c649a99352 0x11d41e38973137e 0x1db4514851b076e 0x147428d89a688eb) (w 0xe441a0880892e7 0xdbc508862d0d56 0x18b60f28785103e 0x18b445f84511099)) (q (w 0x25cc02981c30742 0x18b628d85bb044e 0x18b44c6c627103d 0x16ec18a822712e6) (w 0x11d428d81e5076e 0x21a41e3885a88eb 0x18b60f283b713e6 0x12744d889e310d1)))) (q (q (q (w 0x7941db882d0c5a 0x1db44f784750c02 0xe9c4d5801a8c5b 0xbbc4cf89a908aa) (w 0x18b442d83c30b76 0x70c1d084751112 0x180428e851b00a6 0xf0c4c1447593de)) (q (w 0x25da316c0530742 0x24cc22f846508aa 0x11d41d081c300a6 0x25ce18285ba88eb) (w 0x146c46849778422 0x267e28d85ba9307 0x10a440088c10bfd 0xe843f983d30c4e))) (q (q (w 0x1fac1458937076e 0x18b44cf83050422 0x24cc28f81e50ff6 0x260c1d081c300a6) (w 0x26a61da8508933f 0x26b4367c6cf08dd 0x1db41db884d021a 0x92c3168335133e)) (q (w 0x92c316820b103e 0x114445f8360933f 0x14c0e183a1133e 0xd86124824108ea) (w 0x115416e80390035 0x24cc22f84650b4a 0xd841d081c300a6 0xe5c50d814486c3))))) (q (q (q (q (w 0x260c1b08976917f 0xd8628d80530386 0x51a4bbc3850bfd 0x16b4415498381ae) (w 0xe844c283d2933f 0x6424c2c0530386 0xf1c4da49ab82ce 0x11d44cf4985930a)) (q (w 0x11e407d82ea935b 0x26d61e388589363 0x278c43349bf88ea 0x7941db85ad137e) (w 0x26b64d684750eda 0x237623888dd09cd 0x11924dfc1070f41 0xf0c42c49db876a))) (q (q (w 0xeac1f349e388ea 0x1ab431089a693e7 0xd0406a82a9072e 0x278c4c283d30f22) (w 0x147428d80530742 0x8143ff88850eda 0x11d44da8475135a 0x135a4f1c5ad0c43)) (q (w 0x17b621485ed090e 0x118a508c4ad0bc9 0x129c4004a1b819a 0xafc2d34a298fe6) (w 0x59c0654a2d88aa 0x115415f80e3145f 0xd844f188089463 0x27ca519c3c313c7)))) (q (q (q (w 0x5142748057086a 0x1c8424c86490dbe 0x4344c286cf0efa 0x200c40588171026) (w 0x11d43b683b7135a 0x278c1e38a3306c2 0x17144be476d8a36 0x129c40c85ff0b3a)) (q (w 0x26624bec813093a 0x139437386e90d66 0x1df424c834912fa 0x202c40987e9130a) (w 0x28cc1b0851f0742 0x1db41788309078e 0x16b428d89e30b76 0x1b9c31088168dcf))) (q (q (w 0x202a1b0c47506c2 0x180440c86271312 0x16d44ca8311102e 0xedc0e181e50b76) (w 0x4ec28d80530742 0xc2c2dd447586c2 0x1b9e1b0851b0c43 0x1a5634a87210ce1)) (q (w 0xd8402983a1132d 0x1fac31387f28edb 0x25f618985ba8c4f 0x16d24c2c3610a36) (w 0xedc4c688211316 0xedc0f289850c4e 0x189e3b686e70a36 0x216a3b6c45508bd)))))) (q (q (q (q (q (w 0x146c31385b50c02 0x84412589808c4f 0x70c31385bb0626 0x1b9c1b0851b00a6) (w 0x189e153874c8497 0x261627085df0c11 0x26d2487c36d121d 0x22144bf498b8496)) (q (w 0x21640e183a100a6 0x264a4bfc24b06c2 0x544108845f0516 0xf4c21485bb0626) (w 0x260402983a10386 0x261444788850a3e 0x146c1b086e70496 0x14c1d081c31312))) (q (q (w 0x3242d3498986c2 0x17b426680c702e6 0x44c3d681a10336 0x1aac39086cf01f6) (w 0xa3414582a9072e 0x70c10887ff0492 0x219c4158053076e 0xd044c4898b12fa)) (q (w 0x2614447897f0f22 0xd84270851d0a36 0x1b9c1258475058a 0xb9a063c51b0b6a) (w 0x16b4063419b86da 0xcc419785a6818f 0xfb446c86da8497 0xca41af4331896a)))) (q (q (q (w 0x11d6043815e86bf 0xe5a25ac0fb08dd 0xc442dd451d854e 0x204c4c088088bdb) (w 0x16ec06383610622 0xb941ca40c78a36 0xd862d6887285cb 0x6840cf842d02d5)) (q (w 0x223a0b5c3a1117a 0x21d430386cf8b5a 0x1b9e4f780c70db7 0x1c86214842109e5) (w 0x2064444862d10b5 0x15542c946e78dce 0x18141e1884e9027 0x22f606389ef0dce))) (q (q (w 0xf4a46cca1d072d 0x18041b0462d8c5a 0x27bc373897d8c0a 0xe84316497f818e) (w 0x203445e886f00a6 0x27bc373860512fe 0x1144230462d818e 0x18b41e3884e917b)) (q (w 0x31c4f786e70c0a 0x12cc1ba85e48c5b 0x25fe04f80b08dcf 0x1c924c0c56b0bc1) (w 0x13ec29249858e1e 0x23c0ca49898a6a 0x26362bd824e9317 0x11ea4c9c4bd08ed))))) (q (q (q (q (w 0x11ea4cbc12d08b2 0x131c2fd49ad88a2 0x1ae638c86b8936b 0xbea4f1c5410b75) (w 0x16124f7c05100a6 0x99c0ca4a1d8856 0x24ce1d089329467 0x24862c989210a25)) (q (w 0xb6a51ac4fb0a45 0x28de076815f005a 0x17a244ec4b31139 0x17a6377870f0e4a) (w 0x13e2387c0f105b5 0x26143774a39888e 0x17a62f485128ddf 0x1bc216ac2d50a15))) (q (q (w 0x12cc3d646f18e0a 0x5624c2c867111e 0x16ea51dc15d0056 0xedc2924a3d8a6a) (w 0x22943854a3f83ca 0x5a41994a4188da 0x291629888509487 0x682523c04b0a49)) (q (w 0x3c42304a49893a 0x29362d182d69497 0x1a527c5a305b5 0x12fc23e461d8c3a) (w 0x294e155874e94a3 0x2c252ac09f0341 0xe0c1be4a578136 0x29660f082da86fb)))) (q (q (q (w 0x17e452dc28f05ed 0xbea52ec5bf0706 0x297e15b889b0516 0xe4c530c9090bcd) (w 0xf2c1f24a638ad6 0x283e50782da94cb 0x164a531c2a914c5 0x15a42ff4a678ad6)) (q (w 0x1ad635b86b494d3 0x226a1c9c72b0726 0x26f4236489b86fa 0x10ca535c4b30dce) (w 0x29744e54a6d8142 0x13c17b4a5d856e 0x198635b866094df 0x1752538c11f02b1))) (q (q (w 0x1c341ca4a7389fa 0x21ec1a4878a94eb 0x21641a4878494ef 0x169428182da94f3) (w 0x3c446a84651186 0x1b9c1ba895094f7 0xadc08f88e892a3 0x1eb4089882a94fb)) (q (w 0x17542cd850a94ff 0x93c1bf85fa9503 0x7141614a8393e2 0x17262a985c88587) (w 0xf5a2c0c54f0b01 0x153c2c143d78742 0xf561d083d48b07 0x8421e9c3a107a5)))))))) (q (q (q (q (q (q (q (w 0x70c10a42118386 0x84e0e18212842b 0x159a2c2c54f0b09 0x7040f145678a9a) (w 0x29f61818a7c83c7 0x157250ec54f1439 0x6fc0fb455d8a92 0x7ee0df81fa83ef)) (q (w 0xe920fcc1bf03f1 0xe741de439b8736 0xef61ce83be874b 0x73a1dfc54b0aed) (w 0x6f40e841cf837a 0x15de184892483a3 0x5aa510c1131441 0x5404a416b8352))) (q (q (w 0x186e30d8006812b 0x1a309c613000d 0x18a401440078c32 0x2e632080b88053) (w 0x8fa30cc67d047d 0x1a0c11f46298cfe 0xa0e3448282847f 0xfb2192c69f0649)) (q (w 0x1b0c1f646418d82 0x19fe36383ec8cfb 0xfb2341c6c907d9 0x1c7405c43ed8d96) (w 0x18f6382863c8173 0x197a328c6e90ca1 0x1adc32e465f8dd2 0x18fe35b863e8cbb)))) (q (q (q (w 0xa0a014c6b70051 0x1c5c30c42838d6e 0x190638b86408c33 0x18a2309c7190c25) (w 0x1c6433e46298e32 0x18ce38486328cfb 0x1992322c7090c89 0x1c2433546658e12)) (q (w 0x1a2638486ba8cd7 0x8fa003c6fd000d 0x1bf433f423f8dfa 0x18ee36e863a8cff) (w 0x1af232ac6dd0ca9 0x1b7430d469f8dba 0x1a0e36e86828c37 0x195a353c6a90d4d))) (q (q (w 0x1aa433746578d52 0x18d635486348cdf 0x6a1fac3f50035 0xe7c00d43a38746) (w 0x1aa63df801a873f 0x6a1ccc3990035 0xfc400d43a18742 0x1ade3f7801a87e3)) (q (w 0x6a35dc8310035 0x212c00d46bd908e 0x1b0e41a801a8d83 0x6a363c81d0035) (w 0x1d8400d46c9907a 0x1b7641c801a8d97 0x6a374c8070035 0x1e0c00d46fd8e7e))))) (q (q (q (q (w 0x6600c83f88037 0xfe2382c7c307f1 0x541fc400f801e 0xfe63ed8704802b) (w 0xe62354c1bb0d51 0x1ecc35b43998f82 0x1aee3e386ba8d6f 0x1b0235ec7e30d79)) (q (w 0x1f2c36146c18fce 0x1b1e3dd86c68d87 0x1b2a364c7d30d91 0x1f3c36e46cb8eae) (w 0x1ba63db86e88dbb 0x6a37ec7350df9 0x27f417e401b8ef2 0x25600480948e0b))) (q (q (w 0xdb4462890d0719 0x1c5e1d683a28e13 0x1c6622f846508aa 0x1c761a083430f21) (w 0x3c00a80191085 0x46442147359102 0xdb4462473f8246 0x1cac34e82e88ec3)) (q (w 0x44c1bb889d0ef3 0x1efe13685d88f07 0xbe23e1c3771189 0x1c341c847db86fa) (w 0x201e2b5880e8fdf 0x20761ba836d1059 0xadc418c1d905b5 0xd0c1a4877c906b)))) (q (q (q (w 0x20f622a839e9073 0x211e3d0836d103d 0x1ba2384c3410e11 0x225a425c1230232) (w 0xcd41cb489d8aaa 0x2a1601a82d693fb 0x271e0f481ef138d 0x1852543c5bf0bf5)) (q (w 0x7b428a4a8981fe 0x12842f24a8b8ad6 0x10dc21c83ec951b 0x2a462ce847a951f) (w 0x1662549c0d3028d 0x128c27249199232 0x2a5e15c8a42952b 0x2a662a4854b0b25))) (q (q (w 0x6f60df81bd043d 0x32e22c812b0195 0x1be634186f90ab9 0x139207fc0ff05d1) (w 0x7ec10f44a18942 0x2a6e2698a8683f7 0x176254ec0570449 0x8fc3504a9f8b86)) (q (w 0x1c323434d869a 0x1a8607a845e800f 0x124c2504aa188a2 0x2a8e1e384768943) (w 0x1792552c56b0a29 0x7b428b4aa7893a 0xddc25685e69553 0x39407b83989557)))))) (q (q (q (q (q (w 0x2abe1e283de955b 0x186a558c3c11145 0x15ac2894ab3819e 0x2ade0f582ea956b) (w 0x222400780150d81 0x23403c80b29573 0x295e0368a569577 0x26c2084c1091511)) (q (w 0xba24d8c451037e 0x4c44824a89820a 0x2af646585e4920b 0x25222c6c58d09d1) (w 0x295c42149498262 0xadc18d4abf9576 0x2a1a560c2df05ba 0x1c06d4ac3870a))) (q (q (w 0x2b160218516800f 0x9e613c82750a29 0x107e20e841f0a25 0x1c52020c0411589) (w 0x33c24d4ac58ca6 0x1b1433f86150db2 0xb742cf85d8958f 0x2b2e2a585e09593)) (q (w 0x16c2566c3690bc9 0xf1c2904ac5958a 0x139c20d85e0959f 0xe41cf4ad18956) (w 0xcec1b3839095a7 0x286602e8a1895ab 0x50256bc0f70d79 0x18441114ad9958a)))) (q (q (q (w 0x19dc1124adb8c9e 0x83c17f4add828e 0x114407a846295bf 0x2b4e0e08ad295c3) (w 0x1c361cb870d0b61 0xbaa255c4ab0bc9 0x641d04ae3820a 0xa6c151868495cb)) (q (w 0x3d41ac8ac095cf 0x3c00a86c295d3 0x1aaa431c8630032 0x69c55f4abd957a) (w 0x1a963528378957f 0x2bae1e4813508f5 0x11fa576c6b50721 0x2bc61db8aef88a2))) (q (q (w 0xe42579cacd125d 0x241a57ac64d0d5e 0x232c2f34af79196 0x2bee530839495f3) (w 0x117257ec8a705d1 0x11445514aff8b3a 0x2c062b485e09547 0x22b2581c0fb15e1)) (q (w 0xdbc1744b058d2e 0x2c2634e86f4960f 0x222644480191571 0x1e8255ccaf90dbd) (w 0x139257cc85b09a6 0x19dc0a24b0b91ea 0x1392586c2230cef 0x70416b4b0f8932))))) (q (q (q (q (w 0x22642734b11838a 0x149258ac1471627 0x11ea58bc47f0b42 0xf245724b1987a2) (w 0x2bf43554ae58782 0x233622888cc9637 0x84258ec36f15f9 0x2c7e2928521051e)) (q (w 0x2c861f2802f07b9 0x2c74591c6ab0729 0x2af41ca4b2586de 0x2ca60f682e4964f) (w 0xb62595c0e508c1 0xa4c2c14a85950a 0x2cbe54389c3165b 0xe52598c36d05c9))) (q (q (w 0x2c241764b33923e 0x2cd622c83a29613 0x237e27288df0bc1 0x2bea59bca5f1395) (w 0x2cee2568b3986ea 0x161259ec1050f45 0x9e41ca4b3f884a 0x2d061a3839684f3)) (q (w 0x2d0e082836d05d1 0xe9220fc41f09cd 0x7cc17343a5808a 0x7d41754b4586d6) (w 0x1a0430d8109168f 0x105c2894b498d0a 0x107e20f841b8836 0x11da5a5c1fd05ed)))) (q (q (q (w 0x18b42914b4d8992 0x2d3e2ef862d8a42 0x118a5a8c8f30e25 0x3ec17e4b538a06) (w 0x2d5e30385b896ab 0xf5a5acc6050b71 0x16945254b5b8852 0x291a51bca37005e)) (q (w 0xb44d44a478092 0xbec024815a96bb 0x25b64b684e496bf 0x84a5b0c12708f1) (w 0x147e029828f0a3e 0x1ada5b1c07502bd 0x1c41d14b658096 0x11e421483d496cf))) (q (q (w 0x2dae22c8b6988f6 0x1a40d5811d02b9 0x2dbe2b585e696db 0x57a5b8c375095a) (w 0x176a5b9c159008e 0x16ac3f44b758ac2 0x2de624e85fa96ef 0x31e29080c70a45)) (q (w 0x14125bdc4a909cd 0x296a5bec53509f6 0x4bc35b4a5b8526 0xeac2324b7f8252) (w 0x3dc07286b69703 0x2e1610789889707 0x29be15b8a6f1429 0x17625c3c6ef0a29))))))) (q (q (q (q (q (q (w 0x2e262df860114ba 0x31a5c5c4d30f31 0x1b125c6c53509f6 0x114422e4b8f8cca) (w 0x17ec52d89f09723 0x11725c9c37d0bfa 0x22942374b958756 0x2e664de8980972f)) (q (w 0x280a377c6ef0bc5 0x4d44d6435586aa 0x124424f896c9407 0x2e760df82e69737) (w 0x169a5cfc10d08dd 0xdbc4244ba189f6 0x117401b845e9747 0xb6415d8ad2974b))) (q (q (w 0x3540a04ba785be 0x13d43028ba29753 0x2eae05e83989747 0x122e2458ba508be) (w 0x2eb6253836f0c45 0x2eaa5d7c5691719 0x16ac4204bab81de 0x2ece1d684649763)) (q (w 0x16ac4024bb581e6 0x2ee61d5882e976f 0x17fa5ddcb95105d 0x276c1cc4bbd8b7e) (w 0x20140f082dc977f 0xf0c2904bc18b56 0x32422f4bc38af2 0x11544ed83a28193)))) (q (q (q (w 0x2eae5d587c108be 0x2f1618681db05bd 0x2f1e194835902e5 0xe744e884a70c45) (w 0x2f262d488448c47 0x5ba5e5c4511191 0x3c1cc416f8126 0x9a40f14bcd8032)) (q (w 0x2f461ce8aa8979f 0x2e7a5e9c3c707c5 0x17625eac70b114a 0x19940e74bd78652) (w 0x2f4079839897b3 0x15ac377851297b7 0x76c27d89a68ddf 0x2f605e80c897bb))) (q (q (w 0x16ac5e08bc71009 0xb740ec831a8193 0xca45db8aad05b2 0x122c0bb8173065e) (w 0x2eac05e83990b5e 0x117c2d280c8865f 0xe64197878117b6 0x3262458bc9017a)) (q (w 0x20ec273858f0a25 0x15a42bd849d072e 0x17ec35a86f10dbe 0x1b5c36988a51446) (w 0x27745cf8175070e 0x176441983350652 0x1f041ce8bdb126e 0xcbe2df8601107e))))) (q (q (q (q (w 0x16fc3008bd702e5 0x26d419788368da7 0xca44ee8175070e 0x18042df86d30bb2) (w 0x2e920bac83f0f82 0x188c419832f88a2 0x5d4424836f0732 0x5cc5ed89da82eb)) (q (w 0x2e942ce85d90652 0x276a311c3990c0e 0x3bc5df46d381de 0x188c41b81750ebe) (w 0xc4c49241758732 0x122c0ba881a8c47 0x16d2064c0c91082 0x22dc0a041758a82))) (q (q (w 0x22de0868b9f0917 0x2eae23c842908f5 0x11ca5dfc48b08dd 0x1a74462448b8916) (w 0x5525e0c4730dae 0x2a1a5e3c1ab0102 0x14ec2da4bc98c02 0x2f605e80c897af)) (q (w 0x8d2064c5ad1009 0xe425edc1c90532 0xa9c1ca4b1b9636 0x16b42f6880497bf) (w 0x2f8e30285b497c3 0x20cc1b681131781 0xe7426384bf0f3e 0xe743774bc1893a)))) (q (q (q (w 0x1bbc51e883a8ddf 0x2f9e29a85b497cb 0xe52239c10d08e5 0x1ad43f68be98552) (w 0x241c402872b061e 0x1274422836f0b5a 0x2fb629585ba97d7 0x2a22239c39d08e5)) (q (w 0xdbc4594a8986ee 0x20bc5568b8097df 0x2f605e88450192 0x20ba064c5ad1089) (w 0x2fc62da8aad8a82 0x11da5f9c1af09ed 0x14423c4bf588a2 0x14d441d4bf788ee))) (q (q (w 0x1fb25fdcbd117f3 0x11445fb4bfd8a86 0x300629786ee97ff 0xdb40cc865f0d35) (w 0x20ba32fc10515c6 0x1d7c32f879f1292 0x12740f6845117c2 0x16b446888048cbf)) (q (w 0x58432f87ed1807 0xdbc2f4465f97fe 0x17a630088490ad6 0xf8a602c39d0b6a) (w 0x20bc1e483ab00e6 0x301e09d85bb062a 0xc3c604c52f0fd9 0xe742f44c0b8b76)))))) (q (q (q (q (q (w 0x301c6058c048bd3 0x3022602c49d1036 0x16d42dd85e90626 0x197c4228c050ebe) (w 0x2f440d8bff093a 0x10bc2c245e9955a 0x197e2928521041a 0x11f421184570029)) (q (w 0x13c1f2894508f6 0x4c423f4c058092 0x17bc21784da980f 0x4c402784890a4e) (w 0xf442da847b17ee 0x2fac42444898b42 0x16ec5fb86070c0a 0x12262d084890b6a))) (q (q (w 0x13c528865f08f9 0x26b226dc3d10a4a 0xf442448525009e 0x206c55685e91076) (w 0x13c23d4489817a 0x20bc1e588ec8bd3 0x78a476c4fb148e 0x30262848beb8ac6)) (q (w 0x2f629a88ed0179 0x834476cb3f07c9 0x13ec4c48a470a42 0x2f92605c53b0796) (w 0x6a427a4be58a56 0x119427e85b4981b 0x2cb42fd48c39186 0x14ac4684b2d8bee)))) (q (q (q (w 0x300437787ed181f 0x16b41b788050ddf 0x18143038849108a 0x30061b78c009823) (w 0x20dc4178c1102e9 0x304605e883b1036 0x2e7a609c3ab0a09 0x129c4834c15873a)) (q (w 0x30662a185ba982f 0x129c4c04c1b8626 0x300e2a38c02983b 0x307260fc601108a) (w 0x307c42489d1137a 0x2f824dec39d105e 0x20bc5f0c8450a82 0x27443af88490c02))) (q (q (w 0x2f4437989e1182a 0x2fc44de87ed0a5e 0x20cc05e883b1822 0x2f640d839d0912) (w 0x1fb2244c0f108c9 0x334299895303b6 0x194c38581410b62 0x4345cf86d7114a)) (q (w 0x20141d584890ebe 0x5024a9c39d0b56 0x194c2d089bd9436 0x76c2a286d7134e) (w 0x1d7c18d810d173e 0x16ac402881b073a 0xeac24488410756 0x20bc4a985ab100a))))) (q (q (q (q (w 0x2f640d80bd1082 0x2eea4a9c3ab1179 0x114447f4a1b88a2 0x2f450d88329777) (w 0x286e075845e817b 0x13ca608c70b0b61 0x3c45c04c1f888e 0x20fc00a8bcc9843)) (q (w 0x308e1378566979b 0x1422612c455130d 0x22dc4194c2789f6 0x11941ce80cd1722) (w 0x206c610875f0756 0x30ae26284f29853 0x2f32614cc29105d 0xe3a616c4b7097a))) (q (q (w 0x17142474c2f86de 0x10942fe4c318972 0x30a45db4c338846 0x44c4d287c2976f) (w 0x11742ce85d48f87 0x30d62038409134b 0x30d45e6845312c9 0x30de2a085ec92cb)) (q (w 0x20141888be50bd9 0x2124422836f0b5a 0x2f9627886050c0e 0x20ba61cc3110b71) (w 0x181c0644c37986e 0x16e40a889368193 0x13e40d68bc109be 0x2f9461b88050192)))) (q (q (q (w 0x2c9226fc3f307de 0xe9c4174bc18552 0x504066846517cb 0x11cc08686d70ca6) (w 0x1172239c4df0ebe 0x11cc419845117ca 0x2440c94473893a 0xab43c0873d036a)) (q (w 0x22441ca83350692 0xdbc3038845017a 0x210440d86051092 0x229c5a14193976e) (w 0x64e40d81930d56 0x268a5f2c1a909e5 0x13ec29a852303ca 0x22cc2f1883b0ad2))) (q (q (w 0xd241c886ab1196 0x64c3cf8be50f02 0x181c424884506de 0x11cc26f875f0c0a) (w 0x13c440d8bb71082 0x2edc420881b08e6 0x21045fd881a8327 0x2ff429586ed176e)) (q (w 0x2c1a239cbb71082 0x11cc2da44df821a 0x2102239cbb71082 0x2fca5fdcbb70b6a) (w 0x2b8c39e879f098e 0x1bd4111869d00c6 0x1fb40f68bd10552 0x2fce188830f0ebe))))))))) (q (q (q (q (q (q (q (q (w 0xc540cd89690f3d 0x2f4437a869d1036 0x2d645f9821703da 0x11cc3388bfb0a56) (w 0x2ff440d8bb71082 0x2edc4208bfb1092 0x2edc2a188408337 0x30043f6447397f6)) (q (w 0x2fe440d819b08e6 0x66e5db884117f6 0x12ec42487c30f3d 0x1bd624e839d0972) (w 0x27223e1c26d0acd 0x14d441f84fb1772 0x20141b786ef1076 0x64c30288490192))) (q (q (w 0x21040cd86071036 0x115c5fb4193976e 0x302c1ec8b1e8337 0x2124600883b1392) (w 0x20bc2a085b50c0a 0x2edc420881b107e 0x2fce2e582170326 0x2fe65e68441105d)) (q (w 0x2fcc2cd85a1091d 0x2fce0c98bf9017a 0x2f45fc83f712c9 0x2fcc42286070326) (w 0x2f3205ecbb71082 0x30b421188330dea 0x2f60c9881b017a 0x1bd661686f51065)))) (q (q (q (w 0x1fb24b2c5430b69 0x16ea239c0bd08e6 0xc3c41d8bf38a7a 0x21245d188050dde) (w 0x32630284ef0192 0x210440d86f508e6 0x2f43f68193176e 0x108c064896488e7)) (q (w 0x210440d8473179a 0x2f43f68193176e 0x2f4223882e817b 0xaa42cb40bd8326) (w 0x17845d7883a8193 0x11ac4f08729183a 0x2f441b84a7073a 0x3045238398817b))) (q (q (w 0x2e0422e83e7006a 0x269c5be89c90812 0x180427d883f0756 0x64e5f880bd1092) (w 0x278460a8be10ebd 0x1fb42978bd10de6 0x1804422881b1806 0x2f605e884917e2)) (q (w 0x150405e81931075 0x64e35a8396817b 0x2e5205ec0bd105d 0x2f4419847388a2) (w 0x301429240bd905e 0x13be29d83c7163e 0xdbc2f146ef89f6 0x1bd607d82e88de7))))) (q (q (q (q (w 0x20ea40dc8e10bcd 0xd0438648e18a2e 0x2e8e25484e492cb 0x2ec25dbc3d508ed) (w 0x30a440240bd817a 0x3c449b40bd817a 0x2f461b182fe979b 0x26425f0c45708f1)) (q (w 0xafc17d4bf1824e 0x14245e7850497f3 0x2ec44024bcf8b42 0x2f45d8c3030616) (w 0x2ff60708c2497f7 0x12262d584891009 0x2fec24485bb1081 0x2d7e0918b5e8913))) (q (q (w 0x12220c9c2a90325 0x2cdc16c4489955a 0x211440282b701e2 0x20fc3e085a90b56) (w 0x20fe2448841017a 0x201407782b714b1 0x4641cc80bd0b56 0x210405e883f0246)) (q (w 0x24f417f41198912 0x2f45d881188733 0x122630085b88233 0xbea41fc603118d) (w 0xdc0ad493d840a 0x2ee408c4037805e 0xe74254846a8233 0x2b7e1b18ade955b)))) (q (q (q (w 0xb6a59bc5410c41 0x2ad25d8c1db01be 0x99c0f14ab5873a 0x2ee61c282fe84cf) (w 0x273a5fdc30105b1 0x2a5a600c30103b6 0xf4459a4a9786fe 0x161259ac47d08f2)) (q (w 0xae416b4c038512 0x120c1f64c0583b6 0xe40f14c0b8806 0x145c13e81f6982b) (w 0x13ec4784c1d8a26 0x29b62218a6c984b 0xadc18280f505b5 0x1154072861e9853))) (q (q (w 0xcb61968172985b 0x26d62ce86031369 0x30de22084470029 0x16842ce82d50bb5) (w 0x30ee1be8a2285ab 0x229c61ec10d05d1 0x3106193824e987f 0x310e2ec85d504da)) (q (w 0x6725a6c4571699 0xac411a419d865a 0x142a03bc07703aa 0x14e461241d58ac6) (w 0xa542188582865b 0x311620b83bc984b 0x17f2623c4a708d9 0x4342b487c909a6)))))) (q (q (q (q (q (w 0x14543f2879506c6 0x26845718b9d05d6 0x6f433888a70dda 0x14ac29d87d10552) (w 0x16b43da4c49837e 0xab449f89f69897 0x1ccc04087b0927f 0xe3a626c2ad0552)) (q (w 0x1cac4594c4f8d56 0x1b9a629c69d18a3 0x1aa262ac6ab1196 0x15ac3e84c5781ca) (w 0x2bd657a814098b3 0x1f1262dc3050b71 0x1f1262ec30513c6 0x2a943e84c5f8a82))) (q (q (w 0x318629581bf0a6e 0x1f72418c0f71061 0x319662e8c638b52 0xab4118806b0e65) (w 0x1aa438681ff0532 0xb5c07283351396 0x6ec41881db1802 0x31743ee82b70fae)) (q (w 0xc0463287e10a56 0x319615481bc80d7 0x319e2d887150cf6 0x1f7403587b10a56) (w 0x3b4354406b98ba 0x20c435440df81be 0xbec10180e518d3 0x8da635c301056e)))) (q (q (q (w 0x1f92636c1d90056 0x1e540e9837d14d6 0x11c09787c9046e 0xbd463686a9026a) (w 0xc0403587d70376 0x31a2035c0bb01f6 0x2ec03582f7009e 0x1ae18082b718d6)) (q (w 0x29aa17ac2870465 0x1ac6004a6b820e 0xc0415b883080d7 0x31ae24e846c98d3) (w 0x319a51ac20b1469 0x31743ee8c678a66 0xf82035c06b0f62 0x14543e84c5d8756))) (q (q (w 0x31be031814698db 0x319234ac6951341 0x12fc5434c718a66 0x26845ce87e506c6) (w 0x1bc428a4c73837e 0x169416d4c758d32 0x272c06f8ba698ef 0x8dc2848201040e)) (q (w 0x174c6024ba789f6 0x285c2838201049e 0x21c27d81db046e 0x14ac29687c50fa2) (w 0x269a63cc7d70376 0x31ee3e281db0a72 0x31c43d88c790b61 0x1a6445386110e16))))) (q (q (q (q (w 0x29ec30187e51342 0x1ee40df8b570fba 0x1a546384a7b80d6 0x1a560df86030fca) (w 0x1f943ca84c712bd 0x19c445389a11442 0x1ec434a8c71037e 0x29ec188830d0fba)) (q (w 0x1ac3dc8bcd0f92 0x29ee4538c1092bf 0x1f42608c1bf1342 0x14b43e28bdd97ba) (w 0x1ec46088c798a56 0x180c3ee87e50d2a 0x1a5603587b90c0e 0x31cc175810d0f91))) (q (q (w 0x2f743d84c11837e 0x14ac299852d17bb 0x1c2c639c5b10f8a 0x1d5434a8c11114e) (w 0x304603587b912be 0x30443ee86950b69 0x1f7434a8c4898fb 0x257c3aa8c7d1822)) (q (w 0x257e3e2806b0f72 0x16e2624c10d05d5 0x1f744af87b1061e 0x285a34ac6951822) (w 0x317c2da495f83be 0x6fc53d82ea9823 0x31843f24a7b8a56 0x1bb45ce83631536)))) (q (q (q (w 0x16c438a870b0d3a 0x43408287c90f2a 0x1ee429587c514f6 0x30443ee875500d6) (w 0x1ac1b787b894f7 0x261c4828c5698c3 0x179424e8451119a 0x2e7434e872b0f8a)) (q (w 0x1f2403587b918c2 0x17944f687948bcb 0x1f3403587b9037e 0x254c3e245e58d2a) (w 0x1e541b18a9a920b 0x27b60df8ae3173a 0x16fc48282d10bb1 0x17963e485e50fca))) (q (q (w 0xb3c482c5a1134d 0x50406685d908c6 0x194453d87c50756 0x179408682eb0d36) (w 0x6fc03587b90eaa 0x311c3f24a7b8b7e 0xbac34d89e114f6 0x6fc3aa85e5021a)) (q (w 0x1ac3dc86950f9a 0x29ee29985b08bcb 0x17941868c670f61 0x1f122f2cc110fba) (w 0x2a6e299852d17ba 0x2b8e6088c730fb9 0x1f4404381db174d 0x14cc29687c50f62))))))) (q (q (q (q (q (q (w 0x1f743eb81bb0a56 0x31c25d3c5e51822 0x1f7457187150cf6 0x37c5e34bdd9822) (w 0xab4118873303fe 0x272c3868299189a 0x17943eb81bb066a 0x2e9c0df82eb01f6)) (q (w 0x1e545ee87b103b6 0x1c5434e8b9d06da 0x1ee460887dd15c6 0x3c45e240df80d6) (w 0x37e5ee87b101be 0x1f9408689ed0f91 0x17960df89a105d6 0x229c3858c790b61))) (q (q (w 0x1d545ee87b10bca 0x1f7403587b901be 0x227438640df9822 0x1796156843d0b32) (w 0x1f741878c650f61 0x229c308870b0b62 0x13ec567489d8d32 0x1a643788aa493db)) (q (w 0x1bc60df86999342 0x2a961548bf30f61 0x134c23f80530461 0x51c35487c900ae) (w 0x3dc07285a5021a 0xb7c16b8755019a 0x1ec43ca81db0356 0x31c4399836d01f6)))) (q (q (q (w 0x1c0c2f28b9d05d6 0x16fc34e86530cf6 0x16c430587150e22 0x1ac3dc81bf0b5e) (w 0x8c606f86950f9a 0x229c3558aa50729 0xdbc37889a10fa2 0x8c43ee86010fca)) (q (w 0x37c03587b9037e 0x22cc2b58b868463 0x24345ce42d7837e 0x1ac3dc8aa5872a) (w 0x31ec3d84acf8532 0x1c5427d867b18e2 0x1f9430087dd0b62 0x1ac3dc8acf06de))) (q (q (w 0x2832567c23101be 0x1ec43998c05055e 0x19ec3818c710bca 0x1f742d887150e22) (w 0x1f5c0dd85bf0c02 0x283606f86950f9a 0x1f4450686f10fc9 0x1ac3dc8231159e)) (q (w 0x1cac5d785e28463 0x1ac3dc8b9d0d3a 0xb5c3e886950f9a 0x1ee43f2860b06de) (w 0x1bc606f869500d6 0x26c3e484d30341 0x3943aa86a9021a 0x76c16f80f101ee))))) (q (q (q (q (w 0x3ec3d887330f2a 0x31c42f2836306da 0x19ec3818b9d05d6 0x16c438a87110d3a) (w 0x1bc42df86010fba 0x1ac3dc81bf0462 0x8c606f86950f9a 0x6fc2b4857b18d9)) (q (w 0x120c24b83308d53 0x162c27384e908d2 0x1f4428a8517083e 0x27c35482970402) (w 0xe44175879506c6 0x23cc3d887331122 0xab435a869d0dda 0x1c2c38982990552))) (q (q (w 0x1f742d8870d0e2a 0x1ef40df85df0c02 0x268c3f242018faa 0x272c1ac87770402) (w 0x6ec0df8231066a 0x1f3403587b90fae 0x26c20ddc0df0d2a 0x1d5408687c909a6)) (q (w 0x19ec63887b1061a 0xdb42d887950e2a 0x31843f286010fba 0x6ec44e8b9d05d6) (w 0x37c03587b9037e 0x37c34a860a8377 0x8c660781ba8403 0x2a9214bc5ed0ea9)))) (q (q (q (w 0x80411887b10552 0x1f9403587b906de 0x180454d87dc8403 0x37c0dd852b0402) (w 0x6ee37787c481bf 0x806187806b0fae 0x1f941b7852f05ad 0x1ec403587b90c0a)) (q (w 0xedc5284231861e 0x268428b80fb0fca 0x6fc45386ed05d6 0xb5c3388c6485af) (w 0x1f4411885b50a56 0x1ec403587b90402 0x134c5814201861e 0x1bb43ca82eb0a2e))) (q (q (w 0x2a94338836d114e 0x6fc1548609037a 0x16d406f806b0f72 0xc3c3d8820118be) (w 0x80618787b10a5e 0x26841b786970bc5 0x8c603587b9037e 0x8040ddc1bb0fa1)) (q (w 0x80603587d7061e 0x19c437685150375 0x1f5c0df82a9037a 0x30620ddc06b042e) (w 0x6ec3d882d78402 0xcc61008bec8377 0x167423c41bb8376 0x3ec3ca84d30bfe)))))) (q (q (q (q (q (w 0x2e74175836306da 0xaa40de8671114e 0x6ec2b482d70f62 0xcc403587b9037e) (w 0x16ec29a8c588377 0x8040dd87e50462 0x8060df8c488377 0x17844c08baf0fa1)) (q (w 0xb5e62f88d08463 0x19c44538201052d 0x317c03587b918ca 0x6ec3e482d70f62) (w 0x269c169846480d7 0x14bc1d587d109f6 0x317c2dd830f0f62 0x1f8463187c500d6))) (q (q (w 0x37e625806b81be 0x148c0ddc42b07a5 0xa5e2d587dc8403 0xf9a16bc3b70969) (w 0x102428243318812 0x12d618485ba883f 0x145e0338635151d 0x16d231ac30b16ad)) (q (w 0x37c3f086958c0e 0x1bbe19a85d88d53 0x8c2378c3b713a1 0x129c36f82319196) (w 0x1f842da86010fca 0x1cce35487cd01be 0xf9c25a802b179d 0xeac3dc846508ba)))) (q (q (q (w 0x10d42c787c5133a 0x1ac0df873309ce 0x16d430087e5094e 0x1aa43e680df0fc2) (w 0x1dde5d68c468e67 0x8c43384795821a 0x12d43d882a9037a 0x129c39987950f72)) (q (w 0x1f842da86010fca 0x6f635487cd01be 0x1ee20dfc1bf13d1 0x6f43aa81bf0c42) (w 0x16d430087e5094e 0x1aa43e680df0fc2 0xabc4bf40df98be 0x13e20dfc081037b))) (q (q (w 0xdd41c842318846 0x1aa61fe849a8ce3 0x139a399c2bd1485 0x37c14b4755886a) (w 0x11b2035c06b0f6a 0x11cc3e240df81f6 0x1d7a035c06b0f92 0x104461141198232)) (q (w 0x1d7e1828a6e852f 0x302a3d8c3011069 0xc345d847b58a92 0x1ef62978a8a8f73) (w 0x1be23e2c01116d5 0xc145c446f98a92 0x13641fb84dc8f93 0x137615d87b889b3))))) (q (q (q (q (w 0x1d2a3dcc60111b5 0x210a3e6c7fd010a 0x2aca3e8c7fd00e6 0x2d4a3eac06b01a6) (w 0x17642ee8ac90b3a 0x3d4460893a8faf 0x7bc02e82208fbb 0x88630189c283df)) (q (w 0x50a3f0c3090b6d 0x40423647e5821a 0x2276499845e906b 0x6840d181a502e5) (w 0x230608882ea82e7 0x74213ec27d077d 0x3b45b143bf8cc6 0x12b425488688cc7))) (q (q (w 0x1e8c25387ae91a3 0x17ac2d348d191a2 0x25fe2bd85fe9277 0x11b24cec11308d9) (w 0x21ca4d8c1130966 0x169422f49e98b52 0x14a42a7898c941b 0x8c611884f48a9f)) (q (w 0x16442cb82570df1 0x294615b8bfa931b 0x644148826b1881 0x67e0cf8917031e) (w 0x9ae027805308f9 0xa461bb811305d9 0x11b2257c4af0bc1 0xef2258c1070962)))) (q (q (q (w 0x180c56146bf8d7e 0x29be2d08462922f 0x1392545c1070289 0x271a54dc4e707fa) (w 0x1ac30749c780d6 0x184e03586128c1f 0x185230ec06b0c39 0x1ac30d461580d6)) (q (w 0x1a1603586848c37 0x1a02343c06b0d0d 0x1ac30c468180d6 0x18a603586288c33) (w 0x2bca11fc06b047d 0x1ac4974aa580d6 0x2ace0358ae6925f 0x2b1a1a6c06b0699))) (q (q (w 0x1ac0034ac780d6 0x4260358108800f 0x12d2035c06b1691 0xdd45084ac98a86) (w 0x19fe33f86d89423 0x14dc4f646a98d52 0x27b629e84b48db3 0x13ec10285390a45)) (q (w 0x2b8e576872a959f 0x18ba508c3751422 0x199a573c0670c1e 0x129c2f34aed8c36) (w 0x3c00a86dc95e7 0xfb2437c86f0032 0xd945594b038c3a 0x17525a4c391072e)))))))) (q (q (q (q (q (q (q (w 0x14fc2914b538b3e 0x9b40ca4b638b46 0x70c500426f84de 0x904124835c9403) (w 0x2e1e18089fe96d7 0x2e2610383d10a49 0x2e76252849f0d89 0xbf417c81fd13cd)) (q (w 0xc0c52c49e78612 0xdf42ff40ed81da 0xba44868890974f 0x3bc232490d86da) (w 0x12c1e94baf875a 0x2f1629c85069763 0x1482442c5a91109 0xef25e3c52300a6))) (q (q (w 0x301a344c6c50d12 0x7b41734bdd87a2 0x15442a68c1297db 0x14625fdc8550aa3) (w 0x15644974af195e2 0x302e0f68222980f 0x25e22a8c5450aa1 0x18743da4c0f821a)) (q (w 0x1afe30e86be8f6b 0x30462838c150a09 0x11b2609c3b50a15 0x1341c44c158222) (w 0x44c592438980a2 0x129c5d68470964b 0x15342a985da975b 0xadc181870e8a9b)))) (q (q (q (w 0x148c0f282e68aa7 0x31064b184789847 0x268247cc8f9071d 0xd1c4974c4983da) (w 0x31361b182e69897 0x315e1dd811508dd 0x87a62cc30b0b71 0xd8c5aa49c7938e)) (q (w 0x17a602985e896ab 0x24ba62fc05307a9 0xb1c1cb4c618ade 0x229c1548c4e858f) (w 0x25d64ba8c3c989f 0x4341b787790bcd 0x14444e24c63894e 0xdbc63184a7175a))) (q (q (w 0x72416449c5821a 0x2c2e5858396975b 0x2fee42a854117f5 0x434632c779120d) (w 0x31b619a838e98cf 0x22ca629cc5317d9 0xda42f143938726 0x31ce20b846a98e3)) (q (w 0x1ad41cb83350a99 0x220429985b10e2a 0x22143fd82a917f6 0x10fa2a6cbfb1102) (w 0x18430d443f80c6 0x113427947fb828e 0x22163438a8e9103 0x7ae34081eb0c29))))) (q (q (q (q (w 0x2a3a2c3c5870bc1 0x2fee27284e70922 0x31e6080810b0c39 0x11aa63dc3ff0ab9) (w 0x13044c84c7d876e 0xa941c74c7f8266 0x2a3c2734c81868e 0x165c12b85909907)) (q (w 0x21542a8854c990b 0x154652085b08a9b 0xbaa42ac6330d01 0x19a520c10d007a) (w 0xd8c1c846338c66 0xdcc1b48684990f 0x322e07989da9913 0x1c2c646c8cb1301))) (q (q (w 0x2fa2648c5b1191f 0x45430a4c938d6a 0x183c32180d8992b 0x9ec140851481b3) (w 0x1fbe3f785b08c87 0x245a64bc25f0b31 0xeec2374917898e 0x11aa64ccc790c3a)) (q (w 0x18c1124c45988a 0x223c15b8bb89937 0x242a64ec82b0f5a 0x14441764c9f86b2) (w 0x245c40c4ca18bc6 0x200c3cd8817101a 0x1e8448b885a9947 0x29f43d04ca5903e)))) (q (q (q (w 0xc0c4a64a7d903e 0xaa454c40e981d2 0x329e1078524929b 0x8924f2c9e505f1) (w 0xb22013c021004e 0x152654c1cb067e 0xdc43404cab8136 0x9fc04c436786ce)) (q (w 0x9fe19a8bac8133 0x99a5d6c1ad0ee9 0x99e28580318062 0x32b60e281c305ed) (w 0x882657c59b0a09 0x4441744cb18af6 0x32d62b081e29967 0x252127c54d049d))) (q (q (w 0x153438240958a9a 0x27762a689dc8e0b 0x27221a7c54d069d 0x15340b549c98a9a) (w 0xdf62a6837c82d7 0x2a0a4e5c54d1395 0x153452e4a838a9a 0x226e2a6889a94bb)) (q (w 0x3a3edc54d0fb5 0x153400a400f8a9a 0x662a68018802b 0x2b923e4c54d0f91) (w 0x15345c94ae58a9a 0x310e2a68c429727 0x30ea277c54d09dd 0x153461b4c3b8a9a)))))) (q (q (q (q (q (w 0x67e2a6819e986f 0x2e9a4f3c54d13cd 0x15345004ba78a9a 0x7ee12c81fa8a9b) (w 0x1ba2500c25b03a1 0x4bc17e4cb7801e 0x32ee15485989973 0x2e9a65ec36b0d09)) (q (w 0x643634cbf94b6 0x6435e4cc1801e 0x111c22088889987 0x6400a86c8998b) (w 0xedc23746c9801e 0x6400a8cb6998f 0x332607d8158996f 0x1ada665c7030b25))) (q (q (w 0x93a666c00f0032 0x6740d04ccf870e 0x30720cec11d014a 0x14e461340418082) (w 0x3c00a8cc2983b 0xcdc19f8684984f 0x33461a4877a9987 0x334e0e281c105b5)) (q (w 0x32fa66acc250341 0xe1c4bf4cbf8b7e 0x256c5d6878892ff 0x6940d5872e92b7) (w 0x1dd40d88730975b 0x76c60e4bad975a 0x2d2e1be8b4a99af 0x2ea249cc1231271)))) (q (q (q (w 0x5a41274cd9820e 0x27740ca8191011e 0x33760ed8b8699b7 0xdee1c0837b049d) (w 0x7fe0ff80a300a9 0x2cc0ca82af13b9 0x67a059c4490122 0x272c2ec416782ce)) (q (w 0x337e20483e0833f 0x3302666c0151999 0xadc49e4cc1802a 0x24f42d188f099c3) (w 0x2ec3744ce38a7e 0x32e61018cb899cb 0x1b720b3c11702cd 0x1b2a673c129025e))) (q (q (w 0xdec65c894f0252 0x1ec45288a0f1396 0x1d4c15b87570ee2 0x59e00b81668f63) (w 0x272c5c381d306f5 0xcb450e8ace970f 0xdec30b824e99d3 0x33ae2b985928c2f)) (q (w 0x21da676c06f0d75 0x152c0f282050a2a 0x4bc094884290ef 0x14f4100852499df) (w 0x33c650e85228403 0x1eaa503ca070b2d 0xa4c50e4cf38952 0x338c49e8b6305fa))))) (q (q (q (q (w 0x74c1be493d840a 0x338e0eb8a1696c7 0xa36146828b0341 0x33d6222844b0e69) (w 0x2a5e12789f1152d 0x502312c625173d 0x1bc4214cf7821a 0x33ee266873499f3)) (q (w 0x93a67ec561049d 0x272c6028a4d142e 0x285e11b823b050a 0x29360ed80870a8a) (w 0x159a602c1170d8d 0x2e7267fc507081a 0x1ad43834d018c2a 0x34162b485229a07))) (q (q (w 0x25760ed895d142d 0xb7c15c81d3049d 0xee446e4a1785b2 0x145246ec4a5086e) (w 0x301a683c56f03e6 0xa841ca4c078aae 0x342e2bf85fe9a13 0x1694505873509aa)) (q (w 0x343e2bc87349a1b 0x33aa67dc4d519f5 0x15a42934ceb8542 0x344e63c83ec9a23) (w 0x34560d08c250bfd 0x279a68bc4470e69 0x47460249e786f6 0x13a447a8396980b)))) (q (q (q (w 0x27be4f783a091eb 0x8ec11b82850429 0x4a409786bc842b 0x8ee21e84e8846f) (w 0xbfa142c61506cd 0x8146748d198702 0x30362638c0c9a37 0x106020866b1739)) (q (w 0x2c0e1dd83b91605 0x165a688c3b71a21 0xab41ca4d1d887a 0xa7e14f8afa9a3f) (w 0x34860fa83bb11f9 0x288a65ec3651979 0x2dba691c57b070e 0x15844804d2586ea))) (q (q (w 0xea465785d49203 0x2b0c4464caf8abe 0x12a43d5849d094e 0xab450389f69a4f) (w 0x41c0a04d29887a 0x34b64ee85d89a57 0x3482580cb01018d 0xedc47e4d21822a)) (q (w 0x23f6291852103ca 0x2a1a697c541103d 0x16fc2fc8d31885e 0x6ee0dd8b1e9a67) (w 0x2a0a69ac44307c1 0x2a1c1c389cb1202 0x34de21b8ac69507 0x142269cc26503c5))))))) (q (q (q (q (q (q (w 0x142265ac505196a 0x178269dc3af03c2 0x13c29245898b12 0x34f629987f0809f) (w 0x1fda69fc57b0a45 0x77460e4d418a66 0x33c42924c1d875e 0x31d663a82ea9a87)) (q (w 0x6400780150d75 0x1a3634682c89a8b 0x34fe127854d1a7d 0x93a4eac3a913a9) (w 0x255c3b947338e66 0x33ec5614d47862a 0x352e00481e29a93 0x2c021bfc37f199d))) (q (q (w 0x15ec61d4b018b36 0x160e2c18a22999f 0x353622084c509e1 0x5726a7c37b0e09) (w 0x29c26a8c30b023e 0x170c67e4a718616 0x15841bd873299fb 0x157c2ea47338bb6)) (q (w 0x133426a8d449aa7 0x14bc2b58cca9aab 0x2dbe34b8b6e9997 0x1a1c6414d5797da) (w 0x35661ff86f89907 0x15a42b58b8d1049 0x357602e81449ab7 0x27742ec8cfd0bb9)))) (q (q (q (w 0x160e699858299fb 0x3226afc32706b9 0x82c68c4d599ab2 0x5560d881549a33) (w 0x3586565871f1531 0x19226b1c2a11985 0x15b46304d65987e 0x47c66a89768adb)) (q (w 0x2442094c61870a 0x33562af83a90892 0xb226b3c8f7072d 0xf3c29248f991f2) (w 0x3b615b80ec9ad3 0x338249cc3071271 0x47c6024ce18602 0x2536299894c980b))) (q (q (w 0x302a6b5c52d14cd 0xe7435f45318a62 0x2a5e1a78a968d7f 0x285a526c30d1499) (w 0xe743444a179622 0x676008819c8d13 0x32fa3d8c3010f61 0x15246034c0b8482)) (q (w 0x2c0e1ce8b02980f 0x27922b6c54b0ad9 0x21405949e58b3e 0x106620c8c728167) (w 0xb62639c59f1a19 0x28361ac80f5141a 0x59a0cec3f70339 0x91c605416781ba))))) (q (q (q (q (w 0x31ce1c38c729817 0x310a399c9dd0e65 0x2a0a658ca871962 0x70c4e54cbf898e) (w 0x35b61e283e09a1b 0x35be3b988eb17c5 0x34926b8c54110b5 0x231434b8d738966)) (q (w 0x167c17f4d7586de 0x149c21385849aef 0x81c02a81ff07ca 0x15ac35f44278796) (w 0x97c2c945718ae2 0xdec52a86168d7f 0x2956297821e8c2f 0x35e64e581d313fd))) (q (q (w 0x1ef26bdc9790c91 0x8723dec1ed1612 0xbfc30d81e51566 0x87607d813d0216) (w 0x2c2626a83871a15 0x13ec29a8579169d 0x22242be862c9a17 0x15ce2b98afa8c5b)) (q (w 0x229c3268a410289 0x35fe35586af1afb 0x1a1a6c0c95710b5 0x285a6c1c2a50542) (w 0x14cc3fa4a179396 0x361e29987b29b0b 0x30aa6c4c4bb09e9 0x168c17c4c2b8882)))) (q (q (q (w 0x36361e583a09b17 0x15a417f83630bcd 0x3ec29285270b46 0x232c4e8846d076e) (w 0x1b026c7c4a7114a 0x2a7c1274d91825e 0x166c2ec4a9f9396 0x365615e8d3e9b27)) (q (w 0x203a674c29319d1 0xbd417b4d978a5a 0x71c2e98a9f03fa 0xadc0ed85090a1a) (w 0xbd666e83570602 0x22e26ccc52d10a1 0x215a6cdcd2b020e 0x22e40a04d9d8b6a))) (q (q (w 0x273654789cc9173 0x15ce64485730d09 0x15ca6cfc1011171 0x28ba6d0c337067e) (w 0x83c35b80e308aa 0x3112517cb7f05fe 0x358c6d04b7f8d3e 0x2dfc085846c988b)) (q (w 0x1aac2b889c09b43 0x368e253839515f6 0x367642786071b39 0x269c65a80351701) (w 0x1a4c6544da58756 0x186c2f08c890e56 0xaa42538d9f15f6 0x320a2f0c06100ba)))))) (q (q (q (q (q (w 0x232c3758ca9095e 0x192c3248653128e 0x2bec0a3836906e6 0x36922f0c4a70bc2) (w 0x1782641c53509f6 0x7244ec45e18552 0x251c56182c91aaa 0xe5c08386ad0f42)) (q (w 0x16fc30086ef11b2 0x20bc42985e110b6 0x15a464182a9103e 0x178629a84fb171a) (w 0x1784377cc831b39 0x14dc6d245e18a6a 0x320e42b89d989f6 0x36943f845e18bc2))) (q (q (w 0x13ec2f087fd0a6a 0x14d46d288088bc3 0x178627d85e1102a 0x1dbc29a8da50ec5) (w 0x139a2f0c4fb0bc2 0x38c3b64a07940e 0x369e0368caa8edb 0x41c27388990281)) (q (w 0x25ec4d44da98952 0x15545404dab876a 0x279625389e49503 0x175a562cac5028d) (w 0x1c1417c859f0ac2 0xe540a0836301f6 0x1c5419a86b50ca6 0x14cc15485b10e1a)))) (q (q (q (w 0x1c162d588028baf 0x1efc46345d78bae 0x175c5bb47bf8b7e 0x175e2f085af063a) (w 0x1e6a6d6c4a91b35 0x70c17d4daf8b56 0xcd44cc4db1838a 0x167c2b085db1b67)) (q (w 0xe143054db585f2 0x175c2708d4f1b6a 0x50407d8db10d6a 0xc7453d87150ca6) (w 0x36b46d785e10b5e 0x1c142f08b770bc2 0xe744e845d78bc2 0x83c1e58da69b5f))) (q (q (w 0x36d6105824e9b4f 0x175c6dbc5ab0eb5 0x358c1ca45d78bc2 0x17826b1cc890722) (w 0x32245f44db98b56 0x194c0a380610c36 0x353c38a82510d6a 0x20143cd8ca314f6)) (q (w 0x36c46dc87e91022 0x3ec08381010216 0x16bc18e85d70b96 0x29ec5bb42518bc2) (w 0x50412887048baf 0x17842eb87150ca6 0x234079819484a3 0x13ec29b89a6811b))))) (q (q (q (q (w 0x157c1d8850a94f7 0x2e9407c845e97d3 0x17042298a2d1a9f 0x36ee2d5880c9b73) (w 0x9462f082511b6d 0x349c2f0c53d0fc1 0x17fc5058d0e8fc3 0x343e2b2860b19f6)) (q (w 0x1a92693c485151d 0x1b5444646a5847e 0xedc2b488db08d6 0x1f842f0832d159e) (w 0xbfc6ca860a8dab 0x3ec08387ab06f6 0xedc5df87df040a 0x13ec29c832d19c6))) (q (q (w 0x2efe12886d513da 0x2ec46a48c030469 0x2b3c53d8be90856 0x1eac27d8539065a) (w 0x119c3f085e11b36 0x2ec616481c9040a 0x2f12143c287049d 0x7245d885d309f6)) (q (w 0x9445df83350592 0xd740d381bc9763 0xaf45a9826d049e 0x29c1b1874b05fe) (w 0x1b5419a83970722 0x1eac02b80fb086a 0x34ac0a3814109ce 0x8143f085e10fbe)))) (q (q (q (w 0x34fc03b88428dab 0x1d2c42b853f1b4e 0x168c15e82bf087a 0x814273860b1772) (w 0x36e439a40778fbe 0x353a2b2cd0f0aca 0x15e42b285db06b6 0x169415e82bf049e)) (q (w 0x2ee44bf85ff0b46 0x129c44685bf070a 0x1eac07d8077093a 0x27b43ef8d2b0282) (w 0x194447986ad0daa 0x8145d88691128e 0x27b4438407784a2 0x205203bc25100ee))) (q (q (w 0x1de128807713da 0x29ea2b2c53d0b69 0x1b5629e85bb044e 0x10d439d808513e5) (w 0x1b1a3f0c4e713ee 0x1dfc30d876d003a 0x209c05e8341188a 0xe5c5ed82c892ff)) (q (w 0x51c02b842712fe 0x1bac35a86530d26 0x1e7440f86d50fc2 0x14f407d81070216) (w 0x22e441684a71b3e 0x1594300882d094e 0x1dc41488031046 0x181c2f0407784a2)))))))))) (q (q (q (q (q (q (w 0x170447f87348acb 0x5ac1ae45e18b3a 0x169415e88f111fe 0x9b41bd82ff0b46) (w 0x35342f085d90baa 0x17862b287df040a 0x148c4788d191439 0x8142ec8d930b3e)) (q (w 0x3ec2f088568b3f 0x14e42b281070f56 0x178460e8cee8dab 0x127445c45e18aca) (w 0x15942f088568fc3 0x242c373888c8bc3 0x16fc3f085fa8dcf 0x19c457a888d06c6))) (q (q (w 0x232c35986e7066a 0x1b9e69586490ca2 0x1b9c3d585390bc1 0x19c22f0c5650daa) (w 0x2e946c646d598aa 0x168c2d282bf11e2 0x1b9e2b287df1a36 0xf9c22983c31a2d)) (q (w 0xeb403f8ba507c6 0x215c2b286e719de 0x1b9e29c85650c06 0x1b9c3d584b31b35) (w 0x15942f08603111a 0x20a429e86948acb 0x1de12880770aca 0x122a2b2cd8f0dbd)))) (q (q (q (w 0x167c47880fb076e 0x1e6c40c84a71b26 0x289a2cfc8db1b5a 0x139c2d8858f1b1e) (w 0x32222f0c565094e 0xe446d086e7854a 0x1c2c35a88a5072e 0x159427385e10e2a)) (q (w 0x231a2b2c50f094e 0x13542668cb70abe 0xcd42b288191586 0x20346d6879b0b3e) (w 0x135610285ab1022 0x167e27d81dd1351 0x178609781290dd2 0x168c15e8ce31a7d))) (q (q (w 0x36b43cd85e11772 0x182c2d587b7101a 0x1dc26a82050b5e 0x33a456744d584a2) (w 0x16945ca88088fc3 0x16ac48b85e11a36 0x2294663832c8bc3 0x1e6c0838d2b0c92)) (q (w 0x94403b85ab0bc2 0xd1434244d589aa 0x1b9c1cb45e18672 0x229462346858722) (w 0x94429c84d48dcf 0x180c2638cb089ab 0x8f466148c78b7e 0x186c478cd630d0a))))) (q (q (q (q (w 0x129c5bf88f0922f 0x1dc26a870492ff 0x12ee25d848e80ef 0x1dba26ac0771b6d) (w 0x1dc3ae84d513da 0x19240a0407784a2 0x946086836f187e 0xbac23784fb147d)) (q (w 0x14fc32488a7114a 0x4342d5880919ee 0x194c67b44d580ee 0x1dc26a85d70e2a) (w 0x1c1607189aa89ab 0x25aa4d5c0e31085 0x231c44649f3821a 0x2f22463c7df0f56))) (q (q (w 0x94c1cb4a2798d6 0x1da129c33f0592 0x1145cf4a3f99ee 0x19ae340866b03f2) (w 0x85c287887f04a6 0x1acc452864b128e 0x30f41b583650ca2 0x28fc32488a705d6)) (q (w 0x2d4e03b84d5021a 0x2c1c17588870cd5 0x30f41b58365021a 0xd8c5a98253144e) (w 0x229c45286b3187a 0x192c3248651128e 0x85c086850f147e 0x129c4f9466b80ee)))) (q (q (q (w 0x72429c8234944f 0x2d4e1b68974947f 0x192451388e71031 0x14f434a880d0282) (w 0x1dc086866b102a 0x1d84463466b89aa 0x28f464148c7960e 0x19ac03b82e1062a)) (q (w 0x1b9c32444d589aa 0x1d6c2d5876e8cd7 0x181c5f34a2789aa 0x1b4437889889763) (w 0x1a744d081e50e4a 0x2ec43b38c170e56 0x1b4603b84d5144e 0x239a378c3871885))) (q (q (w 0x14d46a347258a7a 0x1b443b982e10e4a 0x1de26a8a2700ee 0x148c215801507a5) (w 0x118c2a683b10a4a 0x13ec2ce85c30b82 0x16ac43844d58a72 0xb1e16382248da3)) (q (w 0xfe400a8019073d 0x215a392c3b50762 0x245a513c9d90b56 0x17606880d700ba) (w 0x245a5dfc2051b1d 0x245e06880d70216 0x11925e2c39d08d5 0x18fc3754bdb8e4a)))))) (q (q (q (q (w 0x42c6ae463f8156 0x170422989d29807 0x16ac5c0885693a7 0x4346234c1d819a) (w 0x320e5c0880898ab 0x32c603b8c1d019a 0x2efe3bf8bbf0f11 0x14f434a89ed1045)) (q (w 0x207a674c8a5188e 0x69c66d81bd010a 0x27dc273873b086a 0x245c25386b311e6) (w 0x1eec41388230f3a 0x33a408389ed017a 0x1a5406a80cd177e 0x1c5c2324bbf8a7a))) (q (q (w 0x207c01d845f0eda 0x209c3bf88f10c36 0x1aac4f680bd0f76 0x35c06a80cd177e) (w 0x1c5e658807701a2 0x32c42d785350ddd 0x1ccc3d046ef8e2e 0x2c040e1820b0f0a)) (q (w 0x232c06a85351b1e 0x27b63738107094e 0x1dec3cc8bb3145d 0x19d40e5821c945f) (w 0x368c35783691912 0x35c30d82a9122e 0x28bc6d780d10216 0x16ec6c782ef05e2)))) (w 0x1b9c08389ed0a76 0x33445288cb1596 0xe5c4a701aa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,10920940892388331790341),(20,130868728892618215167950853),(24,98967322140813),(27,887310291930628229),(32,32702281216349055335019047576339806516242026922007),(39,8560329705973257265287),(46,6490685541977482450971669496504329),(53,421967749342159459622661945971799740268548),(59,9335092931777203462164),(70,846764701413154949),(74,4422080338314117699579800034803847),(76,9961593115210722435078),(78,1153061708313116883),(87,837758051981418645),(89,5131957245894737787974504175272081),(92,1878015339741216787),(94,1491011),(99,9187550532977523703905),(100,1657385142991847465),(101,7932901679850289528979),(108,19948309149407446254534660),(111,188026622558295),(116,1139511323186667673),(118,100617461899397),(127,1396149973036507155),(132,14647012062339038109700),(140,548888),(170,55616380669045303128760456),(179,8191075032089131950227),(181,68009604521225754697244822),(183,539803820480350808250998997125),(185,4503234731298638596562915014361230),(186,17181909193),(201,29058629673),(205,122060489285767),(206,67103020661321796974485639),(207,9445872513896116764834),(221,4848070369274782622717381442863238),(222,62870599741582824055120008),(223,62870599741582824055185553),(229,4605448290628804727012934787186420923498700821),(231,1315075283132653572),(232,1315079681447600132),(234,1017926228882333860),(241,810742502202318980),(245,17613609726801645310645872814238875652),(247,89464348038143194538647559),(251,10846928735012546469894),(252,10847144907794660253702),(253,402943173672859393384863905456401867415558),(255,59848285192545700758487175),(256,616563963369094323334083297414),(264,819750800968704134),(265,1035923583082487942),(266,574473698252265855907775185030),(272,1148557009174143198),(280,140752589545632),(283,9297983259302731743356),(285,193520556802065),(287,1806001728584532012),(293,124258908332187),(295,102266259734690),(296,572004985123053588),(297,1441321209106374676),(307,8707881124070914588813),(309,122060220457095),(311,1067448230181314708),(316,13209309965838314881071),(318,13503584176538181550119),(319,1387212600152334356),(321,130870278536229392593764366),(322,262463237929012188374643032068),(323,860289795288826018),(326,8191142590481790394518),(328,11437553330685045162015),(331,16913375373),(335,4685968442362444505105),(353,837769598330101906),(355,792371089490456342997235834888),(362,9335115466820724105365),(363,188029844250711),(370,279253416688271382),(378,9335097444175004999849),(402,1891545932383084570),(406,127006882062505),(407,1761413),(408,8744801638765309755528),(422,307041168527758110209454997532),(423,851279847053607069),(426,828762948898234525),(431,1135011022027194523),(432,138553498271797),(435,1783483730783207455),(445,860288145685758111),(446,1148522920622260386),(447,1148522919883980959),(452,628940642682585683704784609415),(457,572013781686124592),(460,11806740463773598007344),(461,21743894597),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,1468220762757849127),(478,1468229558850871302),(479,1747425245675167748),(489,963883583378350214),(490,1035941177416278150),(491,1035945575865442438),(502,15053020595190753755202),(504,923326993851793540),(506,932334193106534532),(508,119860593524899),(524,188022327484495),(525,1612345848116158543),(527,1044959372391325892),(531,5152306513328635139188379366785159),(543,831924723608170158328480210953),(569,1761481),(570,7416419872882147139732),(580,140204713124024),(581,3468379737509561810964),(592,1585336894333083677),(597,1720444883154100286),(599,1720444884026613847),(600,1540281106178498585),(602,136904768413865),(605,9224385467181551575194),(618,626473528496942879416446689428),(620,1144037465621446814),(621,8560329705975069728903),(622,99517144965267),(623,1396185709312139289),(631,75264155684704446714396840),(651,17614238560735379782372582666172153860),(654,175925887311889),(655,131404995559591),(664,89464975227449398050234376),(678,1040433780048076967),(679,631419243840446821342454792354),(680,544992735825420310),(681,100617461989529),(686,1639378441399271468),(690,315820421673101175488999529224366652358681),(691,138554371571884),(694,33551491928950896100589612),(696,4685972933314735030276),(697,122106193731505510311919660),(699,136902688039081),(704,139654017630414),(705,9445881522747927412910),(706,139654017433774),(707,1720444883959529553),(708,1720444883691094097),(710,1585326998728441905),(719,127558852354181),(740,1144052860663316666),(747,206720266993785),(752,1819512527667970077),(754,111230510583013615382306833),(756,118211594215559),(758,136904768397465),(775,1751936540138848260),(776,3481897),(777,1769950938648330244),(778,1787965337157812228),(779,4503148070054836992469201363058833),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,7748447747163028619411),(784,136904768413849),(785,136902687924377),(786,31435871731111196889497625),(787,1134986279256465449),(788,1769972931565568044),(789,1445714860993806384),(790,5152348603593309358403423781118078),(793,14646894947307175854084),(794,1139547610023387289),(797,3318031),(798,3481873),(799,13023761630398553096200),(800,14352044320389790793794),(801,1612345848116011055),(802,3252501),(806,3449113),(808,3514649),(809,3547417),(810,3318043),(811,3350811),(812,3416349),(813,3514653),(814,3547421),(815,76775349875234927529214087),(816,3547423),(817,6789217058628868120709),(818,3252517),(821,1265581320789745686),(823,3350823),(824,175930383761439),(825,2531625),(826,3449129),(827,163279154626568),(829,3547433),(830,14499618272979467206722),(831,12876304794493026664514),(832,1783483730447679532),(833,14942340130748496445506),(834,1819630179841818684),(835,1842030525603495980),(836,32040297760945562395926534),(838,1265544484197007380),(839,3449141),(841,3547445),(842,139104932921569),(843,3137847),(844,572014334193360934),(846,3547447),(847,3318087),(848,14094344349),(850,311992928758686608703401328670),(851,3350847),(852,2515281262251981717995589676318748),(858,3547457),(859,756685010740740136),(860,3219781),(861,109960961769604),(862,1134987379439861884),(863,13577299091387939422253),(864,1143994578694602878),(865,963850593599782998),(866,14610298737421724516418),(867,819735405523927094),(868,1035947774888738918),(869,684627416702812184),(871,139654889193525),(872,136354475016245),(873,1253509),(874,69824827326495),(876,130857387614409),(877,9482770505089715798069),(878,1008886589873487968),(880,2892061),(883,1860056471602651158),(884,810728206269186100),(886,3383655),(887,42041521049020766026238473087570321433),(888,77380661434362016549847199),(889,210015244632119),(890,170434436251703),(892,37480722203628425615786028),(894,657604719426961424),(897,3481969),(898,846764701547470995),(900,3209981195945246973981),(902,66527433293872),(903,828761849185206425),(907,42041521049025904883448650535488888857),(908,110511791440006),(909,3121473),(910,138548934582325),(911,3137905),(912,123708951290016),(914,14631420101),(921,76473782286916550269329565),(922,1117012568181407864),(927,9150409303414520447096),(938,193528073035870),(943,1121500773102297223),(944,170430141227039),(950,1286291),(955,572010484828921878),(956,210560637919254),(961,69824827285535),(970,572010484828921881),(984,453140764507470868012605882392),(986,269899643983874462136911577092),(988,140204713124028),(990,4685936899572397056022),(991,140754603188397),(993,138554371571901),(994,1035946125218201747),(996,9408979025199076122786),(998,9150490359409638965264),(1000,74960817064825511073480744),(1002,14942159953224739758086),(1003,1153060605445709972),(1005,77075810226508334890238102),(1006,140754468380829),(1008,1144041311764406441),(1010,10330568524683177787400),(1015,66527433310268),(1021,1002816059063685925770140729350),(1027,1035926878865449012),(1033,1657454962383061040),(1037,4685968444013859700798),(1038,139650191056927),(1048,828761849185247365),(1050,1540282755445891091),(1052,98966516506685),(1054,950367834143244420),(1055,140204713017569),(1057,1116972980930379896),(1059,109963377885247),(1061,6752319063033396625460),(1066,1193512179262144556),(1073,981902380337037398),(1079,1008926177124515936),(1083,13208693008427788361832),(1088,1013431975439237265),(1090,262472608100405034161413668908),(1092,1144034165945630846),(1096,175925887426591),(1097,1540287703919812687),(1098,1035927977974374454),(1099,139105000063037),(1100,2892057),(1101,77075810226509984157679766),(1102,945865335302799494),(1103,6383316631413488566420),(1104,12618009843414641926169),(1105,1148536116574019782),(1106,3383639),(1107,3383607),(1108,154485544902678),(1109,279253415144636436),(1110,1720444883153903647),(1111,3416445),(1112,1071984270166614182),(1113,210015244574782),(1114,950367835888459945),(1115,391851654179397652),(1116,423386195406536724),(1117,9150274186628532469809),(1118,14430011540),(1119,270242367599198216),(1120,1396163716931960851),(1121,140754468937876),(1122,1396163717401862175),(1123,6288173449753820459087702195101718),(1124,1148536116573626521),(1125,3383679),(1126,118210990350469),(1127,140204713124076),(1128,1144031963700273247),(1129,8301863582922177691784),(1130,14094344345),(1131,5152286701149998147341654684778638),(1132,270242367599198228),(1133,140754603188412),(1134,463924093772226582),(1135,572017632325910620),(1136,13208904641869636984870),(1137,136904701452472),(1138,833250051756556328),(1139,140204713124072),(1140,9408668240540568117398),(1141,128103306166296),(1142,76775608134141813517041800),(1143,1062973770363863209),(1144,1819630179841818677),(1145,3514721),(1146,436899746759016496),(1147,176478126587984),(1148,2287666510257906286612),(1149,1013428127752511638),(1150,71939646596776401702412310),(1151,14094541001),(1152,1153061709319471277),(1153,9408668240540769443990),(1154,127557510439076),(1155,210015244501047),(1156,3137857),(1157,140204712927420),(1158,32989040074774),(1159,30239791300639),(1160,6825997952935096811548),(1161,84122639171612),(1162,13758963860),(1163,6490685541978257272776157523271701),(1164,111230510583050449021698096),(1165,756688860037414952),(1166,109961431654452),(1167,176480139927614),(1168,4058770142157374799920),(1169,819739254820618292),(1170,136902688047273),(1171,20871364656),(1172,1134991228737126452),(1173,1143998427991883828),(1174,226505905651792),(1175,262470492037476332793191841836),(1176,103366442524819),(1177,896315842521899142),(1178,720662262310944904),(1179,1761428),(1180,855784545856987271),(1181,9482775003198496850098),(1182,76775312846615698860220566),(1183,53332622688273),(1184,833250047327371304),(1185,6825997952930667626524),(1186,1044947826982305928),(1187,3416373),(1188,968389382095757447),(1189,13154623635),(1190,202318260559913),(1191,7010591510958125162646),(1192,69824827228191),(1193,14430052500),(1194,905326891342569620),(1195,1148557009912398008),(1196,118210789007510),(1197,725163659088871452),(1198,9335097437577800917128),(1199,1139538264241643693),(1200,77077322891037679987900558),(1201,950360688727212182),(1202,544992733073637405),(1203,18135842811236782081998860),(1204,9445881507353287975065),(1205,227055460081686),(1206,436900847076171798),(1207,572010484829126678),(1208,101166009729078),(1209,136904768413877),(1210,391847256468676633),(1211,9408965508355497320607),(1212,227052842434582),(1213,13154689157),(1214,1157565308677652533),(1215,56830987505347132377452480479699050502),(1216,210015244574814),(1217,1261037034399662085),(1218,9372081014208897974367),(1219,14094508180),(1220,136904701427878),(1221,6936754982421794029713),(1222,7464233776522854857858349510787138),(1223,14094344325),(1224,14899929238),(1225,1013428127752904902),(1226,1121498015665127448),(1227,118210789040275),(1228,21475328041),(1229,210021687222327),(1230,1540282755446136863),(1231,138550679355445),(1232,170432825581606),(1233,69823015346214),(1234,140754468831428),(1235,127558517072036),(1236,127558516768901),(1237,9150292207624044707960),(1238,14430027926),(1239,1605779),(1240,1540300897387995167),(1241,1761485),(1242,9408979012006815711391),(1243,9187523483888545759384),(1244,27649359932),(1245,175930249445405),(1246,1261123357538197526),(1247,900806792731369495),(1248,227055460081734),(1249,1153061709319880926),(1250,4685936918815998140441),(1251,3300654586388159899674493626128887334977028100),(1252,1135034664614461636),(1253,1139514621721690274),(1254,129672347174268019105546306),(1255,828762948898160788),(1256,1540300898059345990),(1257,1139532766213562525),(1258,1139538264241840329),(1259,175930383720496),(1260,1139537712808100008),(1261,1212549),(1262,1139514621251829917),(1263,194072325898302),(1264,3514711),(1265,16711753912),(1266,945862056898437408332463218775),(1267,75262384554053699334561942),(1268,138553498476640),(1269,1139534965237235890),(1271,60150848751903525773131908),(1272,1148555905367113890),(1273,1860038328989442073),(1274,725166955677581328),(1275,193520556818449),(1276,1261030437330010129),(1277,153941761531924),(1278,21476384816),(1279,846777897297813668),(1280,1315111018065862660),(1281,118210789040263),(1282,1148555359906676799),(1283,4058752123909970722864),(1284,3984965147614998298672),(1285,1148538315596882077),(1286,139100570427549),(1287,828761849185280148),(1288,69825498415135),(1289,109960827248721),(1290,1121500773102297238),(1291,76471347307691621823561876),(1292,1261038134985170951),(1293,14094147737),(1294,139654017376430),(1295,153941627314198),(1296,1396163716931960863),(1297,1153061709319880894),(1298,6715326459403781218327),(1299,9335169521010294980661),(1300,9371909852130196578344),(1301,153945720954902),(1302,137454121574547),(1304,824246153520529555),(1305,6936754985170774499476),(1306,1071984270166646959),(1307,6789217058628868055173),(1308,1153045213423935648),(1309,828750302635278469),(1310,16711999672),(1311,8523188488508103786533),(1312,11437373169105750794247),(1313,75564874335441879278280861),(1314,1035937873579024425),(1315,1044962122310688903),(1316,7010483411371250794591),(1317,115461875736729),(1318,9334957824339279626393),(1319,1022418282630906004),(1320,846777347407683732),(1321,1143993478645424169),(1322,10920936388788704559140),(1323,62871559003799854343397511),(1324,828761849185075333),(1325,1076461478293684399),(1326,633902378470018916152197423266),(1327,828762948898250902),(1328,1445725306757038142),(1329,4685936917165053018153),(1330,8560329696077853819015),(1331,13577375654783514107952),(1332,1148555358832672879),(1333,69824827088921),(1334,71939277553794800009076881),(1335,15235317908),(1336,9187302795410767290516),(1337,1153060609606885573),(1338,25300549680),(1339,1135033560404377661),(1340,138551888150589),(1341,15503794340),(1342,9408740297033415835678),(1343,9297978755151536250903),(1344,1153060605982441581),(1345,77380661434346622715969695),(1346,846777897163571333),(1347,1153061709319749822),(1348,1396185707164459033),(1349,1261055726500126728),(1350,1720444883154198590),(1351,15053020599039849799746),(1352,138003139313814),(1353,1261023840260128773),(1354,1585320401323122719),(1355,77075699505508196780597405),(1356,202317321011248),(1357,193520556818509),(1358,10921089541962830520356),(1359,9445872475962495828130),(1360,14429888669),(1361,127008492937417),(1362,63473212927221098099327446318045315116),(1363,210021687222334),(1364,13208337187766832390185),(1365,14093884489946423025695),(1366,1540284404713676831),(1367,7674777890300112208007),(1368,1148536116574019785),(1369,1819512527466668073),(1370,1612358492567167043),(1371,1396146123806261255),(1372,1589840494832894014),(1373,62871559003799854209179781),(1374,176480139853886),(1375,5030552625516973389041000359534712),(1376,74960337607122626161082516),(1377,9445881522747390484639),(1378,544992731194359816),(1379,168797668150216573936684183442075429158916),(1380,16711606441),(1381,210015244607582),(1382,210015244501051),(1383,130857387352233),(1384,1720568580225638479),(1385,108312969494662),(1386,175930249535519),(1387,9297974246605583335548),(1388,544992731194376212),(1389,10367538570177045381128),(1390,31433842382078812268691464),(1391,8523220018652223955007),(1392,118210654806173),(1393,25703202876),(1394,65894390187793823386845316),(1395,19948751844240868136501252),(1396,76473708490929757775700120),(1397,968389382095954055),(1398,1319590975911280644),(1399,122060220711062),(1400,886432171444096440866301599782),(1401,14093884489946423287870),(1402,279256163923705876),(1403,227057674731575),(1404,1004420927826411550),(1405,572017632124321840),(1406,227053312335894),(1407,2056388),(1409,262474421489161483201370275844),(1410,1400689309610598431),(1411,170432825581590),(1412,1148555357825917087),(1413,436900847075950640),(1414,31433842382079911780335624),(1415,1585335794821480477),(1416,103366442524835),(1417,154487894032464),(1418,3579091732646768836616),(1419,70126220933327874010955926),(1420,1040449725516660871),(1421,34088887443478),(1422,227057674412054),(1423,70126220951332925597876358),(1424,1044949476249747589),(1425,27649359920),(1426,572004985123242015),(1427,69825297104944),(1428,3800308532600855928854),(1429,115461875736723),(1430,9445881521098660233422),(1431,9445881522747927675086),(1432,247724370334834710),(1433,69825901084720),(1434,8523395679379461947524),(1435,136902688039065),(1436,572017632124207135),(1437,572017632325533727),(1438,7895918079571503816727),(1439,139654017458350),(1440,175930249445421),(1441,170427993546777),(1442,170431214968879),(1443,1396172513024851975),(1444,14906410421716219519017),(1445,631405037375556281070769217698),(1446,140202431144134),(1447,9408961004756541432034),(1448,3088737),(1449,391846156621307929),(1450,828762947890700311),(1451,139104932864184),(1452,140204444491960),(1453,1035950524204638342),(1454,127558516547717),(1455,6789226075723727536263),(1456,999917328870596761),(1457,77076068480927015890100386),(1458,7342560826347343609896),(1459,63778253305456582278062212),(1460,8486470663288422318214),(1461,103915929854108),(1462,828749752879423623),(1463,1400689310013571134),(1464,1720444883556900895),(1465,828750302635262087),(1466,139104999669933),(1467,98967321780264),(1468,1153061709118160991),(1469,1585320400987488287),(1470,136905037242564),(1471,122416357268346466149736454),(1472,1646740),(1473,815243901531111464),(1474,1121523314097315975),(1475,626455392838612595821153370271),(1476,8560329705974398263431),(1477,9408843898517549547550),(1478,136905171460193),(1479,10810269458237556883522),(1480,1761476),(1481,633902377326298265033976938658),(1482,1720521),(1483,227054990180374),(1484,188574767833182),(1485,563003285842878486),(1486,119687567288493311217205314),(1487,1540278906014588953),(1488,137454457340082),(1489,1585320401323089951),(1490,1720453),(1491,77078245444448234050519202),(1492,1261037034668236822),(1493,118211594543254),(1494,725163654659670032),(1495,13490135173),(1496,139104932913377),(1498,13490167941),(1499,69521425950599287018160262),(1500,9408663734191356371094),(1501,14430085321),(1502,1148557009174118590),(1504,69822679687190),(1505,9408884439714182586569),(1506,188022797295683),(1507,1071984270166999175),(1508,1148557009912316094),(1509,140202162249881),(1510,14429888665),(1511,8560239617486827618436),(1512,824256599484973119),(1513,8560329699926145007752),(1514,1697904892972556313),(1515,140754200355017),(1516,1787953244006555652),(1517,14631420052),(1518,8523395679382683246727),(1519,175926021529617),(1520,122060489285782),(1521,140204444549345),(1522,1013431975908991133),(1523,17181909223),(1524,139103389196452),(1525,8744680027829260558468),(1526,1396172513494884393),(1527,210015244574775),(1528,122060220588185),(1529,136904701313193),(1530,14899929286),(1531,122060220809351),(1532,828762947891413139),(1533,123323420671528301392281666),(1534,13490135187),(1535,14899929223),(1536,100617462030484),(1537,1261055727171215367),(1538,716156463525953590),(1539,37782953658532082238308398),(1540,586853704657659565798866616452),(1541,77078356052834191549022383),(1542,1153061707440185501),(1543,1860034478551121945),(1544,8707908162161353261224),(1545,129757540024453),(1546,1540282755446136851),(1547,1720444883154165815),(1548,16711614633),(1549,16711491737),(1550,16643432469),(1551,1013431975708008608),(1552,13490364569),(1553,93700532715274969096372279),(1554,16040902799),(1555,1135026966690889852),(1556,1121496924677243037),(1557,1013423729102028959),(1558,99516138307731),(1559,1441221703773904944),(1560,1148541614736162970),(1561,1153061706366836926),(1562,140754468610253),(1563,1013429776953188487),(1564,140754199945369),(1565,77380661434355418943291554),(1566,1396163717401862169),(1567,1860034479021023257),(1568,8191322743814277611670),(1569,9445872513896787853474),(1570,14905541226990418763829),(1571,1540300898059345942),(1572,1396185710385881129),(1573,2535563670948496279326199804018734),(1574,170437120548902),(1575,170978219360297),(1576,237503035269182),(1577,572013781686083625),(1578,12618144956902162227225),(1579,1540287703248461831),(1580,140754199961753),(1581,140754199961781),(1582,1044949476249747592),(1583,1035941177416278183),(1584,631424986385772028161695146137),(1585,4685968444013389733913),(1586,572008833883758614),(1587,4685896380920115945497),(1588,100617462030469),(1589,188031454339094),(1590,175934544527408),(1591,1261030437329993745),(1592,210015244632123),(1593,631424380963437869832120541304),(1594,4058752127205888016406),(1595,950360688592978068),(1596,15089828501747556081668),(1597,1639378441399312428),(1598,188029843783767),(1599,123709488029855),(1600,175930249560109),(1601,12080807988),(1602,1657385142991847469),(1603,21476401212),(1604,1819524075560099884),(1605,1286277),(1606,227057674805342),(1607,207266465505374),(1608,572023680109699166),(1609,29058646057),(1610,119989097627488584571437060),(1611,13577272056596035665965),(1612,1012738319093439244299231444996),(1613,89464347790445215033270289),(1614,623976489818163862212545265694),(1615,1148557008301367453),(1616,945879886450987568304639893526),(1617,54406311020664021645164574),(1618,9335065921172810416158),(1619,8560329705973257527431),(1620,1387137825308483604),(1621,59847953106111429574983815),(1622,104465954168995),(1623,1153060608398696649),(1624,9335169521010294849623),(1625,1396163717401862163),(1626,76473118397796776538341508),(1627,981897982156111924),(1628,7010591510957722427527),(1629,1657384043480219689),(1630,1819512527802261548),(1631,77380661434348271983411359),(1632,981897982156128310),(1633,1819512527668027438),(1634,9371959419221405409406),(1635,188029843726358),(1636,828750302635261975),(1637,15680304479186335432745),(1638,981897982156013608),(1639,633902378470208066786254225570),(1640,756690507694317608),(1641,101167217795220),(1642,1139523419156750481),(1643,127006747828393),(1644,10330568523584068886553),(1645,626450254129021398712042291345),(1646,103366375415977),(1647,71637415024765417651994760),(1648,1040432131384615062),(1649,1139538264241578153),(1650,6641507992001781465140),(1651,8264965591174996852832),(1653,1657394489109315631),(1654,7379458821943284801668),(1655,9150409306713055330424),(1656,76775349875234925918404774),(1657,9150296695278270144599),(1658,9150598490336890331256),(1659,1261055728110739476),(1660,74959636504734939191738488),(1661,9408956492908697215096),(1662,1153060604506030237),(1663,9298203972521199763620),(1664,2150175607069896720337864199553028),(1665,3023169),(1666,1044962122310926447),(1667,1612345848115945519),(1668,21475344431),(1669,140204444541135),(1670,1139514621721690279),(1672,1044962118283944007),(1673,2150158273491163044391430960373764),(1674,631424986385772032009985843350),(1678,13577299091390355341329),(1679,21475344401),(1680,56630687752199),(1681,9445881522747994398879),(1682,1720444883556876319),(1683,123314344747336098826960923),(1684,495453140125728785),(1685,1261055726500126740),(1686,9445872513895646904477),(1687,136904835514422),(1688,9445881522748531531966),(1689,1153061709319626942),(1690,70125335395027397794472072),(1691,1382790498151249048522658191463833430554361860),(1692,851279296895164548),(1693,1044959371854258309),(1694,109962438058089),(1695,631419546256495266526410383522),(1696,1035920281392980070),(1697,9371990951566763212966),(1698,119860593524936),(1701,810742502202318983),(1704,9187302795410767290504),(1705,140754468946125),(1706,1148540514217820319),(1707,4685936917165052977193),(1708,61147003097276738669403987538306498601),(1709,9187298273665976377398),(1711,860291444757594268),(1712,572015983528230960),(1714,1265559328208117785),(1715,436900846270644272),(1716,8560329705973861367943),(1717,13577375661930608123952),(1718,70125372315538792245166215),(1719,9187491942194855477272),(1720,139654688743550),(1721,1720444883556818975),(1722,572013783363805215),(1723,1130507972356915350),(1724,626453277218428270220366127266),(1725,154485075001366),(1726,127254679916888010556358663),(1727,11843201538727361036295),(1728,9335174025161020473470),(1729,224857241894961),(1730,1008898683628757088),(1731,92369916469353),(1732,1153045214363123871),(1733,1022421581367271574),(1734,8523301094991194112132),(1736,76773541770015293968515198),(1737,140754468757692),(1739,1035926878462746676),(1740,126457259958377),(1742,9335174025161019949152),(1743,423386195406520339),(1744,122416357268346466149736473),(1746,9335097460668887367848),(1748,3579060207449779937300),(1749,15571107973),(1750,436896994691325972),(1751,1540300898059345987),(1752,101167352012950),(1753,21476384809),(1754,8523233532201361793186),(1755,98966248038424),(1757,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc4429882f00b9 0x114c1fc83a080bb 0xf2c1d683a708aa 0xf941f3845f0786) (w 0x10d402e821d8a76 0x3340a284e700ae 0x129c36f86490d56 0x20bc48b405d8396)) (q (w 0x70c1d142f190a6 0x168422a8525148e 0x117c232802f07b6 0xbc410ec53b043a) (w 0x1b7c02e84e7086a 0x129c06681cb0d56 0xc54471881e80bb 0x1c5c658807700ba))) (q (q (w 0x1094437405d8dde 0x11942d083a711fa 0x274c427821d08be 0x26c43d2846d093a) (w 0x14f4583869b13c2 0x3543c4810d019a 0x213c29d89b68397 0x2ec402e82e10396)) (q (w 0x4343bb80771962 0x109465b405d80ba 0x168422983a7018e 0x117c232853b043a) (w 0x72e5d8880d1012 0xaa41a283390ae5 0x329c1d142f18d0a 0xeb42d0845507b2)))) (q (q (q (w 0x14ec232845f043a 0x72e06681ca87b3 0xe5c1c883691565 0x1dc0e58cb08ddf) (w 0x33f202ec05d0397 0x114c39247179a46 0xa04409491788ca 0x1efc6678d2c9027)) (q (w 0x307403b49b78b7e 0x1fac5208ae693db 0x4345124a2f817a 0x2a6c01f8d36944b) (w 0x12c45d1814509ce 0x2ace08384a91142 0xb1e35a867b058d 0x3343f383d910b5))) (q (q (w 0x2c0602e807713da 0xe9c47e862d167d 0x117c23285a108a6 0x43429e885b043a) (w 0xc54471885a843b 0x1dc06689ed043a 0x17602e8b01105a 0x26da10ec0d50f09)) (q (w 0x18045eb821d0f8e 0x8743e387168c5b 0x208a10ec60117ae 0x80238bc7a516a6) (w 0xc54696854d0026 0x14d45c685b70af6 0xd4c3df8bd709f6 0x1c5c2df86010bb2))))) (q (q (q (q (w 0x8743c285d9066a 0x16fc3008bd70c5a 0x3542338bb100ba 0x275202ec9ed00ee) (w 0x1740e542018b42 0x876194835c8397 0x1a0a06cc11901b1 0x2a6c27384a1086e)) (q (w 0x69c66d435391e2 0x79468889d086bb 0x229446589a10bce 0x18b61b784a7114e) (w 0xe8a1ecc75707b1 0x109c22f876d003a 0xd4c042875101b2 0x1aac36f872d0ea6))) (q (q (w 0x3ec08a8113016e 0xdbc3bb862d127e 0x16ec1ec875d062a 0x1d6c08c87630a76) (w 0x1d9c253876b0eae 0x1dc0668cb11762 0x259203bc1cb0ee6 0x2f5c3b140b78552)) (q (w 0x72c65880770c02 0x1cfc3f082fc80ef 0xd4e10283070b56 0x289a1ecc3071279) (w 0xd4e03b80ef06a6 0x18b615482ad0e6d 0x14a400a843100a9 0xe9c0388123041e)))) (q (q (q (w 0x1f7c42b87190796 0x11942d084530b56 0x48e03b835308be 0x1dc40483d913b1) (w 0x3bc64143538246 0x1dc09183531096 0xd4e04d80ac8247 0x28fa1d3c53f084d)) (q (w 0x1a4c1c782c90532 0xabc1c443d98d6a 0x13cc2938235089e 0x13ec29c8be9033a) (w 0x241c2f1849d0ad2 0xf6439582c90392 0x20a4103888d06de 0x170422984ba855f))) (q (q (w 0x2c41928cf502c2 0x19a43a586290136 0x7e414c82ad054a 0x1ab44d0838f04ea) (w 0x1a2c4a3868f114e 0x21fc10b850f055e 0x2234414836f0076 0x1b5c4d887ab074e)) (q (w 0x81c1b7834107b2 0x223442188291222 0x3ac0a981510b56 0x1dc06680e101de) (w 0x1c2204dc317042e 0x1d2c3d58911055a 0x9d60db81ad0366 0x9d40ab807b19f1)))))) (q (q (q (q (q (w 0x117c22a85ab1052 0x48c18b82170136 0x1b5c4d8409b80ee 0x1bc46983d90f56) (w 0x13ca13ac36f040e 0x13ec5f4819d089e 0x232c4838071093a 0x7240d68b6d11a6)) (q (w 0xe3c47c87ab0d56 0x9d43fe82a90e12 0x210c3c7836f0682 0x3ac2d5888d1052) (w 0x67606680e101de 0x1e3c45d87090f55 0x6cc2d588291086 0x56c22a8037035a))) (q (q (w 0x67422f846502b2 0xde03b81230136 0x54c18b83a71011 0x1e6c07080ef0dd2) (w 0x26e40c88030f06 0x1bc3168a750bad 0x1ba404d815d16da 0xdbc03b80e101de)) (q (w 0x205440187830f36 0x1e0c3cd81ad1032 0xdc401881900ee 0xde01b8c830246) (w 0x243204dc5ab1085 0x20a43c787ab0682 0x3ac04d811d0b56 0x26e07d80e101de)))) (q (q (q (w 0x11942d583b51085 0x1dc04d845f08aa 0x12cc4f0846c8137 0x20a446387ab0d36) (w 0x26c08e85ab111a 0xdc07d80770246 0x47436986e88137 0x200c3c1879b022e)) (q (w 0x1dc01b809b1032 0x45455b40378246 0xdc368880c8137 0xe8c1cf845c806f) (w 0x64091c3f9022b 0x67600a8153801e 0x9d611286730591 0x213a157c31317e5))) (q (q (w 0xabc27d85351b4a 0xde03b80371762 0x1172192c45308bd 0x35445c438988a6) (w 0xbda1ecc10d074f 0x5c419944278b4a 0xcce453876082e3 0x118a218c4530b4d)) (q (w 0x3c00a83a301f2 0x157c39283f90032 0x14fe2df86f08977 0x51a2ebc66b0281) (w 0x286c10e46698d1a 0x242c2298c3111aa 0x27446a8d5e843b 0x13c40d984251866))))) (q (q (q (q (w 0x14a204ec4c30462 0x19ae2be820d079e 0x3e2339c44109e1 0x111c278468d8176) (w 0x1b4615387088d1f 0x1b4e2e08a730711 0x17742ec84fd15fd 0x1c9425d89a48de3)) (q (w 0xfe61fc83a28977 0x322c2ce8d53002a 0x1c9425d845d0eda 0x1bc637886948977) (w 0x1c5e1b68d651a55 0x10ca38cc52f10a1 0x9cc2f04433814a 0x1e0e2f08b488e7f))) (q (q (w 0xe52425c49709d1 0x1e0c1b5829b8536 0x55c22a8b668f07 0xe7a45dcbaf08be) (w 0x22ec232811d022e 0x190c2f048c7975e 0x3ac46348d38e1a 0x1f546cf87fa918f)) (q (w 0xa6e1b9829a8ff7 0x238e272836313bd 0x23e60418c7d07bd 0x2b0c49783650fd5) (w 0x20043cc82a50872 0x23f613b87ed0ff2 0x1a142c584af0d05 0xa042c94911872e)))) (q (q (q (w 0x269637c892f127b 0x2a6c17884a10d05 0xd3433681fa85e3 0x11b4021897f16fe) (w 0xeac1c441fb93a2 0x26c657f85d892ff 0x23e24dbc85b0756 0x34c55948f98756)) (q (w 0x8451749d19b5a 0x51467b8c1513ee 0x1a7432988a511e6 0x129c38a870b0e26) (w 0x25ba4ecc10d05c2 0x11b44f087290b12 0x129c08689d90b62 0x1fc421a88f88b13))) (q (q (w 0x30843f848f989ce 0x1f524b7c5ab0fd2 0x25e467b8471008a 0x1c543858653114a) (w 0x1fbc2d882a5197a 0x148a4ecc10d0e1a 0x13ec2bd85f90516 0x17e6295852d1a82)) (q (w 0x13345378be91999 0x2a1c16882cf0f32 0x23cc52e89d11a66 0x1c4c3f58653114a) (w 0x27641b187150e16 0x1dec2fc87ef0b62 0xeac5bb87dd1396 0x1fb419a85cb0fe2))))))) (q (q (q (q (q (q (w 0x1d642df87f90f66 0x24bc479884a93a3 0xa9447e83650e26 0x17e438687ef0b62) (w 0x1f744e5877b04e6 0x1e6456187eb16ee 0x1274252849f0952 0x20042df896f13a2)) (q (w 0xcd43f687b30ff2 0xaa4299870c8bf3 0x16ac61087e891fb 0xcd447e896e93a3) (w 0x276647e8b7692df 0x139c25082a51109 0x232c4798397159a 0x1c5438587130d6a))) (q (q (w 0x35041058564910b 0x22142d8852b0a5a 0x1dec13985890fd6 0x1d644ec87dd1396) (w 0x1fe42fc84a712de 0xcd447e87ed0f66 0x159446d89b68acb 0x1dec6d085e08b13)) (q (w 0x244467587dd1302 0x10dc2c387e90eb2 0x2a6c27385ab11f2 0x1c5435a87f90fda) (w 0x1c0c38588cb114a 0x23cc4fb87370e22 0x17e625385b10e26 0x17045c1866b1999)))) (q (q (q (w 0x1ecc2ec87d7153e 0x27542d587e909f6 0x13ec2828a7b04d2 0x14b469e8d410756) (w 0x7ea2fcc5f90a56 0x10dc2c382f11ad6 0xa6c59384e706de 0x1ad415485cb11fa)) (q (w 0x1c4c47987150cf6 0x22946d787110e06 0x1c2c4658acb159a 0x17e425385330b62) (w 0x1c320fdc5650b12 0x1fd4178c2a9066a 0x7422b2c1fb1b0a 0x1a0410f86650046))) (q (q (w 0x14c62b781ed0a62 0x7ec2b288db10e9 0x1c443818d6a8b0f 0x1b7433585b110d6) (w 0x39407b8a9f10de 0x15542b0855f0b82 0x17742ec8d930fae 0x36142d5880d0f9e)) (q (w 0x1fd415485870aca 0xa9465e41fb83f6 0x176a2b2c3970722 0xe5419a85e11026) (w 0x7c0c045878e1a 0x197432980d3028e 0x1a0c21c89188b13 0x17e63868587066a))))) (q (q (q (q (w 0xc8c0c285890115 0x61621c884a8117 0x69c55d8a570d6d 0x1b41048caa8faf) (w 0x23413186b70566 0xa6438683350bb6 0x69c3f58a310fae 0x1e641db80fb021a)) (q (w 0x1aa4258846b08da 0x139c3f88435086e 0x1fb42e58a9b09ca 0x182c2df877b0ff2) (w 0x1f5e27081fb0b5e 0x22ea24dc67f0935 0x18463c40df81be 0x204e0308a928cff))) (q (q (w 0x2b42442c0611305 0x31e423748bb9196 0xd14151839691b7 0x1ad424985f88547) (w 0x16c438887030e2a 0x30845d78cb48bf3 0x14dc1f348f98756 0x25be2d588089223)) (q (w 0x14dc0e48a9d07c1 0x29b24dbc3ab14f6 0xedc1ae80b10512 0x51423780cd00ae) (w 0x229438a86530282 0x1192058c0a10e16 0x277e1d589d981d6 0x23e2058c4430161)))) (q (q (q (w 0x34f46a089ed89f6 0x110c6664a278a56 0x110c4444a2f8892 0x16ac4074a318892) (w 0x216c4ef8792947f 0x295e2538c8c93bf 0x297624f849309c9 0x1a1c49ec6f91279)) (q (w 0x10dc1ca83450672 0x1ad415488fd151e 0x139c38887030e2a 0x16c438988f31536) (w 0x23cc52e85cb14db 0x29ce42985b10e26 0x1a0c404878314f9 0x12a442d8185016e))) (q (q (w 0x214c53984a7094a 0x46438a86b50fe2 0x1c4c4798a5d0276 0x10f437e47838b62) (w 0xedc1ef808300e2 0x139c21a8baf08d6 0x1c4c479870b114a 0xa0a539cbfd0756)) (q (w 0x32f42b682a103e6 0x25c1a283390bc2 0x1fdc3f58c570aca 0x18e41f3853718c2) (w 0x19f404181ab145e 0x1fe43cc87370d06 0x25e09d81190d6a 0xe541a2893d0bc1)))))) (q (q (q (q (q (w 0xaa447e86830507 0x6142f28097129a 0x1294254860b0b7e 0xeac1c48a73093a) (w 0x16bc2e58a5d0f06 0x1c5435a84e103f6 0x1c4c479870b114a 0x4642d887110e06)) (q (w 0x73410f40978276 0x330c5bf861b0a22 0x43c42380e91012 0x214c09d8119032e) (w 0x5ca074c2810086 0x1c140b48d550142 0x164c6a280e90f42 0x11ac2aa855f01f6))) (q (q (w 0xd8c2ed819108da 0x6c41ca83350902 0xaa447e86a901d6 0x1fc442987850e82) (w 0x13942738a9b086e 0x1c5433d86b50b96 0x4ec08c870b114a 0x182c2df85e5012e)) (q (w 0x23cc27081fb0b5e 0x16c438887030e26 0x68408e86ba81d3 0xcd41c3809f011a) (w 0x23f4075816706ba 0x1f1c3c287410f42 0x12742548bad0fe2 0x182c2df85e501d2)))) (q (q (q (w 0x1c0c27081fb0b5e 0x23604b85b10e22 0x2db204fc1a5118d 0x1cbc00d8c61062e) (w 0x2f3c07585370eea 0x2ebc5ca8c2108ca 0x17945d68bfd0756 0x129c25489df0b7e)) (q (w 0x25c0468a73093a 0x16c438887030b5e 0x11c401f8ac68037 0x162463c8141028a) (w 0x178449787ef0646 0x1a0c2c382a1054a 0x172c3fc8759151e 0x1c0c38a86530d6a))) (q (q (w 0x2f140c28a5d0e22 0x10dc272870b114a 0x16c438988f309ce 0xfc4a68a6c807f) (w 0x1c2c45285cb178a 0x23cc52e87110e06 0x1faa01fc5b10e26 0xa844bb85e10aca)) (q (w 0x13a44c685f90ad2 0x1c0c38a86b50b96 0x1fe434185bf0e22 0x1c4c47981850fda) (w 0x22c3f7408d8b62 0xa8415285e1125e 0x18dc34187150cba 0x1c4c47981850c82))))) (q (q (q (q (w 0xa0c386408b8b62 0x1a0c04684e30116 0x1fb43fc87590f32 0x61438a86b50b96) (w 0x1c4c47985bf0bca 0x12742d887110e06 0x147c4db883a811b 0x3ec2b48bb90a26)) (q (w 0x1e7c2378977056e 0xe7405e882f100a 0xce448c8435134a 0x2dc1ca8335068a) (w 0x2344a682a911fa 0xfc24e84a50952 0x29740c2860b0b7e 0x13840fd85af0b96))) (q (q (w 0x229438a867b0d6a 0x1c4c479870b0dda 0x6c2d887110e06 0x1d643eb8736807f) (w 0xfc00d870b114a 0x1c4c47984e7087a 0x2154032408d8b62 0x88c10f802304b2)) (q (w 0x1d8c4db87690a22 0x9c0144065876e 0xe6c12e825900c2 0x1a8c35c86290c26) (w 0x12c4080810d06f2 0x10c2c9828100ca 0x176c236846b0aaa 0xe543548335063e)))) (q (q (q (w 0x234154894d11fa 0x10dc30585df0b7e 0x2a6c5e28435087a 0x16bc2e584e509ce) (w 0x19ec35a84e103f6 0x23cc38588a50e2a 0x16c438887030e26 0x1faa014c03f0036)) (q (w 0x3ec08681a1070a 0x335466680a10162 0x12744e987b30b62 0x179439b87f1034e) (w 0x28a43bd87990b7e 0x1c4438184670eb2 0x12a401f801b0b62 0x7b413e401b8052))) (q (q (w 0x1bfc1bc821f0b26 0x8f412c825f0d4e 0xc7c4d28a8f0d06 0x158430b40438872) (w 0x27d423785db01f6 0x1f043c0879f0e7a 0x1794021839d017a 0xe5419a85bf1232)) (q (w 0xaa44a688fd0c16 0x129424f84a90036 0xfc014849d094e 0x13840fd85af0b96) (w 0x229438a867b0d6a 0x16c438887030e16 0xa603a86ba8037 0xfe00d852d144d)))))))) (q (q (q (q (q (q (q (w 0x10e2d382cd130d 0x115422980150745 0x27545e18d3b0086 0x16fc27d8a7b00ee) (w 0x14b469e860b1a82 0x13840fd85af007e 0x6e00d8d870a56 0x139c2728493151d)) (q (w 0x1962b584ae807f 0x336a03ac30d142d 0x2022046c0eb037e 0x2343c2409794fa) (w 0x1592046c7c70e82 0x1a0c05bca170e7e 0x1e6c21b80f1061a 0x4ec08c87a90f2e))) (q (q (w 0x2040de807481d3 0x43e3e387411012 0x37c23a830d0f6d 0xdac68440df821e) (w 0x43e34185650bc2 0x10f406f80f11022 0x10d409d8119086e 0x1a0c66980b681bf)) (q (w 0x1ce43a480f1061a 0x37c0d58437087a 0x46400d8a5d01d2 0x2de54d84e70276) (w 0x1e14183808102a9 0x1cea06fc81f0e82 0x56c18389430362 0x3ec06f808702ae)))) (q (q (q (w 0xf9a06fc21708da 0x3a61d580870a8a 0x1ad419985ab016d 0x23cc38588a50e2a) (w 0x1e8205bc5b10e26 0x1d040d8808d133a 0x10d40748785087a 0x229405b801b09ce)) (q (w 0x16c438988f30e16 0xd046438938811b 0x3bc070891d0d76 0x2dc600896e816f) (w 0x3a440f87150d6a 0x23cc273808d086a 0x2de00d85b10e26 0x1e14075843d01bd))) (q (q (w 0x139c05b843501d2 0x23cc38588a50036 0x23604685b10e26 0x325205bcc01103d) (w 0x3c403a40df8222 0x159203ac79b0f2e 0x55634181118bc2 0x302a0b3cb510b61)) (q (w 0x1e743cd8075056e 0x15920b4c2171282 0x5520b9c6831986 0x9cc3ba8155830a) (w 0x1e6c03a830d141a 0x1d609d81190f52 0x285c3c2827302a9 0x202448e830d141a))))) (q (q (q (q (w 0x4ec08c88530f8e 0xc340d5847482ab 0x646408874901e2 0x1df20dfc185021d) (w 0x11d418687b7118e 0x6440df8913175a 0x6c03a81550bca 0x127c252813b0232)) (q (w 0x1ad42df808d0952 0x1c0c38988f30e2a 0x1d62d585b10e22 0x1c4c35a88f3037d) (w 0x27c3c985b10e2a 0x2344443885b0fce 0x4ec08c846700ea 0x23424f84a5094e))) (q (q (w 0x1ba41c2893880eb 0x3c407780e11246 0x292c2d2883082ab 0x301408f83ad1006) (w 0x25c043815502b6 0x85c2d5894102d2 0x234254849d0036 0xd8c49c409780ea)) (q (w 0x24ac1a086c10fde 0x56c3c980ef01c2 0x21c183811f013e 0x234442d882d0fce) (w 0x2342538075012e 0x2ea203ac01b08ce 0x100c24d408d821a 0x34430e40978b22)))) (q (q (q (w 0x124c563415581ae 0x139454d8471082e 0x10ec425415b89ce 0x18c4033815b173a) (w 0x8406786150c26 0x1a8445a846482b7 0x29740df416981ea 0x25520c8c2e1017a)) (q (w 0x1d4411ec0f506b2 0x139c3b184370322 0x23cc38a86b50036 0x1d6c2d8876b0e26) (w 0x5a212cc5ab00ea 0x6443a8816986b2 0x1dac3ad8259094a 0x23cc38a86b50036))) (q (q (w 0x16ac03a85b10e26 0x5f4053870c8323 0x139c272800715ce 0x229417080bd182a) (w 0x16c438988f30e16 0x33c57340a78042 0x5a43ba42598042 0x2cc65b425d8f36)) (q (w 0x1ce44e981a70162 0x2c63db877d1012 0x1c4c479809709d1 0x145c04bc7110e06) (w 0x2c40b4878d14d2 0x1c07f836304ba 0x129424f85e504b2 0x290401080a7093a)))))) (q (q (q (q (q (w 0x4340a08145019a 0x6c10b85cb0322 0x194c34e85bf017a 0x1c0c38583330e2a) (w 0x16ac17085b10e22 0xef434f866c814f 0x182c3ee40b183f2 0x56c3c985ab1032)) (q (w 0x31540a288871482 0x23cc0c8810d0282 0x1c4c34e8653114a 0x29c2d887150e16) (w 0x16bc2e582e1017a 0x29e00d821709c2 0x2572059c54518b9 0x2d2c4e5415b8a8a))) (q (q (w 0x5a615b830106ae 0x6c3ab819199ba 0x7e605380750eba 0x56a12cc0e50d95) (w 0x1d8c694872d010a 0xbda0adc3010ad6 0x56c3b482050fc2 0xc0415b81f90ee6)) (q (w 0x1d7400d85ab0eb6 0x36da0adc0a700ea 0x32e412c41f980ea 0x7e41808c690f62) (w 0x12a43b98753070a 0x6c2e5815b094e 0x56e05380750eba 0x2140fccc7d0165)))) (q (q (q (w 0x16ac2f287391012 0x1c44381801b0b7e 0x139c21a870b114a 0x9662d8871311e6) (w 0x206212ec9830c35 0x16c412c85ab191e 0x96603a8077147e 0xe1428985bf14d1)) (q (w 0xe7405e88490f3e 0x25c0c2898c84fb 0x1c4c479849f094a 0x25e2d887110e06) (w 0x1ad404588d30729 0x16c438586ed0e2a 0x6f439942838d06 0x214141877d034e))) (q (q (w 0x10d427184391012 0x15a42f28739012e 0x1e6c1c285bf0bfe 0x200c40c88110f6e) (w 0x1bb4381827d0b56 0x172c2d8870b0e22 0x12740ad80a70036 0x12a424f84a5094e)) (q (w 0x1d403b8a3f04b2 0x7dc1db851880eb 0x19bc2c582a10166 0x1bb410b803f0bf2) (w 0x10dc21a84e50e16 0x179439d808509ce 0x1c4c47987110e06 0x1dfa0dec81f0b62))))) (q (q (q (q (w 0x16fc40f81bd047a 0x1c2c452846d0216 0x6c03a80a70b62 0x35e444d41bd82b6) (w 0x6f41808a5f12e2 0x1c2c452846d01f6 0x6c05380750b62 0xbdc5b189fe837b)) (q (w 0x21dc0b48301056e 0x1bb40de87d9104e 0x29c00d85b10e16 0x343417e41bd80ea) (w 0xcd43f78363129e 0x8f666e81f78602 0x3ec11e89811059 0x16c438588cb0aa2))) (q (q (w 0x1d4053801b037a 0x138c5348096837b 0x1c343bf83870116 0x172c19a83591396) (w 0x209c24f84a5093a 0x1c0c2f2879d0f76 0x56c25485b10e22 0x1d405385bf037a)) (q (w 0x25e2a289a68117 0x1dfc23481850081 0xb7406680f50282 0x22c40f80970b46) (w 0x194c10b882703b6 0x23cc38586ed0e2a 0x1d40de85b10e26 0x1060ad801b014e)))) (q (q (q (w 0x5a43f783631959 0x1f6a045c301066a 0x2c4406681d313f6 0xadc0458a5113fe) (w 0x194c020808b8602 0x6c03a85b10e2a 0x4a46c8404182b6 0x20b4634823d02d3)) (q (w 0x6f4253804111a2 0x1d4053801b08ce 0x36bc24e827c8083 0x22943768bc5155a) (w 0x10602085b10e16 0x6f640f81db14f5 0x1d4053801b104a 0x194c04540a78082))) (q (q (w 0x1762045c5b10e2a 0x33840fb887d13ca 0x22c305855101f6 0x16bc2d8870b1196) (w 0xc04020815b09c2 0x7de00d8075014e 0x234443e816919c1 0x31a40fb84a70116)) (q (w 0x56c00d8467014e 0x14b4020c04100ea 0x22e03b876880eb 0x2ff41d58d8d07c5) (w 0x365a053c59f010e 0x704053415b8b56 0x29c40441f794f6 0x22c51f85ab0f6e))))))) (q (q (q (q (q (q (w 0x104295801b00ea 0x4ec0e5815a814f 0x21f2053c041014e 0x11405841cb8eee) (w 0xba4175846f06d6 0x1da2058c8a5114e 0x19244de423d8a5a 0x2a0c2e982dc84b3)) (q (w 0x27cc12c427d819a 0x2c43244259821a 0x50413e887c8163 0x12a43d380b1094e) (w 0x1d412c849d094a 0x1684526823d021a 0x25c28685a3038e 0x14ac10b8d990756))) (q (q (w 0x1d600d81db0082 0xc3426e8ced12b9 0x169a058c52b0ec6 0x34fc1a882b9116a) (w 0x1f1c42d823d8b7e 0x29ec4af80b10f2a 0x1d466b84fb0b3e 0x104295801b03b6)) (q (w 0x1d40de889480eb 0x1d6020801b014e 0xf5c00a820111fd 0x3a41c483e30842) (w 0x117a043c3ab010e 0xe8a053c45501ca 0x71c04b40b1801e 0xbd40ad41bd8382)))) (q (q (q (w 0x14ac00d8d990756 0x1f820adc0750082 0x76c03b420186fa 0x24e20fbca7b03ee) (w 0x338400980770402 0x338c0fb83d300a2 0x2b3c19684fb0856 0x104295807502b6)) (q (w 0x213c00dc4670036 0xaa44fe890a8083 0x1be412f839680eb 0x15546b5885a82b7) (w 0xe5c19a85dd1216 0x1c5438886b50e06 0x34f43f882a90b62 0x168422e42018082))) (q (q (w 0x9f60778bce84b3 0x3241ff841902b5 0x232c38184af1ad6 0x1c2c38886b5114a) (w 0x15ac15485b10e2a 0x1fc4417885b02b7 0x34f42e582010c06 0x2744100c8510082)) (q (w 0x180c29f89b48507 0x176c13f87e8859b 0x16842ce82d50a16 0x6bc615427f819a) (w 0x157c6b58ccd0c5a 0xb34400827f0aaa 0xe240668d2b0f32 0x1c0c1d58b951702))))) (q (q (q (q (w 0x1c5438886530d26 0x1ecc14187590b62 0x14b4100801b0fea 0x6c6108dba84ff) (w 0xa0e00d82010ece 0x96c366843f0449 0xffc20c86f90cfa 0x1c5433d8d6b0b2e)) (q (w 0x12bc3888703114a 0x16c438588cb0ad6 0xbd62298a0a84b7 0x74424e81ef0ff5) (w 0x1a044118665174e 0x15a42b785310bc2 0x176c2aa85610b26 0xe5c19a8339068a))) (q (q (w 0x1f3c43688371026 0x1c5433d86530d6a 0xaa42d887110e06 0x10d46b641ef8b7e) (w 0x89465d886f00ae 0x157c22a84530746 0x7240f084ff0aaa 0x3d457485db130e)) (q (w 0x20340f7878906b2 0xaa430585bf0b56 0x6c0fd87cf0b5e 0x1c0c38a867b0276) (w 0xeac29685b10e22 0x7be13f82010506 0xa0e2d881930e29 0xeac29682f11361)))) (q (q (q (w 0x1dca178c20104fe 0x34e42ed43179256 0xf1400a855f17d2 0x1ba40388c3707be) (w 0xeac1c48baf1842 0x2e5422a85a10b3a 0x16ac0ad831680e3 0x2e0429685cb0232)) (q (w 0xc5e09782fe82b7 0x10ca12dcab504b5 0xcb62b483c5098a 0x157c3608593002a) (w 0x206416a80f70aaa 0x96c66287af0b56 0x1c0c695894d0552 0x1c2c38886530dda))) (q (q (w 0x180c0ad85b10e2a 0xe2422a80cd05e2 0x7bc1d58b951702 0x6c2e5852d04fe) (w 0x16ac038415b8402 0xe0409782f880e3 0x1e2c64587330746 0x137c4b2831d104a)) (q (w 0x16743e985af058a 0x1a745ca84550b4a 0x3343298d2b0f4e 0x1ad403a887d1702) (w 0x1c43b485b10e2a 0x21ac3fb82010552 0x1d60ad8d410036 0x164c3648c370659)))))) (q (q (q (q (q (w 0x3dc2aa855f0746 0x1e9c03a880f05aa 0x1c4432987031a56 0x1c43b485b10e2a) (w 0xe2422a80cd0552 0x1f4c1d58b951702 0x56c4358d410fee 0x2d1a038c01b0402)) (q (w 0x32f4340861b01be 0x32845ea407586ca 0x1c5434e810d06de 0x285a06fc70b1196) (w 0x339c36e894f01ca 0x1f3c1808c691972 0x56c1c08b8682b7 0x4a435d415b8f9e))) (q (q (w 0x31a454f8cb9129e 0x207c3e387a10602 0x207c3e387a106f6 0x42c1dd847083df) (w 0x5043ea81108403 0x9fe0868c5704b7 0x21a178c1b51101 0x8745ed432d8a8a)) (q (w 0x15844858603013a 0x540914379907e 0x27410e80e101de 0x157c485860306f2) (w 0x31da04ec83f0ac2 0x247422f81db061a 0x232c5f741239012 0x48a10ec5b10e16)))) (q (q (q (w 0x1c423385ab065a 0x2e542d080968247 0x1d6c0ed8763065b 0x48e03885ab0246) (w 0x96c3c480f514dd 0x213c1d580971a0e 0x644411810d18ae 0x1ad43e7886d106e)) (q (w 0x1bb445287150ca6 0x20340ed85b10e16 0x208a0c8c01b0b56 0x29ac06f87a502b6) (w 0x16ac406819110ea 0x56e296801b0b62 0xe8a0c8c1db0659 0x322c3b683e300e6))) (q (q (w 0x1dd41d58545172a 0x216a1bcc7a10f2e 0x334485839b9702 0x1ad44488d2b066a) (w 0xab457343ad8ca6 0x34c0a28a99019e 0x315c086827f0282 0x1e121dec2e1017a)) (q (w 0xffe404885b193e 0xe241ee82cd1989 0xeac2a281bd172a 0x7cc1de837907fe) (w 0x85c5cb8c75076e 0x1c2c45286530d6a 0xeb408687110e06 0x6f60ad85b10e2a))))) (q (q (q (q (w 0xffc5c080cd19ed 0x6f42a5856f04fe 0x194c35a82e1017a 0x16c438588a50e2a) (w 0x2dc40441bd82b6 0x64465240b79702 0x2dc0668d2b1946 0x56c00d85cb037a)) (q (w 0x56e2d887150ca6 0x287c28984691919 0x56c06f856b016e 0x1c2c32986ed0b56) (w 0x48c03885b10e2a 0xcb442840df8a5a 0x1c42d5880f03b6 0xaac64d407181be))) (q (q (w 0x48e1b78c3e81bf 0xb720adc20f062d 0x6f62ed81918a06 0x6c03b809d006d) (w 0x19ac4e541f380e2 0x30bc3dd427f873e 0x334c3f382a90606 0x6f419a827f0f66)) (q (w 0x34f42d887150d6a 0x115422983b50e4a 0x274232859d0b4a 0x27627d80f111aa) (w 0xa0a13fc1e11825 0xa0e3f883351a7a 0x16c4154836f14e9 0x242c69e885b059b)))) (q (q (q (w 0x1aea181c7f10506 0x79417f8129025e 0x77c0f0821f06f6 0xc5e15b87c70392) (w 0x1aec1ca80fb15bd 0x33407280f70282 0x194c33d83171582 0x29ac38a87a10d6a)) (q (w 0x34f442d85b10552 0x207c15b82831216 0x2743f887630606 0x10403885af03e6) (w 0x1060f98040813b 0xe8c39282071ad1 0x117c232845508a6 0x334c29c859f09f6))) (q (q (w 0x8d20f9c30d01e2 0x93c52388b10512 0x48c4dc42838a9a 0xa0c1cf428986de) (w 0x26e2141c2bb0572 0x6f41b78123066a 0xa0c23384d5016e 0xb140f987630b3e)) (q (w 0x76c3e3823d10b6 0x10466b853919c6 0x2de03884fb013a 0x8cc086829911b1) (w 0xcd42e982d103de 0x94440f4123819a 0x1aec103812319ba 0x29ac05b80cd01ca))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c3b1823d10b6 0x76c66b850703e6 0x14e42cf8ce30082 0x10603884fb013a) (w 0x7dc27d88f900ed 0x27602080710a6e 0x1c429b81f713d9 0xf2c69a40b78082)) (q (w 0x114c1d18a4710de 0x37c3a2804308aa 0x173c2d887150cf6 0x7ec3fa8d850ece) (w 0x7dc0e481c10036 0x14dc1d5850513aa 0x29ec04e81e109f6 0x6e05b80710082))) (q (q (w 0xe8c61b83cb07b9 0x2e045ca838901ca 0x70404e81e10036 0x10453d83ab0a6e) (w 0xdbc6ab401b80e2 0x20041b787ea8083 0x1c630e803e8087 0x296204ec5ad1105)) (q (w 0xc144f140b781ee 0xd8c24e85e681bf 0x178a091c2fd1882 0x1c945c841bd9212) (w 0x7ce392845c83df 0x7de25e84b703dd 0x7ee430847310a5 0x203c2b484fb1845)))) (q (q (q (w 0x181440c88b30bc6 0x17bc5c6423d86da 0x202c0f68991101e 0xba43b082e701f6) (w 0x8f440688ad1032 0x224435588a71196 0x202211ec34906da 0x203c128cb7d0756)) (q (w 0xb9c2e681ed0aaa 0x1aac35688a7115e 0x331c4c442838722 0x7940f682e3101e) (w 0x88c011821e8573 0x186c128880f0a5e 0x156465e82b91182 0x19d404d85cd0aaa))) (q (q (w 0x1abc45388a5115e 0xaa41cb86ab0d5a 0xdbc40c8bcb1016 0x1fa440881190506) (w 0x1e6c09d89950626 0x8f41a484990622 0x16cc18987e9132a 0xa3204dc3110276)) (q (w 0x14c176821101f6 0x13ec290852303ca 0x241c2f1849d0ad2 0x203c35588a71196) (w 0xdbc1548393071e 0x203430281ad1032 0xd2411e879b0136 0x1df440b87e9132a))))) (q (q (q (q (w 0xc2c2d983130276 0x79c0f5409b8622 0xa4c14a8a488233 0x148c2b48a1d0bce) (w 0x268407d81e51312 0x18140d6888f160e 0x21cc3d6887b09f6 0x2fb446585b30b5a)) (q (w 0xaa41c786ab114e 0x2bea0f3c09b0e3a 0x2644291849d0ad2 0x2c1c4d080fb03ca) (w 0x219c27d8605111e 0x23142d9887310f6 0x1c741c786ab114e 0x229c5f681e70b5a))) (q (q (w 0x1c74154838f0d56 0x16b43ff41e78136 0x79e04d831303ce 0x16cc04d8be306c1) (w 0x119413e845c83d7 0xdbc0f586ce847b 0xc2c4cf809b03ce 0x14c10841e78136)) (q (w 0x113a0f5c5230a42 0x114c5ca83f307ee 0x94627a81af09e2 0x2ba13ecd030b29) (w 0x114c22f848f0652 0x13d42e085d90b82 0x224441640af84a2 0x14c17f42518f5e)))) (q (q (q (w 0xa3625b80ae8507 0x13ec29481c31b69 0x15e41e68520852b 0x51401081408573) (w 0x7d41dd86248043 0x3fc010861c85c7 0x1aac35788a70c9a 0x176c2df860a85cf)) (q (w 0x14d429043038bba 0x45c37e431789f6 0x20e041807d0e62 0x1e843a081170051) (w 0x57c0ac8b730106 0x78452789a88053 0xca624883ec8107 0xcb61d083a308ed))) (q (q (w 0xd8634386fb0ab9 0xcd41a4891305b1 0xd045084379858a 0xef629a8508875b) (w 0x202a09bc0bb026d 0x16b43f143ff8036 0xad220bc54111ce 0x90c11982150102)) (q (w 0x91c0e181c10026 0x714188870e842b 0x30141c541c58382 0x1b1c1858cad1b62) (w 0x91c009800d002e 0x150c10a4243849a 0x90c170850f0626 0x1ada10ac7df0bbe)))))) (q (q (q (q (q (w 0x90c1b7821518a6 0x5c00680130bbe 0x105c35d42158fbe 0x71437482150d82) (w 0x4c00680170fbe 0x239c67842158eae 0x16b43f185351312 0x71437482150fa6)) (q (w 0x91c0e381c30fbe 0x4c00680170eae 0x7162d487e28387 0x1eda10ac1c30036) (w 0x5c36185ab179a 0x70c10a8013001a 0x15044d341c38eae 0x17f45de860c842b))) (q (q (w 0x91e2b58b3a8487 0x6c36184730f8d 0x4c00b800d1086 0x14541d28512849b) (w 0x210c12681c4856b 0x36009800d002e 0x1f1c0e381c10429 0xaa456e400d801a)) (q (w 0x148c5f18a1c8383 0x1aea0e2c5351312 0xab41cb41c788e6 0xf601e8142842b) (w 0x2c6a0a1c00d0229 0xa3c2c2424d8686 0x26021c5c5250a42 0x2c7a1d2c69d0e56)))) (q (q (q (w 0x40457344178a76 0x10dc24f8d128833 0x10ee1878bf28867 0x28ca21fc5431391) (w 0x113e137850b04ca 0x1da234c36316f1 0x12dc5fb4471855e 0x169c246801888eb)) (q (w 0x2b0200cc4fb079a 0x30040f0827f0f86 0x1714218448d89f6 0x123e30180ae8863) (w 0xf7420fc41f1391 0x9e63218278898b 0x54a26ac6051819 0xd4a0a9c447186e))) (q (q (w 0x1c6c4cc435380da 0x140e1a484dd8b9a 0xb7c287c50108c1 0x4345ce846c8a2f) (w 0x279a06cc0d90c2a 0x11920b4c7e702d2 0x19dc11245018a02 0x147e24a84e88a33)) (q (w 0xe6e40c82d30735 0x22341cd8d710b75 0x14c61698b808737 0x14fe1d58bcf1729) (w 0x152e5c080350a82 0x216a2a6c03912f5 0x154644682c50a96 0x2f822acc2a914a9))))) (q (q (q (q (w 0xeac42d45878996 0x223460d85508b13 0x16d411785b88ba7 0x1b022eec6db045f) (w 0x11822fcc12b0262 0xd62288039006a 0x144421c855b0b29 0x1c0c1758b9f01b2)) (q (w 0x1aac35888a7114a 0x186c65e8565054a 0x223c03b887d1a42 0x16b406880d501ae) (w 0xb1442488870592 0x159201cc77312ea 0x840688a410c36 0x19443568141028a))) (q (q (w 0x1a2c3488947114e 0x17e443480398072 0x1dcc424888701f6 0x221c086803881b3) (w 0x7ca01cc7731092 0x11444c884d10996 0x36401c886908c3 0x20b42e985dd0392)) (q (w 0x15440ee81d702d2 0x117201cc88d0736 0xf1442d40d98b12 0x157c44480a500aa) (w 0x16ec2ed8227045a 0x1b0406c859d08a6 0x1560ee85430eda 0x1b04023805107c5)))) (q (q (q (w 0x216c1d5876d00aa 0xd0c1a0888f0f26 0x7742a18039066a 0xe61cd8551111a) (w 0x35c3248ae71515 0xccc49f803b01a2 0x20b440e86c10e2e 0x151c25a854d0eda)) (q (w 0x85c42484a910b6 0x15630388750ee6 0x21a4052c47310b5 0x1544446822f00aa) (w 0x15636787af0ba6 0x944184892510b5 0xd0416489470d5a 0x1e4c3b980d50392))) (q (q (w 0x15442e9803900aa 0x11da01cc88d0736 0x223a02ac521085e 0x10bc23e40d98b52) (w 0x13c58f41698856 0x8be1e68992809f 0x63605d80c30319 0x362128c4551655)) (q (w 0xe405288690036 0x63c1af81948073 0x36625b8be0814b 0x1c920c7c4fb0779) (w 0x24441eb43338996 0x78a1afc00900fa 0x2d64439439b913e 0x2d5c44743bd8912))))))) (q (q (q (q (q (q (w 0x21621dec3bd10ea 0x21ea1ebcb3716ae 0x1aac4538a3d17da 0x1c74153838d871a) (w 0x3ec48642a786de 0x6dc03487ad02ba 0x1ffc153874d16da 0x3ac35e871d1832)) (q (w 0x2d5c07080ef1252 0xe32034c4e1077a 0xbc41e42a78552 0x27645b9815f08be) (w 0x1c74153402f8366 0xdbc60c802f0ffe 0x1f8c27083bd00d2 0xf5c415406996ae))) (q (q (w 0x1c3a034cb5700d2 0x16ec22f85a50a02 0x1a440b8929054f 0xf04007406996ae) (w 0x11dc1c4838d95ca 0xef62288bbb0756 0xf0640d858f15f5 0xe4a1ebc3b108c9)) (q (w 0x108423e447786de 0x12f411884f1029a 0x14462a088088a03 0x239460c45518b6a) (w 0x1cac34e8c490fd2 0x20642d7836f1166 0x20222c4c5510c0a 0x16262c48803166e)))) (q (q (q (w 0x24435a8c6d0329 0x55c48380890e56 0x71c59a80dd093a 0x113c052408986de) (w 0x39c049c0930766 0x1edc06c8cb70112 0x6cc3f482a909f6 0x3761f9816e8113)) (q (w 0xcc28387c30329 0x71c06e89c915a6 0x224090811b0292 0x136c2778b1f079a) (w 0x13ec15786051032 0x4ec4ca85350c42 0x203c51e809b0366 0xce2a886070b12))) (q (q (w 0x10ac2b3824103d5 0xebc56983d30a0e 0x13ec02780511392 0x2e27d80930016) (w 0x103414b87c30319 0x30c1cd818f0a0e 0x524028800b0dd2 0x188427d82af009e)) (q (w 0x28f404d81b30a6a 0x15443038589101e 0x1c841e9400b8066 0x24d45238b1f07b6) (w 0x188427d82af1392 0x28f404d81b30a6a 0x15443038589101e 0x712044c00b0066))))) (q (q (q (q (w 0xf4c60880530482 0x13ec29a83a9081a 0x30245be409387de 0x2241f7838b0126) (w 0x14d415785510c0a 0xcc2c4880f09f6 0x39c5ae81568067 0x26c0d9800b0066)) (q (w 0x203c29a84fb147a 0x2e2a886070b12 0x239a019c5470b69 0x164a044c8170a22) (w 0xbfa049c9991a06 0x144c0f283b712b2 0x6f41ca409b8a2a 0x132c1c6847a8187))) (q (q (w 0x3762288bbb1322 0x15041d582591b49 0x1aaa073c809102e 0xe94175414995ee) (w 0x278c404416f83da 0x4ac5d286e8831b 0x11443db80dd1292 0xe241c683e281bb)) (q (w 0x347c39c80850756 0x1e6c0828b1d0d56 0x188c3ad836f01ba 0x22440c87b71776) (w 0x39c2bb88030a8e 0x1a5440b40859012 0x37640480e70a8e 0x201c63180870eb5)))) (q (q (q (w 0x202c23880dd101a 0x15dc2a38803010a 0x206440b880901ce 0x4ac19640858112) (w 0x3e2043cb350262 0x7b44d140898012 0x39e1b7880281bb 0x1c0c2cb843517c9)) (q (w 0x203c29788070e4e 0x4ae3cd87e90552 0x10b417f8c1f18bd 0x11f40d085a502d6) (w 0xdbc401813308f2 0x22ca0b5c1a906c6 0x1e6c407816b0256 0x1bb4099809a8257))) (q (q (w 0xe4c355880306c6 0x1df441c89bb08ee 0x201c042879b0256 0x1fa4154880f0a5e) (w 0x4ae1ba8b328137 0x1fa440782a90136 0x27e421e8b128137 0x6f6268833282d7)) (q (w 0x169a0f5c4a718cd 0x2ec05f8479090e 0x13ec228845f017f 0xcce2398808855f) (w 0x11d422f8ba519c9 0x114411781f301b2 0xabe1578724845f 0x66e5a6819b07a9)))))) (q (q (q (q (q (w 0x25a0b3c16709d1 0x232c459438d83ba 0x205423983fe8737 0x14921d2c5cb010a) (w 0xf1c27d8537051e 0x2d9a1eac5810b0a 0x14e45c4407d80fa 0x4b417d43ff89f6)) (q (w 0xeac4a5442d857e 0x11c61da88bc889f 0x16a440b83a51011 0x1544117860888eb) (w 0x8be04285df0b96 0x200c1b787790de5 0x26c07d8543096a 0x172c2a886091322))) (q (q (w 0x8bc40385df010a 0x12dc25e81f28137 0x177c22886090136 0x26e2a880850b96) (w 0x2ffc4c880bb0741 0x5b406541f397ea 0x22600880888197 0x312a0b6c5c51659)) (q (w 0x2b541ca839706e2 0x310c14989c2845f 0x24da23bc5bf0bf6 0x12d62288ba503e6) (w 0x1612268c36f17bd 0x14e467144ef8526 0xc4c3b8451189f6 0xf6c0c745818ffe)))) (q (q (q (w 0x1504114822d0a4a 0x984143422989f6 0x11241a94261864e 0x99e1338412850f) (w 0xa1607e81030509 0x3f607e81030c29 0x329a081c70910cd 0xbcc30f43278796)) (q (w 0xbfa16cc2b705b2 0x82c51a82938526 0x169c4f88d4285e7 0x5c27d82b708aa) (w 0xb621a9c2450492 0x92c195835301ca 0xadc27d84550b4e 0xb6607282dc8497))) (q (q (w 0x93c0ef850704da 0x5c15b84fb0416 0x17d4277432b8496 0x2ec06082ff0b4e) (w 0x148c292842b056e 0xb7205dc4fb0656 0x3060ef850704da 0x93c17980c51139)) (q (w 0xcac29280bb0182 0x13ec00880170496 0x26a41cf4017856e 0xe840f080bb8a12) (w 0x13ec2918521041e 0x50a062c00d002e 0x142205dc0bb03c2 0x169c0ef80c108b6))))) (q (q (q (q (w 0xbfc50e85f506fa 0x83c292805105e6 0x5c15b84fb0176 0x329a00bc0c5001a) (w 0x115c4f540c587a2 0x6c2d487fe8497 0x14d415487fd04db 0xb5a179c0170a72)) (q (w 0x14ac2d8870b114a 0x1c5435a8399002e 0x146c29582b70b62 0x14dc42b82f3002e) (w 0x14dc42680170a6a 0xec423142d7802e 0xe840968c2d0032 0xf44228893308e2))) (q (q (w 0x6600682b705ae 0x17cc27742d7932e 0x11fc29482ff085e 0x11c2179c135041e) (w 0xb5c0e3432b81ee 0x11442d382f30656 0x71e00c82b709f6 0x93c14a820b0525)) (q (w 0x82e00c800d056e 0xa4e2e483f70b09 0x16a44338a6b0ee1 0x93c2be891685af) (w 0x117c00c800d052a 0x6c2d487ac852b 0x9b43f942f38f46 0x7560ef81d484db)))) (q (q (q (w 0xbdc0ad82d102e1 0x9242c285c706fa 0x5c6107800d056e 0x2b643a982d70ee5) (w 0x1eac535888c85af 0x2fa416b88650ede 0x3ec0978a5b05a6 0x5c42a7820b049e)) (q (w 0x3d41f8820f0a52 0xf5c06680f701e2 0x3429a852b056e 0x29c0e38019002e) (w 0xec40ea83f307de 0x10c4277412f89f6 0x178c42d4171802a 0x82e2d8870b1196))) (q (q (w 0x1ff444682a90185 0xd8c0b885790416 0x4bc29c852b056e 0x13ec10785290ad2) (w 0x5c29b85350032 0xdd42598afa8187 0x1ff444687ab0552 0xdd4179417190ca)) (q (w 0x15a40b8885b0416 0x13ec29485390a56 0x14dc29a81c70032 0x83c061815b002e) (w 0x10c400a40c3856e 0x14a4061815b8af2 0xadc0978019041e 0xd4414a401989f6)))))))) (q (q (q (q (q (w 0x9fc24682dd0ac2 0x50c07b80ed03c2 0xadc27d812f0032 0x5e05380170a6a) (w 0x141200cc5ad1115 0x102c13340c38e4a 0x63a097c411081e 0x13ec39280c317d6)) (q (w 0x181462d41718a6a 0xbf415b831c838f 0x3bc1fa420b85fe 0xd7c0f1427f81c2) (w 0xfbc1f984d6852b 0x204c601861485af 0x36c01e82ec85e7 0xf632281090c2a))) (q (q (w 0x123a195c5390b3d 0xb0406543538972 0xd7e30388c28197 0x20a1ccc6070de1) (w 0x15241b0408381ee 0x1561e6805486c3 0x36721d0c1a70c2d 0x13ec0e243d78b5e)) (q (w 0xf6e6b7876e838b 0x21ea1f8c3fd0d51 0x9940ca440b8a5a 0x2920cac031014a) (w 0xdf2052c29704de 0x5c4044265801a 0x2cfc1ee426f903e 0x14ec06383c30afa)))) (q (q (q (w 0xf0e18f82e8852f 0xa9a048c091050d 0x2024143c31101e2 0x103e25f8bf6854f) (w 0x10461b78ae30de5 0x10c61ba8abd0ce1 0x21222bc9dd0bb5 0x2df443d44639872)) (q (w 0x223c20484070082 0x8c424e84c7184e 0x20ac0d68d8909ea 0x1a409d858118b2) (w 0x1e44228810288e3 0x101c31389d908ba 0x1c7448641038896 0x117c43380eb14fe))) (q (q (w 0x8c46138453096e 0x1a4188881709ea 0x101e3d68c591056 0x26443a686d110cd) (w 0x5340db84ed0f22 0x1eb408184070366 0x4ec2c08c591056 0x40e0348311102e)) (q (w 0x2a2443384c10f59 0x2784635414d89be 0x1dc40a6810d0d36 0x12f44d98c26829b) (w 0x1f8c25a4407896e 0x1eb2247c4bf091b 0x30643ff44b391f6 0x101e203848c896f))))) (q (q (q (q (w 0x28aa246c2ad13ad 0x112c2228c2708a6 0x2c6c38e81b509e6 0x1604086830f102e) (w 0xc24415840710ce 0x12343a687ff096e 0x1a6c32888a70d56 0x219c189814d09be)) (q (w 0xc24415836f080e 0x5363ff84b70b02 0x223c302803310b1 0x1c22019c7ff029a) (w 0x5363c881b70c4e 0x25a20dbc47109f1 0x40c27c440788e2 0x6cc0a64445880e))) (q (q (w 0x101c41587ad088a 0x219c231803318b2 0x6b40db414d891e 0x2f5c692887a836f) (w 0x231442c869d0e56 0x223c1bb8867130a 0x20ac0db87ad029a 0x13e20a6c0690616)) (q (w 0x6dc081893702a2 0x1a62081c14d00d2 0x6de297814d83da 0x2940ca85a10a0d) (w 0x16cc0d980eb08be 0x40c034831103ce 0x1a6019821709c2 0x1dc40868bc10065)))) (q (q (q (w 0x41425940a580d2 0x2c74034877101f6 0x219c22883950d56 0xdbc01982a9014a) (w 0x223c302817480d3 0x299a034c85900d2 0x21ec2aa80a58a5e 0xb240e48a7b0a1a)) (q (w 0x1ab435889470e06 0xeac154871d1332 0x11745da8bce8207 0xcc10b83ab0206) (w 0x15045f1888f058a 0x37c042403390b2 0x2164034882b0066 0x1a65c088588067))) (q (w 0x22ea019c033019a 0x37e32486530dd6 0x1d2081c3d3163d 0x129c0b74075968a) (w 0x13342fd416f821a 0x1958b8a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,19949194611137382822494212),(5,1121520014354227252),(6,163),(7,119860593524869),(10,119860593524871),(11,15503646901),(12,138555109081141),(13,16979533911),(16,153933305790469),(19,10920940892388331790341),(20,6789122479188066156560),(23,8301863584571713593492),(24,98967322140813),(25,138555177050236),(26,14429757573),(27,9372085527155850346583),(28,17047003262),(30,540419911934525061317946868104186550173700),(31,123323420585954960468361245),(32,572013783833567273),(33,1144014372185038888),(39,70126220951332925597876375),(42,8560329705974398599375),(46,76473081297118850762317849),(50,1720444883556851799),(52,16912646268),(53,421967749342159459622661945971799740268548),(56,7139670653093635900641845482405892),(58,51509735027125421816706391553976975364),(59,1139537711398584407),(62,7785431311701242953865),(65,127555698335877),(66,136901278269492),(67,8523395679379462021252),(68,810733705035423879),(69,9334863232799689334808),(70,10330568524685056909337),(72,61964864567030738534408327),(73,4058770142154488938537),(74,4422080338314117699579800034803847),(75,124258304204964),(76,9961593115210722435078),(77,1121514516795875380),(78,16912310325),(79,905312596214915225),(82,13577375654783446548521),(83,1482899),(87,1153060607929073883),(88,65894242622850079749456006),(89,936859236700594312),(91,101167217918085),(92,1878015339741216787),(93,8560307163233692827782),(94,1491011),(95,8338914727846705537171),(96,8560307163234766790804),(97,1062977070576648398),(98,8560329705974398378119),(99,9187550532977523703905),(100,1657385142991847465),(101,968376734893375635),(108,123709756727446),(110,572013781551865897),(111,154489907322959),(115,819754096751271988),(116,114362699554969),(118,100617461899397),(126,14647012049144898576388),(127,1396149973036507155),(129,4706091024657542326584348369027206),(132,14647012062339038109700),(135,792313664997628419433094897693),(136,14906410421715883900957),(138,89070240841860),(140,2150098843603716459575852614696964),(145,945851176566060885467527635054),(149,69825900970015),(151,1017926227808551053),(155,7895918115861831000198),(161,9798992004),(164,176480139853879),(166,572014334193360937),(169,1013429776953229513),(170,15089733919008555704326),(173,77077839584555615481380999),(179,544992736026787920),(180,131406069620886),(181,3579091711206292111377),(182,9445881510103007060174),(183,38387195238940656766623769),(184,616563963073910392107228790916),(185,6490633543660572011995913402097710),(186,17181909193),(194,193520556679197),(198,136901547163700),(199,136904701411492),(200,8744644003431160627348),(201,29058629673),(202,1153061707037786271),(205,77077507502626044510847176),(206,14631420108),(207,9445872513896116764834),(219,69825901027369),(221,4848070369274782622717381442863238),(222,122609976516767),(223,7140200494150643926110192521371677),(224,3837107434709196111880),(225,1335320),(226,1121523315909181606),(227,1148554809278128309),(229,76775275507223353132245014),(231,1315075283132653572),(232,1315079681447600132),(234,1017926228882399405),(241,810742502202318980),(245,4685909891718998056985),(247,14631493838),(249,999917325649092740),(251,15101321431),(252,103370832327901900572442711),(253,876630),(255,59848285192545700758487175),(256,12618036868861837647879),(261,74960411403106120388247702),(264,819750800968704134),(265,1035923583082487942),(266,21475328017),(270,572023680109699127),(272,1148557009174143198),(276,9187518990734614405257),(279,6490680590218210865775342847918111),(280,140752589545632),(283,9297983259302731743356),(285,193520556802065),(286,1044942877770449049),(287,1806001728584532012),(289,9408956501156377116862),(291,572013784034836511),(293,1139534965237276850),(294,562984041973194774),(295,102266259734690),(296,13154820243),(297,1441321209106374676),(300,1859780),(301,53174799168548895017744276937077080070),(302,1002816059063739968965534875654),(304,105016045478050),(306,140200551833772),(307,71334962222445873614717096),(309,122060220457095),(310,117659019452456),(311,127007015223348),(314,257509664014224383754369138696),(316,1612464595439247407),(318,1445715960773869616),(319,932334193576419462),(321,7342659925882862485639),(322,262463237929012188375112933380),(323,16711590041),(324,572004985458843673),(326,1153060607929049303),(328,11437553330685045162015),(329,9372081034555299414190),(330,291316270190887822936672453396001879007385),(331,628948804112657879697423106145),(333,175930383654953),(335,4685968442362444505105),(337,175924880678941),(339,136902620684340),(343,1040449725248610451),(346,108210888628098510292172878),(348,9408884439714182652111),(353,837769598330101906),(355,130870057134768111030018056),(358,572023680109305897),(362,9335115466820724105365),(363,1144037465621446861),(364,846776247694688403),(369,3837386685925652897799),(370,279253416688271382),(371,1012731970867714610003559235590),(376,1013431975439212689),(377,983009019209995691254937231378),(378,140202430685341),(385,1139547061006106812),(395,136905171460294),(402,1794196),(403,8560329705973458854023),(404,1010196854899879905402200621122),(405,15503532165),(406,8191322731717166416004),(407,1761413),(408,8744801638765309755528),(409,14429880372),(422,307041168527758110209454997532),(423,851279847053607069),(425,140204712927451),(426,828762948898234525),(430,76470978287233507569860753),(431,139104932864148),(432,4575283464424686731308),(435,1783483730783207455),(444,6789217068524472606781),(445,860288145685758111),(446,1148522920622260386),(447,1148522919883980959),(452,1794244),(453,9371990951566763475142),(454,124258304204933),(457,572013781686124592),(460,139104932864188),(461,227057674805310),(463,887298196832829572),(464,549700692145365843257385468049),(465,950348591616016516),(466,139101711269940),(467,3468379728163981434902),(470,572010482547023901),(478,122060220735650),(479,1747425245675167748),(480,4685968448412107653182),(481,1396149423549374486),(489,963883583378350214),(490,1144045711421718729),(491,1139547610493288544),(492,3468379729265103708185),(493,1013393487498772504),(502,15053020595190753755202),(504,307041169708493862060008423452),(506,932334193106534532),(508,65894242622850078675615876),(511,127008022798471),(517,1135033558257049705),(519,1148541614467727495),(520,69826370830391),(523,616563963369035775440288284806),(524,1764733055693061634021262897496068),(525,1612345848116158543),(527,1135034664614502596),(531,950363987329343654),(534,968375087236694163),(536,69825297088543),(537,17614238573116594117520286645661917188),(541,136904701288617),(543,9298280533715335020713),(551,13490167955),(555,9335178530957926088861),(560,14429708438),(564,1153061709117382719),(569,1761481),(570,12080586804),(571,1153061709319749794),(580,140204713124024),(581,3468379737509561810964),(582,175930383720465),(589,307041169708493860410606764060),(592,1585336894333083677),(597,1720444883154100286),(599,1720444884026613847),(600,1540281106178498585),(602,14899929250),(605,9445872496305608491160),(610,9298203972521468412100),(616,1441221703438245905),(618,1148554809277931677),(620,1144037465621446814),(621,8560329705975069728903),(622,563009333223718953),(623,1396185709312139289),(640,9445746393866841825433),(641,563009333223563293),(647,128107198849172),(648,139103724478633),(651,8597128597636841382036),(652,31433842382078812268707848),(654,175925887311889),(655,1585335794821365837),(664,110513335214245),(671,1044945626549518468),(677,1121506820214816933),(678,1351813),(680,140754199937076),(681,100617461989529),(684,1333122117302272036),(686,1639378441399271468),(690,1819630178432155703),(691,138554371571884),(694,33551491928950896100589612),(696,4685972933314735030276),(697,122106193731505510311919660),(699,136902688039081),(704,9298280511169976664088),(705,9445881522747927412910),(706,139654017433774),(707,120410952949910),(710,1585326998728441905),(740,1144052860663316666),(747,4685909891716514758676),(752,1819512527667970077),(754,111230510583013615382306833),(756,118211594215559),(758,136904768397465),(775,1751936540138848260),(776,3481897),(778,1787965337157812228),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(784,136904768413849),(785,136902687924377),(789,1445714860993806384),(790,11275468849),(793,14646894947307175854084),(794,1139547610023387289),(797,3318031),(798,3481873),(799,13023761630398553096200),(806,3449113),(808,3514649),(809,3547417),(810,3318043),(811,3350811),(812,3416349),(813,3514653),(815,76775349875234927529214087),(816,3547423),(817,6789217058628868120709),(820,2213847999418284015624),(821,1040455772629491847),(824,175930383761439),(825,1153045214564835529),(826,3449129),(829,3547433),(831,123615875086324775648419849),(832,1783483730447679532),(833,14942340130748496445506),(834,1819630179841818684),(835,1842030525603495980),(836,32040297760945562395926534),(838,6641530511650326749316),(839,1153045214564819145),(842,139104932921569),(843,3137847),(844,572014334193360934),(846,3547447),(847,3318087),(848,14094344349),(850,311992928758686608703401328670),(858,3547457),(861,109960961769604),(863,13577299091387939422253),(865,963850593599782998),(866,14610298737421724516418),(873,140754468806875),(874,69824827326495),(876,130857387614409),(878,1008886589873487968),(880,2892061),(883,1860056471602651158),(886,3383655),(887,14906410433264178659369),(889,210015244632119),(890,170434436251703),(897,3481969),(898,846764701547470995),(908,126457259827241),(911,3137905),(914,14631420101),(921,76473782286916550269329565),(922,1117012568181407864),(938,193528073035870),(943,1121500773102297223),(944,170430141227039),(950,1286291),(970,572010484828921881),(986,269899643983874462136911577092),(988,140204713124028),(990,4685936899572397056022),(991,140754603188397),(993,138554371571901),(994,1035946125218201747),(996,9408979025199076122786),(998,9150490359409638965264),(1000,74960817064825511073480744),(1005,77075810226508334890238102),(1006,140754468380829),(1010,10330568524683177787400),(1015,66527433310268),(1033,1261030437598470149),(1037,4685968444013859700798),(1050,1540282755445891091),(1055,140204713017569),(1057,1116972980930379896),(1059,109963377885247),(1073,981902380337037398),(1079,1008926177124515936),(1090,1261037035473543173),(1096,175925887426591),(1097,1540287703919812687),(1099,139105000063037),(1100,2892057),(1102,945865335302799494),(1104,12618009843414641926169),(1105,1148536116574019782),(1106,3383639),(1107,3383607),(1108,154485544902678),(1109,279253415144636436),(1111,3416445),(1115,391851654179397652),(1116,423386195406536724),(1118,14430011540),(1119,270242367599198216),(1120,1396163716931960851),(1121,140754468937876),(1124,1148536116573626521),(1125,3383679),(1126,118210990350469),(1127,140204713124076),(1130,14094344345),(1131,5152286701149998147341654684778638),(1132,270242367599198228),(1133,123625283020393905364606980),(1134,463924093772226582),(1135,572017632325910620),(1136,13208904641869636984870),(1137,860257354326458460),(1139,140204713124072),(1140,9408668240540568117398),(1141,128103306166296),(1142,76775608134141813517041800),(1143,1062973770363863209),(1144,1819630179841818677),(1145,3514721),(1146,436899746759016496),(1147,176478126587984),(1150,8120664105),(1151,14094541001),(1152,1153061709319471277),(1153,9408668240540769443990),(1154,127557510439076),(1157,140204712927420),(1158,32989040074774),(1159,30239791300639),(1162,13758963860),(1164,111230510583050449021698096),(1165,756688860037414952),(1167,176480139927614),(1168,4058770142157374799920),(1171,20871364656),(1174,226505905651792),(1175,262470492037476332793191841836),(1176,103366442524819),(1177,896315842521899142),(1179,1761428),(1181,9482775003198496850098),(1186,1044947826982305928),(1187,3416373),(1192,69824827228191),(1193,14430052500),(1195,1148557009912398008),(1197,725163659088871452),(1200,77077322891037679987900558),(1201,950360688727212182),(1203,18135842811236782081998860),(1205,227055460081686),(1206,436900847076171798),(1209,136904768413877),(1210,391847256468676633),(1211,9408965508355497320607),(1212,227052842434582),(1214,1157565308677652533),(1215,1794249),(1216,210015244574814),(1219,14094508180),(1220,136904701427878),(1221,6936754982421794029713),(1223,14094344325),(1224,14899929238),(1228,21475328041),(1229,210021687222327),(1231,138550679355445),(1232,170432825581606),(1235,127558517072036),(1236,127558516768901),(1237,9150292207624044707960),(1238,14430027926),(1239,1605779),(1245,175930249445405),(1247,900806792731369495),(1248,227055460081734),(1249,1153061709319880926),(1250,4685936918815998140441),(1251,3300654586388159899674493626128887334977028100),(1252,1135034664614461636),(1253,1139514621721690274),(1254,129672347174268019105546306),(1255,828762948898160788),(1257,1139532766213562525),(1258,1139538264241840329),(1261,1212549),(1264,3514711),(1265,16711753912),(1268,138553498476640),(1271,60150848751903525773131908),(1275,193520556818449),(1276,1261030437330010129),(1279,846777897297813668),(1280,1315111018065862660),(1281,118210789040263),(1282,1148555359906676799),(1283,4058752123909970722864),(1284,3984965147614998298672),(1286,139100570427549),(1287,828761849185280148),(1288,69825498415135),(1289,109960827248721),(1290,1121500773102297238),(1292,1261038134985170951),(1293,14094147737),(1294,139654017376430),(1296,1396163716931960863),(1297,1153061709319880894),(1298,819741999438700567),(1300,9371909852130196578344),(1302,137454121574547),(1304,9371927889075674161278),(1307,6789217058628868055173),(1308,1153045213423935648),(1309,828750302635278469),(1310,16711999672),(1313,75564874335441879278280861),(1314,1035937873579024425),(1315,1044962122310688903),(1321,1143993478645424169),(1323,1860056472005386327),(1326,1585320401255981085),(1327,828762948898250902),(1328,1445725306757038142),(1329,4685936917165053018153),(1330,8560329696077853819015),(1333,69824827088921),(1335,15235317908),(1336,9187302795410767290516),(1339,1135033560404377661),(1340,138551888150589),(1341,15503794340),(1344,1153060605982441581),(1346,846777897163571333),(1348,1396185707164459033),(1350,1720444883154198590),(1351,15053020599039849799746),(1352,138003139313814),(1354,1585320401323122719),(1355,77075699505508196780597405),(1356,202317321011248),(1357,193520556818509),(1360,14429888669),(1361,127008492937417),(1362,63473212927221098099327446318045315116),(1363,210021687222334),(1364,13208337187766832390185),(1365,14093884489946423025695),(1367,7674777890300112208007),(1368,1148536116574019785),(1372,1589840494832894014),(1375,5030552625516973389041000359534712),(1377,9445881522747390484639),(1378,544992731194359816),(1380,16711606441),(1385,108312969494662),(1386,175930249535519),(1387,9297974246605583335548),(1388,544992731194376212),(1389,10367538570177045381128),(1390,31433842382078812268691464),(1392,118210654806173),(1397,968389382095954055),(1398,1319590975911280644),(1399,122060220711062),(1400,886432171444096440866301599782),(1401,14093884489946423287870),(1402,279256163923705876),(1404,1004420927826411550),(1405,572017632124321840),(1406,227053312335894),(1409,262474421489161483201370275844),(1410,1400689309610598431),(1411,170432825581590),(1412,1148555357825917087),(1413,436900847075950640),(1414,31433842382079911780335624),(1415,1585335794821480477),(1418,3579091732646768836616),(1419,70126220933327874010955926),(1420,1040449725516660871),(1421,34088887443478),(1423,70126220951332925597876358),(1424,1044949476249747589),(1425,27649359920),(1426,572004985123242015),(1428,3800308532600855928854),(1430,9445881521098660233422),(1431,9445881522747927675086),(1432,247724370334834710),(1433,69825901084720),(1434,8523395679379461947524),(1435,136902688039065),(1436,572017632124207135),(1437,572017632325533727),(1438,7895918079571503816727),(1440,175930249445421),(1441,170427993546777),(1442,170431214968879),(1446,140202431144134),(1447,9408961004756541432034),(1450,828762947890700311),(1451,139104932864184),(1453,1035950524204638342),(1455,6789226075723727536263),(1456,999917328870596761),(1458,7342560826347343609896),(1460,8486470663288422318214),(1461,103915929854108),(1462,828749752879423623),(1463,1400689310013571134),(1464,1720444883556900895),(1466,139104999669933),(1469,1585320400987488287),(1470,136905037242564),(1472,1646740),(1473,815243901531111464),(1474,1121523314097315975),(1476,8560329705974398263431),(1477,9408843898517549547550),(1478,136905171460193),(1479,10810269458237556883522),(1480,1761476),(1481,633902377326298265033976938658),(1482,1720521),(1484,188574767833182),(1485,563003285842878486),(1486,119687567288493311217205314),(1487,1540278906014588953),(1488,137454457340082),(1489,1585320401323089951),(1490,1720453),(1493,118211594543254),(1494,725163654659670032),(1496,139104932913377),(1498,13490167941),(1499,69521425950599287018160262),(1500,9408663734191356371094),(1501,14430085321),(1507,1071984270166999175),(1508,1148557009912316094),(1509,140202162249881),(1510,14429888665),(1511,8560239617486827618436),(1512,824256599484973119),(1513,8560329699926145007752),(1514,1697904892972556313),(1515,140754200355017),(1516,1787953244006555652),(1518,8523395679382683246727),(1519,175926021529617),(1520,122060489285782),(1521,140204444549345),(1522,1013431975908991133),(1523,17181909223),(1528,122060220588185),(1529,136904701313193),(1530,14899929286),(1531,122060220809351),(1532,828762947891413139),(1533,123323420671528301392281666),(1534,13490135187),(1535,14899929223),(1536,100617462030484),(1537,1261055727171215367),(1539,37782953658532082238308398),(1543,1860034478551121945),(1544,8707908162161353261224),(1547,1720444883154165815),(1548,16711614633),(1549,16711491737),(1552,13490364569),(1554,16040902799),(1555,1135026966690889852),(1556,1121496924677243037),(1561,1153061706366836926),(1562,140754468610253),(1563,1013429776953188487),(1565,77380661434355418943291554),(1566,1396163717401862169),(1570,14905541226990418763829),(1571,1540300898059345942),(1574,170437120548902),(1575,170978219360297),(1576,237503035269182),(1579,1540287703248461831),(1580,140754199961753),(1581,140754199961781),(1583,1035941177416278183),(1586,572008833883758614),(1588,100617462030469),(1591,1261030437329993745),(1592,210015244632123),(1593,631424380963437869832120541304),(1595,950360688592978068),(1596,15089828501747556081668),(1597,1639378441399312428),(1599,123709488029855),(1600,175930249560109),(1602,1657385142991847469),(1604,1819524075560099884),(1605,1286277),(1606,227057674805342),(1608,572023680109699166),(1609,29058646057),(1611,13577272056596035665965),(1612,1012738319093439244299231444996),(1614,623976489818163862212545265694),(1620,1387137825308483604),(1623,1153060608398696649),(1625,1396163717401862163),(1629,1657384043480219689),(1630,1819512527802261548),(1631,77380661434348271983411359),(1632,981897982156128310),(1633,1819512527668027438),(1635,188029843726358),(1636,828750302635261975),(1637,15680304479186335432745),(1638,981897982156013608),(1640,756690507694317608),(1642,1139523419156750481),(1644,10330568523584068886553),(1646,103366375415977),(1647,71637415024765417651994760),(1655,9150409306713055330424),(1657,9150296695278270144599),(1659,1261055728110739476),(1661,9408956492908697215096),(1662,1153060604506030237),(1663,9298203972521199763620),(1664,2150175607069896720337864199553028),(1666,1044962122310926447),(1668,21475344431),(1669,140204444541135),(1674,631424986385772032009985843350),(1678,13577299091390355341329),(1679,21475344401),(1683,123314344747336098826960923),(1684,495453140125728785),(1685,1261055726500126740),(1687,136904835514422),(1688,9445881522748531531966),(1689,1153061709319626942),(1692,851279296895164548),(1697,9371990951566763212966),(1701,810742502202318983),(1704,9187302795410767290504),(1705,140754468946125),(1706,1148540514217820319),(1708,61147003097276738669403987538306498601),(1709,9187298273665976377398),(1711,860291444757594268),(1712,572015983528230960),(1715,436900846270644272),(1718,70125372315538792245166215),(1721,1720444883556818975),(1722,572013783363805215),(1723,1130507972356915350),(1725,154485075001366),(1726,127254679916888010556358663),(1727,11843201538727361036295),(1728,9335174025161020473470),(1729,224857241894961),(1733,1022421581367271574),(1740,126457259958377),(1743,423386195406520339),(1746,9335097460668887367848),(1748,3579060207449779937300),(1749,15571107973),(1750,436896994691325972),(1751,1540300898059345987),(1753,21476384809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14120d9c4370d89 0xfa0f3c3a919be 0x185430e8377973a 0x3c40344007800e) (w 0x101e15b82fa80d3 0x23cc54684ab037d 0x1c2c38986b51196 0x2f41b785b10e2a)) (q (w 0x19fc0a3444585c2 0x2a3c28f444b8282 0x2fec252849f07da 0xa261a4828888c7) (w 0x1504238c9051729 0x200c2bb854b091f 0x205c005875b0512 0x2ed429f4289874a))) (q (q (w 0xa2440a85770efa 0x2f8c40c809b1016 0x7a428a409b902a 0xc540c641e98ade) (w 0x2c6a0c6c13b042e 0xb9c23142898676 0x1acc0f882e791e6 0x434150839505ca)) (q (w 0x43417386b283e3 0x32cc010803c85cf 0x118c375869d0ca6 0xe4434086870692) (w 0x7c408682891902 0x204440280851006 0x1abc6be82e6807b 0x2014408803d0d56)))) (q (q (q (w 0xf6401810d010a 0x5020f8c10d1afd 0x4002810d01b6 0xd2411f86471152) (w 0x32041ca83910542 0x16086828903e2 0xab415086330d01 0xa2457e86ab072a)) (q (w 0x144548021028a 0x200c086818d1022 0x43458d8085068e 0x82412740059006) (w 0x14d404d880881b7 0x1fa41548b33101e 0x1600285af1592 0x1440c86050aa1))) (q (q (w 0x2062002c00b0eb6 0x16bc04d8be301ce 0x1600288090a82 0x1600283331015) (w 0x2e39586b509a1 0x26e22e854b1209 0x16845e7802d134d 0x150410b809a81cf)) (q (w 0x5040668464831b 0x7c6199880b021a 0x8fe34382a51681 0x202440183ab03e1) (w 0xeac0c641f18c9a 0x15dc0f8418d9012 0x7c60c687e91012 0xf41b2836b047d))))) (q (q (q (q (w 0x1b8c2318ac91006 0x6343f481f10d5e 0x202c04288051022 0x16002880d0666) (w 0x15041d586230479 0x23d2002c0050eb6 0xa5201ec3490932 0x272426282690812)) (q (w 0x305a042c18f16fa 0xdbc1c8400b8016 0x160028808831b 0x1600284751029) (w 0x41c41a80211605 0x18620f8c4a91142 0x131c5f2423f86d6 0x5b61fb816c852b))) (q (q (w 0xb9e204842110c5 0x218a199c5ad0009 0xfa1d2c4b90986 0x39456b447598f2) (w 0x12ce00d884c8957 0x28da25bc1251631 0x45c0a1414b8296 0x3cc0718142822f)) (q (w 0x12e62d6885881c7 0x2a2225ec5ad0065 0x13245f044c1960a 0x13160678d008987) (w 0x12263cc690009 0x1241ef44cd8b56 0x4b40a144d180a6 0x11c17e44d7826a)))) (q (q (q (w 0x16a442c44ed8092 0x145654d849a89df 0x1228dc01b10bd 0x33fc0c7451f933e) (w 0x78c292c53509f6 0x28f42988a7a8a53 0x147e28f881f0a63 0x13e1e8804f1631)) (q (w 0x275414b83891981 0x14d447384fb0756 0x2f9c28f86071046 0x9f41cb4297903e) (w 0xa6c66186ee84fb 0x14fe00b83328a3f 0x152629a84fb1b55 0xc9c42c454b8286))) (q (q (w 0x152a2a7c53509f6 0x153c2a5c4fb145a 0x13ec06385eb0a7e 0x13845f386090a6a) (w 0x153e2b38c108a7f 0x50a2a8cac91b49 0x30442e78a2d1b56 0x114402a85850482)) (q (w 0x5c56485b5018a 0x21322bbc4fb0a6a 0x15e600b853f00ee 0x15442bc88e70aed) (w 0x13ec06380170c42 0x31e14b853f0a6a 0x2b4c15f84591741 0x31629a84fb018a)))))) (q (q (q (q (q (w 0x2f5c2a585eb0c11 0xc9e29a84fb064e 0x78a146c6070519 0x2df40c78269006a) (w 0xed426b4035802e 0x36430443b5806a 0xecc007424b8496 0xbbc12587248767)) (q (w 0xed401a8be7147a 0x14841e68b4f0a46 0x2872125c4fb0a6a 0x3141208a910bd6) (w 0x14d427d85071822 0x1e92062cbe7002e 0x161c43a849d1672 0xaa443784c317c2))) (q (q (w 0x90450e42ef8fea 0x181c5f1854f0716 0x5a4062840d05de 0xed4125856917ce) (w 0x5c29a84fb006a 0x152a01ac297018e 0x91450e8293170a 0x181c2a780c58482)) (q (w 0x2f9c00b853509f6 0x217403b86088497 0x92e206824a8527 0x181c12580c51821) (w 0x18845f384fb0526 0x213a062c0170a6a 0x3144738605064e 0x78a062cbe70a6a)))) (q (q (q (w 0x5c5be82690a92 0x181c42e424b831e 0x17242a5429380ee 0xfbc1fb854f048a) (w 0x14d400b84fb07a6 0x2d3c107824b0756 0x92c06285230a42 0x13ec3108be70526)) (q (w 0x1722062c0170a6a 0x21ca107cba1048a 0xd4062424b8066 0x92a01ac297018e) (w 0x2b2401a40c58b5a 0xab413e4035852e 0x2ed43b68142818f 0xbbe41a82f2852f))) (q (q (w 0xba193c1311631 0xd1c343402f81d6 0xfbe2258462876b 0x140a22cc5ad10cd) (w 0x12447645038932 0xb844c48417051e 0xb6220bc4fb006a 0x18c58642d98576)) (q (w 0x168452383a28a43 0x216c01c8a7a8a7f 0x330c65e8d088a97 0x154624f846c8a9f) (w 0x15de0868335117d 0x1acc2e68257072d 0xd1c3258651115e 0xa261b2828884af))))) (q (q (q (q (w 0x359a2bcc11702b1 0x38c49b4587855a 0x232c4cd899081c7 0xe4458d86ab01f6) (w 0x162601a836f0eca 0xba42b486971555 0xc9c07d85270ea6 0x38c58c85e907a2)) (q (w 0xdbc2c483410ea2 0x1d9422888e70a96 0x1de01a800500ee 0xc4c03b85ad0b01) (w 0x85c18780050a7a 0x16d430380c480ef 0xc3c00280770ece 0x1de5f9853d0626))) (q (q (w 0x2e82193c8cb0de5 0x2c5a160c5c30582 0x2c1c4d080fb03ca 0x496092814287a3) (w 0x28f418a85310ec5 0x149e03b803505c2 0x14c601a836f0a95 0x14f600283111479)) (q (w 0x14c42c4cbe712fa 0x162429345318a4e 0x172c3048be68b13 0x14fc0ab458f8b12) (w 0x3ac3828a1b003a 0x1e2408c80fb0f4a 0xcfc58389a10ec2 0x17b40028341066e)))) (q (q (q (w 0x21b417080bd1966 0x1caa08cc335006a 0x256a0abc7f51926 0xd0401a81190ec2) (w 0x14d449385ed000a 0xaa449341198fea 0x2a9c4c8453f8fea 0x217429f80350dea)) (q (w 0xaa42a581570232 0x157c5be41198fea 0x2f8459a83b310de 0xd41e886f5079a) (w 0x34142f341578a6a 0x17b401b43b383ca 0xecc4d040378a6a 0xdc42e8157093a))) (q (q (w 0x229c2a584fb0a6a 0xaa41c786ab1196 0x92c01a87f50232 0x70c03b85890b1e) (w 0x31201bc5310a4e 0x2cd201bc0371762 0xa1c0024119824a 0xde2938037024b)) (q (w 0x2e9407084b7073d 0x55e22889371722 0x13ec29d85ed0109 0xb0a042cd0b0756) (w 0x158c6a54245848a 0x63c4e481030bda 0x13ec29a8d0b16fa 0x2cd2143c03505c2))))))) (q (q (q (q (q (q (w 0x152408cc1190236 0x2fc1cf438f8bde 0x36ac02780550e4a 0xb842288b91126e) (w 0x14d427d8077006a 0x149c2d6853c809f 0x916122815a817f 0x2d3a1cfca4714c9)) (q (w 0x6ee01a82e10376 0x6ac5b686630af1 0x3c607880048767 0xdc5c6838f17cd) (w 0x44122438f8386 0xa1c0dd85290762 0x17b447380850a92 0x13ec03b803505c2))) (q (q (w 0xe3c01b8b8d0a6a 0x15ec0cf8314810b 0x2e342df860112ae 0xb8404287710a6a) (w 0x70c01b8077006a 0x21c4264085817e 0x2c7c0048afb094e 0x2cec3d084fb0a6a)) (q (w 0x1dc0e182e10552 0x2142a5803506de 0x10ac2178569006e 0xdc5c680770fe2) (w 0x13e0e1804e810f 0x2400a85ed02e1 0xd4170804f0206 0x13ec043852700ee)))) (q (q (q (w 0x3694613404f8a6a 0x21c4ea8608810f 0x2e345f384170856 0xdc270807709f6) (w 0x14ec2f6853b017e 0x13e2938085009e 0xfcc1d58da51391 0x13c29380770bda)) (q (w 0x2e82043c53509f6 0x161422982490586 0xfdc01a82e10b82 0x13845f385ed0c12) (w 0xdc5c68527010a 0x14d404381030022 0x1dc02783f709f6 0x55a01bc03505c2))) (q (q (w 0xde29380370386 0x2cf2027c60108ed 0x18b41724077821a 0xd24208408586de) (w 0x110461b80b0810f 0x3c1fc40b1888e 0x40e66887fe817f 0x29c0a180f713b5)) (q (w 0x141c2e7860882af 0xb2c169893b1742 0x13ec2dd85b508be 0x169422d819082e3) (w 0x1194169818e8323 0xd440c885da831f 0x3040ad824f0c12 0x16940c7845b0762))))) (q (q (q (q (w 0x262410681710b3a 0x16ec2da84fb062e 0x4e0ab80130a6a 0x114c51e8725031d) (w 0x56e0ab8013079e 0x13ec29a81710a45 0x55c009805302b6 0x117c16985248027)) (q (w 0x1c940e284530482 0x13ec05d83cf00a6 0x28f40c7800d014e 0x14920abc5350d2a) (w 0x117c16982cb041e 0x21c3c3415b947a 0x21c0868084810f 0x1dc0424087812a))) (q (q (w 0xacc04381a9036a 0x56c2d2845b0182 0x10942b481e509e6 0x262432f83f70cd6) (w 0x152c0ab838b062e 0x291c34a8be30496 0x28f40c783b109b6 0xd427d85350176)) (q (w 0x10ec27080a7006e 0x26ea009c013001a 0x153463b40858552 0x12043c98f01ee) (w 0x3d400240138026 0x5600a80be812b 0x1fe417080bd037d 0x194c37586510d66)))) (q (q (q (w 0x127c249896c814f 0x30655c84e4817f 0x26241138d4b0421 0xd4170842b0afa) (w 0x2e820abc013058a 0x218a0adc4530b82 0xb0c0ad80c30abe 0x56e22a82c08187)) (q (w 0x5c6395869d1511 0xcac5c882af0db9 0x28f402a831507fe 0xa4c22884fb0a6a) (w 0xd41708be70c0e 0x4c16280370276 0xe245e98862831f 0xeac4ea822902ae))) (q (q (w 0x4c162805d14f6 0x14d427d80370276 0x30a0abc511147a 0x16141e982490022) (w 0x1b0a061c4fb0716 0x350c127820702b6 0xd417080c30afa 0x4ec00982c500ba)) (q (w 0x14d427d800d006e 0x30e0ab832b0a22 0xffc0a182af1721 0xcac061845100aa) (w 0x14d451e8b8d062a 0x63c5f3860109f6 0xdc09d803505c2 0x10fa02ac013058a)))))) (q (q (q (q (q (w 0xc5427d80550756 0x4c162803505c2 0x30e01b813b147a 0x30c1d4833116f9) (w 0xd417083150452 0x4c16280370276 0x4a01aca3d0a76 0x226411d40138b5a)) (q (w 0xd442c403798de 0x12009c0550026 0x25cc1994035861e 0x16641fe856c80ab) (w 0x2dbc26f40c38b26 0x181c057415786de 0xdd448f8670815f 0x63e1b7824c82b7))) (q (q (w 0x2e541f384550161 0x6720c8c3ab12fe 0x15620cfc68f0ce6 0xd9411f41b583da) (w 0x7162d6891a8377 0x1a1c40d8d270181 0x198433881990642 0x1cac15082a50d6a)) (q (w 0xdd42568b711676 0x5c455540c18ad6 0x83624e83d882e3 0x133c451842b1385) (w 0x246c67b8758841f 0x2a140024211819a 0x8fe5e684cc8453 0xf741f38dab16c9)))) (q (q (q (w 0xeac22e84550b42 0x8f61d5823c848b 0x114455888ff1999 0xc9c3854249969a) (w 0xa1e0e28758849b 0x252149caa10009 0xabe2e581030686 0xdb4066810515e9)) (q (w 0x3332143c287055e 0x2e2a159c4c31756 0x1d7c3f580431122 0x922021c39106c6) (w 0x260440087f10792 0x127402186ab1196 0x1407b8b8303e6 0x114422f82af0b5a))) (q (q (w 0x4c3fb87ff0f66 0x28a418289028087 0x2c3c3cc87eb01f6 0x23cc6958cf70282) (w 0x1fcc35786b30c9a 0x1bac2528b0e8493 0x2fc3298257125e 0x1fac08683650422)) (q (w 0xe5c1b182770ebe 0x1dec24c82490722 0x246c07a8b830eb2 0x1fe43f680cd055e) (w 0x1fc212bc0050fe6 0x1ffc1fd8257122a 0x10e3ff85ad0086 0x1e620e2c1c50ffd))))) (q (q (q (q (w 0x127466684cb0862 0x9de22889911756 0x2e0c3f5818f0009 0x28443cc81310266) (w 0x63e157827701f6 0x2ffc13bcb830665 0x4d413b42c189a6 0xb043cc82870fd6)) (q (w 0x1ffc021818f1002 0x11440c788010566 0x120c7c0430ffe 0x36b43f94277942a) (w 0x29c1084287819a 0xe441b18a150fd6 0x95c12483e9014f 0x120415787f3000a))) (q (q (w 0xa1c3cc82f50ef6 0x682108c5ad019a 0x29a0d0c1a30312 0x3d41f5877b0492) (w 0x10542d6800504ae 0xabc3f98211199a 0x100412b40a7819a 0x12642d6818709d2)) (q (w 0x192c32c80cd055e 0x3d43bd86530dd6 0x238a07ac5ad000a 0x1412b8a15092a) (w 0x1fac4008a290b5a 0x50407d810d014e 0x63c06687f301ea 0x10c3ff81c50eb2)))) (q (q (q (w 0xfdc264819a8087 0x3d615d8004814f 0x1fc20c7c30b16bd 0x1732021c0431702) (w 0x194c45786eb0b1a 0x66e46c81410c96 0x120e2c01b1105 0xc4400241d383a6)) (q (w 0x92616d80048423 0x1212bc3050009 0xb7c002428785ba 0x3e616280f88567) (w 0x12072c0e50009 0x3dc00242bb85a2 0xb06169800481ef 0x12161c30d0009))) (q (q (w 0xc0400241d983b2 0xade15b80048597 0x120edc1db0009 0x78400241df83be) (w 0xb46162831c83c3 0xc62169c2c50629 0xb140f142db858a 0xb3e167800483c7)) (q (w 0x1216ec3590009 0x235400242df86ae 0xc164ff80048603 0x12186c34f0009) (w 0x272c002430f941e 0xc5652f80048623 0x1218bc6a10009 0x1d7c002431995c2)))))))) (q (q (q (q (q (q (q (w 0xc863e48004863b 0x12193cc210009 0x2f34002432b86aa 0xb5616a80048663) (w 0x12199c2c5179d 0x3004002434f919a 0xd564e7800486a3 0x121abcc290009)) (q (w 0x1f740024359913a 0xe3e49980048717 0x2daa076c0ed0009 0x327400243b1858a) (w 0xf3e54b8004879b 0x121e8ccdd0009 0x32fc00243d3941a 0x176162805c87d3))) (q (q (w 0x22a1f5c2c51abd 0xb1425d408b858a 0xde61bc800487e7 0x12041c0830009) (w 0xb1434643f798b6 0xffe28b800487f3 0x12200c2c51a71 0x24c4002425184a2)) (q (w 0xc61628030882f 0x1200bc0170009 0x2ec00241c7838e 0x4be162812e8177) (w 0x99a0eac1d50009 0xb140444267858a 0x2de05b80048113 0x12203c4070009)))) (q (q (q (w 0xb1404d406980d2 0x39e16280e68137 0x12217cc770009 0x25cc00244318aa6) (w 0xb6616c80048877 0x120a5c14b0009 0xecc002443f8956 0x1604380048767)) (q (w 0x233a043c2c50479 0x26643fe423d8abe 0x9f62b4827c858b 0xf3a0a9c44102a5) (w 0xe82186c30d1316 0xf2c05d43cf99de 0x94427d853707ba 0x2ec2d089868883))) (q (q (w 0xf741f3804b071e 0x1bb4554404b84a2 0x40430783be87bb 0x72414380cd0282) (w 0x210443c852f043e 0x5c154867b0ca6 0xadc13d8c031026 0xcd419c83410d4a)) (q (w 0xaa44cc82a3072a 0x20a40cb85df10fe 0xed20cbc6530d6a 0x11c4d6427b8676) (w 0xed65da89aa8677 0x168407784010a15 0x30ca1dfc45d08ca 0x1efc2af873507d6))))) (q (q (q (q (w 0x242c41f835309e2 0x193417743eb8c06 0xbbe35586af114a 0x1bac2508a9b1549) (w 0x192432980df1196 0x367a06fc29b0546 0x5c43c4401819e 0x155414085930a5e)) (q (w 0xce441485db0d0e 0x43c1ca83350682 0xaa44cc803f086e 0x13942738a9b0926) (w 0x2c3c44585bf0546 0x37c38186eb111a 0xbbc179864f0ca6 0x37e200884110fe))) (q (q (w 0x139c54d84930365 0xdac0cb86eb09ca 0xce41b386810f56 0x21fc1548999072a) (w 0x37e06f82a31082 0x65e4218bb50f1d 0x62140c5a9087d 0x36439242ef8b56)) (q (w 0x3662288b911756 0x26a223c3411635 0x269a22dc5410756 0x278c160825984b2) (w 0x12861d585411702 0xf9c1f182e70a09 0xe2422e822d0b42 0xeac2dd848f0136)))) (q (q (q (w 0x116c426422d8942 0x116e60d886485cf 0x243a247c2ab140d 0x2132255c2a903da) (w 0x2cdc42644ad82ea 0x12b443244b790ca 0x1a6443288690c02 0x217c25b882103da)) (q (w 0x116c3f988650026 0x4c42f852f08b2 0x49422d87f310ca 0xc9c426412590ca) (w 0xf1413f8b8088b7 0x2ff4006807d07be 0x157c177427f8756 0x9fc00a832704ce))) (q (q (w 0xeac07483e70a82 0x3403e84530b42 0x150400c40e997fa 0x10242b34087810e) (w 0xeac04b88ef03ae 0x21e04380e90b42 0x21a007c421001d 0x108400a40878b56)) (q (w 0x151447783e30812 0x1f422985a10756 0x9fe0748bfd001a 0xf8c19989d5001d) (w 0xefc2ed400f8b42 0x167400a840905df 0x167417743bf88a6 0x17fc1b18bde85df)))))) (q (q (q (q (q (w 0x1c0435a8a57111a 0x1d2c15585990e0e 0x4943fe887110f2 0x108c17785550b56) (w 0x14dc1df84250886 0x21c007852b0a82 0x1f4228859d0756 0x3407480b1086a)) (q (w 0xc9c13f8bfd08a6 0x110c557400f972a 0x289403b882080fb 0x21e0c5898680ef) (w 0x5622a84530029 0x3a61fa80731ad9 0xf84024804705fd 0xa0e028828284ff))) (q (q (w 0x394421427f84fe 0x1f2177c351098e 0xccc22e407d80da 0x7b46bd813e864f) (w 0x14dc4148879021a 0x1f4416880e705f6 0x33402380730092 0xa5c64588650b4a)) (q (w 0x113c239845d08ca 0x3c3b780570756 0x39c04a846481cf 0x8543e640e78756) (w 0x194435983411332 0x1e3c02b80d5028e 0xcce007876f01ce 0x1f4416c85771051)))) (q (q (q (w 0x1fc0ed82ef055a 0x1dbc3fe87cd00e6 0x8ea03fc057001e 0x23cc63780ab02f6) (w 0x1ac4359864d0c7a 0x5ee21e82a90d5e 0x5f40bc863f0475 0x18f40554179887a)) (q (w 0x51c01b864f02fe 0x10f40bd821502f2 0x61400340378552 0x19e408588f30157) (w 0x704112851901a6 0x72400b88790a5e 0x210420b82d90636 0xaa410b876f10fe))) (q (q (w 0x300c05540d3816a 0x19344798813028e 0xcd44cc86af0d66 0x1b442180b501a6) (w 0x1fc01b874b00f2 0x1e3c02b887f1082 0xccc007876f01ce 0x1e62398864806f)) (q (w 0x2b6c09f4037806e 0x1eaa03fc10d03da 0x294083888d070a 0x1ac43268703027e) (w 0x142c5ef85550d5e 0x258c17f82c106c6 0x20a415b8b950b42 0x14ac3a582ab00fe))))) (q (q (q (q (w 0x1b4023804910f2 0x1f440a184410096 0x34066802b01f2 0x15c007876f0756) (w 0x21944bf815301ce 0x119401b887108e6 0xae1d589af0756 0x61401bc0cf000d)) (q (w 0x192436f8cf71026 0x1b60f6804992f2 0xd3c055c0e50285 0x6bc4b040b592a6) (w 0xdbc1b6888d0f56 0x18c172874b06c6 0x20a403f810d03da 0x27bc028804d0552))) (q (q (w 0x16941d180cd0ffa 0x14295854510f2 0xf7c2208b951702 0x54c12888650096) (w 0xeac006897f08e6 0x136015800f0ede 0x3344b188b71051 0x6fa031c46508ba)) (q (w 0x18a03fc6b30dd6 0x21941d5805100a6 0xedc007876f08e6 0x1441c7846480a3) (w 0x10ca028c3ab001a 0xf40cd8b0b0aae 0x222c24c83490a06 0x13fc0e0830300c2)))) (q (q (q (w 0x21c443f88410392 0x1b2029c2a90a56 0x14c1828829021a 0x14e438887f1082) (w 0x20a2031c18506ed 0x236407d810d062a 0xf419a888b0622 0x21e43fe82a900a6)) (q (w 0x151421a803b0f1e 0x210c06680950a6e 0x119400283e307be 0x11cc432805104a2) (w 0x3c3b783ab001a 0x1602688710056 0xdf4355839b1119 0x434024404d86c6))) (q (q (w 0x210441481ed05c6 0x1263b787fd10fe 0x146328865300fd 0x43467b88dd017e) (w 0x1dbc43f88411052 0x15b425886a480a7 0x15542c980a50ade 0x61444583390606)) (q (w 0x26ec1ca82a31332 0x229438186b30dd6 0x192432786510ca6 0x14bc270887f1082) (w 0xce44e3406d8552 0x19e4151899903a2 0x1fe154852f0d66 0x199c03f88f300c5))))))) (q (q (q (q (q (q (w 0x112c08082f30c36 0x1ff403688130282 0x21e402982e10596 0x1e3c4218a7b0076) (w 0x3dc07282c10576 0x21fc42080cd012a 0x2194007876f000a 0xbcc1bb405388e6)) (q (w 0x614409810118f2 0x18c01b814080c7 0xde4098c03030a 0x32ec421843504fd) (w 0xa1c2aa81e109fe 0x222c1b183350606 0x1c0c4dd83951332 0xeac37586e50d6a))) (q (q (w 0x261c22a85a509c2 0x36ca031c2a900a6 0xdc328806d0d66 0x210402482e100c6) (w 0x219443f800f0ede 0x1ff443c852f08e6 0x126679846c806f 0x79410580fb19de)) (q (w 0xa1c0e481e1043e 0xe544cc8363066a 0x21e4297831b0552 0x184432488a50ffa) (w 0x18e32886b30c9e 0x127425483cf0f55 0x222c5cd822e80db 0x33bc27f87ab0bb6)))) (q (q (q (w 0x79421a820b04fe 0x87c2738a9b06c6 0x1ad433d86df072a 0x1b423686d7114a) (w 0xeac46e89f90e96 0x14bc2ce887f1082 0x1e3c03182a90636 0x11cc4328879006e)) (q (w 0x34007876f000a 0x210c0ef81c90ffa 0x11542d2828703c2 0x36a036c053130e) (w 0x1eac1bd82ff1486 0x210c03680fb020e 0x167414381e103be 0x16943c7831b08aa))) (q (q (w 0x21940298987006e 0x14006876f08e6 0x20d4003406d801e 0xfec1f784e3004e) (w 0x1c0c4798cbb09ba 0x15543e188a50cea 0x1aac35786b10d66 0xb744cc850b1116)) (q (w 0xaa40368335059e 0xdc3c780631806 0x21fc42088790a5e 0x2194007876f000a) (w 0x16941d58a6f08e6 0x1e3fe8053130e 0xf840f384250029 0x14dc05d83cb178e))))) (q (q (q (q (w 0xde22a83ab001a 0xdc00381db012d 0xeac029898714de 0x13414140078056) (w 0x222c18d82a91376 0x1ff400a81d50abe 0xf1443c878f0a16 0x2541608545071e)) (q (w 0xf7c22085a50b42 0x54c5ca8b810322 0x14003887112fe 0xac00783ab001a) (w 0x99c2af8018800b 0x1ac4665888c800f 0xaa400c82c507d6 0x153428585550682))) (q (q (w 0x10a41da8143032e 0x11540038015078a 0x145ca8b810b42 0x1ff429b887907be) (w 0x25fc0a983e70a8a 0x1e1d5802b10e2 0xde2258c0302a9 0x12026c4b103e1)) (q (w 0xdc23140198032 0x12941dc89c080a7 0x5404385d880c7 0xe041e288d71aee) (w 0x32bc67e81ff0146 0x1384015800d0c16 0x80c2a28019000e 0x168c4ea8c7280db)))) (q (q (q (w 0x1b42df8bb90e66 0x41c41487ab0406 0x1dbc00680fb021a 0x151400c8467001e) (w 0x1bac3aa80b280db 0x842458653076e 0x1406b802b00da 0x210c003800f0ede)) (q (w 0x702036c01d089e 0x14bc03fc061039a 0x21e406b806d0ffa 0x1dbc00c800500ba) (w 0x1a1c01f406d801e 0xd2c19e829d0dd6 0x204c3348add0ca6 0x1ff42978061039a))) (q (q (w 0x1dbc06b887f1082 0x139c21a81f8810f 0x192432988a50dd6 0xe42051c0070056) (w 0x121432b81650646 0x1ab40c08187007e 0x1a444a3865b11e6 0x8c00f83410592)) (q (w 0x21040518cd9028e 0x21c06b800310fe 0x17443c806d0f1e 0x14003876f0032) (w 0x1b840c14003801e 0x33da043c4e500db 0x9416440a380a2 0x9632c89470302)))))) (q (q (q (q (q (w 0x51c011801f12cd 0x68c0b080250c96 0x33bc4bb8385184a 0x21041a080a31052) (w 0x17406b801d10fe 0x1274007876f000a 0x12a43d5849f094a 0xc253888d0b7e)) (q (w 0x1d2a00fc019000e 0x101414c84430152 0x13a42a2823901d2 0x10e43fe8099033a) (w 0x7940f6863b07f6 0xdac1758cbd02e6 0x20a416d810d1156 0x21fc42083ab001a))) (q (q (w 0x21e4000801d0056 0x113c24f84a500ba 0x12a43d5849d13a6 0x193c31e8649114e) (w 0x251c12986530dd6 0x1e3c32886b30c96 0x1c00c8003003e 0x14007876f01ae)) (q (w 0x2ee42d289868003 0x309410481a1004b 0x33bc4bb83850e66 0x113c42185bf001a) (w 0x467b40998032 0x7c3c780991052 0x12a425387ab111a 0x1c02e8003093a)))) (q (q (q (w 0x1dbc06b801d0032 0x603c8005001e 0x32f405c865502c5 0x28c3b0836500ea) (w 0x154445388dd1156 0x1acc1298649114a 0x50432589470ca2 0x109c1c682d08007)) (q (w 0x3cc147898714de 0x33bc399838512ee 0x1400783ab001a 0x2e8a00fc0190b7e) (w 0x7c3d58da907e2 0x1bac46e85cb0f1e 0x192445285510ca6 0xc414888d0282))) (q (q (w 0x6402e887901f6 0x1c000847310ca 0x3c3b7887f000a 0x26645ec40759082) (w 0x6141a086c50592 0x21fc420825300ea 0x251c43c88dd0002 0x1bac32886b30c96)) (q (w 0x192445285510ca6 0x17407d80070282 0x3c3b78019000a 0x2294623847310ca) (w 0x219400381410c92 0x3ec007876f08e6 0x1ca4257849a80eb 0x25b436f89e11536))))) (q (q (q (q (w 0x129c2b5896b08da 0xe34074407991ba 0x28e1d5800d0a8a 0x1bec2c9833f0ab9) (w 0x14bc01b89990552 0x33540ce80a30ffa 0x27dc273874b086a 0x1c2e588411536)) (q (w 0x11cc432805d10f2 0x3c3b78019000a 0x1c0436f86490d56 0x159419f854e8147) (w 0x20a409c803b0c36 0x28c25487ab003e 0x29bc06880010d56 0x223422984550756))) (q (q (w 0x3ec066898700f2 0x11cc432805d10f2 0x210443f80070b96 0x1dbc03a80d50f1e) (w 0x2a600c8005001e 0x15543a58cc3018d 0x20a422b835d168a 0x1eac0ce801f1612)) (q (w 0x12a4547861b07f6 0x11b464c83bb1606 0x229c452855108de 0x344000800d0152) (w 0x1e444684530b3a 0x21e407d80cd130e 0x172c239886500ba 0x1e3c420887f000e)))) (q (q (q (w 0x3c3b7807501aa 0x1eaa054c019000a 0x11b441484a9003e 0x1e3c45388a5187a) (w 0x2a42b485ff06c6 0x21e406a8079111a 0x3c3b7800500ba 0x642e5847310ca)) (q (w 0x1674420887f000e 0x3ec03a80cd130e 0x2dec1bf87aa803f 0xe5444b858b0ac2) (w 0x7c35586df0722 0x2a42b485ff06c6 0x261c2ce8079111a 0x3ec03a80cd01aa))) (q (q (w 0x172c43f8841001a 0x1402e8879000e 0x2194007876f0032 0x110c0ce401f88e6) (w 0x1d2c2af8abf00eb 0xe5468f88970532 0x2a600c844f0722 0x16411d87b50b29)) (q (w 0x28c3a5843d055a 0x17fc68a8569034e 0x51406680d114de 0x21041d588dd0282) (w 0x17443c80070002 0x192400f847310ca 0x1dbc00287010dbe 0x2a41b1844f001e))))))))) (q (q (q (q (q (q (q (q (w 0x1aac00c89d30b7e 0x330c10a874a8173 0x1ccc68a8273034e 0x404086861b1052) (w 0x2a41b180b90216 0x21fc420800d0b7e 0x11cc432805d0002 0x1dbc00286ab003e)) (q (w 0x2a600c89d3001e 0x20a412083a10e95 0x129c4e28cfd13ee 0x34054888d0c16) (w 0x17443c800709c2 0x1dbc002847310ca 0x6436f801f001e 0x15a450281988153))) (q (q (w 0x16fc36b80a30cc2 0x1345378481090a 0x2a6c06683f1111a 0x2e8c5bd80c111ba) (w 0x1eac08384a91a56 0xeac0bb844f0152 0x1c2e5887f1082 0x219400c805d10f2)) (q (w 0x1436f864908e6 0x1062051c00f0ede 0x51c4cc82150216 0x1e3c06a83410282) (w 0x400288410146 0x11cc432800f0ede 0x73a051c6490d56 0x1bac1648185171e)))) (q (q (q (w 0x194c15482a5128e 0xd040a088d90c96 0xa3c01240a981aa 0x25dc04c873301e6) (w 0x22342df801f001a 0x1544054878f0dce 0x21e446e80a3114a 0x11cc432801900ba)) (q (w 0x21fc00280070002 0x96420800f0ede 0xcfc2ad827d0bfd 0x1ac1f68a8f054a) (w 0x3441b181f50c3a 0xba41758b4506ca 0x122001c8dd0006 0x16fc0018829004a))) (q (q (w 0x21042a886e7111a 0x21e4003800110fe 0x11cc432801900ba 0x1405188a5114e) (w 0x612001c00f0ede 0xfb2012c49700da 0x2e74043849300c6 0x6243c78341004a)) (q (w 0x58443f8841019a 0xb441138096804b 0x29bc2d28bb905f2 0xe1400783ab130e) (w 0x34540d180250093 0x16fc4bb8385184a 0x1402e8879000e 0x31e4051801f0032))))) (q (q (q (q (w 0x1eac08688290c2a 0x21040008101020e 0x11cc43280030216 0x1aca00fc00f0ede) (w 0x15ac47884af139a 0x7c44684a7004b 0x42c0808c790c36 0x210405188cb0006)) (q (w 0x21e4003800110fe 0x14239886500ba 0xe007876f0032 0x33ec1fd889307d9) (w 0x20d430e81070f56 0x17443c82010002 0x21fc4208019000a 0x11cc432800f0ede))) (q (q (w 0x11b4001849d000e 0x11cc4328003093a 0x1bac0c98066803f 0x19e2738587162a) (w 0x2cc1688d8b025d 0x33403384350826 0xe142af8049112e 0x1eac1db882919f6)) (q (w 0x12c423580fb021a 0x22342df801f0aa2 0xac43f83ab004a 0x18bc30d861d1196) (w 0x210400088350c1e 0x17443c88a50402 0xc24e8019000a 0x1dbc003847310ca)))) (q (q (q (w 0x34430a401f801e 0x33ec3d58d2b06ce 0xe543c7833f19aa 0x300c15480df1332) (w 0x27dc3a5887f1082 0x12040ce4025893a 0x172c0bb8cd50936 0x35423a81408093)) (q (w 0x2cc21480490f1e 0x21fc42080250ffa 0x6400280010056 0x2a6c27286490d56) (w 0x10dc21a89f70e96 0x1dbc00f86df09ce 0x12742398865001e 0x261a000c0070006))) (q (q (w 0x24024801501f2 0x3c5ad84290022 0x2943058a808013 0x28405682990062) (w 0x113c02481a7157e 0x1ff401b803f0f1e 0xb5c26c80090166 0x10d421b8001111a)) (q (w 0x2a6c4fb84e70e96 0x192436f870109ca 0x21e4001849d003e 0x64239886500ba) (w 0xac002800709c2 0xeac420876f10fe 0x15ac46f4001801e 0x1e30081748007)))))) (q (q (q (q (q (w 0x9b4004c4730fe1 0x6610781ee802b 0x15ac20880550fd5 0x543fe80130fee) (w 0x1ff42a087f0803f 0x1fc200fc01f002a 0x6a418b84f30162 0x40c1a183250eda)) (q (w 0x172c3d9801f055e 0x960a987f0803f 0x181400984f102da 0x543fe801f1002) (w 0x2bc01284f0803f 0x7c01980258c0e 0x1ff200fc0150ffa 0x2002012c015004a))) (q (q (w 0x40c278815b0c0a 0x4c3fb82f1089a 0x18140b6819e8057 0xac31689511002) (w 0x1fcc00980250fe2 0x1e6400a87fd0012 0x44c223401f803e 0x1ecc23b402586da)) (q (w 0x7c3fa80430c02 0x15ca015c0150ffa 0xd1419c85e10542 0x139c21b86830d0a) (w 0x124c64686ab0dbe 0x1fb43fc8003092e 0x543fe80130fee 0x7c3fa80091452)))) (q (q (q (w 0x1e62001c02b1002 0x20046ba87f1013e 0x1ecc07588c30c02 0x1dec3f580130fee) (w 0x7c3fa80430006 0x543fe80090fe6 0xac4e287588057 0x1fcc00987f70fd6)) (q (w 0x10c02788010012 0x543fe801f0fea 0xc9c21d401f8f66 0x1fc45da85410756) (w 0x1ff4001877b003e 0x26c21d4003802a 0x543fe85410756 0x7c0ab87ea803f))) (q (q (w 0x3c47387591002 0x1fcc00987f70a82 0x1ff4001849d0012 0x1fc2004c7f1002a) (w 0x7e00a87fd02ea 0x7c27585410489 0x1ff400480430fea 0xe3f88003002a)) (q (w 0x1762004c00f0ee5 0x562df85830762 0x7e61d837d1a61 0x147a015cb890005) (w 0x1d8a018c8850c36 0xf44001403793c6 0x4c0db885e8087 0x35c03086688093))))) (q (q (q (q (w 0x1762a0884c80ab 0x95a033c9e31099 0x16da033c06705ce 0x16bc09282d300ba) (w 0xc02488690c02 0x143202ec0671042 0x1ee42af83a9059e 0x16dc6998195033a)) (q (w 0x2402035c6010a82 0x1ac1c3837f0622 0x1dc598406b8c02 0x174426806b0f46) (w 0x20840f6804910d2 0x1f2c00182a900ce 0x4943b2801310be 0x354c0ce40498b5e))) (q (q (w 0x18042df8d33032a 0x50c094813680bb 0x8b2033c31d04ee 0x126024884d0a8e) (w 0xa035c1db0005 0x1bc001406d9832 0x4c08d87c480df 0x21e007881e80ef)) (q (w 0xcb204bc01b0f0d 0x2662288bf7065e 0x17fc49785690d7d 0x1c0c272849d0946) (w 0x1c4421b843911e6 0x26e2d881670e26 0x672050c01b1041 0xe92051c4c9099e)))) (q (q (q (w 0x69c04840a9897e 0x2b60a7814a8123 0x7a2057c0131659 0x3408c40b18a5e) (w 0x2e630183e88167 0x2ea05fc34306f1 0x4c12140bb801a 0x31e21e85868183)) (q (w 0xa067c1a70619 0x34e2de80d18626 0xa06bc2b10005 0x150c00140db83a6) (w 0x39e2a3800281bf 0xa074c5390005 0xc2400140f38a8a 0x20604080028207))) (q (q (w 0xa03dc07b0005 0x764001407380e6 0x46618380028227 0xa08dc2cb0005) (w 0x7f4001412f8456 0x4e61038002826f 0xa09fc2050005 0x774001414b83ae)) (q (w 0x56e1018002829f 0xa0b0c2c30005 0x8cc0014035806a 0xe11a800282c7) (w 0x78a0b2c2170425 0x85c18d416d842e 0x5e610b82d282e7 0x14220bdc4911529))))))) (q (q (q (q (q (q (w 0x9a40b6417f80d6 0x16ea0b6c5050a12 0x70c08a418181a2 0xd42dd41158276) (w 0xe1c2bd80c08307 0x4bc5fc81428183 0x4be08c807b00de 0x50a0c3c9bf0ec5)) (q (w 0xf54212839f1642 0xf1c36c853709f6 0x45e08e81168313 0x317c17e85f10b71) (w 0x49c5b0830b08f6 0x59208ecbab0026 0x37c1c185f104d6 0x316431082fb05f2))) (q (q (w 0x64600981270616 0x17da0c9c0df0301 0x134c09080af02d2 0x5a601a806c815f) (w 0x3440cac0e70b75 0x233c27e8464832f 0x313c510419991ce 0xffa0cdc1ed06da)) (q (w 0x2fe19a80bf0b4a 0x169422a818f0285 0x662288018831f 0x3a427d814f1351) (w 0x67e1e4833a829f 0x213c2d6800710e5 0x60e07381828343 0x48c24e81e515e1)))) (q (q (q (w 0x15ac37688cb1302 0x10c40c7850e8247 0x3b6076843b01e2 0x68e4f78a030285) (w 0x9dc09183631645 0x10ec29582570266 0x6a61548b28834f 0x6520d7c6090b79)) (q (w 0x16840b641c18206 0x70e2288b6882db 0x10b417c828b02c9 0x213a096c2bf025a) (w 0x1ac1aa4165801e 0x74606f8956839f 0x58a0e9c195109d 0x74a0b1c2f704c2))) (q (q (w 0x73413a41d38206 0x32241c941d580c2 0x1ab401841d78552 0x32a434889470ca2) (w 0x14bc0ea861b03ae 0x5b422e40318552 0x22f20eac5410756 0x103c5db41d78e4a)) (q (w 0x35c13841d9897e 0x141a047c14b011e 0x50a06bc5610296 0x572037c06f00f6) (w 0xc1203dc119025e 0x44c124411981b6 0x56c09a84068227 0xb7c08c412f8236))))) (q (q (q (q (w 0x360c1f641198236 0x95464b4135845e 0x24bc20e85128297 0x15a42c88c850806) (w 0xd8c1b2836b0bfe 0x120c24e82e1017a 0x76e1568d1c82bb 0x132047c561011d)) (q (w 0x194c5bd8ba307fa 0x23cc38588a50e2a 0x4dc188404d8e26 0x99426b82f70452) (w 0xadc08d81190fb6 0x96c1b582e88233 0x1d9a0eec10d18ae 0x129427341df82ca))) (q (q (w 0x29740c2810f086e 0x1a04084825a821f 0x11f41db83dc8213 0x32463d859283c7) (w 0x6ec2ff85690dee 0xaa41ca82a306c6 0x97c13c834c8377 0xc7c2ff85690b26)) (q (w 0x14cc4cc839506c6 0xdc404d41e78552 0x1ad41ca8363063e 0x13da04dc5b10e2a) (w 0xd4c51c81530152 0x5f456c40a98c06 0x1ad41ca82850136 0x236a04dc5b10e2a)))) (q (q (q (w 0x10dc21c8a8f0d12 0x18401387e482fb 0x2eec05183bc804f 0x15fc0ce41e9801a) (w 0x33c17a85db081a 0x3418c809505ba 0x5740b340cf8b7e 0x23cc38586ed09ce)) (q (w 0x16c438887030e26 0x57421b82b482bb 0x33c3c281110d3e 0xd8c1b585ff0ad2) (w 0x1d0438586ed08ce 0x2d0c3d085bf0bca 0x1a74388870310a6 0x33e2d887150d6a))) (q (q (w 0x15a42ff8b7506fd 0x16bc18185550b22 0x1c4438185bf001a 0x144a088c7a10b62) (w 0x11fc1db81110b16 0xe5419a82e901f6 0x1d8c5a180cf0fde 0x207c2d5845110a2)) (q (w 0x1a7435a85af0c1a 0x16c438586ed0e2a 0x1d8a088cd99047e 0x177c0888af91686) (w 0x16c438a869d103e 0x4464278d99047e 0x33c21586f515dd 0x2be44288b2f1386)))))) (q (q (q (q (q (w 0x1c5434e881f1686 0x13bc2ef8d990b62 0x8fc08887630b56 0x5ec09a40cf909e) (w 0x7a4067411195aa 0x342d58118819f 0xc3a09ac0cf0233 0x46c0978b930502)) (q (w 0x4d430685ab056e 0x4d6067800d0b5e 0x20bc57c811110b1 0x12742738a9b086e) (w 0x7ec2ef81350232 0x23cc38a86b508ce 0x366406785b10e26 0x33c08c89e88223))) (q (q (w 0x44a067c1e90222 0x44626b82b70236 0x2fd4215822109dd 0x44e22880cf03b2) (w 0x44c5fb85ab0169 0x2e94059411388a2 0x2a8c3b180b388a2 0x2d0c3d041198226)) (q (w 0x16c438a869d103e 0x4660898aa30232 0x32c16c80db049d 0x50a065c00d01ca) (w 0xc4406580db829e 0x114408c80c117ba 0x30600685ab0226 0x3040898aa309dd)))) (q (q (q (w 0x50c07b81108183 0x46c097842d080e 0xd645fa40cb827e 0x4460068451081e) (w 0x2e8407a802b0285 0xae428487250b8a 0x14ac0a7806b09f6 0x16ac06581110182)) (q (w 0x2ca2015c4510226 0x211c23c885101f6 0x207c2288bcb0166 0x1c0c0dd40b38552) (w 0x1c5438887850d6a 0x2cc0b985b107a6 0x207c42c85bf0a66 0x16ac01585af10a6))) (q (q (w 0xa8c04d86a48167 0x2c40f3831f1026 0x194c3768703072a 0x1c5438587110d6a) (w 0x21442d888fd0552 0x1d8c2df80170a66 0x2fc40fd882f10b2 0x177c23380b305c2)) (q (w 0x2d2015c5ab0056 0x16ac228802b17ee 0x7a4427402b8b52 0x16b43c8402b8056) (w 0x16ac1c789368167 0xac2288bf5081e 0x3bc08a402b801a 0x50406681d68183))))) (q (q (q (q (w 0x1324082836d1152 0x33a077c02b099e 0x32e01584bf0196 0x16ac19888ff0ec5) (w 0x133c264819d08a2 0x3bc40f40cf8056 0x2be406785ab0196 0x6ca065c02b0bbe)) (q (w 0x2b64409849301fa 0x75c18c80cd0f0a 0x194c47984e509ce 0x12742d887150e26) (w 0x177c57c819d07f6 0x32c3928853105e 0x133c26480cf0b56 0x23fc06585330056))) (q (q (w 0x133c264819d08a2 0x2eec42740cb8056 0x32c26784c9033a 0x1d72015c02b097e) (w 0x215a065c81f032e 0x354c05140018002 0x33e082890c8147 0x70a077c3410821)) (q (w 0x2261fc808908e6 0x3f61a081490319 0xbe2088c0e90a0d 0x341bd824f057a) (w 0x4562c081948227 0x4663c580eb0ed1 0x16fc02786010145 0x11cc42c40a3801a)))) (q (q (q (w 0x6442d2811c826b 0x22208ecb37024e 0x4c2288937174a 0x23e1ad808e8113) (w 0x4b209fc7231301 0x44a008c0130022 0x362c17e80d7026e 0x140414681ee81af)) (q (w 0x362089cb570c0e 0x3ba06cc32f09ae 0x2f7406d40ef8ad6 0x37c34a40db88a2) (w 0x7dc00684b4825b 0x14342aa8920826f 0x2c841f383b7005a 0x34188402d875e))) (q (q (w 0x526006837a8283 0x27a05cc00d0171 0x34190409f801a 0x57600681f2829f) (w 0xba025c00d0095 0x34027402f801a 0x7e006801e809f 0x68a04cc00d0131)) (q (w 0x340b14167801a 0x165c0918700801b 0x52406b41238ad6 0x58e06f85b48293) (w 0x38e071813108c1 0x62098c60102c5 0x1e1200cc0a70c02 0x4c42880e301de)))))))) (q (q (q (q (q (q (w 0x15ac0b887a10002 0x29e000801310a2 0x207a077c10300d9 0x1d8c00080ef014e) (w 0x4c425c40a790b6 0x222053c001014e 0x1d8c0b887a101c6 0x400988510ad6)) (q (w 0x1e8409984608113 0x22440f82a9048e 0x4053801310a2 0x22400c885a8113) (w 0x22625c80010026 0x2d0c07d84610f49 0xdbc628869d160e 0x1a54411886b10ea))) (q (q (w 0x4c03680df0206 0x4c00c812d0ece 0x2036c0890002 0x1b406240a7818a) (w 0x1e82036c0010112 0xaa440f8c7f0256 0x214442d884f036e 0x403680890026)) (q (w 0x29c009801880db 0x66000808900da 0x1b600c81930001 0x632044c1130979) (w 0x28ec35d40a78682 0x284c3d081ab16da 0x22442740e3848e 0x49c185812301c6)))) (q (q (q (w 0x1dc42d81b7103e 0xaa400988510e32 0x18041a1885880ef 0x167435580af1332) (w 0x2be409088c903c6 0x214438c84ab0f42 0x47440f85df0026 0x400c806d00ee)) (q (w 0x13ec088401988e6 0x18c21b892c80db 0x1de0a9829480c7 0xa7a044c62b072d) (w 0x186c3408c890aea 0x16602c805f0c2a 0x3f202fc8f7014d 0x38406040af894e))) (q (q (w 0x3865b6815f0183 0x51c01f80231931 0x251c32486df0592 0xd0409f8b99191a) (w 0x129c1d3810101aa 0x4c417885310a2 0x1243c2885b0ec6 0x12e442780010032)) (q (w 0x14ac310881e807f 0x1d045098d2900be 0x21443d0856b0356 0x5943c284a7075a) (w 0xfc09280010026 0x49202fc85b0032 0x298a057c019015e 0x30403d84ed06c6))))) (q (q (q (q (w 0x1884538811f1aa2 0x1e84057881f0616 0x214442d84a7075a 0x6409287850682) (w 0xfc0b280010026 0xe1400a403f80be 0xd8c1068bc880bf 0x1ee06a810d1156)) (q (w 0x12742548ac30f41 0xe9c02f8186815f 0x1e1403d881f015e 0xfc30080130ec6) (w 0x17e00080190092 0x1aac02e88a71899 0x3444cc87a103da 0x1e142448341004a))) (q (q (w 0x17c62c881f10a2 0x12401f86010026 0xfe42780010032 0x6ac04080d101c1) (w 0xfe01f84b880bf 0x400c804908b1 0x2f4028808c80f7 0x129c004882d110e)) (q (w 0x152028c49f094a 0x115407c4055839a 0xeac00e845d08ca 0x2f403186c50c2a) (w 0x4c41288270276 0x42c46f84970926 0x20942b583a70802 0x400983d9105a)))) (q (q (q (w 0x18e007808a803b 0x1dcc3d7805f0e9d 0xdbc53080a680bf 0x94063805f0ad6) (w 0x22012c0630002 0xd040124009836e 0x6ba012c0630012 0x1dc400480d101ce)) (q (w 0x144009802510f6 0x21c3ae40098002 0x14400e8009004b 0x6fa004c03f00f6) (w 0x1acc3758bc9013a 0x25d4328865306c6 0x127c24e8341011a 0x5e4073401d894a))) (q (q (w 0x14630085b50912 0x741ec405f9056 0x4ec05e800100be 0x39c4738114803b) (w 0x18e007877080bf 0x2400e8001000e 0x2004c07b007e 0x18541bb401d8382)) (q (w 0x614085810118f2 0x2046d788488103 0xb240a3821b1532 0x251c326870311e6) (w 0x1abc35886b3114a 0x266446c86ab0d5a 0xd0402a80d50552 0x2cdc3b9401d803a)))))) (q (q (q (q (w 0x23600787688117 0x232c04584a71302 0xd0400989990d56 0x76000801d0382) (w 0x2a64040839d11c1 0xb240a382190436 0x251c326870311e6 0x1abc35886b30dda)) (q (w 0x266446c86ab0d5a 0xd0402a80d50552 0x15600081c10026 0x18044738c5911d5) (w 0x400e805500c6 0x2603d803f0012 0x2200ec0e701a5 0x14405940098b5a))) (q (q (w 0x1e2c3bf89c50f26 0x186a028c13b0026 0x42c0188c4500fe 0x129c29785d71b3e) (w 0x261c016816c80ab 0x15406685410756 0x129c2b58a07086a 0x14bc154878d0f02)) (q (w 0x4c3c580510382 0xb40038792805b 0x23cc029402d8f22 0x266435786b30c9a) (w 0x14401683430382 0x1d42016c78d0f02 0xfc000802d001e 0x2600480190f0e)))) (q (q (w 0xdbc24e8bc910e9 0x22ac45c824b06c6 0xc2016c10d0b5a 0x236443a81010216) (w 0x20dc0e982a90342 0x208c009886b10da 0x217406a8341005a 0x1e24000801903be)) (w 0x98012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031736),(1,8560081975006121230376),(2,136352931708980),(3,140204713124041),(4,123155772276789),(5,4685909891718528180241),(6,574461306762619314506298589224),(7,1646745),(8,9187446923794593243177),(9,2040039),(10,77380661434351021366411317),(11,15503646772),(12,14429388853),(13,16979533911),(14,1153058407294640168),(15,9445881522746383851692),(16,153933305790469),(18,12214255640),(19,6004286520538175549615884430680069),(20,6789122479188066156560),(21,17114521721),(23,123707407442073),(25,138555177050236),(26,136901613223976),(27,136901546934296),(28,17047003262),(30,563003285104361501),(32,572013783833567273),(33,103366374359080),(36,139104932773974),(37,1044949476249731124),(38,113945169672346519912833049),(39,140204713124062),(42,21103644623548494313357602417971240980),(44,172881056756101831427634025303195282186249),(46,1148557009912053919),(47,9408960984408326995992),(49,138551954997272),(50,1720444883556851799),(51,616558824106055749874933071924),(52,138548733771828),(53,11073388584),(54,129757875568680),(55,84122438541352),(56,7139670653093635900641845482405892),(57,110510113611816),(58,981899631423725713),(59,9408852907368287297693),(60,2576173060833839604113330233638934),(62,932355636938809479),(64,7139670653093377646224814018584580),(65,127555697942580),(66,175930249388061),(67,12215066678),(68,486445939729858608),(70,126457326911512),(71,1139505824017817640),(72,7564070381167729320071),(73,4058770142154488938537),(74,10537312308),(75,1139528363938881564),(76,14899929234),(77,190836491082345361875378704668352164582778170306142212),(79,110511590187161),(80,1139528365683712054),(81,140204713124055),(82,13577375654783446548521),(84,9408979012006144376918),(85,81922609938484),(86,689133765310586932),(88,196819493969961),(90,118210989965364),(91,101167016222772),(92,1148557008301187124),(93,1044959368162885684),(94,1491011),(95,70426718083503389778878516),(97,61146678563865985976694842920517632044),(98,138555175993397),(99,53332622671889),(100,1657385142991847465),(101,1121496366397587480),(103,32989040074777),(104,136901614051368),(107,626467784586531578548141080616),(108,15101255863),(109,8523395679379260588072),(110,572013781551865897),(111,16712015912),(114,10000425012),(115,136904835670056),(116,15638257704),(118,136901479833652),(119,16711606312),(120,10268876852),(121,15638011944),(122,12013690932),(123,10000310324),(127,1396149973036507155),(129,136901614297128),(132,3568500365629460880526439213829927637583183876),(135,871606505633623524486425272349),(139,87421443301508),(140,1035909834756816920),(141,101717106917416),(146,117658012811350),(150,139104932864040),(151,968374534258720808),(154,16913195132),(155,1843415),(156,127004801294376),(160,139100905914420),(161,9798992004),(164,626467784365166140016685137960),(165,1657381842846195757),(166,572014334193360937),(167,1148557009911996468),(169,123709689569481),(170,15089733919008555704326),(171,4685936917166730698777),(173,100616522227752),(174,122060220309636),(176,101715093651496),(178,15033639008),(179,7932928714643803881604),(180,16710533160),(181,3579091711206292111377),(183,38387195238940656766623769),(185,1116994424628510761),(186,17181909193),(188,833265996822650921),(190,465523892287833935297345225051994960478212),(191,1044959371517657128),(192,136904768167976),(193,136902686965800),(194,193520556679197),(195,900806797093953559),(196,1144041313375166610),(198,175930383761463),(199,9187428908844314689668),(202,136902688047144),(204,140204713123988),(205,3800421125340789022751),(206,14631420108),(207,118210989990023),(211,616559126079148136362253123632),(212,463904850170945558),(218,1333122118241820708),(219,69825901027369),(222,122609976516767),(224,136902688038952),(226,68177841971287),(227,1148554809278128180),(229,76775275507223353132245014),(231,828762946682650664),(232,1148557009912004648),(234,1121506816992649257),(237,1657385142991986705),(238,465559453355915470247164900542973988806681),(239,15033171992),(240,11074052148),(245,4685909891718998056985),(251,15101321431),(264,136901614051380),(270,572023680109699127),(280,140752589545632),(283,9297983259302731743356),(286,140204713124045),(291,572013784034836511),(293,138555176222816),(294,207266465562679),(296,13154541620),(299,136901614297140),(300,127556839309476),(302,1002816059063739968965534875654),(306,140200551833772),(311,127007015223348),(315,1121500773102043188),(317,1842040974185308206),(319,574467049787510335894369747079),(323,846774597487591476),(324,68723436609558),(328,11437553330685045162015),(329,14429691956),(331,13490167942),(333,175930383654953),(337,175924880678941),(339,136902620684340),(345,846777896022474804),(347,12282388532),(349,103916265185332),(355,130870057134768111030018056),(358,572023680109305897),(362,9335115466820723843124),(364,103365100068916),(366,139100905775156),(378,140202430685341),(384,14094114868),(398,1121500773101920308),(404,1010196854899879905402200621122),(405,828762948361232436),(407,1761413),(408,14429659188),(422,307041168527758110209454997532),(427,1121496923536334900),(431,139104932864148),(432,4575283464424686731308),(452,1794244),(453,140754468184116),(460,139104932864188),(473,6789117975588439728180),(480,4685968448412107653182),(481,1396149423549374486),(486,623971955755936409499168309278),(489,139100570230836),(491,1139547610493288544),(493,1013393487498772504),(503,58491711198742370810111272034475646996),(504,307041169708493862060008423452),(505,9445872496305608261685),(507,140754199961652),(512,423386195674996755),(517,1135033558257049705),(525,1612345848116158543),(527,1135034664614502596),(535,950360687451996212),(541,136904768413748),(543,1134989028707237940),(546,38387859362269055624339485),(547,279253417023741974),(551,13490167955),(557,117658012532788),(560,14429708438),(564,1153061709117382719),(568,15570903204),(569,1761481),(580,140204713124024),(582,175930383720465),(583,33249297399070480161644561),(592,16711753780),(601,139102583849081),(608,572010482681241625),(610,144295842390971137499199812168315419279364),(616,936859236566360199),(618,1148554809277931677),(622,563009333223718953),(623,1396185709312139289),(647,128107198849172),(650,58488547095799759462933123253595029532),(653,1139537163924217958),(654,175925887311889),(656,31433842382079911780335633),(680,1540284404982276118),(691,138554371571884),(696,4685972933314735030276),(794,1139547610023387289),(806,3449113),(809,3547417),(826,3449129),(829,3547433),(842,139104932921569),(846,3547447),(850,311992928758686608703401328670),(858,3547457),(863,13577299091387939422253),(873,140754468806875),(874,69824827326495),(883,1860056471602651158),(886,3383655),(897,3481969),(908,126457259827241),(911,3137905),(950,1286291),(970,572010484828921881),(988,140204713124028),(990,4685936899572397056022),(991,140754603188397),(993,138554371571901),(1033,1261030437598470149),(1059,109963377885247),(1073,981902380337037398),(1106,3383639),(1107,3383607),(1120,1396163716931960851),(1121,140754468937876),(1125,3383679),(1127,140204713124076),(1134,463924093772226582),(1139,140204713124072),(1140,9408668240540568117398),(1141,128103306166296),(1145,3514721),(1150,8120664105),(1164,111230510583050449021698096),(1179,1761428),(1186,1044947826982305928),(1187,3416373),(1192,69824827228191),(1193,14430052500),(1212,227052842434582),(1215,1794249),(1219,14094508180),(1228,21475328041),(1235,127558517072036),(1250,4685936918815998140441),(1257,1139532766213562525),(1264,3514711),(1265,16711753912),(1275,193520556818449),(1280,1315111018065862660),(1283,4058752123909970722864),(1284,3984965147614998298672),(1289,109960827248721),(1292,1261038134985170951),(1293,14094147737),(1297,1153061709319880894),(1298,819741999438700567),(1304,9371927889075674161278),(1314,1035937873579024425),(1315,1044962122310688903),(1321,1143993478645424169),(1333,69824827088921),(1336,9187302795410767290516),(1339,1135033560404377661),(1340,138551888150589),(1341,15503794340),(1351,15053020599039849799746),(1378,544992731194359816),(1388,544992731194376212),(1397,968389382095954055),(1398,1319590975911280644),(1401,14093884489946423287870),(1405,572017632124321840),(1413,436900847075950640),(1415,1585335794821480477),(1421,34088887443478),(1426,572004985123242015),(1433,69825901084720),(1441,170427993546777),(1450,828762947890700311),(1451,139104932864184),(1472,1646740),(1482,1720521),(1484,188574767833182),(1485,563003285842878486),(1487,1540278906014588953),(1488,137454457340082),(1494,725163654659670032),(1498,13490167941),(1508,1148557009912316094),(1512,824256599484973119),(1514,1697904892972556313),(1519,175926021529617),(1537,1261055727171215367),(1539,37782953658532082238308398),(1543,1860034478551121945),(1547,1720444883154165815),(1562,140754468610253),(1566,1396163717401862169),(1570,14905541226990418763829),(1586,572008833883758614),(1592,210015244632123),(1606,227057674805342),(1608,572023680109699166),(1620,1387137825308483604),(1635,188029843726358),(1636,828750302635261975),(1679,21475344401),(1684,495453140125728785),(1687,136904835514422),(1706,1148540514217820319),(1708,61147003097276738669403987538306498601),(1709,9187298273665976377398),(1712,572015983528230960),(1721,1720444883556818975),(1722,572013783363805215),(1728,9335174025161020473470),(1740,126457259958377),(1751,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x312016c1250ec9 0x138400080190092 0xdbc00a885a8063 0x207c086844706c6) (w 0xc4270824b0c0e 0x16b400080130012 0xfe0818b56802b 0x15ac0328d590149)) (q (w 0x1efc00f40518552 0xfcc20a805110b6 0x20bc42883d70da6 0x232c4a387031952) (w 0x266435586ad0d62 0x92c303803f0e32 0x4ec1a084e10026 0x16b4018800101aa))) (q (q (w 0x22200ac009002a 0x67424385d50aaa 0x13d41188435186a 0xd7c0bc815109f2) (w 0xaa4303834116ae 0x4c125812d0e32 0x242d684e10002 0x92c31a8762803f)) (q (w 0x7c2d6800109c2 0x5d200ac0150012 0x4270824b0c0e 0x562d680150012) (w 0x92c30381750f09 0x54004800109c2 0x12443340098b5a 0xe2403e819c802b)))) (q (q (q (w 0x752018c3ab003f 0x4340e5403f976a 0x39c0e0882511ce 0x2142024c01310a2) (w 0x1243b480d1032a 0x126009886b10f6 0x1e43d080fb0291 0x34a43a0808f14d6)) (q (w 0x207c253856b02ee 0x14e429882f138a 0x1e8406b80fb00f1 0x14c1e0836306ea) (w 0x207c253856b02ee 0x37c429882f138a 0x213c4e2881f0206 0xd8c02e40538092))) (q (q (w 0xcd40678b1b0f42 0x216c40f87b9021a 0x400a800900a6 0x74442d405d8032) (w 0x54029805d0206 0x216400080090032 0x1760bb807880a7 0x3114329805904b9)) (q (w 0x31c375833f066e 0x244018405993ee 0x40402c873b0063 0x2714253882700ba) (w 0x11c201dc03b017a 0x17202cc0e70072 0x271401d8827144a 0x239c0e080bd00b2))))) (q (q (q (q (w 0x1d201dc29701ce 0xedc3a283e5128a 0x27843558b9f091a 0x127434d88a713a6) (w 0x35d40ab84df0f4a 0x1cc01d88751046 0x6400a88e7052e 0xee00081c101ce)) (q (w 0x16622e85a1083d 0xa5c03983ab07ce 0x124029803b01ce 0x40048019002a) (w 0x76c38f8d728077 0x15ac29587a10e82 0x216c2dd81a50362 0x3ac037848902be))) (q (q (w 0x1243b1876d01a2 0x77c0008009002a 0x1cb2029c0190076 0x1cac35a8d1f0062) (w 0x35d41b7875315e6 0x32c0c087730ad6 0x17c07381c1052e 0x2400a804900a6)) (q (w 0x6401d81df0002 0x7402f86088063 0xec01888590ee2 0xfc428401d8002) (w 0xcfc1b040318026 0xdcc1b48999014a 0x2bec35587010872 0x15ac25386e7140e)))) (q (q (q (w 0x154201dc52f0552 0x22435583f1114a 0x12742aa89991616 0x1ee402788cf066a) (w 0xaa4429882f10b6 0x5dc46e803b007e 0x19201dc0310a5e 0x5541638a8f0e56)) (q (w 0x281c0858055027a 0xaa429784a70ad6 0x1245cc8dae8093 0x14bc15484a71ac2) (w 0x15542b480928093 0x233c1c28a23066a 0x61c40f86010f72 0x12401f82a910b6))) (q (q (w 0xc4297803b021a 0x400c80150012 0x2162018c13b003a 0xc40008009007e) (w 0xfc4274031803a 0x7400480310002 0xee0d28a708063 0x63c3d38b251049)) (q (w 0x286c0098bb5013e 0x230c300887d10a2 0x400987690232 0x12600482a902ee) (w 0x207c3d080eb0075 0x77c123803f0ec6 0x400481b70552 0x400a801d0092)))))) (q (q (q (q (q (w 0x66200cc0310032 0xfc3b1885b01d6 0x7401880090032 0x18c42c40198002) (w 0x139200cc0310032 0x8c41f9401d8a2a 0x181c1cc86d30316 0xcc1af80eb0d2a)) (q (w 0x16b400480010032 0x2609481428003 0x21ea00cc2550d7d 0x25c3c840318a36) (w 0x223c01588668067 0xfe050882a8077 0x1d2024c2f500ed 0x714430404f8892))) (q (q (w 0x15606c881e80a7 0x176426802b10b5 0x202fc4950651 0x3c3d040018b56) (w 0x196000833080c7 0x1be00082dd0bb5 0x194034801b08b5 0x10bc18040758002)) (q (w 0x3c4035816100ef 0x3c42b40798002 0x129c020885080f7 0x1fe00080ec80fb) (w 0x1ec009807d010e 0x1da03cc079001e 0x1ec10884890072 0x409280f100f2)))) (q (q (q (w 0x5941af88568073 0x400780f10072 0x4034806500ea 0x20ac2058444801f) (w 0x39457587910312 0x220c4a980b5012a 0x219c01584510076 0x324201cc8590002)) (q (w 0xfc00b80310816 0x3c3b884a70f2a 0xee000803908ce 0xadc47480b7046d) (w 0x166c23440658002 0x3cc4d38c3d003a 0x23cc42c81dd0aa2 0x1ad434e8653114a))) (q (q (w 0x16c438a870b0e26 0x220c422852d11ba 0x16bc306803b111e 0x1dc401c810d09c2) (w 0x76000806b001e 0x1a60188a7b10b1 0xe4233806b003a 0x5f40a5401d8002)) (q (w 0x7241b5834d036a 0x8450c8551021e 0x1c0c15983950786 0x194c33d88a511e6) (w 0x1c4406686b50d3a 0x2b6438a870b0e26 0xaa40b983350b62 0x43400e88fd0a66))))) (q (q (q (q (w 0x220c42285af05c2 0x401c800f0ee2 0x8dc0f283cc803b 0x1eb40e481e1043e) (w 0x18404040218002 0x25456c8ac50066 0xcd40108287019a 0x19408d88fd0552)) (q (w 0x13433d88f30f5a 0x102c2d887150e26 0xfc00b82b70062 0x119c01d888f003a) (w 0x220c42287710072 0x219a00ec001001e 0x14b410e4039826a 0x1ac01c846700d2))) (q (q (w 0x12442c403b8002 0x2d0c0ee87ad0066 0x1ad434e8653114a 0x14b42d887150e16) (w 0x119c4398883108a 0x291c0014033911e 0x98c16c80bb0272 0x5fc20685670f86)) (q (w 0xc427d80e900da 0x1dc4035803b0066 0xe4233801d001e 0x1142b840038002) (w 0x9345ea80ff05da 0x9c34e810d06de 0x1c5432982a90cf6 0x12a013c5330b62)))) (q (q (q (w 0x13ec1d58537083e 0xcc01888590002 0x119c00e8003004e 0xe00787710072) (w 0xe4456c815b16a9 0x73c19a80cd087e 0x1c5435a811b0086 0xfc00b840b0b62)) (q (w 0x1dc401c84670006 0x142013c001001e 0x15ac12f85970836 0xa1a019c2a9014a) (w 0xf3401084d1087e 0x3c3b880fb020e 0x8600083ab056e 0x51402b8cc707bd))) (q (q (w 0x266419a80330042 0xeac4bf81530552 0x232c381802710b2 0x194c33d88a50dda) (w 0x1c5438587110d6a 0x5c018840b0b62 0xe42338003007e 0x3c3b8801d10e6)) (q (w 0xf8a001c001108a 0x2d407983c900e6 0x1d8c00ec0010756 0x3c001801b0eca) (w 0xb642e88ba08043 0x14240de80db01ea 0x14ac6cc84fb00da 0xe2c3d08785088a))))))) (q (q (q (q (q (q (w 0x16bc427860b0982 0x174015845100d6 0x400e88530036 0x3940fb8098804f) (w 0x4013802b926e 0x2aa010c0210006 0x46c09781cf016e 0x8440f8001056e)) (q (w 0x3cc12c4021803a 0x8403584b30756 0x1e12010c0010006 0x16bc222817307a6) (w 0x174000885305c2 0x9e299801b08e6 0x9c239802b109d 0x40108003001e))) (q (q (w 0x10e400c8360804f 0x32414d88fd014a 0x1c5435a82a918e2 0x1c44381870b1196) (w 0x214400cc56b0b62 0x154137884f148a 0x6c013847300ba 0x9e00080210006)) (q (w 0xb32015c0010525 0xc2019c0210a66 0x8429980170032 0xfa00cc001004e) (w 0x6601380190066 0xd141b588130211 0x28641ca8787063e 0x5cc15483d311fa)))) (q (q (q (w 0x194c35a88330b5e 0x1d9429985b10e2a 0x14c00082e10036 0x9c001800f0042) (w 0x13fc13f81428067 0x113c037828703c2 0x41d582b7012a 0x26c05886a48073)) (q (w 0xe43c382a31026 0xd8c48c84350966 0x23f41ca8335063e 0x194c35a88330552) (w 0x1c0c38586ed0e2a 0x16fc29985b10e22 0x5c018801b10d2 0x8400c8033007e))) (q (q (w 0x3c001801b0eca 0x66000802700a6 0x404a8b810965 0x2f7c0238bd08073) (w 0xf143a186b507be 0x294431801f0e0e 0x50c2aa855f09a2 0x54c12880f705aa)) (q (w 0xeac4bf8b81172a 0xee00082b70552 0x2e4054801f0371 0xb5443481430abe) (w 0x2e5401d825101ee 0xe425983ab1702 0xcc01f80170062 0x84013801910ba))))) (q (q (q (q (w 0x4001801b001e 0x5e00081688007 0xf242a0819f07c5 0x6600083ab016a) (w 0x215a008c01102cd 0x6e001801d002e 0xc002c00510ad 0xdbc0d4401d8002)) (q (w 0x69c230881f01f6 0x214415482470f42 0x28c00c801310b6 0x4dc427401f8002) (w 0x4d400e8019003e 0x164025401b8036 0x7442c83ab0a82 0xd401b401f8002))) (q (q (w 0x10ec01240218002 0x1da4253804111d6 0xe62012c0010026 0x41af8b570576) (w 0x840018024804f 0x9c0ef800f002a 0x8600d801f003a 0x843b988eb11cd)) (q (w 0x7c00e8003001e 0x8600081828007 0x19c0a0828b0019 0x1ac15b8043039e) (w 0x3600080df006a 0x214442789c5103d 0x20c010800d0026 0xc007803501be)))) (q (q (q (w 0x74013801b002a 0x1cea006c001003e 0xe2421a804f091e 0x356c1d5804b0a5e) (w 0x129c21d8001103e 0x1c2007c00102de 0x1b7c20088131806 0xf4c64687850c92)) (q (w 0x150412b882f10a6 0x129c0b7800f1a5e 0x5ac3a3400f8002 0xe24412804f021a) (w 0xeac2a0804b0876 0x4c253800f10a2 0xaac290400f8002 0x13c08681ed0e8a))) (q (q (w 0x12c21d83891046 0x21ac29783ab0a82 0x9c009800f109e 0x54001800d0002) (w 0x3600f801d0036 0xd406f80211b01 0x14bc290400f8002 0x239c5188a530e9e)) (q (w 0xeac2a0804b0712 0x8f46aa40218002 0x6a41b188471792 0x7b4010885b05c2) (w 0x20b2007c00f021a 0x42a0843b11ce 0x216c0a7881e8043 0x21f2010c0010042)))))) (q (q (q (q (q (w 0x840078851000e 0x7c001800d0026 0xe00d801d002a 0xa003c34901b9) (w 0x1600080050b52 0x204c60184c507dd 0x1d8a006cb0f030a 0x640008005054e)) (q (w 0x142d7802d000a 0xac53c80dc801f 0x4c40f85cb10a2 0xc00280170032) (w 0x1e8408281a8802b 0x57422f401b908e 0x114442d801b09a6 0x540098851103e))) (q (q (w 0x1400c8017065e 0x5e00b8004802b 0x6600084a10009 0x3e0078015109a) (w 0x1d8c1088bad0051 0x5600081ed0522 0x8440d88cc918c9 0x25400a87690e8e)) (q (w 0x2c1b7801302ee 0x305c395869d094e 0x1c3c2400b8002 0x1c53b818c800f) (w 0x305c39586b50016 0x102003c0130b96 0x25fc0a9400b894e 0x141d585410096)))) (q (q (q (w 0x1c640a640158002 0x4c00581df002a 0x2e00b800f000a 0x5640af80ad022d) (w 0x29dc36a87a7035a 0x3c40b28211005e 0x2c0468769000e 0x1400980030b96)) (q (w 0x1e0008017001e 0x2142005c10d0f79 0x4c005886b002a 0x1c1b781eb000a) (w 0x2bb2003c017001e 0x88c0118a0100b6 0x229c33a88c1036a 0x147404486ab0d5e))) (q (q (w 0x18c1d987411426 0xaa42dd80bf0336 0x7b43b180f10422 0x6400080130e32) (w 0x1400780bd0006 0xa9c1ed400b802e 0x77c00a80010b5e 0x2e00380050016)) (q (w 0x4c005808d10a1 0xd1c061400b800a 0x1b7c380899909ca 0xaa40f68c0f0d56) (w 0x23740d4836b180e 0x9ec044401d821a 0x2a3a00fc4e300be 0x7c26e8a0904f6))))) (q (q (q (q (w 0x6a41b58c07003a 0x1c6442982a911ba 0xc5cd82890032 0x4340028013017a) (w 0x7600780170016 0x1aaa00dc4d50035 0x6c3c2808512f2 0x7400c885b109e)) (q (w 0x43400380050006 0x5c0f6800f0016 0x1c00c8850800f 0x261a003c0050026) (w 0xf42d0877f012a 0xeac0258435083e 0xc2e5881f1a5e 0x5c00382a9000a))) (q (q (w 0x5440f400b8002 0x1e003800b1046 0x12005c9e30009 0x44426400f81de) (w 0x460008257056e 0x99422a831d0285 0xd5c04a832b0a1e 0x10ec12b82b7016e)) (q (w 0x4200ac001000a 0xadc05b800f0016 0x4003800504ae 0x1934479800c8023) (w 0x1e144cc86af0d66 0x1d8c417885314f2 0xfdc30480150b96 0x44270800f0b96)))) (q (q (w 0x1403f82570016 0xe0008003000e 0x1e8418e800904ed 0x216c599895106c6) (w 0xaa4000801310a2 0x2c15b80b70022 0x1c007800504ae 0x71c42740098002)) (w 0x95c00580030012 0x8005000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h36 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4033,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u37 Z1909 37),Z3291⟩,⟨⟨Z184,Z4157,Z184,Z184⟩,(R u21 Z1144 21),Z2276,Z3521⟩,⟨Z516,Z1422,(R u114 Z2583 114),Z3826⟩,⟨(R Z692 u16 16),Z1596,(R Z2853 u120 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1013 u28 28),(R u101 Z1985 101),Z3331⟩,⟨Z335,(R u56 (R u32 Z1191 32) 56),Z2385,Z3602⟩,⟨Z545,(R u21 Z1455 21),(R Z2641 u123 123),Z3881⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),(R Z3969 u36 36)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z2042,Z3403⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),Z2415,Z3661⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1512 32),(R u114 Z2687 114),(R Z3906 u36 36)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,(R u121 Z3137 121),Z3991⟩⟩,⟨⟨⟨Z155,Z4127,Z155,Z155⟩,(R u85 Z1104 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3467⟩,⟨(R u106 Z489 106),Z1341,Z2435,Z3759⟩,⟨Z618,(R Z1550 u96 96),(R u114 Z2797 114),Z3927⟩,⟨(R u114 Z929 114),Z1867,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z979,(R u101 Z1934 101),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z190,Z4161,Z190,Z190⟩,(R u85 Z1159 85),(R u101 Z2317 101),Z3543⟩,⟨Z520,Z1429,(R (R u114 Z2591 114) u122 122),Z3854⟩,⟨Z698,(R Z1601 u96 96),(R u56 Z2865 56),Z3952⟩⟩,⟨⟨⟨Z61,Z4062,Z61,Z61⟩,Z1023,(R u101 Z1995 101),Z3338⟩,⟨(R Z377 u16 16),(R u56 (R u32 Z1200 32) 56),Z2389,Z3613⟩,⟨Z550,(R u85 Z1481 85),(R Z2646 u123 123),Z3885⟩,⟨Z807,(R u114 Z1750 114),(R u58 (R u57 Z2947 57) 58),Z3975⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),Z2050,Z3432⟩,⟨(R u65 Z450 65),(R (R Z1309 u25 25) u28 28),Z2420,Z3668⟩,⟨Z594,(R u32 Z1516 32),(R u37 (R u21 Z2710 21) 37),Z3912⟩,⟨Z883,Z1800,Z3155,Z3997⟩⟩,⟨⟨⟨Z172,Z4132,Z172,Z172⟩,(R u85 Z1109 85),Z2188,Z3500⟩,⟨Z497,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨Z647,(R u32 Z1557 32),Z2806,Z3933⟩,⟨Z943,(R u37 Z1873 37),(R (R Z3237 u59 59) u61 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u101 Z1941 101),Z3318⟩,⟨Z288,(R u85 Z1169 85),Z2332,Z3569⟩,⟨Z528,Z1436,Z2613,Z3862⟩,⟨(R Z720 u110 110),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u56 Z2880 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4080 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R u101 Z2000 101),Z3352⟩,⟨Z404,Z1220,Z2395,Z3617⟩,⟨Z556,(R u85 Z1493 85),Z2656,Z3897⟩,⟨Z814,(R u114 (R u106 Z1755 106) 114),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4107 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u121 (R u106 Z2093 106) 121),Z3437⟩,⟨Z462,Z1326,Z2426,Z3719⟩,⟨Z603,Z1533,(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨(R Z908 u50 50),Z1811,Z3193,Z4003⟩⟩,⟨⟨⟨Z176,Z4138,Z176,Z176⟩,Z1128,(R (R Z2195 u44 44) u59 59),Z3508⟩,⟨(R u106 Z501 106),Z1372,(R (R Z2482 u108 108) u110 110),Z3789⟩,⟨(R Z666 u69 69),(R u32 Z1561 32),(R u56 Z2814 56),Z3938⟩,⟨Z953,(R u101 Z1890 101),Z3247,(R Z4022 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u37 Z1960 37),Z3323⟩,⟨(R Z326 u5 5),Z1182,Z2345,Z3577⟩,⟨Z541,(R Z1443 u96 96),(R Z2619 u59 59),Z3868⟩,⟨(R Z747 u16 16),Z1659,(R (R u56 Z2885 56) u64 64),Z3963⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u56 Z2025 56),Z3384⟩,⟨(R (R Z429 u25 25) u41 41),(R u121 Z1268 121),Z2411,Z3633⟩,⟨Z562,(R u32 Z1503 32),(R u114 Z2677 114),Z3901⟩,⟨(R Z824 u96 96),Z1782,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨Z146,(R Z4112 u36 36),Z146,Z146⟩,(R u21 Z1081 21),(R u121 Z2106 121),Z3452⟩,⟨(R Z481 u42 42),(R Z1337 u122 122),Z2431,Z3746⟩,⟨(R Z614 u108 108),Z1545,(R u56 Z2768 56),Z3922⟩,⟨Z923,Z1845,(R (R Z3207 u110 110) u122 122),Z4007⟩⟩,⟨⟨⟨Z180,Z4151,Z180,Z180⟩,(R u21 Z1133 21),(R (R Z2219 u108 108) u123 123),Z3514⟩,⟨Z506,(R Z1390 u123 123),(R (R Z2487 u108 108) u110 110),Z3816⟩,⟨Z688,Z1579,Z2849,Z3942⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R Z3259 u123 123),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R u37 Z1913 37),Z3293⟩,⟨⟨Z185,Z4158,Z185,Z185⟩,Z1154,(R u37 Z2278 37),Z3522⟩,⟨Z517,Z1423,(R u114 Z2586 114),Z3829⟩,⟨(R Z694 u16 16),Z1597,(R Z2855 u120 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1014 u28 28),(R u101 Z1986 101),Z3333⟩,⟨Z343,(R u32 Z1193 32),Z2386,Z3608⟩,⟨Z546,(R u21 Z1461 21),(R Z2642 u123 123),Z3882⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z3971⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),Z2044,Z3412⟩,⟨(R u65 Z443 65),Z1282,Z2416,Z3663⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1513 32),(R u114 Z2688 114),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),Z1797,(R u121 Z3138 121),Z3992⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,(R u85 Z1106 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3488⟩,⟨(R u106 Z492 106),Z1358,Z2437,Z3760⟩,⟨(R Z642 u5 5),Z1553,(R u114 Z2798 114),(R Z3928 u36 36)⟩,⟨Z930,(R Z1868 u108 108),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u101 Z1935 101),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R Z270 u5 5),Z4165,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u101 Z2320 101),Z3563⟩,⟨Z521,Z1430,(R (R u114 Z2592 114) u122 122),Z3858⟩,⟨Z709,(R Z1603 u96 96),(R u56 Z2869 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u101 Z1996 101),Z3339⟩,⟨(R Z379 u16 16),(R u56 Z1201 56),Z2390,Z3614⟩,⟨Z551,(R u85 Z1482 85),Z2647,Z3886⟩,⟨Z808,(R u114 (R u106 Z1752 106) 114),(R u58 (R u57 Z2950 57) 58),Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z2052,Z3433⟩,⟨Z455,Z1317,Z2421,Z3670⟩,⟨Z596,Z1517,(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z894,Z1801,Z3158,Z3998⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,(R u85 Z1110 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3501⟩,⟨(R u106 Z498 106),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2469,Z3764⟩,⟨Z648,(R u32 Z1558 32),(R u56 Z2811 56),Z3934⟩,⟨Z944,(R u37 Z1875 37),Z3239,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,(R Z1957 u110 110),Z3319⟩,⟨Z291,(R u85 Z1170 85),Z2333,Z3570⟩,⟨Z531,Z1440,(R (R Z2615 u49 49) u59 59),Z3863⟩,⟨(R Z721 u110 110),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u56 Z2881 56) u64 64),Z3960⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,Z2009,Z3353⟩,⟨Z405,(R (R Z1230 u96 96) u120 120),Z2401,Z3618⟩,⟨Z557,Z1496,(R u56 Z2665 56),Z3898⟩,⟨Z816,(R u114 Z1757 114),Z3096,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u121 (R u106 Z2096 106) 121),Z3439⟩,⟨Z470,Z1328,Z2427,Z3721⟩,⟨Z605,Z1536,(R u101 (R u85 Z2746 85) 101),Z3919⟩,⟨Z920,Z1813,Z3199,Z4004⟩⟩,⟨⟨⟨Z177,Z4139,Z177,Z177⟩,Z1129,(R (R Z2196 u41 41) u59 59),Z3509⟩,⟨(R u106 Z503 106),Z1375,(R (R Z2483 u108 108) u110 110),Z3791⟩,⟨(R Z669 u69 69),(R u32 Z1562 32),(R u56 Z2815 56),Z3939⟩,⟨Z954,(R u101 Z1891 101),Z3251,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1005,(R u37 Z1961 37),Z3325⟩,⟨Z331,(R u32 Z1187 32),(R Z2354 u42 42),Z3578⟩,⟨Z542,(R Z1445 u96 96),Z2630,Z3874⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z3964⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z1041,Z2026,Z3388⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2412,Z3645⟩,⟨Z565,(R u32 Z1504 32),Z2681,Z3902⟩,⟨Z830,Z1785,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨Z147,(R Z4113 u36 36),Z147,Z147⟩,(R u21 Z1083 21),(R u106 Z2152 106),Z3456⟩,⟨(R Z484 u42 42),(R Z1338 u122 122),Z2432,Z3752⟩,⟨(R Z615 u108 108),Z1546,(R u56 Z2769 56),Z3923⟩,⟨(R u114 Z924 114),Z1848,(R (R Z3209 u110 110) u122 122),Z4008⟩⟩,⟨⟨⟨Z181,Z4152,Z181,Z181⟩,(R u21 Z1140 21),(R (R Z2220 u108 108) u123 123),Z3515⟩,⟨Z512,(R Z1391 u123 123),(R u121 (R u114 Z2516 114) 121),Z3817⟩,⟨Z689,Z1591,Z2850,Z3943⟩,⟨Z962,Z1905,(R Z3260 u123 123),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4036,(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,(R u37 Z1914 37),Z3296⟩,⟨⟨Z186,Z4159,Z186,Z186⟩,(R u85 Z1156 85),(R u37 Z2285 37),Z3524⟩,⟨Z518,Z1424,(R (R u114 Z2588 114) u122 122),Z3830⟩,⟨(R Z695 u16 16),Z1598,(R Z2856 u120 120),(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1015 u28 28),(R u101 Z1987 101),Z3335⟩,⟨Z344,(R u56 (R u32 Z1197 32) 56),Z2387,Z3610⟩,⟨Z547,(R (R Z1470 u25 25) u61 61),(R Z2644 u123 123),Z3883⟩,⟨Z804,(R (R (R Z1733 u36 36) u42 42) u50 50),(R u121 Z2944 121),Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z2046,Z3415⟩,⟨(R u65 Z447 65),Z1288,Z2417,Z3665⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1514 32),(R u114 Z2689 114),Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),Z1798,(R u121 Z3143 121),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4130,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1107 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3491⟩,⟨(R u106 Z495 106),(R (R Z1362 u25 25) u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3761⟩,⟨(R Z644 u5 5),(R u32 Z1554 32),Z2799,Z3930⟩,⟨Z936,(R Z1869 u108 108),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,(R u101 Z1937 101),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z284,Z4166,Z284,Z284⟩,(R u85 Z1167 85),(R u101 Z2322 101),Z3564⟩,⟨Z522,Z1434,(R (R u114 Z2593 114) u122 122),Z3860⟩,⟨Z718,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u56 Z2875 56),Z3955⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,(R u101 Z1997 101),Z3341⟩,⟨Z401,(R u56 (R u32 Z1202 32) 56),Z2392,Z3615⟩,⟨Z554,(R u85 Z1487 85),(R u56 Z2652 56),Z3895⟩,⟨Z810,(R u106 Z1753 106),(R u58 (R u57 Z2953 57) 58),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4104 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z2055,Z3434⟩,⟨Z459,Z1322,Z2424,Z3690⟩,⟨Z597,Z1525,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨Z897,Z1808,(R (R Z3182 u61 61) u64 64),Z3999⟩⟩,⟨⟨⟨Z174,Z4135,Z174,Z174⟩,(R u85 Z1111 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3505⟩,⟨Z499,(R (R Z1366 u28 28) u59 59),Z2470,Z3784⟩,⟨Z656,(R u32 Z1559 32),(R u56 Z2812 56),Z3935⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z3240,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,Z988,Z1958,Z3321⟩,⟨(R Z298 u69 69),(R u85 Z1171 85),Z2343,Z3572⟩,⟨Z532,(R Z1441 u96 96),(R (R Z2616 u49 49) u59 59),Z3864⟩,⟨(R Z723 u110 110),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u56 Z2883 56) u64 64),Z3961⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,Z2011,Z3359⟩,⟨Z406,(R (R Z1232 u96 96) u120 120),Z2408,Z3619⟩,⟨Z558,Z1500,(R u114 Z2675 114),Z3899⟩,⟨Z818,(R u114 (R u106 Z1758 106) 114),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z139,(R Z4109 u36 36),Z139,Z139⟩,(R u21 Z1078 21),(R u121 (R u106 Z2100 106) 121),Z3447⟩,⟨Z471,Z1331,Z2428,Z3722⟩,⟨Z612,Z1543,Z2753,Z3920⟩,⟨Z921,Z1814,(R (R Z3205 u110 110) u122 122),Z4005⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,(R u21 Z1130 21),Z2207,Z3510⟩,⟨(R u106 Z504 106),Z1384,(R (R Z2484 u108 108) u110 110),Z3792⟩,⟨(R Z670 u69 69),(R u32 Z1563 32),Z2824,Z3940⟩,⟨Z956,(R u101 Z1894 101),Z3252,Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R Z1010 u28 28),(R u37 Z1969 37),Z3327⟩,⟨Z333,(R u56 Z1189 56),Z2382,Z3579⟩,⟨Z543,(R Z1446 u96 96),Z2636,Z3875⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z3965⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R u56 Z2031 56),Z3395⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),Z2413,Z3649⟩,⟨Z567,Z1506,Z2682,Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1787 u36 36),(R (R Z3104 u108 108) u122 122),Z3989⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,(R u21 Z1084 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3458⟩,⟨Z486,(R Z1339 u122 122),Z2433,Z3756⟩,⟨(R Z616 u108 108),(R Z1547 u96 96),(R Z2778 u50 50),Z3924⟩,⟨(R u114 Z925 114),(R Z1865 u108 108),(R (R Z3210 u110 110) u122 122),Z4011⟩⟩,⟨⟨⟨Z182,Z4153,Z182,Z182⟩,(R u21 Z1142 21),(R (R Z2221 u108 108) u123 123),Z3517⟩,⟨Z513,(R Z1392 u123 123),(R u114 Z2579 114),Z3823⟩,⟨Z690,Z1592,Z2851,Z3944⟩,⟨Z967,(R u37 Z1907 37),(R Z3262 u123 123),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1932 101),Z3302⟩,⟨⟨Z187,Z4160,Z187,Z187⟩,(R u85 Z1157 85),(R u101 Z2316 101),Z3525⟩,⟨Z519,Z1428,(R (R u114 Z2589 114) u122 122),Z3832⟩,⟨(R Z697 u16 16),Z1599,(R u56 Z2862 56),Z3951⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,(R u101 Z1988 101),Z3337⟩,⟨Z372,(R u32 Z1199 32),Z2388,Z3612⟩,⟨Z548,(R u85 Z1475 85),(R Z2645 u123 123),Z3884⟩,⟨Z805,(R u106 Z1749 106),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),Z2048,Z3417⟩,⟨(R u65 Z449 65),Z1305,Z2418,Z3666⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1515 32),Z2693,Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),Z1799,(R u121 Z3144 121),(R Z3994 u36 36)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4131,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1108 85),Z2170,Z3495⟩,⟨Z496,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩,⟨Z645,(R u32 Z1556 32),(R Z2803 u120 120),Z3931⟩,⟨Z941,(R Z1870 u108 108),(R (R Z3236 u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u101 Z1938 101),Z3317⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,(R u85 Z1168 85),(R Z2325 u110 110),Z3566⟩,⟨Z525,Z1435,Z2594,Z3861⟩,⟨(R Z719 u110 110),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2878 56),Z3958⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4079 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1030,(R u101 Z1998 101),Z3351⟩,⟨Z402,Z1214,Z2394,Z3616⟩,⟨Z555,(R u85 Z1490 85),(R u56 Z2654 56),Z3896⟩,⟨Z812,(R u114 Z1754 114),Z3052,Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4105 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2060 u120 120),Z3436⟩,⟨Z460,Z1325,Z2425,Z3716⟩,⟨Z599,Z1532,(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R Z906 u50 50),Z1810,Z3186,Z4000⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R u85 Z1112 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3506⟩,⟨(R u106 Z500 106),Z1369,Z2481,Z3787⟩,⟨(R Z665 u69 69),(R u32 Z1560 32),(R u56 Z2813 56),Z3937⟩,⟨Z946,(R u101 Z1889 101),Z3245,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u37 Z1959 37),Z3322⟩,⟨(R Z322 u5 5),Z1180,Z2344,Z3575⟩,⟨Z539,(R Z1442 u96 96),(R (R Z2618 u49 49) u59 59),Z3866⟩,⟨Z724,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u56 Z2884 56) u64 64),Z3962⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R u56 Z2019 56),Z3372⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),Z2409,Z3620⟩,⟨Z560,(R u32 Z1501 32),(R u114 Z2676 114),Z3900⟩,⟨Z821,Z1765,(R (R Z3100 u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨Z141,(R Z4111 u36 36),Z141,Z141⟩,(R u21 Z1080 21),(R u121 Z2102 121),Z3449⟩,⟨Z473,(R Z1336 u122 122),Z2429,Z3724⟩,⟨(R Z613 u108 108),Z1544,(R u56 Z2767 56),Z3921⟩,⟨(R u114 Z922 114),Z1817,(R Z3206 u122 122),Z4006⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,(R u21 Z1131 21),(R (R Z2217 u108 108) u123 123),Z3512⟩,⟨(R u106 Z505 106),(R Z1389 u123 123),(R Z2486 u108 108),Z3810⟩,⟨Z671,Z1572,Z2832,Z3941⟩,⟨Z957,(R u101 Z1895 101),(R Z3258 u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4053 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1011 u28 28),(R u37 Z1972 37),Z3328⟩,⟨Z334,(R u32 Z1190 32),Z2383,Z3593⟩,⟨Z544,(R u21 Z1449 21),Z2639,Z3880⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z3967⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2033 u36 36),Z3399⟩,⟨(R u65 Z440 65),(R u121 Z1277 121),Z2414,Z3651⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1511 32),Z2683,Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1788 u36 36),(R u121 Z3132 121),Z3990⟩⟩,⟨⟨⟨Z152,Z4126,Z152,Z152⟩,(R u21 Z1085 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3465⟩,⟨Z488,(R Z1340 u122 122),Z2434,Z3758⟩,⟨(R Z617 u108 108),(R Z1548 u96 96),(R u114 Z2796 114),Z3926⟩,⟨(R u114 Z927 114),(R Z1866 u108 108),Z3211,Z4012⟩⟩,⟨⟨⟨Z183,Z4156,Z183,Z183⟩,(R u21 Z1143 21),(R Z2222 u123 123),Z3519⟩,⟨Z515,(R Z1393 u123 123),(R u114 Z2580 114),Z3824⟩,⟨Z691,Z1595,Z2852,Z3945⟩,⟨Z968,(R u37 Z1908 37),(R Z3263 u123 123),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

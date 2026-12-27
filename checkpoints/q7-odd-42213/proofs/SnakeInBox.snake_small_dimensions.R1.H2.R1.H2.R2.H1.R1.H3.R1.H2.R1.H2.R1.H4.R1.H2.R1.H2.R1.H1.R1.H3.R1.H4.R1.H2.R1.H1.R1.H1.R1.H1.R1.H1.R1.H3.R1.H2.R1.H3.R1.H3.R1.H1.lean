import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 15101206735) (lf 3326229)) (node (lf 87420906365063) (lf 12953460911) (lf 15101305051) (lf 3375457)) (node (lf 84022336846697872777953286) (lf 9224227824150620029082) (lf 1108016365720846534) (lf 138548666662936)) (node (lf 2080612369) (lf 1728707) (lf 16712130791) (lf 16644374568))) (node (node (lf 9463472261) (lf 483375) (lf 14564352197) (lf 3326247)) (node (lf 1812127763) (lf 3557187603) (lf 1826911) (lf 3391859)) (node (lf 118209782210711) (lf 139100906021021) (lf 1941739) (lf 10603487262)) (node (lf 6510092313) (lf 963883583311200390) (lf 16980599003) (lf 117659958689846))) (node (node (lf 11208351879) (lf 15906250925) (lf 119311441649815) (lf 3424567)) (node (lf 29139004465157) (lf 103915996881045) (lf 122609976598687) (lf 83572547584016)) (node (lf 102815008792731) (lf 35738356211743) (lf 7449927759) (lf 12080930868)) (node (lf 55528894341157) (lf 7315529805) (lf 210014908956734) (lf 14362001475))) (node (node (lf 92918464454789) (lf 12819243183) (lf 136904298930329) (lf 3424585)) (node (lf 12147990677) (lf 1107989974220161190) (lf 1153045214430691536) (lf 86871619387416)) (node (lf 990895282651873420) (lf 864796144299262110) (lf 140753327751344) (lf 1925155)) (node (lf 30239724216359) (lf 7449862223) (lf 3195139) (lf 15772336214)))) (node (node (node (lf 1597573) (lf 26940786663461) (lf 123709085556881) (lf 3408153)) (node (lf 96217938911367) (lf 11879686313) (lf 14832853149) (lf 3514795)) (node (lf 118207768879251) (lf 35738221977645) (lf 1108016365720617126) (lf 92369446043676)) (node (lf 6509813785) (lf 13758931077) (lf 16577781943) (lf 12080144436))) (node (node (lf 11074117765) (lf 1925293) (lf 14564237461) (lf 3244331)) (node (lf 10403094675) (lf 12550840499) (lf 6510338127) (lf 3375485)) (node (lf 1261021641035644936) (lf 106115557073053) (lf 1941613) (lf 100066161770526)) (node (lf 303139) (lf 12175328519692063703106) (lf 2072701) (lf 16644489270))) (node (node (lf 13356032135) (lf 12684992653) (lf 9076770979996205891734) (lf 3391803)) (node (lf 10268876947) (lf 846776247694688404) (lf 1008928926440472734) (lf 10939924496)) (node (lf 120407194820755) (lf 4228341815) (lf 16040911023) (lf 12886237248)) (node (lf 95119098552453) (lf 14027432133) (lf 141304224751841) (lf 15301640259))) (node (node (lf 756683911430455428) (lf 12819226767) (lf 104576584825608357357961242) (lf 3260747)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 130307497435301) (lf 98966247473176)) (node (lf 87421577519247) (lf 106115691421873) (lf 1666398938913718322) (lf 16912449571)) (node (lf 56628540137479) (lf 14027448463) (lf 3260675) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 792726454291169416) (lf 1728595) (lf 3244315)) (node (lf 927837190414786694) (lf 106114751733905) (lf 139103322218701) (lf 3178861)) (node (lf 100615582834823) (lf 68723570810925) (lf 843817) (lf 13087506460)) (node (lf 1946361873) (lf 5839118407) (lf 140754200477912) (lf 125356405981236))) (node (node (lf 13221798021) (lf 1532067) (lf 120960373522580) (lf 3211569)) (node (lf 12013723795) (lf 1482805) (lf 6376054863) (lf 3506557)) (node (lf 118757524684948) (lf 139100905971885) (lf 15906676909) (lf 123155906297886)) (node (lf 1351843) (lf 1925325) (lf 14020088513050138345532) (lf 117660629778496))) (node (node (lf 1677795333) (lf 3288719399) (lf 16711885015) (lf 3326271)) (node (lf 86321931657349) (lf 1396149973036711958) (lf 6510321745) (lf 117657408552976)) (node (lf 1286173) (lf 106115691405495) (lf 16040960209) (lf 14362001443)) (node (lf 125905424130181) (lf 14832738501) (lf 141304224555201) (lf 1925187))) (node (node (lf 112709673787525) (lf 1450033) (lf 16846151899) (lf 3408215)) (node (lf 30238247673863) (lf 12819341499) (lf 1062975421309026468) (lf 13087473688)) (node (lf 122608365592727) (lf 1153027620231151792) (lf 2023603) (lf 105564391079976)) (node (lf 127005338443943) (lf 16040845519) (lf 3416479) (lf 138553498501216)))) (node (node (node (lf 1409359877) (lf 96768366002312) (lf 1794259) (lf 3178789)) (node (lf 936845489248256140) (lf 7084346957107568115856) (lf 14832738461) (lf 3285391)) (node (lf 118208171532435) (lf 106115557187741) (lf 893035) (lf 126454307012636)) (node (lf 6509797393) (lf 127008023109831) (lf 1024123) (lf 138550545711156))) (node (node (lf 9597689991) (lf 4094009381) (lf 1540282755446358086) (lf 3506485)) (node (lf 29138736029715) (lf 1387137825643986964) (lf 123710025162959) (lf 3408255)) (node (lf 1269787) (lf 9298023808194401632412) (lf 139104127590573) (lf 138549069316126)) (node (lf 1351717) (lf 1794243) (lf 1139548160517701820) (lf 12885778496))) (node (node (lf 84122371432583) (lf 7449468967) (lf 136903762043033) (lf 3506497)) (node (lf 10268876933) (lf 105015642841255) (lf 1013431976714764496) (lf 15771762704)) (node (lf 121508719730829) (lf 106115691307167) (lf 140753462198448) (lf 15301640227)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 17248821441) (lf 16913031292))) (node (node (lf 112710479093893) (lf 106114751783081) (lf 68725987057755) (lf 3440987)) (node (lf 47832446984211) (lf 12819325083) (lf 61029808365607) (lf 126454038577176)) (node (lf 999903581552459918) (lf 680003) (lf 1859795) (lf 123156577386536)) (node (lf 100617059360903) (lf 1712209) (lf 3383707) (lf 16644882534))))) (node (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 123709085573265) (lf 3211543)) (node (lf 96216999387271) (lf 11879702673) (lf 139103322218715) (lf 3408225)) (node (lf 84023517438318590189256710) (lf 1548349) (lf 1108016365720846502) (lf 86871887822876)) (node (lf 4362330141) (lf 1859779) (lf 16712130775) (lf 138549740404776))) (node (node (lf 10000343173) (lf 10994736881380318609442) (lf 14161584277) (lf 3457321)) (node (lf 5570224147) (lf 3959873587) (lf 53332690034775) (lf 3449251)) (node (lf 7896026205551422750854) (lf 106115557138605) (lf 1958123) (lf 10940039198)) (node (lf 6510092305) (lf 1035941177349128326) (lf 16980598971) (lf 123157516910646))) (node (node (lf 13355835527) (lf 12684992677) (lf 9076798002144061571270) (lf 3473719)) (node (lf 10182728842672787832836) (lf 103366241173668) (lf 1008928926708973774) (lf 85771570872336)) (node (lf 120407194837147) (lf 4362592311) (lf 7449927727) (lf 12214255651)) (node (lf 55528894275589) (lf 6241755205) (lf 210014103650366) (lf 14362894422))) (node (node (lf 92919001325701) (lf 12819226791) (lf 1117015867454570648) (lf 3162443)) (node (lf 12147925125) (lf 1107989974220161174) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 990895282651824268) (lf 860289795624386718) (lf 1007699) (lf 1925283)) (node (lf 30239321546759) (lf 14027448519) (lf 3219847) (lf 16644751446)))) (node (node (node (lf 1204359) (lf 10920688686960707141640) (lf 14027432081) (lf 3490073)) (node (lf 113810124955783) (lf 106114751766673) (lf 15101305037) (lf 3539297)) (node (lf 87421443301511) (lf 35738221977629) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 4362330129) (lf 15369543813) (lf 16577650871) (lf 13087703092))) (node (node (lf 13221601413) (lf 1433763) (lf 120960776290500) (lf 3260715)) (node (lf 12013707411) (lf 12148170899) (lf 6510338079) (lf 3391869)) (node (lf 119307280507017) (lf 139101174472877) (lf 13429720636300764741676) (lf 105563719991326)) (node (lf 319523) (lf 1695949) (lf 1711436586065690716) (lf 138550679928886))) (node (node (lf 1122313) (lf 15906349229) (lf 9076798002144061472918) (lf 3522875)) (node (lf 99516339626131) (lf 103366241058964) (lf 1004422578034032798) (lf 92368640737296)) (node (lf 981886983952629915) (lf 4228309039) (lf 16040714415) (lf 1597475)) (node (lf 125905692598437) (lf 14832771277) (lf 141304224751809) (lf 15302418532))) (node (node (lf 756688309476966532) (lf 16040583343) (lf 14967087323) (lf 3293515)) (node (lf 47830433718291) (lf 4228358203) (lf 129757741859012) (lf 100065759117336)) (node (lf 105014032031895) (lf 141300197728433) (lf 2056439) (lf 16912769148)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 3293443) (lf 15033262176)))) (node (node (node (lf 1597587) (lf 96768366002340) (lf 6107619411) (lf 3326235)) (node (lf 927837191354310790) (lf 12953460905) (lf 123709890863261) (lf 3309933)) (node (lf 118207768879239) (lf 68723570810909) (lf 827433) (lf 117658213859356)) (node (lf 4362313753) (lf 6912925767) (lf 16712122584) (lf 126455917625396))) (node (node (lf 1105927) (lf 1053944579064430754) (lf 120960776175764) (lf 3375413)) (node (lf 14161207443) (lf 11363464594523139899412) (lf 6376054815) (lf 3539325)) (node (lf 972861642219094152) (lf 139100905971869) (lf 16980484301) (lf 125354929586206)) (node (lf 1368227) (lf 1695939) (lf 1153060609606910172) (lf 123158187999296))) (node (node (lf 2751537157) (lf 4228259887) (lf 14564384921) (lf 3350935)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 1585320401457348688) (lf 123154966773776)) (node (lf 6241361941) (lf 106115691405471) (lf 17248936113) (lf 14362632278)) (node (lf 99517413499013) (lf 15906480325) (lf 17249018081) (lf 2031683))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 14967070875) (lf 3424599)) (node (lf 47830433718279) (lf 12685107379) (lf 129757741613220) (lf 117657945423896)) (node (lf 855771350710796430) (lf 140750441922736) (lf 2056419) (lf 11274838056)) (node (lf 100616656707719) (lf 14966972559) (lf 3449251) (lf 126459138850916)))) (node (node (node (lf 2483101701) (lf 96768365985928) (lf 1728659) (lf 3309861)) (node (lf 936845489248256136) (lf 1466419) (lf 16980353181) (lf 3309935)) (node (lf 118209782145171) (lf 139101174472891) (lf 909419) (lf 15771861020)) (node (lf 6510092317) (lf 118211393151111) (lf 8389615675) (lf 105565330604086))) (node (node (lf 10134560903) (lf 7315234853) (lf 1540282755446358038) (lf 3522869)) (node (lf 29139004465171) (lf 11363464594523139899412) (lf 123710025162911) (lf 3441023)) (node (lf 10404368998033204142098) (lf 9298010295745849426076) (lf 139104127393965) (lf 11274616867)) (node (lf 29140078370853) (lf 1925339) (lf 1153060608667254972) (lf 15772155968))) (node (node (lf 92918464454791) (lf 7449600047) (lf 16711950553) (lf 3522881)) (node (lf 12147957909) (lf 105015642841239) (lf 1153045214564942040) (lf 16644177936)) (node (lf 846763051944411276) (lf 105015911309471) (lf 130857723101360) (lf 15302156388)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 1157563659344150720) (lf 123159664394326))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 68725987057741) (lf 3490139)) (node (lf 47830836371463) (lf 16845889723) (lf 61029808136231) (lf 10201423896)) (node (lf 999903581552427150) (lf 811075) (lf 1859763) (lf 125355600674856)) (node (lf 127005875364007) (lf 6510223439) (lf 3490067) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 16913465468) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 14027448465) (lf 3277079)) (node (lf 96217938927759) (lf 106114751766697) (lf 123709890977949) (lf 3440993)) (node (lf 87421443301523) (lf 35738222026805) (lf 1071983720075411622) (lf 10469269532)) (node (lf 6509813789) (lf 1613893) (lf 16712130743) (lf 100067638165556))) (node (node (lf 11074084997) (lf 1433773) (lf 14832836805) (lf 3162411)) (node (lf 82814444134824463330082835) (lf 3691405331) (lf 6510338135) (lf 3187075)) (node (lf 1253401) (lf 106115557138589) (lf 1925347) (lf 92369580261406)) (node (lf 10625612833327407104016) (lf 1035945575395639430) (lf 16846119099) (lf 126456051843126))) (node (node (lf 11208417415) (lf 11611185293) (lf 8191327264458147414166) (lf 3506487)) (node (lf 86321931657363) (lf 103366241173652) (lf 1008928926708973726) (lf 86871082516496)) (node (lf 120407060603027) (lf 4362592303) (lf 13503516619794991923246) (lf 12215148598)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 1720442135247568958) (lf 15033172035))) (node (node (lf 92919001391241) (lf 11745419407) (lf 1794139) (lf 3195211)) (node (lf 6641530511650192507012) (lf 1107986125593821334) (lf 15504023779) (lf 10939990040)) (node (lf 1302559) (lf 1581121) (lf 1007667) (lf 2031651)) (node (lf 56628540153895) (lf 14966989007) (lf 3227907) (lf 138552827412566)))) (node (node (node (lf 1335431) (lf 92919941079177) (lf 15101206673) (lf 3522841)) (node (lf 113811198828687) (lf 12953460909) (lf 16980386013) (lf 3309923)) (node (lf 100615985504407) (lf 68723839311925) (lf 843877) (lf 100066027552796)) (node (lf 6509813777) (lf 1026932878448541828) (lf 140754200477912) (lf 117659824472116))) (node (node (lf 11074183301) (lf 1532079) (lf 120960776290452) (lf 3309867)) (node (lf 14161191059) (lf 12550856883) (lf 6376087639) (lf 3416479)) (node (lf 84122707067016) (lf 139101174472861) (lf 16980484325) (lf 13087522846)) (node (lf 417827) (lf 1679555) (lf 1711436586065690684) (lf 12885450816))) (node (node (lf 1677795335) (lf 15906218125) (lf 9076798001593970114710) (lf 3277117)) (node (lf 10537312403) (lf 1499191) (lf 1843297) (lf 105562780467216)) (node (lf 981886983818403986) (lf 4228309023) (lf 1076488969238724782) (lf 1335363)) (node (lf 99517145063557) (lf 15906513101) (lf 17249050849) (lf 15435874371))) (node (node (lf 86321394720901) (lf 16040452239) (lf 16846135515) (lf 3342667)) (node (lf 30238650343447) (lf 4228341787) (lf 129757741858980) (lf 105563317338136)) (node (lf 122606218076311) (lf 106115624304816) (lf 2023651) (lf 98967321215016)) (node (lf 100617059377319) (lf 16040714439) (lf 3326211) (lf 15772418144)))) (node (node (node (lf 873787397950718084) (lf 792726454291169416) (lf 5839151123) (lf 3490079)) (node (lf 792713258540826760) (lf 11879653521) (lf 139103322218653) (lf 3211631)) (node (lf 118209782161559) (lf 95509714830349899919622172) (lf 197918938923048) (lf 123155772080156)) (node (lf 6509797401) (lf 5839052807) (lf 17181909208) (lf 15772057652))) (node (node (lf 2617434119) (lf 1417261) (lf 1761367) (lf 3391797)) (node (lf 7748434236364146507923) (lf 1387141674136125476) (lf 123710025195735) (lf 3359103)) (node (lf 118757524684936) (lf 139100905906333) (lf 16980484269) (lf 126454441230366)) (node (lf 1466531) (lf 1794255) (lf 1153060609606910140) (lf 125357211287616))) (node (node (lf 1677860873) (lf 7449485359) (lf 136904298930391) (lf 3375425)) (node (lf 10537345173) (lf 1396149973036613654) (lf 141302345490649) (lf 125353990062096)) (node (lf 103914386186381) (lf 106115691372719) (lf 17248919729) (lf 15033172003)) (node (lf 125906229502117) (lf 13758931085) (lf 17249018049) (lf 2031811))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 9224371956933029675162) (lf 3490135)) (node (lf 47832447000599) (lf 12685107355) (lf 1892455) (lf 123155503644696)) (node (lf 999886538786652302) (lf 140750441906352) (lf 2056403) (lf 13087604776)) (node (lf 127005875314855) (lf 16040714383) (lf 3514795) (lf 16644866148)))) (node (node (node (lf 2483200005) (lf 385069) (lf 14698602707) (lf 3211559)) (node (lf 936845489248239752) (lf 3691421747) (lf 139103053652125) (lf 3342703)) (node (lf 100615985488007) (lf 103916399665309) (lf 876643) (lf 16644276252)) (node (lf 4362280977) (lf 127007486173319) (lf 1007707) (lf 12214362166))) (node (node (lf 11208302727) (lf 11879686309) (lf 1540278906820018198) (lf 3359031)) (node (lf 29139004497941) (lf 1387141674136010772) (lf 123710025097375) (lf 3506559)) (node (lf 10404369013426366930962) (lf 1564735) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 210014909087838) (lf 16644571200))) (node (node (lf 92919001325703) (lf 7449468943) (lf 15101272217) (lf 3547567)) (node (lf 99516339626117) (lf 105015642742935) (lf 1153045214564942032) (lf 138548129792016)) (node (lf 990878240020267148) (lf 105015642808479) (lf 1153052362329948336) (lf 15435874339)) (node (lf 8412526040113556504708) (lf 1695823) (lf 3162371) (lf 125358687682646))) (node (node (lf 918828891648401540) (lf 11879702697) (lf 68725987057693) (lf 3178845)) (node (lf 47832447049751) (lf 12550824091) (lf 127008828350631) (lf 15771828248)) (node (lf 8191210140077751713934) (lf 1614019) (lf 1728691) (lf 126455112319016)) (node (lf 127005338427527) (lf 6510223437) (lf 3178773) (lf 2031723))))) (node (node (node (node (lf 1335429) (lf 1384489) (lf 15101206733) (lf 3375385)) (node (lf 113810124972175) (lf 97318390276241) (lf 16980353243) (lf 3490145)) (node (lf 100615582834835) (lf 68723570860085) (lf 1108012517094375590) (lf 10940022812)) (node (lf 4362330137) (lf 15369609413) (lf 16577781975) (lf 105565196386356))) (node (node (lf 13221568645) (lf 1532077) (lf 14832836757) (lf 3195179)) (node (lf 10134659219) (lf 12282405043) (lf 53332690001951) (lf 3219847)) (node (lf 1677910037) (lf 139101174472885) (lf 2056427) (lf 98966650126366)) (node (lf 1335331) (lf 1477224662940811272) (lf 1135045110511911098) (lf 15772074038))) (node (node (lf 13355901063) (lf 15906218149) (lf 9076798002144061571222) (lf 3522871)) (node (lf 99516071190675) (lf 99517749035156) (lf 1008928926708908190) (lf 9663963152)) (node (lf 120409073885339) (lf 4362592287) (lf 16040911055) (lf 12885426211)) (node (lf 99517413531813) (lf 7315628109) (lf 17249050873) (lf 15033983072))) (node (node (lf 684626317392527492) (lf 16040452263) (lf 6376104027) (lf 3244363)) (node (lf 1237015) (lf 1107989974220062870) (lf 1876069) (lf 92369177608216)) (node (lf 86441664369572064459407374) (lf 1441187619047702576) (lf 679987) (lf 2031779)) (node (lf 56628540203047) (lf 16040730831) (lf 3252619) (lf 125359358771296)))) (node (node (node (lf 1597575) (lf 97318121808009) (lf 1008921229322190992) (lf 3195163)) (node (lf 783713206245908614) (lf 11879686289) (lf 15101304989) (lf 3342697)) (node (lf 118208171548823) (lf 68723839311901) (lf 6913040425) (lf 105563585773596)) (node (lf 6510092319) (lf 1630279) (lf 17181909238) (lf 123157382692916))) (node (node (lf 13221666949) (lf 1925295) (lf 118761350267028) (lf 3326251)) (node (lf 10403111059) (lf 12282388627) (lf 52232909938719) (lf 3441021)) (node (lf 972861642219094152) (lf 103915996946589) (lf 15906676941) (lf 117658348077086)) (node (lf 811043) (lf 1794253) (lf 1711436586065559612) (lf 13087801408))) (node (node (lf 2751537159) (lf 1433647) (lf 15101272279) (lf 3211583)) (node (lf 12147925139) (lf 1396149973036711974) (lf 6510338141) (lf 13087408144)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 17248936173) (lf 1597603)) (node (lf 125906229469349) (lf 14027432077) (lf 17249050817) (lf 15436636262))) (node (node (lf 95117487743109) (lf 8781505959783715618958) (lf 14832853147) (lf 3359063)) (node (lf 47830836387863) (lf 94905178124558541550665754) (lf 125909249589412) (lf 10201096216)) (node (lf 122606218043535) (lf 140750441922748) (lf 2023635) (lf 100066832859176)) (node (lf 96218610196615) (lf 13893165199) (lf 3350935) (lf 16644833376)))) (node (node (node (lf 1089541) (lf 92919873962120) (lf 1761491) (lf 3293473)) (node (lf 936828446616682632) (lf 12953460881) (lf 16980353229) (lf 3244399)) (node (lf 100615985488019) (lf 106115557187765) (lf 1925227) (lf 125354795368476)) (node (lf 4362313745) (lf 56630687883271) (lf 2056315) (lf 16644472884))) (node (node (lf 4765048839) (lf 3288703013) (lf 47834326425623) (lf 3424565)) (node (lf 1220629) (lf 1387141674136125460) (lf 123710025195679) (lf 3383707)) (node (lf 118757524668552) (lf 9298023808194401697964) (lf 139104127590605) (lf 16644292638)) (node (lf 1859747) (lf 1925327) (lf 1153060609606779068) (lf 126456722931776))) (node (node (lf 2751668233) (lf 4228243495) (lf 123709622509721) (lf 3408193)) (node (lf 99516071190661) (lf 11437260579116744491030) (lf 9445746397716005191888) (lf 126453501706256)) (node (lf 121506572230797) (lf 106115691372703) (lf 140753462198480) (lf 15033720928)) (node (lf 125906229436549) (lf 15906611405) (lf 141303956119745) (lf 16912449603))) (node (node (lf 95118293049477) (lf 11215841098488869093392) (lf 1810525) (lf 3539287)) (node (lf 47830836371475) (lf 16845873339) (lf 7449927779) (lf 125354526933016)) (node (lf 999903581552459926) (lf 581699) (lf 2056371) (lf 117659019165736)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 3547567) (lf 15772467302)))) (node (node (node (lf 4630683653) (lf 483373) (lf 14430134419) (lf 3309863)) (node (lf 1543675923) (lf 3959857203) (lf 9298167940976811278492) (lf 3482023)) (node (lf 118208171532423) (lf 139100906021045) (lf 1007723) (lf 138548935098396)) (node (lf 6509764625) (lf 127008023044231) (lf 1007675) (lf 13087719478))) (node (node (lf 13355786375) (lf 12685025453) (lf 1540282755446259734) (lf 3408183)) (node (lf 29138736029701) (lf 103915996995749) (lf 122610245099679) (lf 3539327)) (node (lf 87421711769747) (lf 4362592315) (lf 1957999) (lf 12080021539)) (node (lf 55528894308389) (lf 6241787981) (lf 210014909087806) (lf 138551351017536))) (node (node (lf 84122371432581) (lf 11879702695) (lf 16711884953) (lf 3375433)) (node (lf 10537312389) (lf 855784546461073558) (lf 1153045214564909264) (lf 85772107743256)) (node (lf 990895282651873428) (lf 864796144299327662) (lf 140753461969072) (lf 15436374118)) (node (lf 1368103) (lf 7449731143) (lf 3187075) (lf 126458199326806))) (node (node (lf 918828892453707908) (lf 106114751783057) (lf 12839366271999406604316) (lf 3318163)) (node (lf 47832446984199) (lf 16845856923) (lf 131407143297191) (lf 16644243480)) (node (lf 2080612377) (lf 1630403) (lf 1126035161941164210) (lf 15771959336)) (node (lf 127005875298439) (lf 6510223377) (lf 3277077) (lf 2031851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2403c3930871 0xb9a404c0f901fe 0xb2a16fc2df0ae2 0xb9e06e81d3065e) (w 0xb2a405c2a705c5 0x1702406c0dd039a 0x20461a6880f8b32 0x1f2409c5630b81)) (q (w 0x1adc337481587aa 0x206635b863c902f 0x1aaa408c4ab1021 0x1a0e341881b8d5a) (w 0x88c1a581e1059d 0x179c30c8629038a 0x42ee85e50bbe 0x15c42bd85028c33))) (q (q (w 0x14b4017838c903b 0x16842d9842b085a 0xbd40a7481f8832 0xb420a7c15d02c6) (w 0x1aec32285c10aca 0x19cc33a85f30bea 0x1b6c13a87809043 0x10ea13ac05900ba)) (q (w 0x33400a48238ace 0x2096215842d005e 0x16cc413c5750859 0x3f414e82d09053) (w 0x20b635b86b49057 0x16bc2e0882f8d52 0x20ce2cc84b31063 0x1116222856f0895)))) (q (q (q (w 0x16ca225c0bd056d 0xd6411948358ad6 0x36c216435386a6 0x20e63568656906f) (w 0x1a0241dc6a70cc9 0x18da35bc6b50d6e 0x206431946378d46 0x20fe29684ea907b)) (q (w 0x18d2343c6890d0d 0x16642de48399072 0x210e25d84469083 0x16fa422c5630b79) (w 0x160c2c948478b32 0x212e1a185c09093 0x1a9c307484d8b32 0x213e0e382328c1f))) (q (q (w 0xb12428c0db0e15 0xa1411948538ae2 0x215e149837490ab 0x164a159c29d0565) (w 0x14b42dd48598b0a 0x18b433f866a90b7 0x164242ec2230752 0x16142c8485f8b06)) (q (w 0x218e15582c490c3 0x33c00a4865819e 0x21a619e82e290cf 0x18ba435c3270b6d) (w 0x10b2317c2230bde 0x204c21c486d882e 0x21c619985b690df 0x2142439c5a30465))))) (q (q (q (q (w 0x126c216485181aa 0x122424c83bc90eb 0x21e615382c490ef 0x18d243dc23d0465) (w 0x1f5400a487d8d5a 0x14cc2dd47d58ece 0x7b416f487f893a 0x220e2e485949103)) (q (w 0x155a442c4bb0889 0x15f417248878a5a 0x15942e048898ade 0x223624884d69117) (w 0x10ea316c62d0445 0x1cb400a488f9026 0x162c17247238e46 0x1cb60d981b50e8a))) (q (q (w 0xdd2448c2930431 0x18dc3574893865a 0xc4c2d782b70c6f 0x2092357c0bd08fa) (w 0x1664357482590ee 0x21de31b85ae8d5f 0x16ba433c0e310cd 0x16642d7489588fa)) (q (w 0x226629e855a912f 0x16bc16788190d51 0x20c244dc5990686 0xd0c16748318b32) (w 0xad431985f90c7a 0x98c12f836c8c7b 0x227e0688136913b 0xfac450c4730985)))) (q (q (q (w 0x15fa451c17b02e6 0x21dc15a48a58b4a 0x229e2cc831308fa 0x1b82454c4a50871) (w 0x20ec34a48ab831e 0x209241dc5450752 0x6cc1bf83a1082e 0x19d443748258092)) (q (w 0x19142f985f50d76 0xd0c25282cf0c82 0x21be35186728beb 0x212c21c88ad8d76) (w 0x12942fa85650ace 0x212e2c085928beb 0x1902457c6a30cc1 0xb3c320c6bb0d46))) (q (q (w 0x169c2bf46a38b82 0x22ce19882329163 0x7d445ac5f50dd5 0xc7e18f88b2916f) (w 0x104c234813902f1 0x178c33283a908f2 0xd142a286e10d2a 0x203c2de833d068e)) (q (w 0x1bbc37d86790d76 0x151233cc599094a 0x166440785bd068a 0xb641ad88b09167) (w 0x1bac07d86e102f6 0x1b8c37e88090002 0x16b216cc0e70dde 0x1aa42d548098a52)))))) (q (q (q (q (q (w 0x1ad41e183c50bf2 0x1a5433388b30752 0x17842f285e30bce 0x104420980a305b2) (w 0x1c042cc86ef0df6 0x19e41e184d2878b 0x19cc2fc85f30d02 0x26a1e1c4a50cde)) (q (w 0x1b041e2801700d6 0x10e421f85550346 0xe3c1c283c309d6 0x1bdc38084a50092) (w 0x134a1e1c6e70a26 0x1294342867908f6 0x180c0c78100878b 0x40600085e10bc6))) (q (q (w 0x17d408080a30871 0xe9c21f804f00a6 0xf142f986610ce6 0x1b8c0ef838f0786) (w 0x1b9c38084a50dde 0xb8c17d85a6809f 0x5445a82af0afe 0x179c2f282d9002e)) (q (w 0x105407383a90cce 0x10e421f84110826 0xff433c85f30ce6 0x77c0d9838f009e) (w 0xed437786fb0dfa 0xfac1f183ef07ba 0x1294024837f0742 0x1bb445b87010de6)))) (q (q (q (w 0x77c27a85d50b8e 0x212c22886f30b1e 0x13e2c0838f09fa 0xb1a051c6830b5d) (w 0xa7415a4101909e 0xf0e15382c685b3 0xb3a1e2c2a90465 0xcd41194411853a)) (q (w 0xbe41af43218642 0x17b22f1c17b02ea 0xaac05a45ed8bde 0x13b42aa821a8bdf) (w 0x90c11945f3839e 0x202c16382c506b6 0x32c00a45f9854e 0x198634384d28c07))) (q (q (w 0x2044255866f8d7a 0x19d634486748ce7 0x32c43146798c8a 0x1a1615682328d07) (w 0x1bda35ac3430821 0x16042c7484f8a26 0x22c61a8836e90c7 0xdc2459c5130dcd)) (q (w 0x11442c648b58606 0x22e633c843e916f 0x10fc45dc67905a5 0x129445ec0f5053a) (w 0x624451872a917f 0x17dc30648c1899a 0xdcc19483528c1b 0x179400048c386ea))))) (q (q (q (q (w 0x144c3da45e58bce 0x103e20785568bcf 0x1cba462c14102ed 0x2292463c4a50956) (w 0x14a42ad48a5883a 0x7ec34282e29193 0xa9c16146858366 0x191e2fb86469197)) (q (w 0x2034466c2ab0029 0x7c4119480d858a 0x23460a08160919f 0x232a2fbc5f70c75) (w 0x18a4111463b83aa 0x199e33383a88c53 0x8ca469c3170465 0x203446ac32f063a))) (q (q (w 0xb140e688cc901b 0xbdc08048cd8596 0x11d2080c5270aee 0x1ab430448d78286) (w 0x90c16248d98c6a 0x23762e3858e91b7 0x13b246fc5cb0b1d 0x65438745398a72)) (q (w 0x2471c1a111c3 0x180a2eec5df0bba 0x235446582c5005a 0x1a7c31145df854e) (w 0x6cc0fd85de8c07 0x6cc40682008bbf 0x1a7e15683008c47 0x10b2406c37f0741)))) (q (q (q (w 0x1ec2472c0b708ee 0x22fe3cd8787117e 0x52473c5c710c5 0x15f41558431004e) (w 0x71c11f82c70436 0x52474c867119a 0xb1c2bf81cd0836 0x127c47483c510ce)) (q (w 0xeac1da83b70c46 0x164c08084510742 0x16040fa81f1119a 0x6cc024886709fa) (w 0xe2c277410186fe 0xaac00a8899078b 0xf8c1d58867058e 0x2262311c37f0742))) (q (q (w 0x106c44cc01503ae 0xe841f183ab0afe 0x97c31182bf06fe 0x13f44738225045e) (w 0x16040d9804909fe 0x188e2b3843c89fb 0x8b447385a709f9 0x8bc1bf83a1076a)) (q (w 0x11442c944fd8092 0x13f62c084fd0b4f 0x2262466c5810b4d 0x13fc16282cb0556) (w 0x89447381b310ce 0xf8c1d584fd04be 0x8bc1bf88cd0742 0xc5c47144fd8092))))))) (q (q (q (q (q (q (w 0xe841db85df0466 0x164c162824308a2 0x13f410082a70786 0x16041bf88670202) (w 0x13c02481b3099a 0x124406410191ce 0x13f609f815e8743 0x23342ea81a1117d)) (q (w 0x40402781df071e 0x177e03980988203 0x1aac15b85650b5d 0x20922f8c5f10c6a) (w 0x26231ac3a108a2 0x5403b86ab851e 0x5d41ad813f0466 0x1240d9837f1182))) (q (q (w 0x62439588e30f76 0x8ca03bc19f0d9a 0x540a0806d0d56 0x1dc16e811702f2) (w 0x18d41f783e307d6 0x67c471872b0d9a 0x1240d9837f0312 0x1eec08081fb009e)) (q (w 0x1de2c085a70baa 0x10ca080c5d50f7d 0x144c3ee42dd8716 0x209609f80b48c6b) (w 0x6840274867819a 0x7d43b8404f80ee 0x13c2c740778f36 0x16642d8404f8b02)))) (q (q (q (w 0x226622f85928b63 0x17c04b48bf8b02 0x116622c85929183 0x57a027c8bf009d) (w 0x105c22348e98286 0xbfc17e857e91d7 0xbfe1fe84d285fb 0xcda460c06d1181)) (q (w 0x99404842f585ea 0x234e19188d28123 0xada476c45f0b19 0x11842c9483d907a) (w 0x23c620b842e91df 0x23ce25983470b81 0x10fa47ac10d05c5 0x234a47bc3930966))) (q (q (w 0x23e61b9836f04fe 0x26a42fc45510bd 0x116c2c848fb810a 0x23fe2e9858e91fb) (w 0x89c1b049018b02 0x13942834903844a 0x1cc0b149058b02 0x242625c8442920f)) (q (w 0x242e20e84b50885 0xc6618c83290465 0x89c15481db0585 0x11c02482e4921b) (w 0x24462728502921f 0x35c09b8025058d 0xdd41aa83189227 0xc64458491586e6))))) (q (q (q (q (w 0x245414682810466 0xdd414683529163 0x100426f491586de 0x100425c84de922f) (w 0x246e24984e09233 0x247609a80230261 0xdca48fc5d30b29 0xc8c469835304be)) (q (w 0xdd414583529243 0x214137492386de 0x24841a9827f124b 0x2486491832311a6) (w 0xd441aa828d0465 0xb82493c36f06ea 0xd44119492983f6 0x24b622788ea9257))) (q (q (w 0x24be01180250595 0x21ea498c14102bd 0xfc283487b84c2 0x24d606d842e9267) (w 0xb1a49bc57b0585 0x105c49a49398af6 0x17b62f680009277 0x234a49ec28111a5)) (q (w 0x24fe1ba837306aa 0xd824a0c08502f5 0xd1c419494385e2 0x25161168338868f) (w 0xb924a3c1d7058d 0x2526153880b04c6 0x24a24a5c4010abd 0x1624405494d8b12)))) (q (q (q (w 0x202c4a48942929f 0x236e46d82c69287 0x254600280030245 0x27232dc65d0cb5) (w 0xa40b14953881a 0x25242fc894292ab 0x2522fcc2a7058a 0xdca4a1c03d0082)) (q (w 0x1234216495786a6 0x256e25084da92b3 0x2576195831b0465 0x257e112822d0675) (w 0x10ba4b0c4e50a01 0x36409b8963804e 0xd5c16f49658ade 0x25a6086813092cf))) (q (q (w 0x249a4b5c59911e5 0xdd249ec93f127a 0x13c249fc323051a 0x1e924b6c5b30ae6) (w 0x48a4b7c73501fa 0x20524b8c2a70556 0x10404848158056 0x246291854c8083)) (q (w 0xe321d1c37f0745 0x6cc100438d86fa 0x8160d982048403 0xe92101c1b30405) (w 0x148429e43a586fe 0x76e0d881da8a7b 0x7720ecc1b103b1 0x161440541dd8362)))))) (q (q (q (q (q (w 0x22de2c188b68a9b 0x169a4b9c5850b1d 0x114c49d45a78b06 0x21ee0d8887a9277) (w 0x7aa295c5190a55 0x146c2a241eb8356 0x138e28e84e28a8b 0x23d20e2c1a90389)) (q (w 0x3bc47b48f58b0a 0x1a162c4868491ef 0x207a486c2311219 0x6a430c481f8772) (w 0x17ae2f580008c33 0x22f0c5e10001 0x17ec05240018bd2 0x17a63128222814b))) (q (q (w 0x88a2fdc6270445 0x192417742238c56 0xbbe32582ee8c4b 0xea2313c6630751) (w 0x19a41d4462b8cca 0x192e33583a88c93 0x11a21d4c66d0751 0x1a3427144698cf6)) (q (w 0x15a6350856889c7 0x15a2312c6ad0c49 0x1a2430545698d5a 0x185634486148c17) (w 0x11a2052c6890149 0x197417744698d12 0x17a635285e885df 0x1782313c6a50c4d)))) (q (q (q (w 0x1a9c2fd45e18d4e 0x18ae353862a8bf7 0x88a000c6990001 0x1a6432442238d32) (w 0x185e33f86168c93 0x192a2f5c67f0bd5 0x194c328464b8cfe 0x184e32986128ca3)) (q (w 0x1802310c6530c41 0xecc00a46018ca6 0xe061c080148767 0x521bec37d0029) (w 0xdfc00a46538e96 0xe0e1c1801486ff 0x521d6c3ad0029 0x1dd400a43b98772))) (q (q (w 0x198e3e580148cbb 0x52332c7af0029 0x1f0c00a46698fb2 0x19b63cf80148cd7) (w 0x5233dc7cf0029 0x1f1c00a467f8de2 0x1a363c580148d13 0x5234cc6cf0029)) (q (w 0x4c1de40158e22 0x1a863a783bc8027 0xef2004c0090779 0x1d8c350400f801e) (w 0x194e0d38652877b 0x138a1c1c1b70705 0x1cf432e41af835e 0x19763ad866289c7))))) (q (q (q (q (w 0x19a2331c7490cc9 0x1d4c33546658ed6 0x19ae3a2866c8cd3 0x19fa336c75f0cf5) (w 0x1d5c344467b8dca 0x1a263a0868c8cff 0x52346c6c90d31 0x1a1416f40158e0e)) (q (w 0x1a661d7881e8d0b 0xb1c46d802503b5 0x3c00987d48d43 0xdf2352c7ff0012) (w 0x1f52353c111020e 0xb42356c111020e 0x141a1a0c34101fa 0x1b3e0fa86c98b12))) (q (q (w 0x1bc635f864705a1 0x73c383c2ab058d 0x1d161c987928e23 0x10fc20a83950bc9) (w 0xa741a0474b8876 0x1d3e0e682c68683 0x100426b4763854e 0x1e2e20d837c8eeb)) (q (w 0x138a3cfc433106e 0x140a3d7c111020e 0x126c2dd47c383ea 0x9fc145892a8f8f) (w 0xdca3e5c37506de 0x9a404a47cf86aa 0xb416147d984c2 0x243648682a9103f)))) (q (q (q (w 0x16ec2db824110e5 0xaa448682c48483 0xa2c13f823290e7 0x3a607485e4921b) (w 0x2d2050c0a10275 0xaac495c41f0232 0x1b6a4bac0cb027e 0x25de3b387ff121a)) (q (w 0xb424bcc2a505a1 0x168c2db497b8ace 0x25fe11e81da92fb 0x1a924c0c0e30859) (w 0x198a4c1c4c1097e 0x2616004800f0026 0x2044c3c0730129 0x3a607880e89313))) (q (q (w 0x2002076c0ed05a1 0x200628c851f0b5a 0x1f524c5c59b0b5d 0x16fa4c6c119023e) (w 0x2492129c25304aa 0x15dc2db492586ba 0x146c2de498f8592 0x167c2e0451f8a3e)) (q (w 0x264e20b84309323 0x76a4cac03106f9 0x38c33249978a6a 0x26560d889949333) (w 0x15124c2c7bb1309 0xf4424f499b8d2e 0x101404c499d885e 0xe641fb499f810e)))))))) (q (q (q (q (q (q (q (w 0x130404384050a8e 0x192c349852a9343 0x269634e85449347 0x269e2a481fb0a05) (w 0x4c004800f0cd1 0x144c3fa49a98fc2 0x26b635f85c09357 0x11124d7c5a30b71)) (q (w 0x21e24d8c98d1306 0x1a924d9c32501c2 0x190440849b58a8e 0x10bc1e8838c936f) (w 0x1406789b9885a 0x21c20280969377 0x26fe2d185b4937b 0x14224e0c5c7116d))) (q (q (w 0x14d42da49c38a92 0x26aa4e2c233063e 0x241c649c78b4e 0x105c228842c9393) (w 0x23e413588d29397 0x8ca490c9231242 0xb0a146c28d0502 0x163a4e6c1b50362)) (q (w 0xc9416549cf8baa 0x195440c82d093a3 0x2756067837e93a7 0x141c28082670401) (w 0x1ed428787b693af 0x207e40f82c493b3 0x58a4edc41f0701 0x21404c49dd80ea)))) (q (q (q (w 0xd7449449df8506 0x38446a82c49253 0x18d64e3863493c3 0xb0a4e3c0810129) (w 0x15c42da881f132e 0xf4c1c645b58ad6 0x3a40f482d2932f 0x278e31686290bd6)) (q (w 0x279602d80610cc5 0x279e04d80210131 0x16524f4c30d0b59 0x8403f49eb8baa) (w 0x1632010c0990136 0x42c27149ed8b92 0x123421949ef820a 0x27ce29685b293e3))) (q (q (w 0xc6c4ae828d0f9d 0x11dc41947cf924e 0x27de01f83a293eb 0x210e22b810f1085) (w 0x10ea499c03d1265 0xc4c41845638ac6 0x173c3e7483188fa 0x27e602f81368f9f)) (q (w 0x1eba4fdc08502e5 0x171c2c847af80be 0x45444484488b23 0x27f61f583a29113) (w 0x4d24ffc449088e 0x280e02c8a018216 0x2816098803b026d 0x10c2503c027026d))))) (q (q (q (q (w 0x7542764a098832 0x13c2814a0b8a62 0x1394276404f8a02 0x34402f812c941b) (w 0x284627284ea941f 0x284e08b811d09c5 0x10fa50ac4170891 0x13940274a178726)) (q (w 0x3cc2f64a198b02 0x199c1d4874b01d6 0x14b441a88dc9437 0x287e227886c943b) (w 0x18ea510c48d0b75 0x8fc04a432f865e 0x5b60b6815c8c77 0x15fa511c0f50879))) (q (q (w 0xa7415b4a2589ca 0x28a61a182d0944f 0x28ae215802f0859 0xb2c16282ab1329) (w 0x2082517c431145b 0x288a518c4a50686 0x5ea519c37906ee 0x117441b4a3584da)) (q (w 0x28de20684dc906f 0x112251cc1cf0595 0x91c0ec4a3b8b0e 0x28fe19685ba947b) (w 0x16da520c0e70261 0x13a42184a43865a 0x291e24d85b8948b 0x1122524c45f0b29)))) (q (q (q (w 0x111a525c44707d6 0x2562526c58308a2 0xa740764a4f88b6 0x294622f813081db) (w 0x10ba529c5810b19 0x10b252ac42d07a2 0x15242ad499d933a 0x29662d387c094af)) (q (w 0x165252dc461123d 0x1f32230c4610bae 0xd340764a5d90c6 0x297e22d859481db) (w 0x175c52f4a618ba6 0x298e245843294bf 0x29962218047088d 0x29921cdc39b0889))) (q (q (w 0x299e2c1841708a2 0x1632534c11f0899 0x29ae2c184550ba6 0x1eb2536c52d09d9) (w 0x171c2ea87d7109a 0x129445486750d7a 0x1f043ebc37906ee 0x29be2b7858c8f83)) (q (w 0x14cc1c64a4f949e 0x7942fa4a718a5a 0x29d6252884c94e7 0x21d253bc05d0431) (w 0x29e620b845301aa 0x57a53dc35306d9 0x107c05a4a7d864a 0x29fe08480c70556)))))) (q (q (q (q (q (w 0xdca540c41b0859 0x2a0e13e821304c6 0xe6a4dfc52d137d 0x1394277439b8226) (w 0x21ae2e8886a950b 0x10ac543c5750b65 0x23ba544c3c9079a 0xa7451448ef8b06)) (q (w 0x1f4a546c0f51517 0x116c3e985d30b2a 0xc3415a4a8f8fa6 0x1e7442487c09523) (w 0x117c2ca8a8f0f8a 0x2a4e21482c68f83 0x1f2454ac1cf09de 0x16042ca87cd0a1a))) (q (q (w 0x1f262c7856d0ae2 0x1eb43e6c29306e5 0xa74168833d1462 0x1f243c486770c8e) (w 0x2a3c3e287d71466 0x1f04377879d01ea 0x1f0603a809c8f13 0x144452e47c98816)) (q (w 0x1e743eb87890ee6 0x1dce52c8a8f0f8a 0x1e262b083e70ab1 0x15623b9c7730fa5) (w 0x114c436479d8a96 0x173442d47c581b6 0x21b62c288988faf 0x11ac2634a338fa6)))) (q (q (q (w 0x2976246842a94b3 0xb1a547c1f505c9 0xbc0994a9781b6 0xfc4444a99804e) (w 0xb92444c58b007a 0x162c4754a9b8af6 0x28ce519877291d7 0x2a760e780c7058d)) (q (w 0x13b2122c24503b1 0x10a42774a9f8a62 0x2a8e41182d29543 0x1114223839f13b5) (w 0x133c35149db8b0e 0x133e1a185991136 0x156242ac27910a9 0x16ec190854904fa))) (q (q (w 0x7c413e8218954b 0xf1c23383a8954f 0xd241a5885c9553 0x2ab601881d89557) (w 0x13b4557c4eb0486 0x14b442d85b30ae6 0x13943674ab18b8e 0x68c0c786c49567)) (q (w 0x2ade0d088aa956b 0x26be1198321135d 0x2400780130cf5 0x33c2f74ab98dfa) (w 0xbe40a645ef8836 0x3d441182d0829b 0x8ca55dc8171032 0x17b45544abd85e2))))) (q (q (q (q (w 0x16bc15b85ad003a 0x42c0974abf856a 0x5360a681749583 0x22562cc83131129) (w 0x223a561c3110b5d 0x1afc562c343094a 0x2b1e32286470cea 0x16043ae83930be9)) (q (w 0x116c3aa45f58356 0x6b45484ac98bea 0x161446f4a918352 0x2b2e2c288dc91bf) (w 0x27b2566c0d7128d 0x6843aa49ed88b6 0x2b462e98972959f 0x14443ae4acf959e))) (q (q (w 0x2b562ea874695a7 0x1b8a567c973159e 0x1d3a56bcacf10da 0x7ec488474f81c6) (w 0x2b5e56b87649223 0x10ea56cc40d0135 0x222409a4845908a 0x2b6e2968a0c9113)) (q (w 0x194a56ec57d058d 0x194e004800f0026 0x16542c78ac90ea1 0x3d41694ac990be) (w 0x1604286875c95bf 0x22ee45d843a95c3 0x2b4e2c7858115a5 0xd0c571c6410b7d)))) (q (q (q (w 0x1d1c2e98ac895cb 0x2b2656b874314be 0x2b7e0d681ab15bd 0x2b9e44c8571152d) (w 0x2ba62cc84a50b79 0x2b1e07a8ac715bd 0x16545708a950eb1 0x1cec2c785710ada)) (q (w 0x226254ac5d515a6 0x1d5456b87430bea 0x1d1c2d387511592 0x2b1c37145f5952a) (w 0x1d5454a87470bea 0x1d0c2d387511592 0x270a2fac76515ae 0xfb440649c383e2))) (q (q (w 0x4b2563c503152b 0x117c4f54ac980ba 0x2a443a3876515a7 0x2b5e2fa873f10fa) (w 0x1cfa570c585139d 0x1d1a548c5f51522 0x2bae43e8a9115c2 0x1d8424c84890ca5)) (q (w 0x2bae57587648ca7 0x2bb63b285d510ad 0x151c1a98653120d 0x67c50c87210d8e) (w 0xdc447e87550312 0x1d7413885810baa 0x144410587590eca 0x2bb439d80570a26))))))) (q (q (q (q (q (q (w 0x6a43b081a70356 0xc0c32187050c06 0xad416980b7017a 0x2bac3a180f50572) (w 0x2b5c3718a910e8e 0x1cfc0d481ad0356 0x1d0a0d3c87d0bea 0x69c31f8adf159e)) (q (w 0x1ad456a41ad8eca 0x22642ca85850e86 0x1d940d686e308be 0x1cfc0d581a70c7e) (w 0x129426941a78bea 0x1d1c23086e2835b 0x18cc40c86b515be 0x1d0c18180b7057a))) (q (q (w 0x15bc2c285b7085a 0x116c24688fd0ad6 0x1cfc0d481ab0b92 0x6a60d387690bea) (w 0x1b8c25283931179 0x160422f87430eba 0x6ac2c785950b0a 0x6a43aa85f50e7e)) (q (w 0x14b42128a108353 0x15d421841ab9562 0x1da42e381a88417 0xf9427041a7834e) (w 0x69e0d387648353 0x1d42230c5891221 0x4c20d3c1a70b4e 0x69c3b245f5821e)))) (q (q (q (w 0x180e19e8372834f 0x190e29984070ac1 0x1bba329c40d09bd 0xdec0d746c79466) (w 0x1b8e20b8a4c835f 0x24a2027c581009d 0xf2c54446ef8b12 0x1c862e38a1c8e0b)) (q (w 0x1a6239dc5191551 0x36c3cf4699890e 0x1d0e0178a068e7f 0x131626283b50991) (w 0x1326282856d0a11 0x26ea282c2ab1539 0x116c44145098836 0xf441ea81608e8f))) (q (q (w 0x263c2ba8a4487a3 0xccc24d85b70b76 0xc44cb43d581c2 0x263c2dd85750862) (w 0x126c070833310e2 0x1d562b588dc8ea3 0x238c24d85c710e2 0x2a8a3acc7470f66)) (q (w 0x1bb23aec819102e 0x14343da47598eb2 0x171c52487588ec3 0x1a8402e83808eb3) (w 0x1d960d8857d004a 0x16ea3b4c0f50251 0x10ea198c5350662 0xe4c21e40eb81d6))))) (q (q (q (q (w 0x21c607189d48f3f 0x4c2441c0d713f1 0x4da483c109018e 0x12943f1491188ba) (w 0x1f341b5821a9253 0xda410d498f839a 0x18c0e682cb131e 0x127c218436981b6)) (q (w 0xeb41dc837d131f 0x26ec02282169377 0xb1c0da857d0556 0x10c24eac325064e) (w 0xa4c53b49f9871a 0x1c7250ec045140f 0x291639b8a33830a 0xc9c50e89bb020a))) (q (q (w 0x4ac4ea81b1064a 0x293606d836908be 0x293420d8a1d0701 0xda406d89d50362) (w 0x2b244dd49d58256 0xb1c0da857d143b 0xda406d8505039e 0x29364ea8325064e)) (q (w 0x6d42be82ab1439 0xc9c1b480db058e 0x117c3ff4a1d864a 0x19ce1ff86729513) (w 0x52c1d7846f13f1 0x4b24fcc41b0bde 0x26ea548c9d501b6 0x1d960d880db0eca)))) (q (q (q (w 0x28d24c7c38d131d 0xf2c51ac55b0986 0x28d21ebc3ab07ae 0xf5c21883d30792) (w 0x5241a9898f0756 0x1d9420d85ef13f2 0x234c42a8a9100ba 0x293450e81b11512)) (q (w 0xc9c18b832513aa 0x114c1b480db0646 0xf5e032821887a7 0x1ea436d86731009) (w 0xe3421884770e6e 0x21e4162857d1472 0x17be2e7845f01b6 0xf5c2f78a770759))) (q (q (w 0xb1415589cd113a 0x8cc1b4829301b6 0x2a2453d82c50552 0x36c16581c70526) (w 0xf4c42b83d3139a 0xf5e0f7821087a7 0xf4e22f83d30fdd 0x19fa2f7c45f0fdd)) (q (w 0x1d92339c10b020a 0xc9c1b4821914ee 0x4da3b2c1cf064a 0x14243b2498f841e) (w 0x36c1e9898f039e 0x21541eb82328ecb 0x26744dd83bb00ba 0xc940da857d0556)))))) (q (q (q (q (q (w 0xb1c1918327062e 0xf4c1b480db0596 0x36c10681368777 0xdf2106c3bb07a6) (w 0x15f4155842f140e 0xf4c1b480db058a 0x1d9410683bb0362 0x1c0a106c3bb041a)) (q (w 0x1b0a1b4c6c50332 0xda61b48185031a 0xeee14e830d099d 0x13720d4c1a909b5) (w 0x29721e9c4070926 0x274c1b343d7889e 0x2af2267c343053a 0x5740af82690492))) (q (q (w 0x40a3b2c17702ea 0x40e16882cf006a 0xb3e06787110a11 0x12be07784af0875) (w 0x1c4620484030011 0x17724cec5790861 0x69c00045dd834e 0x17860d385e08003)) (q (w 0x17922f6c1a70bd9 0x69c2f545e5834e 0x18b60d3862c8bd7 0x18a2317c1a70c5d) (w 0x69c2f44629834e 0x17ee0d385fa8bd3 0x1d2a111c1a70445 0x69c42e474b834e)))) (q (q (q (w 0x3a60d380e890bb 0x286a4ddc1a713c5 0x69c55549d3834e 0x69e0d38abe93ab) (w 0x278e37f84530fc5 0x27e6228845f0de5 0x240c0ee49e393c6 0x17ac30f81ea9207)) (q (w 0x1f0e27287c28c3f 0x7160e285eb0c35 0x104230dc31906e9 0x79c2a1834b15c6) (w 0x281e0df82b88a87 0x286e10c80250425 0x2876126824b02c5 0x1324467c1b3119d))) (q (q (w 0x23ae08a88ea946b 0x11fe313867d08fd 0xad415b801d0389 0x24340378094838b) (w 0x1624547462780be 0xa7407a82d08cfb 0x1f0e2c487c29473 0x24d2526c03f1019)) (q (w 0x28141628a2d0afa 0x124280493581b6 0x2a264ca8a778a06 0x2a3e292852314ed) (w 0xb92534c39f14d1 0x29c09b4a91822a 0x7942084a9d826a 0x148c14b840e9547))))) (q (q (q (q (w 0x116c29083b70762 0x24421d8c5d50b2a 0x36409b440f81b2 0x175e2eb885e9553) (w 0x10fa42fc0f50eb9 0x291c38d4aab81ea 0xec43ff471b9006 0x13b455684ea8763)) (q (w 0x2ac620a8568955b 0x1fb42e9840d0aad 0x14942908523009e 0x8a41d882990ffe) (w 0x28c421f4229845e 0xa5436c422f894a 0x8a41d887bb0346 0x115440642298fda))) (q (q (w 0x160454785010b26 0x14941db85230ffe 0x105c1eb42298452 0x123420b8a2a8533) (w 0xc2c186871a876f 0xf5e29085270606 0x201a22ac45b0ffd 0x149e40b882d1026)) (q (w 0x1fb422f81a10df9 0xec422ac7bb08aa 0x20e41b345578ffe 0x1c6e2e987ec8db3) (w 0x155c3dd85950342 0x263a3f6c3b10ffe 0x69a403cae701b6 0x145c2cc884d0962)))) (q (q (q (w 0x200a0d3c29d0fa2 0x21f440d81a70b8e 0x195c07c80ff105a 0xf5c1b384cf0caa) (w 0x1e9c1a188070f2a 0x9c42d388590fc2 0x1bf42ca83b10f76 0x69e3ff85570fda)) (q (w 0x1dfc11485110fed 0x15c416141a7834e 0x148c0d385588453 0x160c22c42718a42) (w 0xf5e2ea82708763 0x28c441186f10b85 0x116625280f50686 0x198228bc5c704e1))) (q (q (w 0x213421686bd08ee 0x226406d87a70ade 0x200c3dd845f10da 0xf5c28b855b07f2) (w 0x12942908523034e 0x84a290c3b10fc2 0x17dc3bf82b50372 0xeec35f81df03ca)) (q (w 0xc340d3884d053a 0x69c43687a6834f 0x1eec1d887e1094a 0x1fdc28b880307ae) (w 0x1e542928523009e 0x69e138871b0a42 0x11562c983d708a9 0x8bc41184fb0d45))))))))) (q (q (q (q (q (q (q (q (w 0xd0c22c84a51462 0x1f8438d822f81ea 0x16142c187f70f4e 0x9c42cc84550b02) (w 0x145c40183d70f76 0xaf20d3c1a70dfa 0x35424f42718372 0x4c21ebc42b085e)) (q (w 0x208c378445581aa 0x213428bc82108b3 0xad2290c34301ea 0xc0c15b4523837e) (w 0x155e2528aaa8a4b 0x150625485410b79 0x123c25d844f09b1 0x17a62f486908b87))) (q (q (w 0x106c157811710cd 0x18a40f185e48cab 0x166c18385ac8caf 0x1a46023880c8cc3) (w 0x1bc60f585fb0c39 0xcfe1a2833f0c59 0xb7237ec0270865 0x164560471b81be)) (q (w 0x1e5601581628eff 0x17923d3c40d0ab9 0x82415a47bb81fe 0x191c2fb83670822) (w 0x430242098cb6 0x69c3ff40018206 0x69e1a185be8207 0x88e18a82230c99)))) (q (q (q (w 0x8ca18ac1ff0a0d 0xb941a883550366 0xea2302c10305c6 0xd244c8459d8b3a) (w 0xa740dd86188c9b 0x192c0d74619837e 0x9120d7c3910726 0x6cc17040298052)) (q (w 0x3e40524245836a 0x1f462b984ea814b 0x8ca3f0c0f912f1 0x40c1a942338206) (w 0x1a16081868486a7 0xc823f6c1031185 0x40c46a43218206 0x1ffe08188d28fef))) (q (q (w 0x245218cc1030631 0x40c49e48038206 0x20e6081887a900f 0x248a433c103124d) (w 0x40c4ab487b8206 0x234e081895c9187 0x17e218fc103063d 0x40c47c45f98206)) (q (w 0x26081800891ab 0x9023e5c1030f95 0x40c48642418206 0x3e081800e91f3) (w 0x2712009c1030025 0x40c4e4490d8206 0x248e08189e0922b 0xa32490c1031241))))) (q (q (q (q (w 0x40c3e7428d8206 0x22c608188b08f9f 0x2a9242ac10310a9 0x40c4d749278206) (w 0x1c460818710927b 0x29ea3b2c1030ec9 0x40c30d49578206 0x25760818a348c37)) (q (w 0x233a313c1030c4d 0x176440341038206 0x233e0048688900f 0x24924bcc11d05bd) (w 0x24960fd82830a92 0x24009800f0cd9 0x4c00788ce931f 0x26460e58a9e919f))) (q (q (w 0x26be004801309c5 0x5ea42bc32710ad 0x22e085808b029a 0xad40e2823706cd) (w 0x6d40d882c6829b 0x8de14a8218838b 0x57a4e2c1cf1509 0x21404a40af815e)) (q (w 0x9f414482329393 0x1cc0a0823293c3 0x28d6190816302be 0x8ca53dc1cf1195) (w 0x1d92547c35d06b6 0x37433d4765827e 0xad254fc6df0196 0x26ba0e0c3090382)))) (q (q (q (w 0xd441194309801e 0x95e12b81ea935f 0x215a552c57b05c1 0x7cc4bc48578ba2) (w 0x19ce33987309557 0xd4a3b2c1050ec9 0x2af61b78375050a 0xcac18d88551185)) (q (w 0x26be1aa89ae957f 0x2b0608b811d0cfd 0x22023b2c0110ec9 0x8ec15a488186ba) (w 0x173420084dc9593 0x2b562ec88b0959f 0x231654788c50465 0x1d7a129c25306cd))) (q (q (w 0x1f4256bc1b50cfa 0x84a3e8c9f30a5a 0xdc256fca1b03ba 0x45c3ea4ae3851a) (w 0x2b1c2834aeb823a 0x236c30285f895db 0x293410c4605854e 0x9ac1f682330512)) (q (w 0x15ec16f881d0d9e 0x16141728aef855a 0x72e0e5853895e3 0x1f5229cc0550db5) (w 0x140a579c1050216 0x12143524af58a92 0x100c20486a495ef 0x2be620684e08813)))))) (q (q (q (q (q (w 0x1fe257dc4bd0d49 0x12f45674afd8a1a 0x2bfe01e87d4959f 0x27ca4c4c05b1311) (w 0x9840bd4b018b9a 0x2c16082866a9607 0x1992500c05d1401 0xb2a583c06300ba)) (q (w 0xb42584c0d30fee 0x171c2ca4b0b8c7e 0xaa40e38232961b 0x1fdc587c2c50596) (w 0x262614389889623 0x16fa589c1050d11 0x13243fc425984b2 0x2bde2498af6962b))) (q (q (w 0x40e119810315e9 0x19f258bc5730b46 0x286a33ec1f515de 0xd141294aef93c2) (w 0xd16026812884a7 0x2bc258cc53f0991 0x17dc0a64b1b83ea 0x7d45764b1d8cb6)) (q (w 0x2c160858b04963f 0x14aa0b5c16b02bd 0x100435245e98bd2 0x225c4178a749643) (w 0x2c8e20384e0905f 0x57258fc585163d 0x6cc1094b258286 0xe3c58c4b278362)))) (q (q (q (w 0x120c24886a49633 0xf9e1f386a49653 0x2af2595c80d0a15 0x9e41204abd957e) (w 0xab457a8232957f 0x162454782e90af6 0x22d619e88b4965b 0x88e17582390445)) (q (w 0x29b209ec13d02cd 0x6f430c41678362 0xbae13082408473 0x275a021c0431019) (w 0x77c4824619952a 0xc9c2da4a95871e 0x8e415c45b58b96 0x236646c8128965f))) (q (q (w 0x1e1a598c53506a5 0x2241194b338eb2 0x1160228506966b 0x2c9a55fcabf06e1) (w 0x7b456f4b378526 0x2ce628887f895bf 0x15824dfc9bf0519 0x14d41194b3b8a66)) (q (w 0x168c4d385bb167b 0x23ea59fc5b70ae6 0x47440648fb8506 0x7ec56784c9165a) (w 0x1ec3524b418642 0x1ee0af81630286 0x1bda5a1c25f0ab1 0x99c5a14b458a1e))))) (q (q (q (q (w 0x2d0e0c9871484cf 0x8f6556823d09d9 0x29ca5a3c1df1631 0x15245a04a738726) (w 0x1fa25a0c321066a 0x4340974b498a22 0x2ab62b98aac9697 0x1a1226bc4bd09ad)) (q (w 0x12742d94b4d951e 0x2ab42d9449d8a6e 0x2d3e0dd82b4955b 0xa741a186d9056d) (w 0x2d4e02c87d496a3 0x234044826d1655 0x1d3e153874e96ab 0x2b32475c45311d5))) (q (q (w 0x113c1db4acd854e 0x2c160868b04876f 0x59a321c5cd0c85 0x16244d34167836e) (w 0x12be20984ae934f 0x2c42052c2a50149 0x273458742a5838a 0x189e0038626939b)) (q (w 0x22a0d7c37b035d 0x9945aa408b8016 0x17e60e285f886f7 0x13a45178003132d) (w 0x15dc2dc857d0862 0x384165849b058a 0xf543a84a2f8666 0x29620a80a487ab)))) (q (q (q (w 0x22a0d7c51d035d 0x3143b2408b876a 0x1d462e88abc8a3b 0x1e923b2c0570ed1) (w 0x143437b47698a22 0x1be2587c6f9157b 0x168c59e4b118a22 0xc8459ec5b70b76)) (q (w 0x2d5647387928643 0x1a4257dc4b715f5 0x1f0c559867d07da 0x1a4628987808cfb) (w 0x250654789411189 0x1b7a559c50d0fe9 0x1fa25abc19b0342 0x144c3f94b598a1a))) (q (q (w 0x1dee286877a8fe7 0x1a443fa4b5b8efa 0x2d7602f812e8d23 0x178a5afc40309b9) (w 0x2bec26e45e39606 0x2d8620186a49607 0x1e42529c5c714a5 0x2abc5064b638a1a)) (q (w 0x12544934aaf89ca 0x12562e681670a5a 0xc7e18f897d0465 0x15245538a4d12b9) (w 0x42c589495d845a 0x293628987e692fb 0xc82553cb41167d 0x1b4c38a849b124a))))))) (q (q (q (q (q (q (w 0x2a9c38e49258e62 0x249447e848d0e6e 0x16240c3819d0326 0x17343f74925886a) (w 0x68449285c7154f 0x1cf4289875a9627 0x213c3734b139626 0x239c3d44b139626)) (q (w 0x2092589cb131683 0x6ac52948258836 0x1f5a5b2cb130357 0x12345b3c52d155e) (w 0x2c4c5b281a10fde 0x2d940d586fe96cb 0x172c4314b139626 0x33420d887496cb))) (q (q (w 0x2c4c5b285e690eb 0x2dae5b2877096d3 0x2c4c5b581ab16d1 0x28fe24d8a3e96d3) (w 0x26d25b5c5490abd 0x8f42ac8699070e 0x1394296846309d6 0x13343c084351356)) (q (w 0x26d60168432847b 0x2c4c3de85cf0479 0x2d9c4d5423d96d2 0x902589c48d0f02) (w 0x1fba120c37104fe 0x8f65b4823d1626 0xcb4190828106e1 0x6d40d982e49627)))) (q (q (q (w 0x2d362c48b4d16d3 0x2db603680df02c5 0x50c0b48711012d 0x12f4043817a82d3) (w 0x5ec1f2809a8e23 0xbac1ba4b6f810e 0x12cc2b142eb86de 0x2b5c5784b7191e6)) (q (w 0x1b3a56bc1f509ea 0x772578cb1f008e 0x7761098a1b048e 0x2b2c58fc1a10f79) (w 0x121c24b86a496e7 0x986130823296eb 0x2d045b98acb0fdd 0x2dce2e489729683))) (q (q (w 0x1ef43b384cd1249 0x165c479492596e6 0x1322479c48d0b6e 0xac1054b73901a) (w 0x24962e689248417 0x1ea45bbc58113d9 0x286a492cb41124a 0xb8457582ad10aa)) (q (w 0x7d42c4835712ce 0x62439b48558ece 0x237c3f7885512cf 0xcac56f88d290ab) (w 0x162459f82930cfa 0x237c3b385d1091a 0x1ea233ec43510aa 0x8f4492867d16ca))))) (q (q (q (q (w 0x19f60d0878e847b 0x215627281d10789 0x237e1c1837f0d9d 0xc8414a840d16d5) (w 0x1b40b449258b9a 0x2b7e1e4838c82d3 0x126c51f8b311625 0xa7c15b4b138b9e)) (q (w 0x1bac56586fe9663 0x105430f423d847a 0x2d065a38844967f 0x13f25b5c5570eba) (w 0x123449244fd819a 0x1b6c38e8b770ece 0x1ef2492c19316ee 0x1544928b7996ee))) (q (q (w 0x249611e80f50252 0x181c40c8a8b16f1 0x249611e80f5124a 0x8560fb82950429) (w 0x6e45b684fd0cfe 0x126c15b82b90606 0x1cc4369871510fa 0x6840c381930c7e)) (q (w 0x4a4025829d1516 0x8543314b7981ea 0xc0c0dc8b6d09fa 0x85624d82b70572) (w 0x1d7421d834b167d 0xb343b988171576 0x18cc10a4b3f81ea 0x238c0c4872b167e)))) (q (q (q (w 0x2de43d986cd094a 0x12c14e820709ea 0x14402a80f50252 0x85607a8129009a) (w 0x12942ab8b191089 0xb4c54581df0f66 0x181c40c8817105a 0xa7407a8925042a)) (q (w 0x20b45b54215847a 0x249625280f5102e 0x93429d8b610139 0x28842db83530b42) (w 0x12343b385d10482 0x26b632389ac9633 0x165c39b8a390966 0x9042db8b19067a))) (q (q (w 0x2c6624687670ba2 0x187c0bc81390149 0xb4c2508353010a 0x5fc40c8b3f0e6e) (w 0x1c7412786330c72 0xcb419588d30a4a 0x1d9c36d82911632 0x81c166877309ea)) (q (w 0x3d4094804b053a 0x4a4026805100aa 0x2962e8886301ea 0x28e419e8525157d) (w 0x1824303887d1032 0x12343b3829d014a 0x2afa052c5d110c6 0x1f544c483530b9e)))))) (q (q (q (q (q (w 0xcb424d8b6d09fa 0x62438e86db0e6e 0x1fbc3b38195033e 0x249430340a5814a) (w 0x8545b280a48a4b 0x19f43c340a5847a 0x1e5c2c08b6513da 0x182c3b240a5814a)) (q (w 0x2a2c10ac7810c8a 0x8f447387bd01ea 0xc6c1464639814a 0xcf417583730637) (w 0x12342e882151472 0x105459742158ece 0x1dcc25283490876 0xa7416981e3059a))) (q (q (w 0x206440b8a3903c7 0x3d4304860710fa 0x8543f787650ffa 0x18e411e80a50f02) (w 0x28e233ecb77042b 0x9042cb833d135a 0x1c24196849b0b6e 0x4a402a81950d96)) (q (w 0x1494252873d01ea 0x1f9a292c7790b96 0x147c0f141ab8356 0x281c51c81ab094a) (w 0x21f440c8817105a 0x14943b286090c0e 0x8f414e80a501ea 0x29633e82150c72)))) (q (q (q (w 0x2943cb84f516a9 0xdc21f40a58dfe 0x171c43180a4806f 0x61c3de40a5814a) (w 0x3c009837c8357 0x8561c58387077a 0x10c211ec1870e6d 0x2448a80130702)) (q (w 0x2caa28fc3bd001e 0x2d34567857b023a 0x7ec11285890dde 0x1ef4190823d0a92) (w 0x123421a87a90ece 0x1fbc05280bd0e3a 0x77613e81dc847b 0x10e211ecb1f0479))) (q (q (w 0x266a1bbc37706f2 0x10fc422874b07be 0x2c7c553823c86f3 0x20544d78240847b) (w 0x10c41968163143a 0x126c51f85b70aea 0x1ea43b3871d065a 0x8f405280bd016e)) (q (w 0x204a11ec23d0b9e 0xde4422843b04b6 0x8f611e87968483 0x126c2d0841911ad) (w 0x249c0f881dc86f3 0x7762e684950642 0x2c0a21cc0f51589 0x21fc39b85a11642))))) (q (q (q (q (w 0xad418188f30b6e 0x1e045b387f5037e 0x10e43f785cd03ba 0x191c43e86750d7e) (w 0x126c545863f0c8a 0x2f43b3871d0f7a 0x2943cb80f5053a 0x1e544cb41dd847a)) (q (w 0x216c2db85750862 0x1c74196849b147e 0x29405b80bd0b9e 0xdc59f40a583ba) (w 0xde40b80f50eba 0x1e5a0eec1950e15 0x190444740a5814a 0x12941a18a8b1462))) (q (q (w 0x205c4168240847b 0x29647380a48483 0x85224ac9730f09 0x9c04b45258832) (w 0x18e61c685cb8056 0x12b433ec4130875 0x17742fe80c28ddf 0x3ec3a545dd8d8e)) (q (w 0x29437f40fb8bca 0x6600c85dc814b 0x17f61a581e10821 0x53a052c8e70149) (w 0x53e01580271696 0x1e5606480d90cfd 0x2972409c081012d 0x4c1de838106fa)))) (q (q (q (w 0x1a64203800f0012 0x117424684e10352 0x23ce052887f8b9a 0x1a1248ac62f1349) (w 0x23cc3f74685935e 0x148a479c0a5117e 0xa7429146d98db2 0xdd413188d2924f)) (q (w 0xf942ae499b86e6 0x15bc2be82e0934b 0x281e07e843e935b 0xd3407e88b91055) (w 0x5cc450817a9173 0xd8a450c08516de 0x1b8251fc225044e 0x10c2553c0fd01ea))) (q (q (w 0x24007838101ca 0x14dc10a83bd0026 0x22a62b388a88a6f 0x206440b81e31575) (w 0x78e304860710fa 0x13aa521c49b1485 0x2afe2968721084a 0x852562c45f1619)) (q (w 0x1f464f987d10b42 0x109410a85a113e5 0x14b450c8a110a8e 0x78c3b24a5394a6) (w 0x163a0f1c0f5094a 0x15b455f45b58b6a 0x1d642ca85b511ba 0x2c664698b3c8b6b)))))))) (q (q (q (q (q (q (q (w 0x72c4f0879d0465 0x72e29685730b46 0x13722d1c4b31171 0xe941fb44dd8aa2) (w 0x72e0e587d0874b 0x10c22a8c45d0351 0x29c072479d8ade 0x20f641e8a388fa3)) (q (w 0x135a430c45f10c1 0x15ac4f644d78802 0x293a45cc48d13e6 0x2a1c52e49e188b6) (w 0x14de24682150a6e 0x3c1dec3bd0701 0x21d438d8575093a 0x123410a853714ba))) (q (q (w 0x14de2b3879e893b 0x1be218fc331063d 0x21c010479f832a 0x208422c888e90eb) (w 0x2ab222cc34d01fa 0x14b442d832b064e 0x264124802090b7 0x25b4160843093db)) (q (w 0x25b614182328583 0x3ea22cc4b308b1 0x4b207bc74b01ee 0xa0c52b40fb80b2) (w 0x16f412d85449473 0xa0e14188a0949f 0x177252bc19b0e11 0x3e43dd4a5d803a)))) (q (q (q (w 0x2fc05c85ec8f77 0xf341e484ea8bdb 0x3cc1cb843e8793 0x3ae20a80ea81e7) (w 0x59c24681cb1601 0xd4434f41678b9a 0x14041d085028397 0x8c4116831e86a3)) (q (w 0x27e04f85dc845b 0x13c21cbc4e90591 0x1ef21d0c1d70716 0x1eda1e6c5c70b9e) (w 0x3d411e44158ec2 0x2d6c28887f28bbb 0x1e0452486e68d3f 0x8bc51885628ec3))) (q (q (w 0x213a117c4a501ea 0x6843b045638342 0x1a7c2c088ed0ac6 0x2d0c37a45638b8e) (w 0x2941ea85630ec3 0x171c34f858111da 0x23b405245638d22 0x158c2c085c70b6a)) (q (w 0x1a7a2b1c69f0d22 0x158e348856316ee 0x70c2fd83050569 0x7040f5861f0c3a) (w 0x10443f082d101fe 0x70614e86470bee 0x25820e1c0e3128d 0x48449643058a8e))))) (q (q (q (q (w 0x187e2e38a528b6b 0x136232bc1e10cad 0x2032348c4b70902 0xb942a38441121e) (w 0xb4a34fc5030a0e 0x2e405f865701d2 0x12410040e9853a 0xa32024c5030a02)) (q (w 0x200c46187f3862e 0x14343ee48ed927e 0x9ac1af490f8fbe 0x6740c386c486bf) (w 0x24fe19585ba925b 0x1d1c38e45358a6a 0x294e3a386fe9463 0x1f3a543c7470fc5))) (q (q (w 0x1572556c7470ece 0x15e42854b2b87da 0x2582285c5870886 0xcac1a949618b02) (w 0x854245842a965f 0x2cfe1888b4e967b 0x2d2e0eb89390789 0x110a50fc0e1143d)) (q (w 0x24ca5a7c37f0702 0x175445849339536 0x286c1448a8e9163 0x20f614e883c9537) (w 0x1dda5aac53d0ab5 0x28f42754b5b8c6a 0x2c141b04a3d89de 0x19ac2c2824516d2)))) (q (q (q (w 0x8ac00680070022 0x6d454b42458462 0x160457641b58362 0x6dc0d9850d0ebe) (w 0xd8600687670b4e 0x342c08ac71209 0x532482c1b70366 0x1ad43f08aa303d2)) (q (w 0x1acc32d86470bee 0xd0c2cc829d0b5a 0xc34482866d048a 0x13b4294852d0ed6) (w 0x6dc0d883610eb6 0x169c3a986630e9a 0x343b381b50d12 0x5363728011000e))) (q (q (w 0x6dc0d9800d15d9 0xd8624784d8848b 0x13b2344c3c708fd 0x112235ac1b70362) (w 0x162c08a88eb13fa 0x13c23a6c453082e 0x13c60db81b10a5a 0x144439e82930425)) (q (w 0x1d6e0a681b30362 0x10ca3b5c391087d 0x120426d47e1891e 0x287a4fec4b5120b) (w 0x43c4424a1f891e 0x1144217488588ae 0xdbc41c83749547 0x2bb6247842a958f)))))) (q (q (q (q (q (w 0x2c162c088990149 0x1f821ebc45f07ad 0x12f404547e188ba 0x2d8625a8a648117) (w 0xb1257cc5d915f1 0x18c3344b6581b6 0x2e42f04b6780ba 0x2dae1cc83048bc3)) (q (w 0x2524dac0311369 0x13aa5b7c09d07d2 0x90c1a94b778a5e 0x2de643d829106e6) (w 0x852551c4171545 0x276c224846b07d6 0x11125bdc587082e 0x275a5bec3ed07e2))) (q (q (w 0x2dbc0044045808a 0x225bfc4990912 0x24225c0c4990912 0x2c8a484c5870732) (w 0xc4c15e4b238916 0xc1c32b4b83817a 0x57417a81628caf 0x2e1625f821485eb)) (q (w 0x1f825c3c4890859 0x33c21647e181aa 0x9c3c54b898836 0x1f845028137085a) (w 0x424224478b891e 0xeac1da849e8893 0xf941e588ce9717 0xe1c5314b8d88d6)))) (q (q (q (w 0x2e3e288879294c7 0x2d8a5c8c26d0125 0x2c3446e856d157e 0x2c163cc8b050f26) (w 0x1e6458289c10f19 0x2c162058b3a8f33 0x276c08f8119169d 0x276e00180e4823f)) (q (w 0x2cee2008407119d 0x281a2dac58b0b69 0x1aec3c6886f0e8a 0x218c2c788110b06) (w 0x12562558799092a 0xdc2051c0a309a5 0x17542c644ab8632 0x1d164f587968b1b))) (q (q (w 0x1ba439387ed03b9 0x1d04149845f092a 0x7763cb85d50e8a 0x1db42ea8863171d) (w 0x203a0eec79703ba 0x50c0bc44958a2e 0x200c140831882f3 0x3d424a45178fda)) (q (w 0x297c3c74741894a 0x26fa0eec79703ba 0x56a3a2c28111a6 0x11c42bf476d8282) (w 0x2ae05380ab088e 0x11b45bd80b10afd 0x105c055842d085e 0x2daa055c4e50b0e))))) (q (q (q (q (w 0x14bc50840b18b0e 0x140554447842a 0x11b61fa8b908157 0x11c620b84530885) (w 0x11c23f6c4811675 0x1fb43c744718b0e 0x114420b84428fdb 0x6843f644438b06)) (q (w 0x1ba24dfc1dd0f0e 0x1e5c3c289bf10da 0x12943378a74937f 0x1e643f683f908ee) (w 0x26fc0ee87870f2e 0x110e1f184428cdf 0x1e1c244819b0e15 0x1fb422188cf03ba))) (q (q (w 0x1e343cb83cb171a 0x173c3a244438cde 0x9fc04289ec8cdf 0x1d1603c83da8e17) (w 0x134a2e0ca4f0b81 0x136a254c4a907f6 0x28ea221c4df0886 0x46c17247ed873e)) (q (w 0x1e9a467c58b055e 0x258a3d3c2970bb2 0x36437e496381b2 0x26fe06a812e8dfb) (w 0x2c8a503c8490f2d 0x122446b4a3b8bb2 0x276e00589da91af 0x24aa527c4891649)))) (q (q (q (w 0x20404c41498292 0x23e418c88d09257 0x11443cb48d184fe 0xe2c4c94a07940e) (w 0x2c964f1842c94bf 0x9822f0c0bf0bc1 0x5ca11fc2f1047e 0x50417480418082)) (q (w 0xf8c5aa4261855a 0x9f44e1895d0756 0x169c027857b1246 0x19411b4b3b8b02) (w 0xe2403883da969f 0x118413582e880e3 0xb12230c58903f6 0x253a5aac2a705e2))) (q (q (w 0x2b60568b550166 0x253a08dc11b1019 0xbdc17d8879014e 0x13942c480ad0afe) (w 0x33c16440ad854e 0x754276824b05ef 0xa9c27281fb0466 0xb925aac0ad0022)) (q (w 0x16245aa82a7014e 0x13b412582c8814f 0x46c2304b6383aa 0xfb40538b630466) (w 0x2b45aa86c90a06 0x13942c4800b0022 0x25cc3ea400b854e 0x2ddc00740a78a9e))))))) (q (q (q (q (q (q (w 0xbec2bf8419042a 0x13fc406804705d2 0x269c5058233054e 0x151c2c4824509ca) (w 0x7fc0eb87d4815b 0x13bc1e2837c8237 0x153c4b9811a85f7 0x2b428381ff05f6)) (q (w 0x162412284e50016 0x7fc17d899509d6 0x2c27280ad0a0e 0xbea056c589048a) (w 0x14040ff837f03ae 0x91400584e50a06 0x1402056c0ad0b12 0x26541bf84eb014e))) (q (q (w 0x139400582fb03ae 0x25cc3b3400b8b12 0x6cc35a85030a9e 0x2e2c484e50016) (w 0x2c2c4839f0629 0x1cc2005c4e5015a 0x13aa053c6d30316 0x3641d940ad842a)) (q (w 0xab441c411b8192 0x32406c87d485f7 0xdfe29d893e862b 0xe7e1d583af0985) (w 0xb4a07dc10b01f5 0x210212bc2d104ae 0x1a9212dc80f04b6 0x16d21f6c4810916)))) (q (q (q (w 0x89c31344618976 0x14ee2e489e089ff 0x2d822bfc0e31695 0x116c576441d883a) (w 0x107e20f84488b6b 0x235a224c45d137d 0x173c58c45c98832 0x6ce0d9899a8c4f)) (q (w 0x2de235ac56b162d 0x161c08f46c98362 0x22260888888823f 0x181246bc51b1229) (w 0x173c42d41c5838a 0x216e2ec88ec8c0b 0x25723a5c3770e95 0xddc07b48ed844a))) (q (q (w 0xb0616085ba81ef 0x1a7a017c02f029d 0x90c0b1414f8b12 0x72a1bbc02905ea) (w 0x72e2d28319028e 0x17021fbc40107ed 0x167434e83a9095a 0x16ee11289448b3b)) (q (w 0xb2a225c3130895 0x2a145a440d781ae 0xc1234fc1d70716 0x13945bb800f073a) (w 0x1cc0b049158b02 0x24fe2e68a2082c3 0x1dd24a2c0cd1501 0x264411947758972))))) (q (q (q (q (w 0x24124aec57b055a 0x14443fd4905896e 0x50c24284749323 0x121627d884488eb) (w 0x23d24cac2cf160d 0x7d40a748f5855e 0x203640689d6829f 0x244a4cdc5d51005)) (q (w 0x2012489c9630afa 0x20da4b1c7fb1096 0x4da4dfc4190902 0x258a4cac0db132a) (w 0x258e4ca87830a22 0x258e4b1845f1009 0x93612683d90a79 0x242a1ecc4a504b5))) (q (q (w 0x129429043a38746 0x205c31182d0932b 0xe2421942d19032 0x148425084428c47) (w 0x1e6422d89730f0a 0x296c37481dd0f0e 0x14343c944438ba6 0x25b6147896c8f27)) (q (w 0x110e2218a070f19 0x1e6442c89950f09 0x110c3c78a070f1a 0x1e4a3c2c1dd0f0e) (w 0x1e443c286e9117e 0x1c9c4be81308f1b 0x15bc217818f0716 0x1e3c3c688510b26)))) (q (q (q (w 0x1ba40ee87870886 0x66c3c347278f0a 0x110c3c7872703ba 0x684374472788be) (w 0x7743c384430f1e 0x1aaa0eec7970e4e 0x3445ae444380e6 0x134c1e085aa81a3)) (q (w 0x173c57143c188f6 0x81601e82048d57 0xc02078c0f10689 0xf3c03f43018b4a) (w 0x89413f87d90136 0xdbc3f9837280ff 0x21cc146427f8baa 0xdd414983270cde))) (q (q (w 0xf3e489873e868b 0x772374c5cd110d 0x9ac4a547278ffe 0x168414086ab1352) (w 0x21ac18f822d0a66 0xc9c3a9848d1442 0x14ce19381dc845b 0x282a355c0cf1331)) (q (w 0x113c4fe478589ca 0xa8c1a486248f0f 0x2a84165459f8b3e 0x1734446478d926e) (w 0x17e62b785f88f1f 0x1e4618c88d11391 0xc623c9c48911d1 0xc620aac15513f6)))))) (q (q (q (q (q (w 0xb2c0ee479786b2 0x1e6622389848597 0x1fb23ecc48b0c45 0x4ac48947ed8226) (w 0x1ffe1538a968fe7 0x155a193c3270689 0x22dc3bb434589f6 0x2cfc31b8ac289f7)) (q (w 0x21ae4db80ec90a3 0x136a23ac4b708e9 0x191c4bd4873891e 0x5dc1f98172910f) (w 0x23a61508ab0911b 0x24de01e803b05bd 0x7724a5c9b303b9 0x20c137490d921a))) (q (q (w 0xc64498408383f2 0x1c020fcc281051a 0x74c06b493192c6 0x212c22d87a281af) (w 0x25ee2c089ce83a7 0x17dc43788a90569 0x22a657486bf0d76 0x1e6c22f81a10dd5)) (q (w 0x16044e781d31096 0x53e4ae814e83a7 0x257643681a10e01 0x25cc2a98b27029d) (w 0xdda0a7c4e5134e 0x11dc27584ed0852 0x1b7c4f485af0a52 0x2ba435c819b1036)))) (q (q (q (w 0xc341b2845f0b32 0x53c0d089f903ba 0x2574272804f0a7e 0x2b5a2a9c8590016) (w 0x187c2a9495d95e2 0x53c42c455383a6 0x1cc17e8232829f 0x28f4214816302be)) (q (w 0x2024557497d96da 0x1224366897d0606 0x65440d870f033e 0x11443d88ae90d72) (w 0x10643a4853f0b02 0x166402785470f32 0x212c272861f0f7e 0x2c4d3886d0dda))) (q (q (w 0x154c272804f029e 0x27a22a9c1d315c2 0x29843f845658aca 0x7fc05a837c8c3f) (w 0x8cc59682ad05fa 0xddc38a40b5934e 0x2d429884ed0326 0x1094210838b1582)) (q (w 0x1cc43ab85810852 0x1ecc37a84e5030e 0x2c570886d1596 0x26f45c040b588b6) (w 0x1c540ce86d305ea 0xa401680250326 0x28445428a3d0a62 0x1bd40c38731016a))))) (q (q (q (q (w 0x2c436845b0f66 0x212c56584e515c2 0x1f0a014c55303a6 0xa60e98029029e) (w 0x15ec367844112b9 0x7d42c082e105be 0x1ebc09b40b590b2 0x159415b414f94a2)) (q (w 0xd561aa894c83ff 0x29321bbc35712f1 0x2a6c56044218052 0x226437a81870e62) (w 0x16042d38b1b016a 0x10843bc81f50eae 0x2b843d944218f46 0x5b2210c7a30842))) (q (q (w 0x241e9849300f2 0x2404210416d88ea 0x10862a48b3a87a7 0x10a607082a5044a) (w 0xa443185d50bcd 0x45c49189028883 0x84c50d89e51386 0x10fc14a8237071e)) (q (w 0x65443786cd0e1e 0x129440786bb033e 0x1ec419e82db01ce 0x16042d380b51636) (w 0x171c3df87490052 0x11043b8807707a6 0x1de0e988630baa 0x175403b88bf0dd9)))) (q (q (q (w 0x169c5ad407790c6 0x2a6c46f42378052 0x1cbc08b811d016a 0x74c0fa87531636) (w 0x1dc1e9818f0b4e 0x6841e94237846e 0x22fc37342db80ee 0xd6c577867a8883)) (q (w 0x21b43708117023a 0x74c0fa8b1b016a 0x63c2c08435048a 0xb6c1e9823700ee) (w 0xa4436884e80ef 0xb6c03b844103a6 0x1de0f88af48053 0xbda05ac24b0a79))) (q (q (w 0x1641c041d38556 0x18ea068c12f01a2 0x19f211bc2f5010e 0x153c27642db8946) (w 0x77407089d085ef 0x11063b589d287a7 0x128e0048b810c45 0x1b7a29ec1cf0f19)) (q (w 0x1bb446e819b0852 0x1b942c084e712f6 0x10a6425845b0dea 0x139450c81cf05ed) (w 0x218c21486f705ef 0x10a6425845b0dea 0x2c741b382510381 0x1afc01a80f90cb6)))))))))) (q (q (q (q (q (q (w 0xd0c53a83bb047a 0xa7438085d50dda 0x1bd421481dd014a 0x218c42586f308b6) (w 0xb343b984f50b4e 0xd637d82070052 0x7062c0830d1132 0xb140f8857b15e9)) (q (w 0xc3c36f80e1054a 0x77444c80350606 0x1c0201ac5810382 0x22640e0c8630b8e) (w 0x1bb201ac0350b02 0x2264128c8630baa 0x20ba01ac581006a 0xc3c4174367861a))) (q (q (w 0x154e01a88b28853 0x8222b2c9010de9 0x1b642954209853a 0x20ec349821d04e6) (w 0x119c1e383e10c96 0x8762d6884d0b7e 0x872139c8bf0ac9 0x1acc35f88971002)) (q (w 0xb343b985990412 0x195a104c30d053a 0x87616687730622 0x2e1a128c8bf04a1) (w 0x111c55c43e18832 0x1164370879308cf 0x1b7c3fb854701c2 0xd940a680290336)))) (q (q (q (w 0x9cc50c854904a2 0x1bdc1a1820903ba 0x13d437386f30aa6 0x9442d480350052) (w 0x15961a182088a57 0x772295c8bf0a55 0xd0c01445bf858a 0x16a42b245e784a2)) (q (w 0x14ac1d885528acb 0x188e1d8852a8aa7 0x8cc15488a508cd 0x2c40ee8a0b0a92) (w 0x1bdc10484e51432 0x160427a86230dce 0xa401a8365029a 0x14ac12882730b52))) (q (q (w 0x16e201ac5530bce 0x121c20c8a25057e 0xd40e042098b42 0x158c3ee4035917e) (w 0x94600483bc8383 0x2452139cb430f65 0xe5a15fc547042a 0x2b721cbc57d0846)) (q (w 0xef64c080e3136a 0x288a139c2730069 0x191c43782d5152a 0xd0c0d386bf0d76) (w 0x108e014803501ea 0x69c21188870d7d 0xa401a80f50686 0x23ea0d3ca4d0b32))))) (q (q (q (q (w 0x124406806b07c6 0x139434f896114ee 0x69c29f85130fce 0x1164398819d0da6) (w 0x49416685810ef2 0x11443ed87b303ba 0x212c22d8029006a 0x40c1798a928093)) (q (w 0x1e1429e89c5039e 0x1fdc139410389ca 0x212c22d875703ba 0x9ce0708b42834f) (w 0x1ecc03b81a7139a 0x774425845b006a 0x2d42ad40778b02 0x152447683ab07c6))) (q (q (w 0xb140d389c304fa 0x40c03b857b04e6 0x7742c085a90092 0xd422887b30eae) (w 0x187a024c84b08b6 0x1264bd804911ce 0x152415f87f70f25 0x1ed42728a190c32)) (q (w 0xa416685810a26 0x1cac3b8874901c2 0x6840ee84350312 0x1de4bd80350092) (w 0x91411281030841 0x28bc0708581054a 0x7744258049086a 0xbf4180407780ee)))) (q (q (q (w 0x1fdc11984190552 0x286430c8549057e 0x1d4c5ad84e50f0a 0xa4166858108a2) (w 0x1dc024884b03ba 0x2d651781dc80ef 0x2374112822b0841 0x12403b81dd0b02)) (q (w 0x69e07082a48207 0x40e03b81dd0206 0x7742c782f70091 0x1dc081822b8b02) (w 0x38607081dc80ef 0x15ec0db88db1675 0x2374024804f01c2 0x13e11581dd0b02))) (q (q (w 0x7740278549034d 0x26141e88b76809f 0x1fdc15482f9114a 0x2864058854906be) (w 0x1d0431a87b109ca 0x1d243b887590f7e 0x1240ee85810342 0xa41668035067a)) (q (w 0x69e00782508207 0x25ec03b804f0205 0x12401a897b11c6 0xc42a880c8093) (w 0x182c094404f89ca 0x2b9454540778c8a 0x175428b41038b32 0x8ae0d087da836f)))))) (q (q (q (q (w 0x91601a88cd1202 0x2334122897b0f61 0x16b431b8a26848b 0x2f446c844a84a3) (w 0x2f4189825084e7 0x8f44bd87be84a3 0x3d447380490c3e 0xa960148035048a)) (q (w 0x18a407486790e95 0x2fc07a82cd0ee6 0x2cfc4bd87b90eca 0x12414e86070c66) (w 0xa9401a82450052 0xd242528995124a 0xa9412287410696 0x95a074c029006a))) (q (q (w 0x144026874b0cf2 0xf745b9404d81ea 0x167412bc1df0a7e 0xe5435e88bd15d2) (w 0x1d2c2f286750066 0x1dcc27a862f0c52 0xd2407a8435059a 0x1aa41e087410696)) (q (w 0x249434084a50b32 0x16b215fc0bf0172 0x4a2162c3111592 0x3d427a82bf009a) (w 0x18743148607094a 0x1aa431982c50bf6 0xd2c14e8599124a 0x26543dc87410692)))) (w 0xa402480e912f6 0x1361528245006a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(4,119860593524869),(5,127008962437301),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1033125766064871907334),(16,62871669684270893469147278),(20,16711999542),(23,4462669919949759019668322038988933),(26,16711999512),(27,1022569303526504009374862876676),(32,62266690225089971408257168),(33,117661570228367),(34,74357461319984127709347991),(36,16711999540),(38,16711999585),(39,74357461333503724295209093),(56,8707854109071897665669),(59,1400633229484130312),(61,614084758006532751171282772116),(63,477902587829106451718490620036),(65,71938096854073946101915783),(69,8301967165713808564359),(72,131407076245678),(79,1033125767164584837124),(80,10404368998033204142103),(81,37783433305411993916276796),(82,1139537711398584407),(83,1008893187614048321),(85,69823915677937673893593235),(86,1062975421309206734),(87,8117414155483945795731),(88,127008962699471),(90,16979828788),(104,4381522934052627903213456376086673),(107,846776247359053957),(112,10537312308),(117,1540282755445891091),(118,1396146124611641369),(120,1261038133911388167),(121,12618036868861837647879),(123,14648255077280829923332),(125,716156463324733575),(128,1157563659410440256),(129,4612181450124217982998),(141,932334193576419462),(143,69823657410009289765150852),(158,389329884951174371177438964367626783047694),(164,8080642276071874658451),(166,12886237208),(167,616559428310643586712864956456),(170,3914975527847423274356054047203469),(176,8117414164280441520273),(179,139103590686889),(180,557121078272726585324201902213),(181,66497967581804913314947220),(182,42540367024654714735253421508955111557),(188,8191340761509711290510),(211,981900731069595794),(212,1153045214430691535),(213,136352327000089),(214,1585320401323090000),(215,3689794720588882346055),(217,1153060605781213351),(218,12148039833),(219,1121502420960272541),(224,1139536064412975204),(225,125906229543045),(226,1107986125795016852),(229,66195809909387146512580765),(233,103366241058963),(236,810742502202318980),(237,1026915284316102788),(238,1474612),(241,262472607989607468980878123028),(245,10847144907794660253702),(252,66498041319243261653786772),(255,940927521757171778295085572116),(256,819750800968704134),(257,1035923583082487942),(258,1035927981531652233),(260,626472017524212379006811938981),(261,1130524462682316933),(262,1008912431551160473),(266,125908712800453),(270,2535563662182935433296210846433284),(273,307041168638461097597651427356),(276,135802303979684),(277,1008923970047057945),(278,77380587521265141070340182),(279,3800466176181140906009),(281,102266259734690),(283,2810193377895418023255689982643803242238148744),(284,51509734935509093791522631834990166022),(286,3579060199205053571094),(287,105016045478050),(288,124825354434387697194942468),(290,16711999574),(294,138554371768461),(296,37783433354930146722947097),(297,14094753691269427855407),(299,8523359606048798924839),(300,1720442132025958439),(301,210015110283311),(304,4989982851225372839188888946917520),(307,140753327480999),(312,1387199398966370324),(313,37780887443024900887068680),(314,9150274186628532019249),(319,1121502422839500962),(321,554661822141750711181315809416),(326,106115355779234),(332,139103322169540),(338,16711999612),(345,11363464595622852853780),(352,633901773380099974109601497269),(354,114859316620756203868667949),(357,103365100077108),(359,118759403888787),(360,15237402456538739040278),(364,1387141674270367780),(365,1540284404982276118),(366,1031445275443626117),(367,104465886920854),(371,99517413433477),(373,9445872497404247769250),(375,130870721258093759498174490),(378,623988277804270929959699251340),(381,860288146155643045),(383,1585320401457348685),(386,1108012517295775942),(388,981897982156013608),(394,136349710721158),(396,869298643609600157),(397,1139516821281841314),(399,9445872497403442348194),(400,9445872497402972487837),(403,1153060605781254306),(407,1031424932129906845),(408,1153060607593193645),(415,1819512527936544812),(416,11437373174605322559519),(418,846784538363160590171068751897),(419,4612100397426224365599),(424,9076870067985174937806),(425,869299742987010207),(426,1040437629077045423),(432,1013431976446263453),(435,37782510945686460199002165),(436,86871888756833),(443,869295344537821319),(444,1139532766213562525),(445,74357461319992923332534415),(446,887298196832829572),(447,9445872497405053116589),(448,950348591616016516),(449,124804368744580),(454,125358017388676),(459,8744788131264694026421),(461,8191327264457945718919),(463,123160269340877),(464,1062975421308903557),(465,609136020865056176677292982406),(466,589328980125787105439928926342),(468,15053020595190753755202),(470,923326993851793540),(472,16711868569),(473,932334193106534532),(475,139103322169477),(476,986377388634980484),(477,4612122903329062166566),(478,120960776052869),(480,114860939934234693262360653),(481,100617461989524),(482,125909249327237),(484,125909249695949),(486,17249050688),(487,66498889887485050399826054),(489,106113879220276),(490,140754468380829),(491,623997043697225914418342690969),(492,1720443783642538031),(496,120411020042388),(499,1117024113858846924),(502,136354543149262),(507,8781663611061588770958),(516,1117016417277452433),(519,123705326895237),(520,1396149973036736550),(522,126459139588160),(526,9076811514592278274183),(527,9076770979995400216723),(532,37782510945686460199002141),(540,115465033783040500491018265),(544,56826646987983072070371289755791048708),(545,936843840786145422),(546,999917878962077846),(547,1040457422635385037),(548,1013396238090027144),(549,11363757328498918924313),(554,118757793144982),(556,5838921759),(560,123709488029855),(564,129661795582611912733114394),(566,131402243891334),(568,1040453574143295641),(570,9224385467181551575197),(575,262472305979671133941301526556),(578,945889556972060246200029601814),(586,4612109404625277739030),(590,5192923325414011220623764684701848),(593,8043753306917111496837),(596,193520556802127),(597,77378373754329416970027165),(599,1540281106178498585),(610,123160269340830),(612,130857387475110),(615,2398346975800010866710),(619,9445746396616225054879),(622,9445809456357461180636),(625,756685010740740136),(632,139103590449315),(637,1153058405079498792),(638,990895282786115731),(639,7121222419309793493125),(642,1031423831812808851),(644,125358822563987),(645,71939609662750368669941926),(651,1153027618351866013),(654,8191345248066774179987),(655,8412706209390170570900),(656,4612109404625479065625),(657,11363649245956354228265),(658,125908243038405),(659,1860043277261791294),(665,139101174472756),(666,1153060607593291949),(667,1540287703248429078),(668,136349105725449),(669,139104932864148),(672,1720442134777831503),(673,549495783079452719),(674,1648378493358686254),(678,1121500773102297238),(680,1153045214430617753),(683,12618009843414642122777),(689,139103523110999),(690,4612145421327199019049),(692,1878068121400131634),(703,15369412741),(710,136905708208321),(712,139104933036248),(718,1010274528383812660026277462082),(719,1878034033922203674),(721,391851654179627039),(723,2040023),(728,1711436585126035516),(730,1121520016367845533),(733,1135012671898640540),(735,103366039601204),(736,14094960856854770204750),(737,1013428127618293917),(740,1126021967331451037),(741,936857034120347781),(747,136904298913985),(750,3579060199205053571097),(751,7674638263315883761806),(752,14499438108649850052614),(753,67102467358088673296040078),(754,1787965337157812228),(756,32947139744644019507281964),(757,1823994134176776196),(758,15089733919008555704326),(759,123159866187872),(760,15385147558008749203476),(761,9482657902458339401864),(762,972895727683575956),(763,3547445),(764,7785390790851347792020),(765,1769972931565568044),(766,1396146124611772457),(768,3350805),(769,140750441807935),(770,1139536614571647144),(773,3514649),(774,3547417),(775,3219739),(777,3350811),(778,3514655),(779,3318049),(781,9445602257236074447005),(783,138555176222816),(784,3350823),(786,126035017979635242799349786),(787,1139531664957227170),(788,1783483730447679532),(789,14499618272979467206722),(790,1819512527466643500),(791,1842030525603495980),(794,15301525545),(796,8412652158497456267406),(798,19647258425753689154437156),(800,3137847),(801,139103322087600),(803,3547447),(804,14794766178158820032578),(805,14942340130748496445506),(806,210013029621815),(808,3350847),(809,1153045214564909201),(810,100615985537171),(813,3547457),(814,1026900988382969956),(816,1711436585125765173),(817,864771401797632064),(818,1134987379439861884),(819,14610298737421724516418),(820,963850593599782998),(821,819735405523927094),(822,1035908187637710950),(823,1139536612759576738),(825,8264830478786853863454),(826,3514711),(829,684627416702812184),(831,1008886589873487968),(833,103366241001619),(834,8523265057398753345686),(835,3514721),(836,269902968640626434001976442908),(838,657604719426961424),(840,1013430327178821791),(844,140754468692184),(848,8412530547011919970441),(849,4501428926438655279142),(850,136354073264332),(851,7268841412844082880644),(853,1135006621899997308),(854,1116993323170717828),(855,4612122896731656658969),(858,9335183031808640229538),(859,3137889),(867,548888),(868,9445602253387179745425),(881,136904097587350),(884,1139541562978214096),(887,188022595969046),(888,262474118076930293647676858374),(894,990910675546087557),(898,1153060607324987597),(899,99516809379987),(901,515044718680813029445344657553),(904,8301967182756440096913),(909,1031445275443699845),(912,139104932896988),(913,711649014467035166),(915,869298643609600052),(918,118208439959606),(925,15053034108739421585474),(927,66498889887485050399801476),(928,4612122915424159850521),(929,118760477499525),(930,71334740861516989099909253),(931,16980582625),(933,14648255077280829849604),(934,1035946124077375622),(935,100617462030469),(936,9335065917327406284959),(938,16980599033),(941,10939588632),(942,15237433991081509568534),(944,1008892088639291457),(945,824258248953725061),(948,126456051449897),(950,6936818032266821402764),(953,1491011),(954,9445746396616225120463),(957,125355600699432),(959,7969709596305851031687),(962,127008962420909),(963,140752589643991),(964,140753327743152),(965,8302007699759789449364),(966,1031443624297406628),(967,9335065933273479381197),(968,4462608014786254088084278891085960),(969,986391683158745236),(970,1008890439170834528),(971,7121303503895436451997),(974,135804451586196),(975,1035911484024823837),(979,1071986468787331217),(989,14647106643980540108804),(992,7674768869354344947848),(994,120960708944025),(995,1153060608666992797),(996,923334691171475592),(997,9445602263833748193425),(998,140750441922729),(999,139101174423714),(1000,6641530511650326749316),(1002,136349240836228),(1003,1139536614907412668),(1004,1013428677172691077),(1008,123708212748441),(1014,8523368657784918974599),(1017,815235655328145541),(1019,851279847053607069),(1023,100617461989529),(1024,208924121587772),(1025,1153027620096721055),(1027,1013416031312847010),(1029,1107989974220185750),(1031,210015110283326),(1032,1720443783642275871),(1033,7674561686727914750087),(1034,108313439240333),(1035,3383639),(1036,3383607),(1037,3416445),(1038,130857387319462),(1039,103366241173637),(1040,1544786353395785750),(1041,1540282755446104086),(1042,6567757048903082606739),(1043,138003475005588),(1044,9445872506202152960148),(1045,11437373172956055117855),(1046,3383679),(1048,4612122919272450531357),(1049,4612100397426023039007),(1050,1153060609405583580),(1051,1013430876531761305),(1052,105015844151461),(1053,274854729019115366590001463342),(1054,26296424243129542303227924),(1055,139103590695108),(1056,210015110414430),(1057,9076811512392851906713),(1058,14094852763866106617878),(1059,210015110414398),(1060,16711876823),(1062,1720443783441031223),(1064,37783433282871452972195881),(1065,135802303979668),(1067,1139534413736353961),(1068,16711876791),(1069,1013416031178473631),(1070,262470492037476332793191841836),(1071,15237433991081509568537),(1072,140754199961753),(1074,12617949331),(1075,1153027620096893090),(1076,1107986125593690175),(1077,4612122897831369629721),(1078,16711606425),(1079,3449175),(1080,896315842521899142),(1081,1153045214564909213),(1082,515045625780947561594412564625),(1083,1391681012522254396),(1084,103366375415956),(1085,9445602263832338882705),(1086,3416373),(1087,16980385945),(1088,824254950418931862),(1089,972877035583185029),(1090,1013428126947205273),(1092,972895729294188679),(1093,210013029646387),(1094,932349587141902486),(1095,14094852755069543628822),(1096,106114214838408),(1097,1153060605781213341),(1098,1711436584387518493),(1099,208915598639164),(1100,16712122521),(1101,37782326356633689086378022),(1102,106115489980583),(1103,972863841443577989),(1104,4543789646985258791548028705710216),(1105,67707742001203571594543246),(1106,9076816018191838306482),(1107,4612122896731656716317),(1108,309518258860444672981253660708),(1109,711652310518341656),(1110,3137879),(1111,3449161),(1112,1121502422369583261),(1114,1153027619290603581),(1115,17181909207),(1116,1153060609539743969),(1117,28412966863738020437475350),(1118,28412966809694825110355993),(1120,7674552683927042113669),(1121,9445602257235940229279),(1122,549700692219197857197899096214),(1123,117658348167263),(1124,130855843790957),(1125,103366375415972),(1127,118209782268051),(1128,544751954487240799467821211788),(1129,1139516821281816738),(1130,9445602264933125603473),(1131,4095636594410358423596),(1132,1391626030229389320),(1133,99517749108884),(1134,16980582646),(1136,864776896872185881),(1138,118761349423125),(1140,15385134050510213914643),(1141,122060220588185),(1143,136904298913945),(1144,118761685811348),(1145,1139537711398125655),(1146,9187334333252542603411),(1147,1540287703248265241),(1148,869296994543485073),(1149,936844940431990920),(1150,140754200477921),(1151,16712122593),(1152,16711999713),(1154,1153045214363582623),(1155,972895729159970963),(1156,8523409190731657134287),(1157,9076811514592278274246),(1158,77380587633839737316589620),(1159,126459139768406),(1160,123705326993544),(1161,972877035583119493),(1163,1153045214564909263),(1164,1153045214162247887),(1165,9445746394416664912029),(1166,118757524684933),(1167,16711950552),(1168,9445602259984048185489),(1169,815249400767201437),(1171,11363649245956488470569),(1172,136353803935839),(1173,7674638255618497020039),(1174,86871082803225),(1175,103366240837765),(1176,138550612819992),(1177,74357461126311749398634631),(1178,118759873749145),(1179,104465886683271),(1180,124806717800596),(1181,118210654806169),(1182,76473265944715673285705885),(1183,139104060448956),(1184,549700692145365843257385468049),(1185,792725353370058887),(1186,120960775856275),(1187,1031423832416747653),(1188,1107986125795221654),(1189,106115154288692),(1191,1040435979809628310),(1192,963870386419851397),(1193,1013406682913538184),(1194,8117414159882394960005),(1195,7121289985950399873183),(1196,1139534415280095380),(1197,1153045214430691423),(1199,1135011022027219100),(1201,138550613057660),(1202,135804182798469),(1203,136350045839385),(1204,972878135497531540),(1205,1720443782971269151),(1206,102266460979345),(1207,8486322015906839584791),(1208,7896021713497137275014),(1209,17181909175),(1210,968373436358566035),(1211,1116998822943662096),(1215,1026918033095172228),(1217,1117015317564457119),(1219,6494033123002691993736),(1220,6383334645262242160775),(1221,1711436584052031547),(1222,1117010915759415428),(1223,1035947774888738918),(1224,138553901154345),(1225,120960709066900),(1226,4612122915424361177113),(1227,130307430326404),(1229,1121502422705127583),(1230,124809335308436),(1231,932341890560434316),(1232,1040449725315408017),(1233,269902968788186869195566759980),(1234,9445804952207943655600),(1237,16644866089),(1238,116011228913830),(1239,869299743725289634),(1240,74961370777932934717628548),(1242,120960775921797),(1244,1026939476390346884),(1245,3456759802610970293228846808983953707041439748),(1246,932332543772033160),(1247,123709756448921),(1248,16980582615),(1251,6493970066010503446663),(1252,6494042131301458346120),(1253,136903963369620),(1255,16712122561),(1258,262470492037476332793527459884),(1260,1035953271506206761),(1261,810733705035423879),(1262,8117490733720443977873),(1263,936844940431990924),(1265,14563328024),(1267,936845489248256133),(1268,14020088513050138124341),(1269,16711876801),(1270,62871669742819887648219278),(1271,6198822165229935296552),(1272,1139534415279980692),(1273,1153060609606852828),(1274,8154023878365960175647),(1275,126457663250569),(1276,136903760986136),(1279,74357424381469331744276614),(1280,972870438916137095),(1281,972864940955279495),(1282,118757524668551),(1284,120960977502356),(1285,125909249466541),(1286,129757876101284),(1287,707149264204210309),(1288,129757876101316),(1289,6752265023136403062824),(1290,1108004270018969750),(1291,1540287703718486038),(1294,1067474069576982676),(1295,123709488013469),(1299,1387141674270367764),(1300,1396151622304153622),(1301,120960776290437),(1302,887312492832915590),(1304,139103321686044),(1305,136349911621663),(1306,626464157218677831915835392145),(1307,1153045214564941969),(1308,1062976519612522641),(1309,123709555318977),(1311,105015575683230),(1312,118757524668439),(1313,1153060609606557853),(1314,136350046322785),(1315,1139548160517439645),(1316,17181909145),(1317,9076770979996205965462),(1319,986375740105851020),(1321,139103321653272),(1322,118761350340756),(1323,756690505815302184),(1324,1008928926910234782),(1325,16711950489),(1326,1365185175439622160390),(1327,1031445275376517253),(1328,2040033),(1329,1031448024223162516),(1330,9076798002144061571207),(1331,136904097587335),(1332,74357461301979076927676551),(1333,16711950551),(1334,139103590695076),(1335,140754200232147),(1336,139104127328388),(1337,3800466176181140906025),(1338,14093875475599671697463),(1339,1108016365720846471),(1340,139102650605721),(1341,1031427681043259561),(1342,8117436686676624883860),(1343,968373436022988947),(1345,1153027619224363172),(1347,139103322161238),(1348,74357719596934551949320338),(1349,1396151622304178198),(1350,11437373174605322559513),(1351,860288145685758111),(1352,9076766458802244731033),(1355,99517749035161),(1356,972885831676248197),(1358,118757524660360),(1359,6678405983748827086872),(1361,136903627669652),(1362,1108010315655078054),(1363,711652309847171095),(1364,118757524570245),(1365,855784545857036423),(1366,139103321989303),(1369,16644866151),(1370,86871083065409),(1371,86871619936321),(1373,15237433991081979469849),(1374,125354526957592),(1375,1139547610292175065),(1376,8264965591174996852832),(1377,14020088513049064284205),(1378,16980582553),(1379,1153027620096917669),(1381,16980582583),(1382,1031424932129742981),(1383,1139534415548506271),(1384,16711950519),(1385,16711688345),(1386,1013416031312691357),(1388,1013406682913554568),(1389,139103724937380),(1391,125358352932996),(1392,16711688375),(1395,136901345706137),(1397,1116993323573371012),(1401,1116980129031184516),(1402,1108012517094187174),(1403,1117016417478754461),(1404,1013430876934512785),(1405,1117016417612955807),(1406,16644882533),(1407,1116984526607818884),(1408,1139548160047980764),(1409,77380403053827703516528799),(1410,1153060606586519697),(1412,6678505071188846551193),(1413,1873531533537984534),(1414,16980582616),(1415,126459139260440),(1416,126454038077464),(1417,1139516819469754525),(1418,1117023562760503398),(1423,136352327540761),(1424,1117016417277452492),(1425,140752589619405),(1426,990907376675242008),(1428,1139547060267884750),(1429,9445795929614452318384),(1431,9334921801041160978591),(1432,1387141674538803220),(1433,1139547607807819828),(1434,6862963503626974257287),(1435,12953395363),(1436,16644882473),(1438,69219305189674169667272909),(1439,11363757328498919055401),(1440,945889561694426729069674815510),(1442,1026904284836732952),(1443,127001042673703),(1444,126458870366249),(1446,1040432130780553366),(1447,92919873872017),(1448,2398346975800010866708),(1449,9150274191577006022788),(1451,85772108308545),(1452,126458870407264),(1455,9445746397716005118097),(1458,103366241173657),(1459,7895967656007152246870),(1460,135252212474006),(1462,990895282651799685),(1463,932341889620869256),(1464,14094852751219776282646),(1466,139104865722574),(1470,1076479072627450006),(1471,66799645494767073151221893),(1472,121509860581509),(1473,11363757328497979400217),(1474,8449613206687204286623),(1476,120960776052883),(1477,1135030266232430748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a62c088ff0fd5 0x20ec4f483c7112d 0x12b425882551036 0x2a3429081030c7e) (w 0x1dcc3d9830d099e 0x273c2cc80f5059a 0xa402484f51202 0xa9402680e9006a)) (q (w 0xada014c2450b02 0xc3c14e889702a6 0x1260678706806b 0x279a026c48f1289) (w 0xc940ee40cf92da 0x29240ca86e681d3 0x54e38487790baa 0x13ec22c81b70e49))) (q (q (w 0x175439e8ae10ede 0x10aa0a9ca6102a6 0x854215424595be 0xafe49a81dc854b) (w 0x772179c2970f81 0x2fc09442f7903e 0xc6c1b7405180a2 0xca403e42f986e6)) (q (w 0xbf61d78793149e 0xc0604d89e700d5 0xc3e5b684fd09c5 0x297c1c48a4f0a3d) (w 0xc6e5c0806d1326 0x1e3a192ca1f03b9 0x854508435f880e 0x6843b843898a5a)))) (q (q (q (w 0x27bc06843d182a6 0x12642518a55128a 0x1c9438486cb01aa 0x117c0c7819b0346) (w 0x1dc439e83d10dce 0x10861d783ab02a6 0x295a069c0d303b9 0x108e0a9877101aa)) (q (w 0x108e21183d10dcd 0xc22233c54d03b9 0x1dea27dc46b0982 0x299c08c84e30716) (w 0x63c39284fb0dc6 0x54c3b880290efa 0x108c4e58aa30842 0x1b9c290876e89f7))) (q (q (w 0x133426289ef1426 0x772262c4a10eee 0x131409842ab8556 0x1b2c373845f1182) (w 0xfcc1f281a30342 0x1e0c2358309093e 0x108426681530ee2 0x4da24fc4fb0846)) (q (w 0x1b9c22f8a05079e 0x54c3b8873d0342 0x68437343cf83ba 0x147e0a9877108be) (w 0x1b2c2e584c501a1 0x1b9c0cd81a30e12 0xc241f983e507a2 0x10cc21684190836))))) (q (q (q (q (w 0x1e0c39e849f0a3e 0x108c21081530ee2 0x63c3b843d189f6 0x8da24fc72502a6) (w 0xc3c18486fd0056 0x1dfc21983e109c6 0x1b9c158845f0a3a 0x68c0d083cf0d96)) (q (w 0x1dc423b847d0e12 0xf4424f842102a6 0x1dbc1b387830846 0x53c3c184fb0eee) (w 0x684373842308be 0x54c3b881a30d96 0x4c444189ee829f 0x127c22f814f03ba))) (q (q (w 0x1b9c0d186cb0846 0x53e0a987710342 0x8de22e80d90fb1 0x772184c5cf0a69) (w 0xb0c0ee41c7838e 0xb1e16381dc8587 0x772173c2e703b9 0xc5c0ee430f9016)) (q (w 0xc8e19181dc862f 0x77206dc0db03b9 0xac407242c98592 0x37606e81dc81cb) (w 0x772065c0cb03b9 0x38c0ee40c7818e 0x7360e681dc81c7 0xcea153c2a703b9)))) (q (q (q (w 0xaa40ee433b8562 0xc7618e81dc8553 0x7720e7c1cf03b9 0x75c0ee41d583aa) (w 0x76615881d883af 0x77219bc2b1066d 0x232c0ee43338666 0xf3e2f981dc86cf)) (q (w 0x7721e8c7f703b9 0x24ec0ee4421925e 0x127e46d81dc8847 0x772262c94903b9) (w 0x23540ee44e3928e 0x147649c81dc89f7 0x77228fc2b112bd 0x1d8c0ee452b92ea))) (q (q (w 0x14f639f81dc8a6b 0x7722a6c97103b9 0x21e40ee45538d42 0x142628481dc8afb) (w 0x7722c0c92303b9 0xcbc0ee45b99242 0x172e53e81dc865f 0x7722f3ca2d03b9)) (q (w 0x29fc0ee45f3906e 0x187654b81dc8c33 0x7721e1c3c303b9 0x14140ee46238f8a) (w 0x18de42981dc8a0b 0x772198c33103b9 0x8340ee463b95ce 0x195e48381dc841b)))))) (q (q (q (q (q (w 0x77233cc88303b9 0xb3c0ee43d587aa 0x19f643881dc859f 0x772349c74f03b9) (w 0x2b340ee42298452 0x7160e281dc8d3f 0x772350c94f03b9 0x1a0c0ee46cb953e)) (q (w 0x1b3e53d81dc8d07 0x77236cc85703b9 0x2c240ee46e3900e 0x1c1e5b281dc8dcb) (w 0x772384c2b111e5 0xac424e42c18582 0xe861d081dc893b 0x77218fc31f03b9))) (q (q (w 0x216c0ee457f8afe 0x6d60da81dc8e4b 0x1f42052c2b10149 0x2e240ee473d8562) (w 0xbd615882f48e7f 0x7723a7c86503b9 0xac44ed47599416 0x70e0e181dc8563)) (q (w 0x772005c00b03b9 0x258c0ee4763937e 0x1dae48981dc8ecb 0x7723bdc7ff03b9) (w 0xc9c0ee477f9262 0x9fe13f81dc864f 0x7722fcc5f903b9 0x74c0ee47838f1a)))) (q (q (q (w 0x35e06b81dc83a7 0x7723c6c7f303b9 0x8b40ee46ab8d56 0x1e163c281dc845b) (w 0x772104c20903b9 0xef40ee4397872e 0x12602481dc877b 0xaf20eec40b0139)) (q (w 0x14443ef41bb8376 0xb4a3ccc0290f1f 0x17543e6407780ee 0x1e643bb8411067a) (w 0x1b423d7c6331032 0x77c0c882130d92 0x1ddc2ea82930f5e 0x6543ed46c98f32))) (q (q (w 0x1b2422587e50ea2 0x1e643bb829d0ea6 0x5fc39746c98e26 0x1f6a364c7130d92) (w 0x290c22d87e510d6 0x1b2428b872f0b2a 0x1b262b587530baa 0xb26154831d0591)) (q (w 0xa920a5c46f0295 0x1c9a152c44f082e 0x11743c5446f8e16 0x11ac1e586a48e17) (w 0xb7606c82dc8797 0x39c5758b710e6d 0x7fa235c82d102e 0x10fa0ffc87d1036))))) (q (q (q (q (w 0x20b440b875d1682 0xedc53882988ea3 0x15c41634753927e 0x1b6c4bb89868f17) (w 0x103418047af844e 0x246459484e08603 0x1f0e2e782f88f83 0x200a3e2c50f0fb9)) (q (w 0xbe62e782f9165e 0xd643e881b0069 0x1f7a3e6c029121d 0x1f8a3e8c0290a1a) (w 0x2d9c1e747d994b6 0x2d3c36843cf8a0a 0x1f6c1dd81df0346 0x164a1ddc3cf0fb2))) (q (q (w 0x4941dd856d13f2 0x1f8c3d887cd0fc6 0x1f921ddc7e31492 0xeee1dd87e3158a) (w 0xeec3d088590fc5 0xf3e3f1812513f2 0xf3c09289f913d5 0x1e643f143cf8fc6)) (q (w 0x20921e7c3cf0eee 0x34c09b45058556 0x106c20c81a68da3 0x7f60fe8af4834f) (w 0x217c2ab8485006d 0x20b440b84a501ea 0x77c0f28b14806f 0x121622c873683cb)))) (q (q (q (w 0x20b440b84a51089 0x1f7610a8ade8fb3 0xd3a3f8c29706e5 0x104c328843b01ea) (w 0x277a21dc83b0b3a 0x12644ee459d80ea 0x8261048ada8ca3 0x1e023f9c5a70f01)) (q (w 0x2b2c3b747f794c2 0x1df422f86e7045e 0x1dc40a787770052 0x1de43f9878102a6) (w 0x16142c847ff8fee 0xa43be822f0ede 0x1dc40a787f30eee 0x1b9a0a9c78102a6))) (q (q (w 0x53c3ff8153158a 0x53e3c087f70ef2 0x54e2e8848d0351 0x1c740bf8acf0e6d) (w 0x16460a9845b091a 0x1cda373c4bd16bd 0x1d9c3f184591626 0x54c22d844f0b22)) (q (w 0x164650b87e282a7 0x12342a8815314a5 0x1ad40a741538ba2 0x143428985b30ff2) (w 0x1a943fa899706fe 0x22dc34c8767093a 0x123414c83b7089e 0x263a14cc87f0ba2))))))) (q (q (q (q (q (q (w 0xa621bfc6a50052 0x120c1bf429982a6 0x53c30285110922 0x117405243b782ce) (w 0x1a9428686990ff2 0x190c3a387e30fea 0xa641db85d10526 0x144c0e0448382a6)) (q (w 0xa641db8483029e 0x12d4352415382a6 0x1f5c2b1822c8383 0x14cc2e886d90ea6) (w 0x16fa116c48d02a6 0xcc435a42998a66 0x1d9c3fa850d0ff2 0x17343a3848d0b6e))) (q (q (w 0x28c40c98a528663 0x1ef2198c3310666 0x8b419883b78e8e 0x120e3e887e28663) (w 0xeee11683bb0661 0x1cdc39f8a010701 0x1d1c22e85f3077a 0x4940a68459091a)) (q (w 0xcc61dd822d0662 0x246c1ddc1930e39 0x21fc35286ff080e 0x1a6422c873709ae) (w 0x2bf21dec48d0b9a 0x1fd41de845d014a 0xedc1988a870e8e 0x158c5434331845a)))) (q (q (q (w 0x1a9c2fc43b78662 0x36c2f989b50866 0xf9446043bd8ef6 0x50c09f84c30faa) (w 0x158a248c17302f6 0x964208449d80ca 0x9661a58819105a 0xf4434182f70fa9)) (q (w 0x2aac15387671102 0x2bac06e853485ef 0x16c3ea42f785ee 0xc6a208c14f00c2) (w 0xa7c177431b81be 0xa428686f8853f 0x14d647285ae85df 0x1022a8c6cf029d))) (q (q (w 0x1f143ef4041911a 0x123439045638052 0x59c19845638ac6 0x1e820b3c563029e) (w 0x1bcc11581671596 0x1d542db4167879e 0x1b243d043318b8e 0xcc42998acb11ba)) (q (w 0xf3c37981670f62 0x109c36482988663 0x237458687a10ae2 0x1ec41e786f31596) (w 0x1bca0b3c33102ce 0x1d0c4dc4299879e 0x108c20b845301b6 0x52c30c4331879e))))) (q (q (q (q (w 0x179c1be80e9062e 0x17d42118623036a 0x28120a5c0db08a6 0xcc22b1c45301b6) (w 0x108c2b1814b0716 0x86c0a7414b879e 0xcc62bd85be8437 0xdd20e7c1cf029d)) (q (w 0x1d7a2b1c5d90502 0xaac16345b38eb6 0x35a063c0c70ba3 0x173c19340d78646) (w 0x179e0c28736864f 0x17e608481130fa9 0x33c1cf8af302f5 0x3a40a5843508de))) (q (q (w 0x1d9c3938085062e 0x3a40cc871c873f 0xe7c1fc80a288df 0x166423e846f0db6) (w 0xc8c402871d06a6 0x1d9c181853301d2 0xe7e0a584a5099a 0xfc01e85070ff1)) (q (w 0x1f543fa812d0a1a 0x255c06b81d515e6 0x1d3c38382a9051a 0xcc431b82cb0ece) (w 0x35e16581b11336 0x10fc1c984950f49 0x754288896e83ab 0x231c40786bb10de)))) (q (q (q (w 0x11643d141d5886a 0x2bd40ea446f8e62 0xcf41b1889d08de 0x53c154828d06da) (w 0x4ac1068707038a 0xc9c3b283310c6e 0x52c16580d70362 0x1140ea412b857e)) (q (w 0xa34023836d067a 0x53c154854d08de 0x4b410687070afa 0xc9c3b280d70256) (w 0xcc431b814b086a 0x52a022c2cb0362 0xaa4383404788de 0xb2c02285d9158e))) (q (q (w 0x85420189ec808b 0x18740ed842f14aa 0x13ec13486790ec6 0x44059872711f2) (w 0x52c21a81230a9a 0x11418b832301d2 0xdca059c131140a 0x2cc329829702e2)) (q (w 0x1a2059c45d0262 0x244422e876b140a 0x48a034c5d90166 0x6c410788c3059e) (w 0x1c9a059c323086a 0x4c40598b371506 0x17640a58a05026e 0x1a622e804500d2)))))) (q (q (q (q (q (w 0x1cc438a81810da5 0x292452240b386d2 0x3a40da85b9008e 0x1fba06bc069008a) (w 0xa041b94123873e 0xc8c0da872706a6 0x1a406b80b3008a 0x11a059c04501d2)) (q (w 0x1754522404780d2 0x11c059804501d2 0x48c2ea80b2808f 0x11e0228069008e) (w 0x3a438e81230bcd 0x26bc13f4069808a 0x11c0228323036a 0x1143f78069008b))) (q (q (w 0x11c0da86e2808b 0x53a022c0db008a 0xfa4049404780ba 0x89414584ff013a) (w 0x14d4513405d80be 0xdfa034c87d1036 0x3543854093967a 0x35e298855c8167)) (q (w 0x1a62091c1130269 0x85c0a7412b879a 0x125c243800e8297 0x6c6448814e82e3) (w 0x1f8200ec01d013d 0x41c08880150d4e 0x1cc40c386f4813f 0x2d5c3b041b5956e)))) (q (q (q (w 0x65c02f86c483ab 0x1b0a0edc7030e46 0x60c0c5801500be 0x281409b810703b6) (w 0x76e22e80db0262 0x76c06d845d12d1 0x24dc24f8a8e83b7 0x1174098420d854e)) (q (w 0x27a107c1db01a6 0x4940a6820f0f1a 0x24440ed815106ca 0x17ba0edc1db01a6) (w 0x1cca107c1db031e 0xa434f87350a1a 0x43410787370e46 0x1c8a107c1070222))) (q (q (w 0x29a10bc67f031e 0x83c33c40a7956a 0x4440838217014e 0x712053c1db021a) (w 0x83e3f781c58b0a 0x85e06d81db014e 0x71413fc19b0e39 0xa06053821701b6)) (q (w 0x8341ae80850921 0x114c2c087370db6 0xd94092814d054e 0x4c409681a303b6) (w 0x29c10b80db038a 0x34c107420d8502 0x8340c1818f0e2a 0x56a053c1db014e))))) (q (q (q (q (w 0x56e036842102d2 0x5a636081a10da5 0x76e0ce81a30de9 0x21412f85530129) (w 0x2a3c17085810d26 0x25627182e700da 0x20e44a1420d81ba 0xf44039867f06ce)) (q (w 0x2a3c1ad80dd0196 0x119c0e282e5098a 0xa9c3ab87ef0b0a 0x250c4bf8366841f) (w 0xf4419780731312 0x131454780dd0d96 0x161423381c505ca 0x83c0d0814d0dfe))) (q (q (w 0x6d40a88365054e 0x83e05381db02d2 0x1b2c33d85850129 0x544153814d0dfe) (w 0x2b042c2820c812b 0x2540d087570fde 0x5a4107811d022e 0xd9415381b503b6)) (q (w 0x97c1804095814e 0x836042811d03da 0x138c0368553012d 0x2bac20482f701ba) (w 0x26b42b5858508ea 0xd74042820d05c2 0x3740ad4097854e 0x56c5688aea82b7)))) (q (q (q (w 0x2b443b3415b87a2 0x1bfa04bc09702b6 0x29840adc737030e 0x25e0538095012e) (w 0x1b2c33d84e31579 0x1be4370811d022e 0x1bfc36080290316 0x25c0a880a7054e)) (q (w 0x83e28686d4841b 0x1a3436b80dd09c6 0x1b6c08e81170052 0x25c106819d125a) (w 0xcbc1074097854e 0x119c36b8b69151e 0x24b436d80290b0a 0x2d12106c097033a))) (q (q (w 0x7cc547814f065e 0x1be417286cb0dc2 0x161423381c50316 0x53437f86c10052) (w 0x29c1b282a7041a 0x1bfa0a6c09702a2 0x71604a80a715a2 0x204a106cad10129)) (q (w 0x250449b8afb00ea 0x1d9c0408443151e 0x1d4352420f881a 0x15bc101847513be) (w 0xb7c38882f70ad6 0x83c206830f0d42 0xb9c34187d4842f 0x85c1ae8a8f07a2)))))))) (q (q (q (q (q (q (q (w 0x83439b8767041e 0x25c0a681c5030e 0x64c37f4095812a 0x75456880978e3a) (w 0x57a04ac0a7012a 0x11fa053c13f0196 0x1434336414d877e 0x1d9a0e2c7670052)) (q (w 0x1d22106c37d14c2 0x14440a78b370342 0x1d9c01485b30cda 0x836106867f06fa) (w 0x83427881c50cb9 0x14341bf41c58cca 0x7141d983ad0772 0x8341c1883f0cba))) (q (q (w 0xf941e541c58cca 0x5a60ed8168842f 0x128a0e5c2310395 0xeac22341db81be) (w 0x97e20582f28463 0x17a2067c007019d 0xc02e42818a32 0x17628d883a8007)) (q (w 0x2dfa145c5191345 0x9a403f42bf80da 0x5563cb815480ff 0xef20ffc30d03fd) (w 0x140174269808a 0xbe1ad8260800b 0x53a129c59904a5 0xa1c0a74261850a)))) (q (q (q (w 0xa1e144814e850b 0x53a0e4c1c9029d 0x9e40a741c7838e 0xa26148814e84f3) (w 0x53a148c293029d 0x9f40a74293852a 0x9ee13d814e84fb 0x53a032c065029d)) (q (w 0x1840a7406380c6 0x16e02d814e80c3 0x53a0e6c1cd029d 0x7bc0a741ed83da) (w 0x7c60f8814e83df 0x53a0fbc1f7029d 0x7440a741f583ea 0x7ce0f9814e83a3))) (q (q (w 0x53a109c213029d 0x8640a742118422 0x8061038200829f 0x762101c2070405) (w 0x81c03541d9840e 0x81e0e784ee80d7 0x13bc275824703b1 0x91e0fa85068433)) (q (w 0x91a14ac1a10cc5 0x117c3ea42478b12 0x16542e983d6859f 0xe040e285a9041a) (w 0xa42d983b9075a 0xb3e16781250faa 0x19fc45b85d50529 0x83455180e50b6a))))) (q (q (q (q (w 0x1f54167867b082e 0xdb40f68318852b 0x4841ab872d05be 0x174c53742f3859a) (w 0x83407287d5085e 0x29bc2da42f7859e 0x1f5410682f70ba6 0xc06148837285ef)) (q (w 0xbde17b845b0fa9 0x39c2c28b691161 0x19ec2ab843f0cd6 0xa43368393059e) (w 0xcf43f8430f894a 0x1af40cf880f0d1a 0x65400a830f0cea 0xb3c33d81c5094a))) (q (q (w 0x1f5414a86690baa 0x5617b867f0cc6 0x520e2c50d0cb9 0x19ec17b867f0342) (w 0x14443364015859e 0x81c0e242958052 0x541c1820d052a 0x7163ea80290cda)) (q (w 0x1b4106c29312a5 0x4a400d82b8852b 0x162c548401b817e 0xa14030809c85ef) (w 0x7cc0e2430f80de 0x77614981dc8647 0xa437c8ad30f6d 0xa1c13e8232864f)))) (q (q (q (w 0xcc61868a26865f 0x13ca0e0c4b90381 0x15821adc52f070e 0x8c21b1c2910bb2) (w 0x9ac0be4367875e 0x24405484d504da 0x39439e855b0ac2 0x1cdc36d80750526)) (q (w 0xeac3de81ab033a 0x26741b184070dfe 0xf6c0e881cf015a 0x1444203835b0a5e) (w 0xebc1d583670ff2 0x116c22e848b070e 0x101c29783628153 0x396468892a815b))) (q (q (w 0xe604e80390131 0x1aa0bec0df15d5 0x32409840238046 0x746031840e8357) (w 0x2a7409a81110389 0x41e08381aa8223 0x6ae08889370389 0x444135c0470389)) (q (w 0x48e023812284db 0x7121b1c0650269 0x4140e243678192 0xe1c219410b8216) (w 0xe2c47843698932 0xdfe023813486fb 0x29941cd81711069 0xfc44d24171882e)))))) (q (q (q (q (q (w 0x14b43378171098e 0x53c156832e82e3 0xe2c21142f785ee 0x4465548110865f) (w 0x27fa1c0c1cf0c75 0xfc50a4383882e 0x73c163403f8076 0x2d621cfc5090556)) (q (w 0x11c3ca43ad8052 0x19ca1d7c131026a 0xebc44c845912ca 0xebe22f88590f46) (w 0xb7c17282fb029d 0xbee0f6823285cb 0x712143c2870435 0x5ec09f8141166a))) (q (q (w 0x14441d743b982ee 0x7121d7c0290fd2 0x73c1e143bd820e 0xebe1d787ee877f) (w 0x53a1e1c0650259 0x1bc00143cb83ea 0x1be1838b308007 0x1cc1ebc05b138d)) (q (w 0x19544a081c5050a 0xb8411f821287b7 0xf9646c82bc85c3 0x224a1f1c3e31655) (w 0x71c10d43e98522 0xfc60f7803d0466 0x7bc213803f0421 0xaa40e285b7121a)))) (q (q (q (w 0xb2c16180e30aee 0xa4429981d30452 0x38e0f88af4807f 0x2400780130389) (w 0x142c132808e8013 0x115c329839b110a 0x3e25c839907ee 0x84a009c03103b1)) (q (w 0x117426f403187e2 0x1c0068014811f 0x10741d142c38022 0x157428f80908737) (w 0x2c8c004409186e2 0x1004240800886e3 0x11740478b2309b6 0x41c0e8826c811f))) (q (q (w 0x1e1c1b8410788ba 0x22136c44f1232 0x5b21d1c905097a 0x15e400a82e901be) (w 0x23404485730af6 0x15240fd826f06f6 0x162416186550956 0x18c00a408986ae)) (q (w 0x7241914047808e 0x2dc1e1408d85ca 0x7261d787da82db 0xc410d80630389) (w 0x34c37282c904fa 0x22063c1cf018e 0xa8c31242c3810e 0x183c2fd813b0b36))))) (q (q (q (q (w 0x7fa09dc2770c62 0xa1a13bc06f0502 0x340e24287838e 0x1bd2003c011000e) (w 0x414023400d8392 0xa1404e4011826e 0x7c40a7409d80e6 0xaa4452410584fa)) (q (w 0x6ae48e81aa850b 0x262a151c0450ded 0xa8c3da42c9860e 0xb9624380088547) (w 0x1840ae813f0029 0x1f2424c807500b6 0x73c10840158526 0xc8e0c9870c85d3))) (q (q (w 0x7721bdc1870e61 0x37c52f41dd80ea 0x87c14586608787 0xa2e06c82ce843f) (w 0x11a167c2151325 0xbde0fa82f7119e 0x26a1f4c5cf07d1 0xa4c04dc7c90586)) (q (w 0x1c17c42c380ca 0x26c202800885f3 0x18aa1f8c2930f92 0x50402043f788ca) (w 0x2cfc29182808807 0xadc11182b88503 0x8d415682fa8447 0xbda17dc2e305be)))) (q (q (q (w 0xb0c36d42f7800e 0x22161c3f907fe 0x15642b9854b0792 0x68437f43c98ac2) (w 0x103e2d38a790813 0x105c06487ed0389 0x109e207827e8843 0x226439e82b10705)) (q (w 0x105c22889cb1456 0x103c21380290b06 0x35421642b188ee 0x10d437f838393c6) (w 0x1c7423b81a1082e 0xac6158880508fa 0x1c19e82fb067d 0xac62d382b085f7))) (q (q (w 0x2a3c11982ad05c5 0x8c435242ad800e 0x35437c433f8162 0x13045c2440f8e32) (w 0x144c19f87f4884f 0x29b400984ea885f 0x171c29689f30ae6 0x111e2e6826c8027)) (q (w 0x1a941cd856b0b91 0x12ec2e184070802 0x1fbc22784f502b6 0x47a1cdc5a70562) (w 0x1fe40ad84bb1456 0x113c20b84770736 0x1c2d382b10fde 0xe6e02d81c4823f))))))) (q (q (q (q (q (q (w 0x10d41c1c4170705 0x101c0e04465824a 0x7062e687c109b6 0x47a0eec06503b9) (w 0x2208fc47708ca 0x17341af86990eea 0x169c08f809686bf 0x70622b81c088cb)) (q (w 0x12ec233c1830e6d 0x47c38e82b10fde 0x103436d446f8b4e 0x11dc237819709b2) (w 0xac43f7846508ae 0x47e2d3811f0e3a 0xac64f9852d0791 0x88a13dc27b1391))) (q (q (w 0xc440dd42238bee 0xf260ca871c8377 0x1c23b832d05d5 0x47c3de87ef0792) (w 0x47c1e685a70dfe 0x27cc2d082b085d7 0xf3431382910563 0x6543f7432d800e)) (q (w 0x1e5c0bb44658e3a 0x1c08c813f09fa 0x5de00385168233 0x2db403680610f21) (w 0x5540ae446f800e 0x1c066813f09fa 0xd4c4c1817888ff 0x16c3d7825f07e2)))) (q (q (q (w 0x263423f81c50102 0x1cdc0cf86db08de 0x6c2240c00710d6 0x2db4030831903da) (w 0xca40b041b1800e 0x1ea4179896682c3 0x20143f782910902 0x1c7408f87bd08ee)) (q (w 0x12063f7880508fa 0xcfc25f858714d1 0x1d40724487882e 0x2ce203ac0070816) (w 0x109c4c940e5890e 0x3940e280cd0232 0x11f438e89ab0786 0x120423b811f0f7a))) (q (q (w 0x1fbc37f82eb100a 0x1fbc37f89670b4e 0x97c29c40cd8b4e 0x2ab43d440e58096) (w 0x12e41524119845a 0x1c56a422d896a 0x9b62ec826c84bf 0x29ac08f87bd019a)) (q (w 0x48c1b340cd819a 0x105c4f18b251456 0x334091c125086a 0x18c2fc42a588ee) (w 0xd9e23b812285d7 0x10ac10a85f91495 0x15d42d089e31456 0x10d429689f3106a))))) (q (q (q (q (w 0x26ac1e6812508ee 0x47c066880506ce 0x11f41c1871c823f 0x11dc21a87ef023e) (w 0x2ce208fc0cd024a 0xa9422b80d90842 0x105c592811f019a 0x3340928477086a)) (q (w 0x2dba066c0cd0762 0x5ec4c6806d00c2 0xab208fc289010e 0xbcc090826104f2) (w 0x11fc0e241218b16 0x11bc144c98d04c3 0x14b43c48b74854b 0xd941e68291065a))) (q (q (w 0xcb600387ce85e7 0x259a1b3c4650dfd 0xe0e37f87ef05f2 0x221e1c877144d) (w 0xa92205c4990912 0x240bc84890102 0xa9208fc983023e 0xa920bcc49900ea)) (q (w 0x267c1eb80090912 0x5e408f835300e6 0x1c148819f0db6 0x47e37f87ef06ce) (w 0x1cda0bcc99f0d49 0x1fbc37f811f10d6 0x259a08fc383100a 0xd9c08f87a90242)))) (q (q (q (w 0x1ef208fc7ef0dfe 0x2c7a090c71d0336 0x47e3f786ff023e 0xa22152c00710f5) (w 0xcfc243831b0912 0x14443fc89ab1342 0x259c0cf86db0f7a 0x1bfc1b381a10fde)) (q (w 0x8ca08fc11f0fde 0x1c1a94233800e 0xc6e00383d08513 0x219a18cc0070631) (w 0x1c4694353800e 0xe0e00387ca86cf 0x16021d9c0070765 0x1c14643d1800e))) (q (q (w 0xf5e003893c851b 0x19f2210c00712ad 0x1c30d4427800e 0x11fe00389ae88cb) (w 0x2312240c007151d 0x1c1904487800e 0x122600389408643 0x28d2245c0070c4d)) (q (w 0x1c3424491800e 0xc7e003831e8933 0x19ba055c0070155 0x1c08d449f800e) (w 0x8fe003823e8237 0x3420fcc00703f1 0x1c0aa40d1800e 0x128e003879682ab)))))) (q (q (q (q (q (w 0x14f2255c0070f85 0x1c0db44b5800e 0x12e600385b8836f 0x2ca25dc0070e49) (w 0x1c04f40b3800e 0x9a60038268813f 0x31a1dcc0070771 0x1c1ed40c7800e)) (q (w 0xc6003803087b7 0x5c201fc007007d 0x1c1704171800e 0x1ef4136811e800f) (w 0x13060bf873685c3 0xe404c846d0f4d 0xd5c23f82490496 0x1764206838306e6))) (q (q (w 0x1234116835e8073 0x111c08f422d889e 0xcc40938a8a86bf 0x61c39b84610f52) (w 0x225c35986470bee 0xc3437f811f019a 0x47e1af880505c2 0x11a170c0ab0389)) (q (w 0x43c09a85f50192 0x36606c837c86bf 0x47c092843513c5 0xe0e24681c086fb) (w 0xbce3de82f31565 0x143c21583870fe9 0x85c2ae4387892e 0xf8c4148b7d088a)))) (q (q (q (w 0x127c296811b0bf2 0x143c3fa817101b2 0xbcc1c386a505f2 0x1fe43de83cd0256) (w 0x47c09289e3082e 0x278c1af411b886a 0x27da095c435024a 0x2c9409789b11716)) (q (w 0x1fd405b80d914aa 0x43c095850f144e 0x17dc41688110e6e 0xc4c44a86b30d52) (w 0x105c4f1811b100a 0x1c7408f8125086a 0x46e3fc87a90fde 0x8441b3802d00fd))) (q (q (w 0x6cc2558375025a 0x11c2016c29100ca 0x151c1cc855f042e 0xf34148812316ea) (w 0x1cda03fc7bd023e 0x1aa441688110256 0x47c03f8805112a 0x10ba03fc7ef0e3a)) (q (w 0x49421a89e30d32 0xb82091c3cd023e 0x278c3f6833f01b2 0x36620b8435024a) (w 0x3643fa81bf114d 0xa743f7871d023e 0x46c03f8123100a 0x22243a6407f8f52))))) (q (q (q (q (w 0x47c092843513c6 0x48e5ba83088237 0x4ae14d88691115 0x17d40998a590df9) (w 0x4ac15d80b7077a 0x1acc35485f7105a 0x292c44487ef112a 0x105c21a812513c6)) (q (w 0x23ac25081150b16 0x48c4028313023e 0x36452587f5037e 0x49421a841713c6) (w 0x126417b858b0e3a 0x1fc08f81150236 0x1fe3de826d0f7a 0xa7405d80c10001))) (q (q (w 0x2ee13f807e8003 0xcc2060c383023d 0x7a432385f70002 0x225c44d81830d66) (w 0x201414e830b0686 0x1f4c06684350182 0x1fc38e811f024a 0x63fc80bb0fde)) (q (w 0x1b6a05dc0bb0fdd 0x1c7403f8363032e 0x115c00087a9022a 0x119a060c11f0176) (w 0x1fc38e84171086 0x2ec060811f0b0e 0x1c7423084668183 0x3363d4807f0176)))) (q (q (q (w 0x151c00740018002 0x2ec2e681c11652 0x332007c001023e 0x13d403f80c10aca) (w 0x600788050002 0x4d409880c5008d 0x17e4023889e801f 0x47c000800f0212)) (q (w 0x1fe59c800186fa 0x2ee07d8a0f0fa9 0x47c03f80d91355 0x49c58540018002) (w 0x16641a183c300d2 0x292a03fc30d053a 0x1c62060c3b30226 0x169c00040c5836e))) (q (q (w 0xa446e87fa8003 0x84c102821a819b 0x3ee17786f681b3 0x1cd2084c5650ff5) (w 0x4243d24113831e 0x4560c886da8213 0x1a9208dc1410465 0x1362049c0930152)) (q (w 0x6c220411f95f6 0x191443e860b0cea 0x2a453141238c7e 0x4ae17c87bc824f) (w 0x6c27c88e91375 0xa74169864d058a 0x6e420881b0b32 0xd3c1f883f70c9d))))))))) (q (q (q (q (q (q (q (q (w 0x4a4037804b00ae 0x20c08d413382ca 0x279c57587d5111a 0x20e20280870886) (w 0x1a945758155149d 0x144400a846f06da 0x4cc05b80830816 0xa5c00d87a90caa)) (q (w 0x150436d853f067a 0x67c1ec8841101e 0x206c34086bd0782 0x1c74323860d0bee) (w 0x19dc33888170cea 0x1f4c2528591032a 0x166437f87bd0ffa 0x1f8c3fc812b100a))) (q (q (w 0x1b9c04840158002 0x14e419e8477081a 0x9cc41e83c30a52 0x1c7405e831304a2) (w 0xa742ec88050b32 0x1fe437f85110522 0x289a048c0010fc6 0x181c43e82d1116a)) (q (w 0x2c0a08dc1290c12 0x2aca099c3ab0802 0x14442ec8b03015a 0x293c10585c8815b) (w 0x101c57d86a505fa 0x14e408d80b7015a 0x1bfc28882910726 0x123c09980010fc6)))) (q (q (q (w 0x103405641558bb2 0x1fe4048848f02aa 0x2b614b80388123 0x1c720aac6ff022a) (w 0x2443d4815504be 0x4ac3de80150fde 0x39457d8a36802b 0x104c09140918a72)) (q (w 0xb1437882d31176 0x18cc34083c101e2 0x78c3a886a90c0e 0x12942cc829d09ea) (w 0x3963a083490696 0x22f42e082571081 0x19d401983950d7a 0x18bc3a585e50d3a))) (q (q (w 0x1aa431982c50c52 0x39405f80b90482 0x12943a0834b0692 0x1ea414e84f50b32) (w 0x201437f87fd0fa6 0xce00087e3014a 0x16240fa8aa5048d 0x223c1ec843a81cb)) (q (w 0x1f64345806f0782 0x21f440d8817105a 0x4a430486070c1a 0xe3c1c880e500ae) (w 0x396252859909ea 0x4a402580570795 0x39421f86770c1a 0x1f4c0cf86db052e))))) (q (q (q (q (w 0x201437f87bd0ffa 0x43f184a5014a 0xddc03081c481cb 0x3c614b81f50796) (w 0xea42e088ad0ddd 0xe542f085ed0d2a 0xb2446b41238722 0xe9c26883fb1586)) (q (w 0x20c2058433070a 0x1af41ec88410a7e 0x15c091843f0cea 0x197c34083c101e2) (w 0x2fc14b82410d52 0x67c07286db016e 0x12940ca871d0caa 0x5943fe87d30b32))) (q (q (w 0x29440284f50dfe 0x426684630fc6 0x1ef400a803306ae 0x14a420685608067) (w 0xa7413982510a72 0xb1437840e58dfe 0x21f440d825900de 0x4a41ca86090c0e)) (q (w 0x123c048811b00ee 0x1f8c3fe80e50e3a 0x1ea414e80010bb2 0x13d414885990dfe) (w 0x43f180a5100a 0x2460bb871c80ef 0x1ea414e805704e6 0x2f404840e58dfe)))) (q (q (q (w 0x39403b85d90dfe 0x43f180a5100a 0xfb426e40778bb2 0x13941828a0d0a02) (w 0x10f425087f5071e 0x159c41181b9037e 0x201437f844b1706 0x21f400087e3014a)) (q (w 0x24630388170c12 0x7e4099817d005d 0x2242478297051a 0x2262c485d90002) (w 0x1c7405e80910251 0x162418080570112 0x1fbc2ec807706ae 0x1bfc3de80150066))) (q (q (w 0xce18c836c802b 0xa4416f81ed0792 0x3d43d4835701ce 0x1f8c3de86ff002a) (w 0x1d43ea40778002 0x1d620581db0d4a 0x5cc04281cb0465 0x102c03a814302c2)) (q (w 0x1fe4288807680eb 0x2460ca86fe80ef 0xa340a0888d005d 0x20a017c357052e) (w 0x19541ab80750a8e 0x1bfa017c589005e 0x1c7401786db033e 0x133423180770122)))))) (q (q (q (q (q (w 0x5407a87a901ce 0x1ef400087e30dfe 0x1bfc3888114805f 0x1de08a86fe80eb) (w 0x2be457d80a91355 0x1d41f68077146e 0xc0459c80890e3a 0x39c01787ef0bb2)) (q (w 0x5407a87a906ae 0x1ef400087e30dfe 0x191433a80f2802b 0xb1431689bb0bd6) (w 0x2e401b86a90c66 0x12942cc829d017e 0xbe3a083490696 0x15240fd881d06a9))) (q (q (w 0x168c39b40378632 0x43f18393002a 0x1de0c486fe80eb 0x1c72041c0150e6e) (w 0x1ea412f8039022a 0x1fbc37f87f900ea 0x1d63de82910106 0x1514110825d0279)) (q (w 0x171407b86110d2e 0x1afc02884af01d6 0x191c30386150cea 0x3b41c88abb0c8a) (w 0x3bc2d1817f069a 0x24ca028c4b30b32 0x84c01280670076 0x16240fa83cb0072)))) (q (q (q (w 0x1d427a80510f52 0x1bfc00087e30522 0x46440280150e6e 0x963de80830fde) (w 0x1cdc3d4851100a1 0x1bfc00087e3002a 0x20c3f78119100a 0x1302012c0250f7a)) (q (w 0x1fba00ac6ff002a 0x943de808304be 0xfb200ac0150e3a 0x1c141f3402587e6) (w 0xe634c85590ac2 0x1fba033c41107e1 0x1d637f80150342 0x1a92041c0970029))) (q (q (w 0x2aca044cafb06f2 0x4cc0448b230152 0x20c0ad85cd091a 0x1f8c40280a50ff2) (w 0x22603a8001002a 0x1e4c2d28249066d 0x121a052c5c9149e 0x2a604e88fb15d6)) (q (w 0x206c05c82c50275 0x18fc41e825510fa 0x2a341a184cf0206 0x1664186829d01ea) (w 0x205c29b82b68173 0x4a4304860710fa 0x19540528066817f 0x39600a8365016e))))) (q (q (q (q (w 0x1cec11d82530c5d 0x7fc416865900de 0x181c305887d0be2 0xc3409483e50c12) (w 0x122418783da80df 0x39403780e701d7 0x12b425880b90f52 0x43f187fd0fa6)) (q (w 0x54425080890b52 0x1d4206808302ca 0x5437f819d0db6 0x1ea414a80a881cb) (w 0x12b407280b90096 0x5940ce86db081a 0x1bfc00087e30ffa 0x12840448075002a))) (q (q (w 0x540ad808302a2 0x39628885648153 0x166444b86890b59 0x1224036846a81db) (w 0xd9400087e305ea 0x1a94038806a81df 0x287404d80870102 0x1aa4077828f0bbe)) (q (w 0x2dc24780a501da 0x13341b287fd0fa6 0x12b4250830d0b52 0x1b6c20681510962) (w 0x1ea403a8083033a 0x5404480a901ca 0x1c600087e30dfe 0x9c0a187450d49)))) (q (q (q (w 0x8c0358a1d02ba 0x1cc043895315ee 0x83c011c28f0bbe 0x1c403780e70912) (w 0x1b6c20680e50f52 0x1f4c2588083033a 0x1d400087e30ffa 0x1bfc02b84a10112)) (q (w 0x540ad80150152 0x2bac2088294804f 0x1954208406f822e 0x1bc0758afb0f92) (w 0x67436d840d0526 0x43f185210f52 0x9c00a80890dfe 0x540ad80750106))) (q (q (w 0x96c0df827680e3 0x20b40dd82bd078e 0x181c43e85f103fe 0x8a054c30d0c12) (w 0x16741014023881a 0x12245a682df15f6 0x103410780230902 0x2a6054812881cb)) (q (w 0x2a405b848f02b9 0x1b44ef82330282 0x39c08e8aeb0046 0x67436d840d01ca) (w 0x148439b87a90106 0x1bfc00087e3030e 0x1c4013808900ea 0x12dc2444023802a))))))) (q (q (q (q (q (q (w 0x20c1f8809d00de 0x61c29087370f52 0x5404480010fc6 0x103402b804b004e) (w 0x1d437f80230a72 0x8e356812c802b 0x9e45183ef0085 0xbe439b83e91465)) (q (w 0x109424540438f7a 0x28442ac80390a92 0x1fe44d5849f0a5a 0x20141e680430a22) (w 0xbfc02e406f8f7a 0x10fc377825b07be 0x20b43ec86870b22 0x225435486b1102e))) (q (q (w 0x1f8c25287d308fa 0x13dc47440718002 0x8ec30082bb0186 0x21042a089d50752) (w 0x206c35e85ad101e 0x19dc33886750bee 0x4943fe87d30b22 0x43f184a5002a)) (q (w 0x255203ac29d0b32 0x1fe4082821b0632 0x11dc23c847b00ea 0x4343d48af3002e) (w 0x1c438e80d5025a 0x90203ac0150522 0x16bc35488170b22 0x4b4579801700ea)))) (q (q (q (w 0x43f184a50fa6 0x1c438e80d50b32 0xca440a4075802a 0x106c27e843102ba) (w 0x11dc0514083827e 0x19436d83ff0106 0x129406a8075008e 0x1c742cc80010fc6)) (q (w 0x1ab203ac01500e2 0x204436d87a90362 0x22633a86bd031a 0xc640fb80af0fa9) (w 0xf2c082814f12a2 0xa4404485910ff2 0x3540968737094e 0x5645b740898fc6))) (q (q (w 0x63419e86db06da 0x22423b840b1066 0x19439b87e30522 0x1c438e818d0db6) (w 0x5400080750e6e 0xa0203ac06f0f7a 0x18cc34085ad0782 0x11ec42840898d52)) (q (w 0x10fc1ef805d11ae 0x22440b87d905b6 0x166424a834b0692 0x44944089853a) (w 0x28e2888088813b 0x354096810d0f52 0x543e980710e3a 0x2a604e80010fc6))))) (q (q (q (q (w 0xafc0b180371671 0xa5c09686ad00da 0x1c743d486db01aa 0x540388459031a) (w 0x43f180a90e6e 0xcc0fd8b38806f 0x1040a0828d0153 0xd5c32a82df0176)) (q (w 0x35405187a9021a 0x543e980710e3a 0x10600087e3013a 0x1cc19e89f502c5) (w 0x162424c82e30652 0x1ab43ea82af1672 0x1b6c06a805900be 0x11640c6871d0f52))) (q (q (w 0x43f1801500e2 0x1d401b80410e6e 0xd9a01bc7bd00de 0x1061b7837304f2) (w 0x1b6a02cc3150259 0x1cdc016806f831a 0x20141e682f907d2 0x5401b80e70f7a)) (q (w 0x11c0328082805b 0x11f438e80d5025a 0x1b6a038c01508ee 0x134c1ff82b702da) (w 0x1acc35885f70d0e 0xa7425285990b5e 0xb403880010fc6 0x1ef401b80e7002a)))) (q (q (q (w 0x1b6c0328058805b 0xa44019871d0332 0xd5c16f81f303da 0x39c3de802d0f52) (w 0x1ba016c015006e 0x1c7406a812d00ca 0x1cdc00a80e7030a 0x1242016c037005a)) (q (w 0x167c35c40599142 0x2174309880f0142 0x1d607e83a913aa 0x15a434d86b90b81) (w 0xe4421b81af0c96 0xd2c02e88a88107 0x7943dd86a3037a 0x1f4c1ee85470cce))) (q (q (w 0x1f8c252829d0ffa 0x2763fc85990002 0x13e1c5879d009d 0x13c10c82fd0429) (w 0x20b42e040a189ca 0x192c493869b0c66 0x20e14e83910106 0x20b416c864d0471)) (q (w 0x1acc35486470bee 0x98405040a38b5e 0x13243fa803d009e 0xb340738513013a) (w 0x20c3fc80fd0e6e 0x1ff425285110b32 0x43f180d50fa6 0x9c0198549002a)))))) (q (q (q (q (q (w 0x11e426685110ff2 0x4b423b81f908f6 0x201423e871d01aa 0x3f439b80e705f2) (w 0x9e00a80010fc6 0x1ec0f083dd00e9 0xa2425186a3046a 0x1c7406a8027067a)) (q (w 0x11dc23c847b08fa 0x129414e87fd0fa6 0x5417c88050b32 0x43f180fd0e6e) (w 0x1f4c25285990146 0x201407f80f90ffa 0x1f8c07e873705f2 0xcb440240278002))) (q (q (w 0x2a416f40338f7a 0x13e06a835703f2 0xca40b1807300dd 0x1cdc28887f90932) (w 0x11f438e80d5009e 0x9c3d4803308ee 0xdc073802d0f7a 0xbb42fd4075802a)) (q (w 0x104c2348695046a 0x1fe402e85450932 0x6b425483fd0a22 0x1a1c407884104b6) (w 0x16bc35486b1105a 0x1294019859900ea 0x1f8c07387fd0fa6 0xb401387a90002)))) (q (q (q (w 0xee2013c7bd006e 0x1ec352807915e6 0xcf44ea83dd0986 0xb60b187fd0fa6) (w 0xe441fd801f074d 0x217402981bd0572 0x78410e85f7115e 0x1a8c07c86bf0d76)) (q (w 0x11ec0168495101e 0x1ff43e9847708f2 0xc1c2cc829d094a 0x1c7406a87930622) (w 0x1cdc18180150626 0x43f184cd08b2 0x6b43a88680803f 0x185c0d284a507fe))) (q (q (w 0x12543fc834b0c5a 0xb625287fd0a22 0x14440d686b70b81 0x17f201bc4a507fe) (w 0x1c2029c3d90c82 0xb0c0d6847702d6 0xc4c38e80d50f26 0xcf440786bd0d0e)) (q (w 0x1ef4148801506da 0x201425280270606 0x17600087e30086 0x1b6c0ef8065029d) (w 0x1cdc07e818d05ae 0x203c35f864700ba 0x10c402836d067a 0x1ef400a829d0522))))) (q (q (q (q (w 0x1f8c25280270606 0xc01140438002 0x63406a86db00ca 0xdb41ab847f0e6e) (w 0xa4401983130e3a 0x1ef400a80430f52 0xda001c0270606 0x108436d807b07ba)) (q (w 0x166427e81f90176 0x8e06a82f9100a 0xa5c4cf80730841 0x102c1ee80370db6) (w 0x18bc073869d0046 0x7c029871d005a 0x166418983070622 0x116439b82f9100a))) (q (q (w 0x1ef400a81250ffa 0x43f180270606 0x434027401f8006 0x1cc23f836c8047) (w 0x1cdc037802d852e 0x8e06a81630046 0x8c38e403788ee 0x7c3d480330626)) (q (w 0x1ef401383030006 0x100c1464023802a 0x43416f836d052e 0x23242d5404386ae) (w 0xfd440786b91036 0x10141b68099067a 0x63436d8297005a 0x8c02187370816)))) (q (q (q (w 0x1664189871d006e 0xc00f87a90066 0xc0c3de8015094a 0xe00087e3004e) (w 0x197c1598019074d 0xd0c1c985270c66 0x7e14e863c8033 0x7ac310868f0a29)) (q (w 0x8440dc8019003e 0x10c41c2838d09ce 0x98c03683f90832 0x93c13d88fb07e2) (w 0x12440ee806500b2 0x4940d186db0526 0x3fc07c80e7094a 0x201406a849b047a))) (q (q (w 0x116439b819b0e3a 0xc00087e3099a 0x68c36d4019802a 0x1e4c02383f1003f) (w 0x126c00c830309fa 0x66c38e880501aa 0x43f184590e6e 0x2b6a00cc0150006)) (q (w 0x283c24e822503b2 0x354096849b0922 0x6453987f9003e 0x39c39b819b0e3a) (w 0x1f8c00a823d08b2 0x6600088050006 0xcc415a80ff0039 0x20c435f85f7047a)))))))) (q (q (q (q (q (q (w 0xd0c00c830d14ea 0xc00a8125053a 0x6600087e3094a 0x20400ec0c90515) (w 0x9e0cd80028047 0x102a016c05f16a5 0x1f240bc4033937a 0x35452782f5051e)) (q (w 0xd741414037802a 0x13e24d84908087 0xc1b28033006d 0x2040a081728067) (w 0x1cc3ea84810466 0x10c027803300da 0x43406a8655005a 0x63c0d187370db6))) (q (q (w 0x400c87a9002a 0x9c38e8003099a 0x6620288748007 0x9e501801d026d) (w 0x2bcc1bf801d0261 0xce3f781d108ba 0x28fa01bc0b30fdd 0xdcc178833b0066)) (q (w 0x176414883750232 0x1ef400187ef002a 0xce0018015006e 0xd0432386bf12d5) (w 0x8c09840378e6e 0x1174149806515b2 0x21c1f684d88047 0x19456c802302de)))) (q (q (q (w 0x65c36d840d0526 0xc3f7845d0066 0x8e0198467002a 0x2bec5278b2109b1) (w 0x123c22e82370056 0x11a015c0d50fc2 0xac5798449009a 0x5400187ef08ba)) (q (w 0x1c7443f8805006e 0x5400087e30046 0xcc3d480030fde 0x1fbc08380148047) (w 0x82011c0230006 0x103457c80d7004a 0x1fd436d853f052e 0x1afc49381810b8a))) (q (q (w 0x20ac31f864710fa 0x128457d8737069a 0x201404785990626 0x1f8c08c85d91476) (w 0x1fbc22e80230002 0x8638e80150006 0x2dc00e827516a1 0x1ef418581350262)) (q (w 0x11743d4871d0042 0x115400a80030fde 0x5400187ef08ba 0x18fc01a8804803b) (w 0x843de8a2910fe 0xc3f780150e3a 0x7407380b3053a 0x5400187ef0f52))))) (q (q (q (q (w 0x1fbc22e8014803b 0x2ce401140218006 0x92c5068244804b 0x69c35684990486) (w 0x28ec0d484e10dfa 0x742ec83530222 0xce00187ef002a 0xfb41f583051355)) (q (w 0x17642c48023011e 0xc3f78015003a 0x1ef2019c0210066 0xce36d8033032e) (w 0x47c01ac2311355 0x10340c187370d22 0x8c00e80ad0f7a 0x1c7401280330042))) (q (q (w 0x235a010c0030fde 0x8d409c8253053e 0x5d432d882d108e 0x1acc354833d0902) (w 0xf7425e8711010e 0x8423b83ed112e 0x1ef40c18737021a 0xc4c2cc8033015a)) (q (w 0x9427a8709100a 0x1fbc00a80010fc6 0x8638e801d0006 0x27c02680d10859) (w 0x11740a883b5000a 0x1122002c0d50fc2 0xb60868655005a 0x1401683e10995)))) (q (q (q (w 0x7422e836101aa 0x103400080150042 0x1222002c0030fde 0x43457d80870886) (w 0x124c57b83470e6e 0x10043ee402d88ee 0x35401584d9014a 0x7412f845d0fc2)) (q (w 0xc3f7802110fe 0x1b6c0c58737002a 0x1fbc010825f0f7a 0x92015c01d0006) (w 0x1cdc57d84b7006a 0x8412f87bd0316 0xc3f78023003a 0x123c01540238db6))) (q (q (w 0xc3f780210046 0x103401680050047 0x201418687e30046 0x97c3de800110fe) (w 0x7400187ef0042 0x3d43d24003802a 0xa22002c029064e 0x5602082a50656)) (q (w 0x1b34032845f004d 0x1c0456987be803b 0x1bdc56987b48043 0x13343a3861e8047) (w 0x9e0b387e4804b 0x712007c011001d 0x117c0074011823a 0xa437c840f0e6a)))))) (q (q (q (q (q (w 0x354007402b82a2 0x1cac56986e0801f 0x12b40ce80b8805b 0x8a019c1870a42) (w 0x6dc38940238a1a 0xa7443586af0e5e 0x116c2c287db0f42 0x1ec42ea89eb0b1e)) (q (w 0xd60018001004e 0x1840368a4f07e1 0x1060d08034806f 0x11dc35c895b1099) (w 0x16143d0807f00d2 0x174c22d88fd0ade 0xc342cc80410fb6 0x401a8003004e))) (q (q (w 0x6545218718806b 0x1fec3db856b0b8e 0xc01480cd0fd2 0x11e07a80be8083) (w 0x1b7436682f90d89 0x17dc1388210809b 0x155c45e867703be 0x543984053894a)) (q (w 0xa4c029861f0f66 0x11c0258055009a 0x1041c980030b46 0x6543864047806a) (w 0x1e6c46e856b1486 0x11c00187ab0f46 0x1b0c0cf8714808f 0x1ecc0cf86cc809b)))) (q (q (q (w 0x15ac521873880a7 0x13402989cf036e 0xe4c2d180bd0006 0x5438f404d806a) (w 0x27cc3da4015836e 0x14fc2de850d0b2e 0x77c35e833d04de 0x22f433a8821010a)) (q (w 0x12942ab804f0936 0x543d987bf0e1e 0xd407a83930006 0x224c39540158526) (w 0xa4c00a87390e06 0xd41c985a3009a 0x290a00ac0bd016e 0x1e6c38688dd0ad6))) (q (q (w 0x11c05e80150f56 0x106020800312e6 0xdd2023c5c70201 0x11c02083030522) (w 0x65411140418006 0x10fc0f386771042 0xa7407a8015117a 0x1ee43cd84a50726)) (q (w 0xa402087b30f6e 0xc0238973006a 0x1f641a2875c802b 0x52020c4a5102e) (w 0x1cd200ac003004a 0x1fa4028879f018a 0xd409280030052 0x11e301883c804b))))) (q (q (q (q (w 0x2002026c30306e9 0x16a4020802f0d52 0x6dc38a402f81ea 0x11c05e802f0e62) (w 0x941c985a3009a 0xa444b98773006a 0x62439440258006 0x1e8c0ca870d036e)) (q (w 0x960018973004a 0x18cc32386bd0035 0x19dc33886750c0e 0x150c07a85570082) (w 0x1e6c25283930037 0x943d987b70f72 0x1dcc01a85990052 0x9600a800312e6))) (q (q (w 0x6e2cc84a50035 0x86c021808d0559 0x1841cd402f8526 0xdc0e2402f805e) (w 0x1954366802f023a 0x4401740418e1e 0x1954366804101be 0x62439540118e1e)) (q (w 0x1e6c2c2819f0022 0x1eb400083930036 0xc01487b70f72 0x17543d98035032a) (w 0x298400a8003004a 0x10141d240118006 0x24042805b0a96 0x2c141bc832107e2)))) (q (w 0x128430f849b0526 0xcc38a87310da6 0x64c47b819d087e 0x1fa407a80010726) (w 0x1afc21c87eb0052 0x2a3432286750c8e 0x560018011006a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(1,2031669),(2,9187298259920470147095),(3,74355911599816155940028456),(4,14631420108),(5,127008962437172),(6,123159664394264),(7,7969709598505209077800),(8,35187929186329),(9,76473745600619275146928169),(10,9445741802295948279833),(12,62569438229367236376887441),(14,75262716536891428280008720),(15,136349106315329),(16,1135044003617046552),(17,1121521658453557272),(19,136903559970902),(20,2040039),(21,75261425008046112659193880),(22,1121483172929060888),(23,4990027424320194348522631089758248),(24,6862981519123384008744),(25,2535563670041322204686571064754201),(26,5771796505),(27,5866771761954726912040),(28,9445872512800296468656),(31,77380587476217597977329704),(34,12953264180),(36,11007057972),(40,37782695390591606166118425),(45,79723788034088),(49,84121834528808),(50,84122371432488),(51,74961444312681808410058792),(52,1032507282506461867226973003829),(53,684622468900487209),(59,136349643186207),(68,170158133085041979987236326952599069990934),(69,8301967165713808564359),(72,136349643186205),(73,74961850438322544826761318),(74,12281454644),(75,136349912072257),(77,65894131807252909323853960),(83,8117414156583860068404),(85,8523427206779501207699),(88,127008962699471),(89,15100780697),(90,16979828788),(93,614066320079845070220752470161),(96,609131789255712106652380577924),(99,1031410636598706216),(101,86321663205428),(103,936850986806395013),(105,86321931657268),(108,8486322025807276703784),(109,10268876852),(110,86321663090740),(112,10537312308),(113,1108012517094187048),(116,106115556941876),(118,7707625166437532506185357479870492),(125,136904499724312),(130,127005338173480),(132,76170812957706756037189673),(133,87421443301508),(137,1035914782559707201),(140,139104865755329),(144,136352328024161),(147,125909182554260),(164,8080642276071874658451),(165,91270472073256),(166,262472305979671135590703185948),(169,1139534413735321653),(173,136350046289985),(180,123155504037953),(213,7969849224387309518994),(218,123155906756673),(219,136902150971549),(225,125906027847732),(226,9798992004),(227,95118829191208),(228,123159664861280),(230,90718635196456),(231,125905154768936),(233,103365100068916),(234,123155772538945),(235,125905155432500),(247,96218475716648),(248,127005338427432),(249,100616522227752),(254,1108012517094187143),(256,819750800901324841),(259,1031448572635545640),(260,76473634951686081421729844),(262,1013389640147730472),(265,96768164659240),(266,125908712800453),(269,96768030212136),(271,7707625164623922361790234163109941),(276,135802303840308),(277,1008923970047057945),(278,139103590686935),(279,3800466176181140906009),(281,12483674284),(286,3579060199205053571094),(287,12819341489),(294,138554371768461),(297,14094753692918695297071),(307,140753327480999),(308,8302025743846857711668),(309,689131016531509288),(310,15101255873),(313,37780887443024900887068680),(318,11879702568),(319,136349911621697),(322,9076816018191838306356),(323,95116883034152),(328,12953460776),(329,11879456808),(332,14362001432),(337,1026875694917255192),(339,12282388532),(340,12550823988),(341,12013690932),(344,9445872502353861935279),(352,633901773380099974109601497140),(354,114859316620756203868667949),(355,97867541938228),(357,103365100077108),(359,8449599697538193670292),(360,15237402456538739040278),(364,1387141674270367780),(366,1031445275443667077),(370,139103053660364),(371,95118292983860),(372,8449401510561984184360),(373,9150553418602596343848),(380,16980123807),(381,1000329907432677491013017133096),(395,106115557187636),(397,103915527053364),(398,103916399468596),(399,1153060607593136180),(400,1153060607593136285),(401,819740898450915353),(402,123709487816756),(403,136896043286552),(407,1031442522436575284),(409,139100905775156),(415,1117019716550607063),(424,9076870067985174937806),(429,15369609380),(436,1031443075682246804),(440,1153045214296473806),(445,1008893184392568857),(448,1121522211564716072),(452,1139537714687459534),(459,8744788131264694026292),(463,972858893237911592),(464,1062975421308510260),(465,9445746398265492471967),(470,136904230871136),(471,123155570753623),(472,16711868569),(475,1139536065151549495),(477,136349911359513),(479,1031424929914322984),(480,114860939934234693262360653),(482,125909249327237),(484,136349911621657),(486,17249050688),(487,14362550358),(488,97868213100596),(489,106113879220276),(490,140754468184116),(491,9335115471767049961629),(496,120411020042388),(502,136354543149262),(516,136349643186241),(517,14832746653),(519,1035909834756816920),(520,1116972981668618280),(522,126459139588160),(526,9076811514592278274183),(527,9076770979995400216723),(528,869298093988085919),(529,118210654576692),(531,109411407282228),(532,37782510945686460199002141),(556,5838921759),(562,1153027619291512989),(570,9224385467181551575197),(577,14362124374),(578,136350045757495),(586,4612109404625277739030),(591,139103590424753),(602,8117540254073347932212),(604,1153027618150424628),(605,123708011438132),(608,136350045282329),(612,130857387475110),(619,9445746396616225054879),(638,990895282786115731),(642,5866771763054439981108),(644,125358822285364),(654,124805576818740),(656,4612109404625479065625),(658,125908243038405),(659,1860043277261791294),(661,968361341596360756),(668,136349105725449),(669,139104932864148),(672,1720442134777831503),(680,1031427681042202664),(689,123708011675823),(703,15369019444),(710,136905708208321),(721,391851654179627039),(723,2040023),(728,1711436585126035516),(733,1135012671898640540),(735,103366039601204),(741,8117436673482283974708),(744,90169886793780),(747,136904298913985),(750,3579060199205053571097),(753,67102467358088673296040078),(761,1013430876531531828),(763,3547445),(769,140750441807935),(783,138555176222816),(785,120960708714548),(794,15301525545),(796,8412652158497456267406),(797,136900204765236),(804,14794766178158820032578),(805,14942340130748496445506),(808,923341288241266833),(810,100615985537171),(811,972895727280873524),(813,3547457),(826,3514711),(853,1134989028707237940),(867,548888),(872,972863841443577908),(884,1139541562978214096),(894,990910675546087557),(909,1031445275443699845),(928,4612122915424159850521),(931,16980582625),(940,125909249400884),(945,123709756219444),(946,138548733771828),(948,126456051449897),(949,972861641346555956),(950,6936818032266821402764),(953,1491011),(959,138546787024920),(961,1031443624297267252),(962,127008962355252),(965,135800693096500),(967,126458199195689),(969,986391683158745236),(972,136903559659561),(995,1153060608666992797),(996,923334691171475592),(998,136904500232278),(1002,136349240836228),(1014,8523368657784918974599),(1031,210015110283326),(1035,3383639),(1036,3383607),(1037,3416445),(1043,138003475005588),(1044,9445872506202152960148),(1046,3383679),(1048,4612122919272450531357),(1059,210015110414398),(1060,16711876823),(1068,16711876791),(1070,262470492037476332793191841836),(1072,140754199961753),(1078,16711606425),(1081,1153045214564909213),(1094,932349587141902486),(1099,208915598639164),(1100,16712122521),(1109,711652310518341656),(1114,1153027619290603581),(1116,1153060609539743969),(1136,864776896872185881),(1143,136904298913945),(1146,9187334333252542603411),(1149,936844940431990920),(1150,140754200477921),(1151,16712122593),(1154,1153045214363582623),(1156,8523409190731657134287),(1157,9076811514592278274246),(1163,1153045214564909263),(1166,118757524684933),(1167,16711950552),(1179,104465886683271),(1189,106115154288692),(1196,1139534415280095380),(1204,972878135497531540),(1209,17181909175),(1217,1117015317564457119),(1222,1117010915759415428),(1224,138553901154345),(1226,4612122915424361177113),(1227,130307430326404),(1231,932341890560434316),(1237,16644866089),(1244,1026939476390346884),(1248,16980582615),(1255,16712122561),(1260,1035953271506206761),(1265,14563328024),(1272,1139534415279980692),(1276,136903760986136),(1284,120960977502356),(1286,129757876101284),(1288,129757876101316),(1307,1153045214564941969),(1308,1062976519612522641),(1312,118757524668439),(1314,136350046322785),(1315,1139548160517439645),(1316,17181909145),(1325,16711950489),(1326,1365185175439622160390),(1328,2040033),(1329,1031448024223162516),(1332,74357461301979076927676551),(1333,16711950551),(1334,139103590695076),(1337,3800466176181140906025),(1339,1108016365720846471),(1348,74357719596934551949320338),(1350,11437373174605322559513),(1356,972885831676248197),(1363,711652309847171095),(1374,125354526957592),(1375,1139547610292175065),(1376,8264965591174996852832),(1378,16980582553),(1389,139103724937380),(1392,16711688375),(1401,1116980129031184516),(1402,1108012517094187174),(1405,1117016417612955807),(1407,1116984526607818884),(1408,1139548160047980764),(1415,126459139260440),(1416,126454038077464),(1423,136352327540761),(1425,140752589619405),(1433,1139547607807819828),(1436,16644882473),(1443,127001042673703),(1444,126458870366249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x543d181a10021 0x445c83b6802b 0x1a431f401b8006 0x15bc1868a8d0b32) (w 0xd4001845b11fa 0xc00d861f0022 0xdc200dc015099a 0xc8c247847509ae)) (q (w 0x15ac2b781870e52 0x5400d845b11fa 0xc4b980110006 0x1eac2ee861e802b) (w 0x1fac01987a28037 0x4400d81a10326 0xd400a85d30b8e 0x5c0e2401b8006))) (q (q (w 0x2b0406f8036802f 0x6d40b48655005e 0x6c2c2812503aa 0x542e981a10002) (w 0x1444008c0110006 0x1edc17c8734802b 0x22d200dc1890a22 0x17543a08089052e)) (q (w 0x1edc3d280050dae 0x26440cf84a50ee6 0xc01480350036 0x6e00885110022) (w 0x1fa43db81530f49 0x4428880030052 0x2c8c1d18872804b 0x9cc39a871908b6)))) (q (q (q (w 0x142e9829d00a2 0x264402b87e90f4a 0xa401a801b004a 0x22002c0110006) (w 0x2c8c48283a3122e 0x1444002401b88b6 0x17743b440058022 0x1fa43a38108804b)) (q (w 0xd40088005004a 0x4428880030052 0x16144e787b6800b 0x6840018029000a) (w 0x4447f87e88023 0xc00285850052 0x1f1c19a8012800b 0x14b400185c70936))) (q (q (w 0x1600a80048023 0x1c62009c5d30035 0xc9c01580158336 0x9600180050052) (w 0x163c2b68abf0b29 0x8430188308057 0xa440db86df0056 0xc2ca845f0dda)) (q (w 0x40028299094a 0x1c3c0cc801c8043 0x1754376845f001e 0x8a00ec0050006) (w 0x94001801d0042 0xb6200ec00502ca 0x8614e82b714ba 0xc8413e82b11579))))) (q (q (q (q (w 0xc52486df0936 0xc340104023800a 0x3fc31980230e02 0x8f40cd852701f2) (w 0x25cc37584a50686 0x59401280031492 0x40028299003a 0x3c0cd871e8047)) (q (w 0x171c002870108be 0x18cc01040338006 0x8f429380f901fe 0x12940cd830d0686) (w 0x8600080050532 0x1bac386845f001d 0x14001819b0042 0x9400e80230066))) (q (q (w 0x47400b400f82ca 0xbec15e82a10186 0x192c11d82c50bfe 0x11e410f885d0c92) (w 0xf042a08253101e 0x1a0435e88970b5a 0x19d432d85f71036 0x1b1c33b8671102e)) (q (w 0x12940018585061a 0x166400080050532 0x39c0178168802f 0x12941c984cd087e) (w 0xbc2868016805f 0x1bec0cd86df0caa 0xcc007858510da 0x59401280030046)))) (q (q (q (w 0x40028299003a 0x29244b986ea801f 0x1e6c43686ec802f 0xe4c2d180170baa) (w 0x1414c8327005a 0x1e9200ec0030002 0x1be439a886d08b2 0x2a9c11e40238052)) (q (w 0x1414c8a49002e 0x1eaa00bc0030002 0x1ca2012c73908b2 0x21b4012818f0042) (w 0xa6400b85c71156 0x8c0018001000a 0xa64007801d0006 0xc9a007c001000a))) (q (q (w 0x5e00280030a22 0x20c419e88f50355 0x5c007401d821a 0xc0148b10802f) (w 0x265a010c005001e 0x4bc41484330dfa 0x1c6420780110936 0x1e9411e819b01ce)) (q (w 0x5c00785c710c2 0x117c00080050532 0x4600180290042 0x1fec00e840f12d1) (w 0x3c01480110212 0x1414c84a5002e 0xc010845f0002 0x44a008c00f0a22)))))) (q (q (q (q (q (w 0x4428880030052 0x1b82007c017001e 0x161437585a30036 0x296c37c88fd0726) (w 0x342e982990052 0x3c0018001000a 0xe05883888003 0x2562002c49705c9)) (q (w 0x22007c9f10a4a 0x29b2008c7930ca2 0x5e00081cf0a3a 0x73c1cf878b0181) (w 0xcbc20b845301b6 0x107c0e2401b8002 0x762c387ed0732 0x743fc85110035))) (q (q (w 0x105c3118005065e 0x1d9400083b108a6 0xccc52340058002 0xccc1cb401b8002) (w 0xe02010c0010036 0x36c00b40238002 0x152454440178002 0xccc1eb80a70ad6)) (q (w 0x9fc000801b0936 0x13943c28adb1422 0x116429687f90e6e 0x6e000801714e6) (w 0x1ea4000800b1671 0x5e00b8ac50036 0xf3a00dc3a115e5 0x22c2424017802e)))) (q (q (q (w 0x12d413480210f52 0x27c44ac882705ba 0x1174246853b001e 0xf3c06d80170392) (w 0x2ccc3de400f8002 0x1143b28005001e 0x414240058002 0x81c10a8233001f)) (q (w 0x13943c280b101c6 0x71200bc0010b0e 0x86c01e86ab0ba2 0x73c148857f0426) (w 0x173c01f40218002 0x7bc02d82e8804b 0xa016c00104fa 0x429685870412))) (q (q (w 0x9600080248007 0x2122017c5a71009 0x10d400286ff13c6 0xcc2d38b1e8067) (w 0x40e780248067 0x1fba012c02f0066 0xbc2d38025045a 0xbc0018b38804b)) (q (w 0xe01789c1004a 0x963de80050811 0x854200854b0dd1 0xc7c2ba85a10582) (w 0x123429685cd1602 0x440280250fde 0xf3424f8038804b 0x46423183650a5a))))) (q (q (q (q (w 0xc0028805004a 0x1c0f986aa804b 0x16141538551077e 0x1fea003c001039e) (w 0xbe30f8029045e 0x1eac01780210f7d 0x1c040018027000e 0x2642001c025000a)) (q (w 0xe01280030052 0xc01285c70055 0x31c3ac83388007 0xb2c16382a90002) (w 0xc2d480db0a3a 0x1637f8001039e 0x14003c0450dfd 0x7410a40058002))) (q (q (w 0x105c3f681c50156 0x4197842308a6 0x7600283cf1672 0x36c05d80010a09) (w 0x39c0cd871d0002 0x68c24a87370db6 0xc22c84a50686 0x15bc53b40218f7a)) (q (w 0x123c38d85f3096a 0x9600084e508ba 0x642aa801b0bc5 0x137c0cb86db010e) (w 0x1c740c1873715f6 0x13942a38785004a 0xb3420085110ff2 0x36c53187630012)))) (q (q (q (w 0x401083af08ba 0x1bfc002801d0f7a 0x661558148800b 0x6e00080e90021) (w 0x1600080070009 0x1e00081d70789 0x1200ec00107a5 0x5ea010c7ef0342)) (q (w 0xd64132898d1306 0x364109857f148a 0x843de801d0522 0x73c1ad87ef059a) (w 0xba200bc001002e 0x402585390526 0x1ef41dd8004803b 0x1f8c00b832504da))) (q (q (w 0x402440178002 0x86c57f8212804b 0x73c01282910afe 0x84013c7bd0002) (w 0x74c3c980668043 0x3b2015c00101c2 0x12c4256802b0606 0x56c04b8193092a)) (q (w 0x1ff409282cd0ee6 0x67436d86a9099a 0xc07a839305a2 0x73c1a18005002e) (w 0xe9a017c0010042 0x1aa432f85b1029a 0x74264838f05a2 0x153c181831b03e2))))))) (q (q (q (q (q (q (w 0x1b6c2478a370056 0x1cdc0ce80970326 0x116425084b1095a 0x13bc2948385092a) (w 0xbc3fc84e5141a 0xb343b980030686 0x3d43fe81cf024a 0x842668005002e)) (q (w 0x71200bc0270002 0x3c0a2823303fa 0x3a420582cf02be 0x1394003878501c2) (w 0x7600085870162 0x99c3ea84e90049 0x8cc2a48af514ee 0x102c2bf800f1412))) (q (q (w 0x2c42c38785067e 0x176c28887f909ca 0xc9407080030b52 0x3e000801706ca) (w 0x1ef4288801d0ff1 0x3e38e8017001e 0x71200ec511002d 0x29a422684270032)) (q (w 0xcfc00384bf131a 0x42c384e5082e 0x1fe40078151148a 0x242a007c7e3003a) (w 0x24c216841d084e 0x1fe42c3890907da 0x3c3f7844f003a 0x3e00087e3082e)))) (q (q (q (w 0x1ac01e839d0991 0xa5c202809a8033 0x1ef439b819f0db6 0x6400ec99508b2) (w 0x13940018547000e 0x2400b85110ff2 0x1334231836907c2 0x14092800f086a)) (q (w 0x28e2010c00101c2 0x1e2c21883d109d2 0x4070856f0ae2 0x140c47d8200804f) (w 0x661a88a770032 0x15242a3831b0021 0x1b6c20680270032 0xb340c38737033a))) (q (q (w 0x1c24780e1024a 0x843f7843509ca 0x1400785110ff2 0x22008c001002e) (w 0x28dc2af84730a8e 0x58c03e8297081a 0x1ef42ec80e90b96 0x13943c280070022)) (q (w 0x123c00b85110ff2 0x38401087ef024e 0x12ec3f740078002 0x1ef422c8737032a) (w 0x3c003871d0326 0x712002c001000a 0x86c109857f007a 0x52c11f8936800f))))) (q (q (q (q (w 0x714007c1f30426 0x73c2a880250386 0x1a008c001054e 0x40e780250522) (w 0x70c00787d4800f 0xa9c0e78551004a 0x144400080050f52 0x143d4800b0ff2)) (q (w 0x2e42480058002 0xa62007c5a70009 0x2e00289f90016 0x3842dd855501b1) (w 0x16542b6878b09da 0x16a40e785930452 0x400280290006 0x5c3cc8004802f))) (q (q (w 0x8aa00cc00f06ca 0x3c002801908b6 0x1c3d8400b8016 0x1eda007c0050b4e) (w 0x160c2c680198a22 0x3c002802908a2 0xa4007878f0016 0xc2005c00b000a)) (q (w 0x1654114836b062e 0xc6a007c0010b26 0x8c0ea8169005a 0x15fc0e78025038a) (w 0xc2010c001000a 0x418d831d04fa 0x1e0c22d8020804f 0x141b28017039e)))) (q (q (q (w 0x290424a40218002 0xa40708a730df2 0xae00084a50686 0xa40158a730029) (w 0x5448f800c802b 0x4c39a402b886a 0xa428887e908b2 0x14010802b0e82)) (q (w 0x4e1a1800b0006 0x10d437c8a730019 0x343a08b48801b 0xc009845f08b6) (w 0x8400580050052 0xa43b440038686 0xe00280030042 0x1401180070dd9))) (q (q (w 0x1400183270a22 0x1e0c01388e08027 0x942bf8017038a 0x4c00181cf000e) (w 0x12e436b40218002 0x175422c819f0e6a 0xa401085110f6e 0x2c0098003000a)) (q (w 0x3c00b400b8002 0x15fc0e78025038a 0x1eca007c001000a 0x14003800f08b6) (w 0x144453087e8801f 0x2c0028029001e 0x1444003400b8006 0x143cd80290f4a)))))) (q (q (q (q (q (w 0x254001c0030016 0x2b8400880190002 0xe00280030052 0x437980450f61) (w 0x1e00082e6800b 0x382005c0010b7d 0x4154400f8002 0x4e000831a8023)) (q (w 0x14aa00bc0010845 0x428440198002 0x8e00083d08043 0x195a012c0010c75) (w 0x41ea40278002 0xb60008b328057 0x2d2017c0010649 0x43b540338002))) (q (q (w 0xde000877e806b 0x32a01cc0011295 0x4069403d8002 0x10600080da807f) (w 0x372021c00101d1 0x425d40478002 0x11600080448093 0x252025c0010399)) (q (w 0x40e3404d8002 0x14600086d0809f 0xc2029c001050d 0x415140318002) (w 0x11e02381c48003 0x8ca005c0430015 0x187c40240118022 0x1bfc2eb86ec80ab)))) (q (q (q (w 0x144175813080af 0x4da01fc457007e 0x105c02089b9006a 0x14645586ec806b) (w 0x14400184530069 0x1ec40c7872e806b 0x2c7c01ac7ef006a 0x1441bd87b280a3)) (q (w 0x2a644dc4035806a 0x10400b8453021e 0xa6437f8003082e 0x1fbc3de80350342) (w 0xd60218420802f 0x13c00380310389 0x1e00c8035044e 0x11a005c00f0015))) (q (q (w 0x11403b4019807a 0xc400387368063 0x242003c2910fde 0x1fbc003871d008a) (w 0xc00b87e30c6a 0x1f3200bc5a7000f 0x1e00b80070006 0x33a00bc00301f5)) (q (w 0x640e2806d0eda 0x143400187f48033 0x1c7423e84288063 0xdc0198120806b) (w 0x14c0088022807b 0x19400f4011820a 0x1ef43fc80350022 0xc401e86ff000e))))) (q (q (q (q (w 0x1343d44011963e 0x4600887bd003f 0x942b7804b1371 0xc22f80411132) (w 0xa420a81a1002e 0x26aa008c0110006 0x2c3a00bc0110006 0x5c0148037158a)) (q (w 0x1efa011c1a10006 0x8e00b8023005a 0x1c00a845f0019 0x21643b4400d8052) (w 0x34587802908be 0x8c00b80290022 0x444ec81a10006 0x3600180170052))) (q (q (w 0x1bfc40280330791 0x1bfa008c00d008a 0x5e0068015808a 0xec21981571119) (w 0x7420280190c72 0x6c3288087133e 0x840cf86db052e 0x10c007879308c6)) (q (w 0xcf40ca87370e3a 0x5c07a849508b2 0x3402284a5086a 0x1e0018011000e) (w 0x543d480390791 0xc9a003c00d000e 0xc1b280010a1a 0xc0ca87168003)))) (q (q (q (w 0x14340ca87188023 0x273c2b8800b0022 0x3400380010052 0x1f9c1d687ef0003) (w 0x42a000c0030002 0x1e098813700c6 0xc3fa8a610001 0x4d448e826a8017)) (q (w 0x3622b810f004e 0x4639b81830e39 0xec4000800d007e 0x56289800a801b) (w 0x29ac37f400d801a 0x360008299001a 0x15c02288ef0f79 0x16000800d000a))) (q (q (w 0x1764021856308c9 0x51c0af400d8522 0x151c00982330012 0x934039855b0a92) (w 0xa4c206820d0f92 0xbc00040038006 0x4e260871c8013 0x4c02483bb0f79)) (q (w 0x29ac00280010012 0x1600584830002 0x4422e8041000d 0x1143de80010166) (w 0x121400240078dfe 0x13f420880028013 0x3b40ce83030db6 0x1f4c3fe84cd0d52)))))))) (q (q (w 0x3c2478151100a 0x2d1c42340038002 0x206441682d105aa 0x3c00183ba801f) (w 0x1fe429084b1095a 0xc286800a8007 0xe004834301ea 0x4643de802b012d)) (q (w 0x426680550b9a 0x16a40014009824a 0x7c00280070012 0x1c7402484c08007) (w 0xc3de8001001a 0x45308015000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h60 h63 h64 h92 h100 h106 h120 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,(R u120 Z2045 120),Z3420⟩,⟨Z331,(R u120 Z1217 120),(R u106 Z2356 106),Z3758⟩,⟨Z533,Z1496,(R Z2641 u116 116),Z3938⟩,⟨(R u16 Z779 16),(R u101 (R u65 Z1703 65) 101),(R u121 Z3027 121),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1050 21),(R u106 Z2145 106),Z3506⟩,⟨(R u1 Z417 1),(R u57 Z1245 57),Z2382,Z3835⟩,⟨Z557,Z1536,(R u101 (R u85 Z2736 85) 101),Z3961⟩,⟨(R u16 Z796 16),(R Z1813 u100 100),(R u121 Z3137 121),Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1106 85),Z2205,Z3575⟩,⟨Z476,Z1331,Z2426,Z3895⟩,⟨Z647,Z1559,(R u63 Z2823 63),Z3984⟩,⟨Z901,(R u37 Z1908 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4083⟩⟩,⟨⟨Z179,(R u85 Z1157 85),Z2268,Z3654⟩,⟨(R u106 Z504 106),(R Z1389 u92 92),(R Z2487 u80 80),Z3919⟩,⟨(R Z721 u80 80),(R Z1603 u127 127),(R u120 (R Z2911 u116 116) 120),Z4006⟩,⟨Z941,(R u37 Z1972 37),Z3319,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z990,Z2052,Z3433⟩,⟨Z343,(R u120 Z1221 120),(R u106 Z2362 106),Z3763⟩,⟨Z542,Z1511,(R Z2645 u116 116),Z3943⟩,⟨(R u16 Z784 16),(R u106 Z1756 106),(R u121 Z3040 121),Z4036⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1064 85),(R u106 Z2158 106),Z3521⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),(R u63 Z2390 63),Z3873⟩,⟨(R (R Z589 u28 28) u44 44),Z1540,Z2753,Z3965⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z3158,(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1110 85),Z2220,Z3591⟩,⟨(R u106 Z489 106),(R Z1339 u122 122),(R Z2433 u127 127),Z3899⟩,⟨Z657,(R u63 Z1566 63),(R u120 Z2839 120),Z3988⟩,⟨Z921,(R u101 Z1932 101),Z3302,Z4087⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1169 85),Z2299,Z3666⟩,⟨Z515,Z1393,Z2586,Z3923⟩,⟨Z761,Z1634,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4013⟩,⟨Z956,(R u101 Z1988 101),Z3323,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1036 u92 92),Z2064,Z3445⟩,⟨(R Z349 u69 69),Z1225,Z2369,Z3810⟩,⟨Z546,Z1518,(R u52 (R u36 Z2657 36) 52),Z3948⟩,⟨(R u16 Z788 16),(R u36 Z1770 36),(R (R Z3101 u92 92) u122 122),Z4042⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1069 85),(R (R u106 Z2168 106) u122 122),Z3546⟩,⟨(R u65 Z446 65),Z1288,(R u63 Z2399 63),Z3878⟩,⟨(R (R Z614 u80 80) u92 92),Z1544,(R u120 Z2792 120),Z3972⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R Z3182 u64 64),Z4069⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1130 21),(R u106 Z2252 106),Z3612⟩,⟨Z496,(R (R Z1364 u28 28) u59 59),(R u16 Z2450 16),Z3908⟩,⟨Z671,Z1580,(R u120 Z2888 120),Z3997⟩,⟨Z925,(R u101 Z1936 101),Z3306,Z4092⟩⟩,⟨⟨Z286,Z1182,(R u101 Z2316 101),Z3718⟩,⟨Z520,(R u85 Z1475 85),(R Z2592 u122 122),Z3927⟩,⟨Z769,(R Z1656 u80 80),(R u121 Z2938 121),Z4019⟩,⟨Z969,(R u101 Z1998 101),Z3331,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1040 u92 92) u116 116),(R u121 (R u106 Z2096 106) 121),Z3488⟩,⟨(R Z403 u80 80),Z1229,(R u106 Z2373 106),Z3823⟩,⟨Z551,Z1529,(R u37 (R u21 Z2710 21) 37),Z3954⟩,⟨(R u16 Z792 16),Z1808,(R u63 (R u57 Z3106 57) 63),Z4048⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1081 21),(R (R Z2191 u44 44) u59 59),Z3569⟩,⟨Z462,(R (R Z1312 u28 28) u58 58),Z2413,Z3882⟩,⟨Z618,Z1550,Z2797,Z3979⟩,⟨Z883,(R u101 Z1898 101),(R Z3209 u122 122),Z4073⟩⟩,⟨⟨Z172,(R u21 Z1142 21),Z2259,Z3618⟩,⟨(R u106 Z500 106),Z1378,(R Z2483 u80 80),Z3913⟩,⟨Z717,Z1587,(R u120 (R Z2907 u116 116) 120),Z4001⟩,⟨Z930,(R u101 Z1941 101),(R u120 Z3310 120),Z4100⟩⟩,⟨⟨Z291,Z1213,Z2332,Z3737⟩,⟨Z528,(R u85 Z1487 85),Z2607,Z3933⟩,⟨(R Z774 u80 80),(R u37 (R u1 Z1677 1) 37),(R u121 Z2942 121),Z4025⟩,⟨Z979,Z2011,Z3341,(R Z4151 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,Z2046,Z3424⟩,⟨Z332,(R u120 Z1218 120),Z2358,Z3759⟩,⟨Z534,Z1500,(R Z2642 u116 116),Z3940⟩,⟨(R u16 Z780 16),(R u101 (R u65 Z1704 65) 101),(R u121 Z3028 121),Z4032⟩⟩,⟨⟨(R u65 Z63 65),(R u21 (R Z1059 u5 5) 21),(R u106 Z2152 106),Z3512⟩,⟨(R u1 Z421 1),(R u57 Z1248 57),Z2383,Z3861⟩,⟨Z564,Z1537,(R u101 (R u85 Z2742 85) 101),Z3962⟩,⟨(R u16 Z797 16),(R Z1814 u100 100),(R u121 Z3138 121),Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1107 85),Z2217,Z3577⟩,⟨(R Z481 u42 42),(R (R Z1336 u92 92) u122 122),(R Z2429 u127 127),Z3896⟩,⟨Z648,(R u63 Z1560 63),(R u63 Z2824 63),Z3985⟩,⟨Z903,(R u37 Z1910 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4084⟩⟩,⟨⟨Z181,(R u85 Z1166 85),(R Z2274 u100 100),Z3661⟩,⟨(R u106 Z505 106),(R Z1390 u92 92),Z2511,Z3920⟩,⟨(R Z723 u80 80),(R Z1605 u127 127),(R u57 Z2924 57),Z4008⟩,⟨Z944,(R u101 Z1985 101),Z3320,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1010 u28 28),(R u120 Z2053 120),Z3437⟩,⟨Z344,Z1222,(R u106 Z2366 106),Z3764⟩,⟨Z543,Z1512,Z2646,Z3944⟩,⟨(R u16 Z785 16),(R u106 Z1758 106),(R u121 Z3041 121),Z4037⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1065 85),(R (R u106 Z2164 106) u122 122),Z3522⟩,⟨(R u65 Z440 65),(R u121 Z1271 121),(R u63 Z2392 63),Z3874⟩,⟨Z600,Z1541,(R Z2776 u56 56),Z3966⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64),Z4063⟩⟩,⟨⟨Z141,(R u85 Z1111 85),Z2221,Z3596⟩,⟨Z491,(R (R Z1340 u92 92) u122 122),(R Z2434 u127 127),Z3900⟩,⟨(R Z668 u69 69),(R u63 Z1571 63),(R u120 Z2842 120),Z3990⟩,⟨Z922,(R u101 Z1933 101),Z3303,Z4088⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1170 85),(R u101 Z2304 101),Z3668⟩,⟨Z516,(R u21 Z1449 21),(R (R Z2588 u116 116) u122 122),Z3924⟩,⟨Z762,Z1647,(R u121 Z2935 121),Z4014⟩,⟨Z959,(R u101 Z1995 101),Z3325,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1037 u92 92) u116 116),(R u57 Z2076 57),Z3449⟩,⟨(R Z352 u69 69),(R u120 Z1226 120),Z2370,Z3816⟩,⟨Z547,Z1519,(R u52 (R u36 Z2663 36) 52),Z3951⟩,⟨(R u16 Z789 16),(R u36 Z1773 36),(R (R (R Z3102 u92 92) u116 116) u122 122),Z4043⟩⟩,⟨⟨Z88,(R u85 (R Z1075 u69 69) 85),(R (R u106 Z2169 106) u122 122),Z3563⟩,⟨(R u65 Z447 65),(R Z1309 u28 28),(R u63 Z2401 63),Z3879⟩,⟨(R Z615 u92 92),Z1545,(R u120 Z2793 120),Z3973⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R Z3205 u122 122),Z4070⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1131 21),(R u106 Z2253 106),Z3613⟩,⟨Z497,(R (R Z1365 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3909⟩,⟨(R u16 Z684 16),Z1582,(R u120 Z2894 120),Z3998⟩,⟨Z926,(R u101 Z1937 101),(R u120 Z3307 120),(R Z4097 u60 60)⟩⟩,⟨⟨Z287,Z1187,(R u101 Z2317 101),Z3719⟩,⟨Z521,(R u85 Z1478 85),(R (R Z2593 u116 116) u122 122),Z3930⟩,⟨(R Z771 u80 80),(R (R Z1657 u80 80) u92 92),(R u121 Z2939 121),Z4020⟩,⟨Z970,(R u101 Z1999 101),Z3333,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1041 u92 92) u116 116),(R u121 (R u106 Z2100 106) 121),Z3495⟩,⟨(R Z404 u80 80),Z1235,(R u106 Z2374 106),Z3824⟩,⟨Z554,Z1530,(R u37 (R u21 Z2716 21) 37),Z3956⟩,⟨(R u16 Z793 16),Z1809,(R u57 Z3112 57),Z4050⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),Z3570⟩,⟨Z465,(R Z1313 u58 58),Z2415,Z3883⟩,⟨(R Z640 u5 5),Z1551,Z2799,Z3981⟩,⟨Z894,(R u101 Z1901 101),(R Z3210 u122 122),Z4074⟩⟩,⟨⟨Z173,(R u21 Z1144 21),(R u106 Z2261 106),Z3619⟩,⟨(R u106 Z501 106),Z1379,(R Z2484 u80 80),(R Z3915 u60 60)⟩,⟨(R Z718 u80 80),Z1591,(R u120 (R Z2908 u116 116) 120),Z4002⟩,⟨Z932,Z1957,(R Z3313 u127 127),Z4124⟩⟩,⟨⟨Z293,Z1214,Z2343,Z3739⟩,⟨Z530,(R u85 Z1488 85),Z2613,Z3934⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),Z4026⟩,⟨Z980,(R u36 Z2016 36),Z3408,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,(R u120 Z2047 120),Z3427⟩,⟨Z334,Z1219,Z2359,Z3760⟩,⟨Z539,Z1501,(R Z2643 u116 116),Z3941⟩,⟨(R u16 Z781 16),Z1712,(R u121 Z3029 121),Z4034⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1060 85),(R u106 Z2154 106),Z3517⟩,⟨Z429,(R u57 Z1251 57),(R u63 Z2388 63),Z3866⟩,⟨Z565,Z1538,(R u101 (R u85 Z2745 85) 101),Z3963⟩,⟨(R u16 Z798 16),(R Z1815 u100 100),(R u121 Z3150 121),Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1108 85),Z2218,Z3578⟩,⟨Z486,(R (R Z1337 u92 92) u122 122),(R Z2431 u127 127),Z3897⟩,⟨Z651,(R u63 Z1562 63),(R Z2829 u56 56),Z3986⟩,⟨Z906,(R u37 Z1911 37),(R u63 (R Z3237 u59 59) 63),Z4085⟩⟩,⟨⟨Z184,(R u85 Z1167 85),Z2276,Z3663⟩,⟨Z506,(R Z1391 u92 92),(R u121 Z2516 121),Z3921⟩,⟨Z724,Z1606,(R u57 Z2925 57),(R Z4011 u60 60)⟩,⟨Z945,(R u101 Z1986 101),Z3321,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,(R u120 Z2057 120),Z3439⟩,⟨Z346,(R u120 Z1223 120),(R u106 Z2367 106),Z3773⟩,⟨Z544,Z1513,(R u52 (R u36 Z2650 36) 52),Z3945⟩,⟨(R u16 Z786 16),(R Z1761 u100 100),(R (R Z3099 u116 116) u122 122),Z4040⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1066 85),(R (R u106 Z2166 106) u122 122),Z3524⟩,⟨(R u65 Z441 65),(R u121 Z1274 121),(R u63 Z2394 63),Z3875⟩,⟨(R (R Z612 u80 80) u92 92),Z1542,(R u120 Z2790 120),Z3968⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4065⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1112 85),Z2222,Z3602⟩,⟨(R u106 Z492 106),Z1341,Z2435,Z3903⟩,⟨(R Z669 u69 69),(R u63 Z1572 63),(R Z2858 u127 127),Z3991⟩,⟨Z923,(R u101 Z1934 101),(R u120 Z3304 120),Z4089⟩⟩,⟨⟨Z284,(R u85 Z1171 85),(R u101 Z2310 101),Z3670⟩,⟨Z518,(R u21 Z1461 21),(R (R Z2589 u116 116) u122 122),Z3925⟩,⟨Z763,(R (R Z1653 u80 80) u92 92),(R u121 Z2936 121),Z4017⟩,⟨Z967,(R u101 Z1996 101),Z3327,Z4136⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1038 u116 116),(R u57 Z2080 57),Z3465⟩,⟨(R Z400 u80 80),(R u120 Z1227 120),Z2371,Z3820⟩,⟨Z548,Z1524,(R (R (R u52 Z2669 52) u56 56) u60 60),Z3952⟩,⟨(R u16 Z790 16),(R u36 Z1774 36),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4045⟩⟩,⟨⟨(R u1 Z102 1),Z1076,Z2170,Z3564⟩,⟨Z455,(R (R Z1310 u28 28) u58 58),Z2409,Z3880⟩,⟨(R (R Z616 u80 80) u92 92),Z1546,(R u120 Z2794 120),Z3974⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R Z3206 u122 122),Z4071⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1133 21),Z2255,Z3614⟩,⟨(R u106 Z498 106),(R (R Z1366 u28 28) u59 59),Z2467,Z3910⟩,⟨Z705,Z1584,(R u120 Z2900 120),Z3999⟩,⟨Z927,(R u101 Z1938 101),(R u120 Z3308 120),(R Z4098 u60 60)⟩⟩,⟨⟨Z288,Z1199,Z2325,Z3722⟩,⟨Z522,(R u85 Z1481 85),Z2594,Z3931⟩,⟨(R Z772 u80 80),(R (R Z1658 u80 80) u92 92),(R u121 Z2940 121),Z4021⟩,⟨Z971,(R u101 Z2000 101),Z3337,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1044 21),(R u121 Z2102 121),Z3500⟩,⟨(R Z405 u80 80),(R u57 Z1239 57),Z2375,Z3825⟩,⟨Z555,Z1532,(R u37 (R u21 Z2719 21) 37),(R Z3958 u60 60)⟩,⟨(R u16 Z794 16),Z1810,(R u63 (R u57 Z3117 57) 63),Z4051⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z471,(R (R Z1314 u28 28) u58 58),Z2417,Z3885⟩,⟨(R Z643 u5 5),Z1553,Z2804,Z3982⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4076 u60 60)⟩⟩,⟨⟨Z175,(R u21 Z1145 21),(R u106 Z2262 106),Z3620⟩,⟨Z502,Z1384,(R Z2485 u80 80),Z3916⟩,⟨(R Z719 u80 80),Z1596,(R u120 Z2909 120),Z4003⟩,⟨Z934,Z1958,Z3317,Z4125⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1215 120),Z2345,Z3742⟩,⟨Z531,(R u85 Z1490 85),Z2636,Z3935⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),Z4027⟩,⟨Z981,(R u36 Z2022 36),Z3412,(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z989,(R u120 Z2051 120),Z3432⟩,⟨Z335,Z1220,(R u106 Z2361 106),Z3762⟩,⟨Z541,Z1507,(R Z2644 u116 116),Z3942⟩,⟨(R u16 Z783 16),(R u106 Z1755 106),(R u121 Z3039 121),Z4035⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1062 85),(R u106 Z2156 106),Z3519⟩,⟨(R u65 Z434 65),(R u121 Z1265 121),Z2389,Z3868⟩,⟨(R u16 Z566 16),Z1539,(R u101 (R u85 Z2746 85) 101),Z3964⟩,⟨Z830,(R (R u36 Z1840 36) u44 44),(R Z3155 u127 127),Z4060⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1109 85),Z2219,Z3579⟩,⟨Z488,(R (R Z1338 u92 92) u122 122),(R Z2432 u127 127),Z3898⟩,⟨Z654,(R u63 Z1563 63),(R u120 Z2838 120),Z3987⟩,⟨Z920,(R u37 Z1913 37),(R u120 Z3301 120),Z4086⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1168 85),(R u37 Z2278 37),Z3665⟩,⟨Z512,(R Z1392 u92 92),Z2541,Z3922⟩,⟨Z750,(R (R Z1628 u28 28) u64 64),(R u57 Z2928 57),(R Z4012 u60 60)⟩,⟨Z954,(R u101 Z1987 101),Z3322,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1027,(R Z2059 u100 100),Z3443⟩,⟨(R Z347 u69 69),(R u120 Z1224 120),(R u106 Z2368 106),Z3800⟩,⟨Z545,Z1516,(R u52 Z2651 52),Z3946⟩,⟨(R u16 Z787 16),Z1765,(R (R (R Z3100 u92 92) u116 116) u122 122),Z4041⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1068 85),(R (R u106 Z2167 106) u122 122),Z3525⟩,⟨(R u65 Z443 65),(R u121 Z1277 121),Z2395,Z3876⟩,⟨(R Z613 u80 80),Z1543,(R u120 Z2791 120),Z3971⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),Z4066⟩⟩,⟨⟨(R u36 Z151 36),Z1129,(R u106 Z2250 106),Z3608⟩,⟨(R u106 Z495 106),(R (R Z1363 u28 28) u59 59),(R u16 Z2439 16),Z3905⟩,⟨(R Z670 u69 69),Z1574,(R u120 Z2887 120),Z3992⟩,⟨Z924,(R u101 Z1935 101),(R u120 Z3305 120),Z4090⟩⟩,⟨⟨Z285,Z1180,(R u101 Z2311 101),Z3716⟩,⟨Z519,Z1470,(R (R Z2591 u116 116) u122 122),Z3926⟩,⟨Z768,(R (R Z1655 u80 80) u92 92),(R u121 Z2937 121),Z4018⟩,⟨Z968,(R u101 Z1997 101),Z3328,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1039 u92 92) u116 116),(R u121 (R u106 Z2093 106) 121),Z3473⟩,⟨(R Z401 u80 80),(R u120 Z1228 120),(R u106 Z2372 106),Z3821⟩,⟨Z550,Z1527,Z2700,Z3953⟩,⟨(R u16 Z791 16),Z1785,Z3105,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),Z2185,Z3566⟩,⟨Z459,(R (R Z1311 u28 28) u58 58),Z2412,Z3881⟩,⟨(R (R Z617 u80 80) u92 92),Z1548,Z2796,(R Z3978 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),(R Z3207 u122 122),Z4072⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1140 21),Z2256,Z3615⟩,⟨Z499,(R Z1367 u59 59),Z2482,Z3911⟩,⟨Z706,Z1585,(R u120 (R Z2906 u116 116) 120),Z4000⟩,⟨Z929,(R u101 Z1939 101),Z3309,Z4099⟩⟩,⟨⟨Z290,(R Z1205 u56 56),Z2329,Z3724⟩,⟨Z525,(R u85 Z1482 85),(R u52 Z2595 52),Z3932⟩,⟨(R Z773 u80 80),(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),Z4024⟩,⟨Z972,Z2009,Z3339,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1046 21),(R u121 Z2106 121),Z3505⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),Z2379,Z3830⟩,⟨Z556,Z1533,(R u37 (R u21 Z2720 21) 37),Z3959⟩,⟨(R u16 Z795 16),Z1811,(R u63 (R u57 Z3118 57) 63),Z4052⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z473,Z1319,Z2421,Z3886⟩,⟨Z645,(R u63 Z1557 63),Z2806,Z3983⟩,⟨Z898,(R u37 Z1907 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4077⟩⟩,⟨⟨Z178,(R u85 Z1156 85),(R u106 Z2265 106),Z3652⟩,⟨(R u106 Z503 106),(R Z1388 u92 92),(R Z2486 u80 80),Z3918⟩,⟨(R Z720 u80 80),(R Z1601 u127 127),(R u120 (R Z2910 u116 116) 120),Z4004⟩,⟨Z936,(R u37 Z1970 37),Z3318,Z4126⟩⟩,⟨⟨(R Z298 u69 69),Z1216,(R Z2351 u42 42),Z3756⟩,⟨Z532,(R u85 Z1493 85),Z2639,(R Z3937 u60 60)⟩,⟨(R u16 Z778 16),(R u101 (R u65 Z1698 65) 101),(R (R u121 Z2945 121) u122 122),Z4029⟩,⟨Z982,(R u36 Z2029 36),Z3417,(R Z4157 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

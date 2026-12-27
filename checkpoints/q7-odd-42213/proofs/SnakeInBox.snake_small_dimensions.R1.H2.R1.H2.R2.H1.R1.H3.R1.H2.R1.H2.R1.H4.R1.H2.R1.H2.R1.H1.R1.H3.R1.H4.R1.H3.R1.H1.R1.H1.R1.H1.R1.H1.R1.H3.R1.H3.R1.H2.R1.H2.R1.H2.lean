import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 1106053) (lf 3288719401) (lf 68725718556701) (lf 3375401)) (node (lf 10134659219) (lf 105015642841255) (lf 130307497435301) (lf 3440993)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 1144046262788145326) (lf 125353990062096)) (node (lf 819750800968704134) (lf 1080987069898670284) (lf 16980484317) (lf 126458065109076))) (node (node (lf 11208302727) (lf 132503030800529) (lf 121510330736797) (lf 3227955)) (node (lf 117110136283283) (lf 1531963) (lf 131407143297191) (lf 3539303)) (node (lf 14966546575) (lf 116561924366468) (lf 16175145137) (lf 136349911810076)) (node (lf 128105521225897) (lf 119311307530389) (lf 17114718399) (lf 138553498501216))) (node (node (lf 92368171745412) (lf 837769598330101906) (lf 140202699612375) (lf 3350935)) (node (lf 14429905047) (lf 4094124085) (lf 1080992019110461608) (lf 3506547)) (node (lf 1315079681447624741) (lf 1794255) (lf 3080313) (lf 1474612)) (node (lf 4094042157) (lf 119311441748119) (lf 139654890193120) (lf 139654889193596))) (node (node (lf 11745222791) (lf 828761849185206420) (lf 15101305049) (lf 3391829)) (node (lf 981886983818403986) (lf 103915996946589) (lf 1080994217999302828) (lf 3506557)) (node (lf 1026919682631049348) (lf 16040714439) (lf 16846119099) (lf 131953610063926)) (node (lf 4228259887) (lf 136354006221012) (lf 3408153) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 3288702993) (lf 123709890978005) (lf 3506473)) (node (lf 14161207443) (lf 855785096552530070) (lf 1062975421309026468) (lf 3539297)) (node (lf 8117414157133615890572) (lf 1144019321196298414) (lf 62129856946225) (lf 138548129792016)) (node (lf 22542605918217) (lf 14295916691) (lf 2089087) (lf 139652204838996))) (node (node (lf 13355835527) (lf 1080961228892078224) (lf 9298167940976811278492) (lf 3424565)) (node (lf 117110136283269) (lf 8254906427) (lf 1071984270166769830) (lf 3285391)) (node (lf 999903581619568790) (lf 127007486173319) (lf 2056419) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 990910679573217476) (lf 1148555359906676926) (lf 136354743648356))) (node (node (lf 112709673787525) (lf 1387141674136125476) (lf 14967038159) (lf 3473729)) (node (lf 18790662164) (lf 4094074925) (lf 68727060930605) (lf 3424633)) (node (lf 95119098552453) (lf 14027432077) (lf 136904835801273) (lf 125356405981236)) (node (lf 7315365933) (lf 118211661586583) (lf 3219847) (lf 7315365933))) (node (node (lf 44533509398541) (lf 34638307680279) (lf 15101272273) (lf 3539285)) (node (lf 10478164998020038606860) (lf 1135011022429913244) (lf 69826572574823) (lf 3408255)) (node (lf 56628540203047) (lf 1712209) (lf 68727732019261) (lf 1736788)) (node (lf 7449600047) (lf 16846135515) (lf 3522841) (lf 7449600047)))) (node (node (node (lf 10000375941) (lf 62125695639569) (lf 139103053766813) (lf 3244331)) (node (lf 1220629) (lf 101717107974313) (lf 196819964190758) (lf 3457381)) (node (lf 10805764239) (lf 21475344444) (lf 13577312605488510795824) (lf 100066027552796)) (node (lf 1333088032240467976) (lf 981902380739747986) (lf 1720444884832075870) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 123710025195735) (lf 3359031)) (node (lf 1237015) (lf 16845873339) (lf 128108608659625) (lf 3441009)) (node (lf 10805813393) (lf 2687056) (lf 1859763) (lf 123156577386536)) (node (lf 483373) (lf 990910679573102740) (lf 17114800369) (lf 136354877866086))) (node (node (lf 95118293049477) (lf 103916265447603) (lf 1843297) (lf 3375433)) (node (lf 1269787) (lf 8389107757) (lf 132507057823949) (lf 3539321)) (node (lf 125905424130181) (lf 15906611405) (lf 8389615675) (lf 138550545711156)) (node (lf 12684992677) (lf 972895731106496662) (lf 3482023) (lf 12684992677))) (node (node (lf 114910844559503) (lf 1396149973036711958) (lf 15436906723) (lf 3473751)) (node (lf 103914386186389) (lf 8523341883) (lf 140203907735783) (lf 3539327)) (node (lf 100617059377319) (lf 62128917192721) (lf 1711436586065690684) (lf 1884262)) (node (lf 12819226791) (lf 14967070875) (lf 3178789) (lf 12819226791)))) (node (node (node (lf 13221666949) (lf 132503030849705) (lf 139103322218701) (lf 3178801)) (node (lf 46732801187861) (lf 101717040857256) (lf 131407277777095) (lf 3408231)) (node (lf 10403111055) (lf 125908377247941) (lf 16175194345) (lf 123155772080156)) (node (lf 101716168335525) (lf 22817710100) (lf 17114816751) (lf 125359358771296))) (node (node (lf 2751602697) (lf 12148170899) (lf 140202833862871) (lf 3522871)) (node (lf 14429642899) (lf 12550824091) (lf 136905372803301) (lf 3539313)) (node (lf 123156108116112) (lf 22012362760) (lf 3080313) (lf 136350717116456)) (node (lf 1532079) (lf 22951944214) (lf 16980582625) (lf 138554572243056))) (node (node (lf 96216999387271) (lf 103916265447573) (lf 193520556802128) (lf 3490121)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 139104127590605) (lf 3375485)) (node (lf 125906229436549) (lf 14966989007) (lf 16980599003) (lf 117659958689846)) (node (lf 15906349229) (lf 136903762043093) (lf 3178765) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 101717107957911) (lf 23891583012) (lf 3211615)) (node (lf 121508719730843) (lf 11732696719070832541742) (lf 140203773452495) (lf 1179664)) (node (lf 127004935774343) (lf 132505178595473) (lf 16980599005) (lf 2080894)) (node (lf 16040583343) (lf 1810525) (lf 3227943) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 3288719377) (lf 1567305453124878364) (lf 3408169)) (node (lf 10403094675) (lf 100617327796375) (lf 1062977070778040516) (lf 3473761)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 1144045712428351662) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 1080987069898670224) (lf 16980484285) (lf 131955623329876))) (node (node (lf 13355786375) (lf 797232803100295312) (lf 139103053717661) (lf 3277107)) (node (lf 99516339626117) (lf 4094124083) (lf 1071984270166999238) (lf 3195245)) (node (lf 14966841499) (lf 125358017388676) (lf 8892402629997261095088) (lf 138548935098396)) (node (lf 128105521160329) (lf 117112149942421) (lf 140204578824415) (lf 139653010145376))) (node (node (lf 147337511043085) (lf 1482805) (lf 14967070935) (lf 3375425)) (node (lf 118209782145159) (lf 4094124061) (lf 1941613) (lf 3252619)) (node (lf 1315106069726691365) (lf 14631420108) (lf 16712016089) (lf 116560312827956)) (node (lf 3288702989) (lf 122610110881991) (lf 139654890127584) (lf 3288702989))) (node (node (lf 13892706439) (lf 846776247694688404) (lf 123709890961569) (lf 3424597)) (node (lf 1286173) (lf 139100905971885) (lf 1135039063399170220) (lf 3539325)) (node (lf 1368103) (lf 13893165199) (lf 1144052860663316666) (lf 136351656640566)) (node (lf 7449485359) (lf 136354476007638) (lf 3424537) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 7583703085) (lf 123709890977949) (lf 3522857)) (node (lf 12013756563) (lf 828762948696850582) (lf 1062977070777794724) (lf 3375461)) (node (lf 10805797015) (lf 4228358193) (lf 62129856716849) (lf 139647641436176)) (node (lf 26940786647049) (lf 14698602707) (lf 69827243663455) (lf 123159664394326))) (node (node (lf 11208417415) (lf 1466419) (lf 1826911) (lf 3473717)) (node (lf 810733704834072708) (lf 8254873627) (lf 1071983720075411622) (lf 3342703)) (node (lf 999903581619568782) (lf 127008023044231) (lf 2056403) (lf 1376296)) (node (lf 8560118005452542083208) (lf 990910679573217428) (lf 17114833145) (lf 138553766936676))) (node (node (lf 95118293082253) (lf 1387141674136125460) (lf 17114587351) (lf 3506497)) (node (lf 153933104447496) (lf 4094074909) (lf 68726792429613) (lf 3449251)) (node (lf 125905692598437) (lf 14832738501) (lf 136904768684216) (lf 126455917625396)) (node (lf 11879686309) (lf 122609976533143) (lf 3350935) (lf 11879686309))) (node (node (lf 44533509398537) (lf 30239992635415) (lf 15101272225) (lf 3359063)) (node (lf 88521223397525) (lf 1135011022429847708) (lf 69826438291503) (lf 3441023)) (node (lf 1324087980348211239) (lf 7584096337) (lf 68727731888189) (lf 1753174)) (node (lf 11879702695) (lf 14832853147) (lf 3277083) (lf 11879702695)))) (node (node (node (lf 11074117765) (lf 7583703057) (lf 123709890928845) (lf 3260715)) (node (lf 3557007381) (lf 136901614297269) (lf 24025817126) (lf 3506533)) (node (lf 12819112087) (lf 175926021685296) (lf 1657386792661942320) (lf 1277980)) (node (lf 1333091880732508168) (lf 1744981) (lf 1720444884832075838) (lf 136353804124246))) (node (node (lf 1122313) (lf 1378133375436881971) (lf 140202833862875) (lf 3408183)) (node (lf 5838921751) (lf 12819325107) (lf 136905372803303) (lf 3457393)) (node (lf 15100813469) (lf 22012362760) (lf 1728691) (lf 125355600674856)) (node (lf 163831125229612) (lf 1761367) (lf 17114800353) (lf 138553901154406))) (node (node (lf 112711552835717) (lf 101716973740197) (lf 53332690051153) (lf 3408201)) (node (lf 18925174811) (lf 8389107741) (lf 132507057823917) (lf 3187075)) (node (lf 99517413499013) (lf 15906480269) (lf 8523833403) (lf 139650057355316)) (node (lf 11611185293) (lf 999917878962077846) (lf 3514795) (lf 11611185293))) (node (node (lf 97317584773261) (lf 1396146124410372118) (lf 1876069) (lf 3490135)) (node (lf 121506572230805) (lf 4228309039) (lf 132507192058063) (lf 92368640737296)) (node (lf 127005338443943) (lf 1513271053890756624) (lf 1711436586065559612) (lf 1966192)) (node (lf 11745419407) (lf 14698569883) (lf 3227941) (lf 11745419407)))) (node (node (node (lf 13221798021) (lf 97318390276241) (lf 123709890863261) (lf 3211569)) (node (lf 1243039680132513813) (lf 136351858475188) (lf 131407277777063) (lf 3424615)) (node (lf 12819062935) (lf 117111747289221) (lf 16175194289) (lf 125354795368476)) (node (lf 101716705222823) (lf 186923151433748) (lf 17114816735) (lf 126458870415456))) (node (node (lf 335881) (lf 12550856883) (lf 15101321431) (lf 3277117)) (node (lf 118209782145171) (lf 16845856923) (lf 132506789388457) (lf 3359091)) (node (lf 1351717) (lf 22012362760) (lf 3080313) (lf 138549740404776)) (node (lf 12483674284) (lf 188022797295638) (lf 16980517089) (lf 139654083887216))) (node (node (lf 113809185431687) (lf 101716973625493) (lf 15101321433) (lf 3539273)) (node (lf 102814874558611) (lf 103916399665309) (lf 139104127590573) (lf 3391869)) (node (lf 810742502202318980) (lf 16040730831) (lf 16980598971) (lf 123157516910646)) (node (lf 15906218125) (lf 136904298930391) (lf 3293461) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 105015777091751) (lf 195720318328868) (lf 3318163)) (node (lf 121506840682637) (lf 12819325111) (lf 140203773452463) (lf 116557896908816)) (node (lf 127005875364007) (lf 132506252353741) (lf 16980598973) (lf 117661971955796)) (node (lf 16040452239) (lf 68725987057749) (lf 3260711) (lf 16040452239))))) (node (node (node (node (lf 1204359) (lf 7583703087) (lf 1567320846287667228) (lf 3424553)) (node (lf 14161191059) (lf 105015642742935) (lf 1062977070778040484) (lf 3490145)) (node (lf 8117414157133615939724) (lf 17114325175) (lf 1974385) (lf 131951059927056)) (node (lf 1384489) (lf 14430150867) (lf 139104127525053) (lf 136353669906516))) (node (node (lf 10134610055) (lf 1080961229026328744) (lf 139103053652125) (lf 3375413)) (node (lf 117108525670533) (lf 8254890043) (lf 1071984270166999206) (lf 3342701)) (node (lf 855771900466610318) (lf 127008023109831) (lf 1007667) (lf 139648446742556)) (node (lf 6789194545579406164104) (lf 121510599237781) (lf 140204578824383) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 33538661834789) (lf 17114587355) (lf 3408193)) (node (lf 963870385950048390) (lf 8389107771) (lf 68727060930661) (lf 3375481)) (node (lf 1315106070263595045) (lf 14027432133) (lf 16712016057) (lf 117659824472116)) (node (lf 7315267629) (lf 119311441649815) (lf 139654621692128) (lf 7315267629))) (node (node (lf 13892968591) (lf 846777897163456660) (lf 15101305041) (lf 3473749)) (node (lf 51131384569877) (lf 139100905971869) (lf 1135037413527748780) (lf 3359103)) (node (lf 30239724216359) (lf 16040845519) (lf 2072701) (lf 138550679928886)) (node (lf 4228243495) (lf 136354476007636) (lf 3473689) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 3288670225) (lf 139103053766869) (lf 3162411)) (node (lf 14161240211) (lf 855785096552431766) (lf 1892455) (lf 3391845)) (node (lf 12819112091) (lf 175926021685296) (lf 62129722499121) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 14430134419) (lf 69827243663423) (lf 125358687682646))) (node (node (lf 13355901063) (lf 3691421747) (lf 69825498701911) (lf 3506485)) (node (lf 954848892909928580) (lf 12819341499) (lf 132506789404901) (lf 3375473)) (node (lf 999903581619536014) (lf 117661570228358) (lf 2056371) (lf 116559507521576)) (node (lf 8560118009301034123400) (lf 972894631594852500) (lf 17114833137) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 17114587343) (lf 3522881)) (node (lf 18790662152) (lf 8389107765) (lf 1639378441600868396) (lf 3473785)) (node (lf 99517145063557) (lf 15906480325) (lf 2056315) (lf 131953475846196)) (node (lf 12685025453) (lf 999917878962176198) (lf 3416479) (lf 12685025453))) (node (node (lf 88520417992841) (lf 34638307581975) (lf 8302034753247350751392) (lf 3408215)) (node (lf 103914654638235) (lf 1564735) (lf 1648379043718676526) (lf 3473791)) (node (lf 1324114368627277863) (lf 6510223377) (lf 68726792364093) (lf 1835104)) (node (lf 12819243183) (lf 14967070931) (lf 3440925) (lf 12819243183)))) (node (node (node (lf 13221601413) (lf 91882494582086001678942224) (lf 139103322218709) (lf 3309867)) (node (lf 5704491029) (lf 136901614297257) (lf 196819964190758) (lf 3539301)) (node (lf 14966595735) (lf 21475344432) (lf 1657386792527724592) (lf 116558702215196)) (node (lf 1333091880732491784) (lf 22817767509) (lf 1720444884831944766) (lf 138552827412566))) (node (node (lf 2751602697) (lf 12282405043) (lf 15101321435) (lf 3424567)) (node (lf 152837888065559) (lf 12819325083) (lf 132506789404841) (lf 3482023)) (node (lf 15100813457) (lf 22012362760) (lf 137454121795762) (lf 126455112319016)) (node (lf 1433773) (lf 22952001623) (lf 17114734817) (lf 139653412798566))) (node (node (lf 112711552966797) (lf 103915996995749) (lf 193520556818524) (lf 3424585)) (node (lf 10537361555) (lf 68723570810925) (lf 139104396091597) (lf 3219847)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 1702429936701104186) (lf 1490998)) (node (lf 15906218149) (lf 999917328870719638) (lf 3547567) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 1396149973036613654) (lf 23891640421) (lf 3539287)) (node (lf 103914386186381) (lf 8523341879) (lf 132507192058031) (lf 98965710602256)) (node (lf 100616656707719) (lf 132506252353743) (lf 1711436585126035516) (lf 2031736)) (node (lf 16040452263) (lf 16846119067) (lf 3326245) (lf 16040452263)))) (node (node (node (lf 7231862348606289805445) (lf 132503030833321) (lf 139103322218653) (lf 3326257)) (node (lf 99516339626131) (lf 136351858475176) (lf 128108608413863) (lf 3457383)) (node (lf 14966546583) (lf 125907840311429) (lf 16175177937) (lf 126454307012636)) (node (lf 97318121824393) (lf 186923151433748) (lf 17114816703) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 12282388627) (lf 15101321423) (lf 3211583)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 136904835899561) (lf 3391859)) (node (lf 55528894308389) (lf 1695949) (lf 3080313) (lf 139649252048936)) (node (lf 1417261) (lf 188022797295638) (lf 16712081633) (lf 138555109113976))) (node (node (lf 11745239183) (lf 846777897163571364) (lf 15101321377) (lf 3293521)) (node (lf 120407060603027) (lf 139100906021045) (lf 130307497500845) (lf 3416479)) (node (lf 1026919682631073957) (lf 14027448463) (lf 17114816731) (lf 125356540198966)) (node (lf 8707709976289488437388) (lf 136904298930389) (lf 3211543) (lf 8707709976289488437388))) (node (node (lf 7674638256168252850312) (lf 105015777091735) (lf 130307766132901) (lf 3375457)) (node (lf 121508719763613) (lf 140200551866551) (lf 131407143362735) (lf 117657408552976)) (node (lf 127005338427527) (lf 123709085556881) (lf 139105067180253) (lf 123159530176596)) (node (lf 8781505959783715618958) (lf 53332555767837) (lf 3309863) (lf 8781505959783715618958))))) (node (node (node (node (lf 9798992004) (lf 3288703017) (lf 12839492374438441811996) (lf 3457321)) (node (lf 10403111059) (lf 855785096552530086) (lf 1044961022799544484) (lf 3514795)) (node (lf 8117414155484147122316) (lf 17114325167) (lf 62129856946257) (lf 136349106503696)) (node (lf 26940786663461) (lf 14698586323) (lf 1139548160517701820) (lf 138552693194836))) (node (node (lf 11208351879) (lf 1080961229026295952) (lf 8265136760400524181660) (lf 3391797)) (node (lf 117110136348821) (lf 4228341811) (lf 1044962122311188646) (lf 3211631)) (node (lf 999887088542466190) (lf 118211393151111) (lf 24831279154) (lf 98967321215016)) (node (lf 8560118009301034123428) (lf 119311307415701) (lf 140203773386943) (lf 131956697071716))) (node (node (lf 95117487743109) (lf 33538661720085) (lf 140202699579599) (lf 3440961)) (node (lf 1543675913) (lf 68723570860085) (lf 62129722662957) (lf 3408249)) (node (lf 99517413531813) (lf 15906513101) (lf 16711884985) (lf 123157382692916)) (node (lf 7315234853) (lf 122609976631495) (lf 138555110064352) (lf 7315234853))) (node (node (lf 927837190414786694) (lf 1499191) (lf 15101304993) (lf 3490133)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 1957999) (lf 3383707)) (node (lf 56628540153895) (lf 16040714383) (lf 68727732019293) (lf 139650191573046)) (node (lf 7449468967) (lf 14967087323) (lf 3490073) (lf 7449468967)))) (node (node (node (lf 13221568645) (lf 7583703081) (lf 121510733455517) (lf 3195179)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 24025874535) (lf 3424613)) (node (lf 14966595739) (lf 175926021685296) (lf 1657386792662171696) (lf 98966515908636)) (node (lf 1333091880732508196) (lf 14698569875) (lf 69826438225983) (lf 126458199326806))) (node (node (lf 13356032135) (lf 3959857203) (lf 192422991355990) (lf 3522869)) (node (lf 954862087519248530) (lf 12685107355) (lf 136904835916005) (lf 3408241)) (node (lf 999903581216882830) (lf 126457663250566) (lf 1859795) (lf 117659019165736)) (node (lf 8560118009301034107016) (lf 990909030104334484) (lf 17114833121) (lf 131956831289446))) (node (node (lf 112711552868493) (lf 1387141674136010772) (lf 9371954918371161194702) (lf 3547567)) (node (lf 18790645768) (lf 4094009373) (lf 139104396091621) (lf 3506553)) (node (lf 125906229469349) (lf 13758931085) (lf 8523849851) (lf 136351522422836)) (node (lf 15906250925) (lf 999917878962176150) (lf 3449251) (lf 15906250925))) (node (node (lf 97317584773263) (lf 1396149973036711974) (lf 15504023779) (lf 3424599)) (node (lf 121506840682651) (lf 4228341815) (lf 1648386740367253550) (lf 3506559)) (node (lf 1324114369164197927) (lf 7583965201) (lf 1711436586065690716) (lf 1867876)) (node (lf 16040468655) (lf 16846151899) (lf 3522845) (lf 16040468655)))) (node (node (node (lf 11074183301) (lf 97318524493969) (lf 123709890928797) (lf 3326251)) (node (lf 5704687637) (lf 136901614280873) (lf 196819964190758) (lf 3359079)) (node (lf 14966595727) (lf 21475328048) (lf 16175194349) (lf 117658213859356)) (node (lf 97318121824421) (lf 186923151433748) (lf 1720444884026638398) (lf 139652339056726))) (node (node (lf 139273) (lf 12550840499) (lf 123710025162959) (lf 3506487)) (node (lf 12282159251) (lf 16845889723) (lf 136904835915945) (lf 3506545)) (node (lf 123705863938193) (lf 2686984) (lf 2039929) (lf 131952670539816)) (node (lf 1532077) (lf 188022797295638) (lf 16980582641) (lf 136355548954736))) (node (node (lf 9731956871) (lf 103916265447589) (lf 193520556818512) (lf 3457353)) (node (lf 12550643867) (lf 68723570810909) (lf 139104396091565) (lf 3277179)) (node (lf 125905692565637) (lf 14027448519) (lf 17114833147) (lf 116560447045686)) (node (lf 12684992653) (lf 123709622509781) (lf 3383707) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 101717107957927) (lf 195720318328868) (lf 3293533)) (node (lf 121506572230797) (lf 8523341871) (lf 140203907735727) (lf 100065222246416)) (node (lf 127005875314855) (lf 123709085573265) (lf 16980599021) (lf 2064508)) (node (lf 12819226767) (lf 9224371956933029675162) (lf 3211559) (lf 12819226767)))) (node (node (node (lf 10134560903) (lf 132503030833297) (lf 139103053717709) (lf 3195187)) (node (lf 117108525670547) (lf 136351858458792) (lf 127008828350631) (lf 3506535)) (node (lf 12819062927) (lf 125908377182341) (lf 16175177905) (lf 131951865233436)) (node (lf 101716168335497) (lf 119311307530437) (lf 17114718431) (lf 136354475212896))) (node (node (lf 92918464454789) (lf 12550824083) (lf 17114603743) (lf 3277119)) (node (lf 14429642887) (lf 1548349) (lf 136905372803241) (lf 3473779)) (node (lf 55528894341157) (lf 1794253) (lf 3080313) (lf 100067638165556)) (node (lf 3288703013) (lf 119311441748167) (lf 139654890193136) (lf 139654620758136))) (node (node (lf 13892722831) (lf 846777897163571348) (lf 123709890961617) (lf 3375445)) (node (lf 14698111123) (lf 139100906021021) (lf 139104127393965) (lf 3441021)) (node (lf 1026915284316102788) (lf 14966972615) (lf 17114816699) (lf 126456051843126)) (node (lf 3288719399) (lf 123159866687700) (lf 3375385) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 101717107859607) (lf 128108474179749) (lf 3408225)) (node (lf 6936696433977169445004) (lf 17114325179) (lf 1080995317645164718) (lf 123154966773776)) (node (lf 127005875298439) (lf 132506252353681) (lf 139105067180221) (lf 125358553464916)) (node (lf 1450033) (lf 68725987057693) (lf 3326247) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c2c384230e41 0x1b2c34047c3857e 0x9923e3c5e30f8b 0x1f26051815305c2) (w 0x9923e5c2350511 0x1f3e05187cd829a 0x1a323e8c54f0b29 0x1abe35787d38dba)) (q (w 0x177c2eb866b0775 0x92a3ebc0cd0fab 0xf323ecc22d012e 0x1b9c33547db888e) (w 0x124a3efc6510fbb 0x1f8633885d10d3a 0x177c3f1c6e70c61 0x8b406482710fcb))) (q (q (w 0x1b7436d47e7812e 0x15bc3f5c67f0fd3 0x14c425247ed88aa 0x1fc605980c88fdf) (w 0x177a3f9c4e90b25 0x149413847f58fba 0x174c37586370b2a 0x1fde33786730b9e)) (q (w 0x10f43fcc4350685 0x1ff604f80068ff7 0x1ffe1d483ab0032 0x1b64400c6e70dc9) (w 0x2016049824a9007 0x8ec07048078596 0x1aa42fd4809847a 0x1b9437386c48bf7)))) (q (q (q (w 0x1b9c32f480b8a7a 0x17b2407c66b101b 0x19122f6c6290d96 0x1b9c33e48118dba) (w 0x205640783989027 0x1aee2eb86bb0a4d 0x18a240bc3070375 0x1b5430748198d96)) (q (w 0x207622583ce9037 0x1d143a18753070a 0x1a7435a8670903f 0x208e3f186249043) (w 0xa22412c3050519 0x1b743304827860a 0x19aa415c67f1053 0x1a1c34248139026))) (q (q (w 0x20be4088626905b 0xaac069430d861a 0xaae365866281a7 0x19fa418c43b079d) (w 0xbd42ca48338dba 0x20de3738642906b 0x190a41cc6e70db1 0xc54137883b8fc6)) (q (w 0x20fe0a381ba907b 0x932420c63104dd 0x164417c4843845a 0x1b3a422c525045e) (w 0x211e342853d0ba6 0x284424c23904bd 0x213605080069097 0x185a427c14704c9))))) (q (q (q (q (w 0x1b1a2e5c1b30b96 0xc5230bc6270dba 0x108c1d5485185da 0x103c210834290a7) (w 0x215e36e862690ab 0x199c42cc6870c59 0x21761cc824d10b7 0x1ad4332485f845a)) (q (w 0x11e41cc88618d22 0x20ae415845890c7 0x97a432c1770951 0x5c4146486785ca) (w 0x21ae17e81ba90d3 0xc5441bc8370dc9 0x21be417831690db 0x199a415c82b0739))) (q (q (w 0x1b2c36448718d0e 0x21d629d88738c8e 0x20a43634877862a 0x21ee29e839910f3) (w 0xa2a43ec6e70d2d 0x10441a1487f8a66 0x185630a81b28823 0xd0a440c0a704bd)) (q (w 0xf9e1f388838696 0xe3e1c780dd07ed 0x1fca43cc8790a71 0x17343194885906e) (w 0x219e11a8866910f 0x1b7a41dc83b0621 0x15cc12588199032 0x222604983ff05ae)))) (q (q (q (w 0x1b7a445c8550ffd 0x2a4426488d8d96 0x83c437824e909b 0x148c2e1486f827a) (w 0x7fc18b488f89ca 0xc6c1f484289123 0x224e1d683ab1116 0xf9e1d683e70755)) (q (w 0x16a418f831b111d 0x1c0548893075a 0x22561c283cb0172 0x14941e7842b1069) (w 0x1b9413a826f0162 0xc5432185d70c62 0xbd4137489785ea 0x226e32183109133))) (q (q (w 0x227617a883b04dd 0xc4444fc8110db5 0x228e36e86029143 0x229630286cb0c8d) (w 0xd3427148a7862e 0xd7c1f8844e9153 0xeaa455c12d024a 0x1832456c5350af2)) (q (w 0x10c0d985d90da6 0x17662b085348087 0x64457c081000d 0xfbc1d483ab079e) (w 0xa62458c38507d2 0xe1444548b384ee 0xed245ac02f065a 0x9bc31b85d30ce6)))))) (q (q (q (q (q (w 0x19ba45bc2f5085a 0x22ee37588b98d96 0x149441a88bd876a 0x195245bc42d116e) (w 0xce434088bf8d96 0xe4461c4571183 0x1bac3658634918b 0x121c0ea84e28c6b)) (q (w 0xb8c0dd48c78906 0x175c33583b49193 0x233636586049197 0x97c467c2dd1191) (w 0x4bc098880891a3 0x15c2469c289025a 0xadc2b148d58986 0x235e11e85350512))) (q (q (w 0xa2246cc2bb0ac5 0x236e11e85350b3a 0x98246ec7eb0ae5 0xc7c46348df907e) (w 0x238e05b800691c3 0x982472c22d0491 0x10b41da48e7846a 0x198436e865291d3)) (q (w 0xae4159812e91d7 0x19442eb884091db 0x20f617a883c9083 0x1212477c2370375) (w 0x156c29a48f189b2 0x97a11fc23f11e7 0x8b413748f5857e 0x23e6098812c91ef)))) (q (q (q (w 0xb7e16f82e70375 0xd52208c4250821 0x6ec00384df0032 0x36406b80830686) (w 0x104416f8109020a 0x1c2ac838e91f7 0x23ec02680450686 0x5c0ee438f8822)) (q (w 0x156c04181bb000e 0x1c42c38109020a 0xe3c1c083470692 0x10440f9806705be) (w 0xd2609e847880e3 0x4b409382b50611 0x23f611c808e871f 0x121c0e7851f1151))) (q (q (w 0xa5c0a78485035e 0x14d4158825c9153 0x6bc10e81bb046e 0x1734330839491ff) (w 0xbec0e881ba9203 0x8d43e5826104be 0x241604e80069207 0x1584483c23b0a69)) (q (w 0x55e0ab84869213 0x19ca485c67f08a9 0x243e31b890d8d0e 0x2122459c2531165) (w 0x1f3c0038849813a 0x244e04e88669223 0x63a48ac54d0b29 0x8ec0dd4917827a))))) (q (q (q (q (w 0x246e05188669233 0x175c48ec67d08a9 0x24861da891f8cd6 0xbd447b492387f6) (w 0x249e2ac8534924b 0x115a419c8330c4d 0x1fac22c492986d6 0x24b636c85729257)) (q (w 0x174c31682cd0fb1 0xb34125492f8cce 0x20ce419824a9263 0x24ce3ae84c50ec1) (w 0xc4249ac8a10ae5 0x24e61258937905e 0x19fc49dc36b08b1 0x24fe36d85cd127b))) (q (q (w 0x1f246ec8dd08a9 0xd7c19649418262 0x7ac0cd81809287 0x251e2af81ba928b) (w 0xc5c4a4c89f0ae1 0xb3444e494b859a 0x229c0c9494d845a 0x229e01d820f059a)) (q (w 0x174c304820f0325 0x253e1b583390cb2 0x1cbc3c889518076 0x243e487827292a7) (w 0x2556059822d0776 0x25524abc5d50cb5 0x13242b84959885a 0x232c33e44c9859a)))) (q (q (q (w 0x1c4a4adc36b08ae 0x14d24aec6f90262 0x1fa42f048d991b2 0x19624afc0cf0aea) (w 0x258630486598d0e 0x17a24b1c5090ae1 0x259e06789658baa 0xce24b4c443079d)) (q (w 0x2c4066496b8076 0x25be1b8845692db 0x1b7a4b8c0950e1d 0x25d61ce89738556) (w 0x25de2e98667072d 0x25d42b949798c5a 0xcca4bec2cd12f7 0x33a475c39d11d6))) (q (q (w 0x203c474497f8bc2 0x228c330480f872e 0xe5a451c39d0322 0x25443d349818cc2) (w 0xec06749838e66 0x25fe01d897e930b 0xec19b89010ca5 0x262606b8128930f)) (q (w 0xe52491c42d1245 0x262e36f85cf0cc6 0x6c4c6c3450641 0x17624c7c4850a46) (w 0x6ec1a185d98716 0x120a4c8c4d309a2 0x6c0ad498f931e 0x265601d83369327))))))) (q (q (q (q (q (q (w 0x1b7c2b982cd0e4e 0x198c2e685cf0ca6 0x25f24cbc3950cc2 0xfec4cb497d812e) (w 0x26662e586aa932f 0x266e1b484c30a45 0x1b7c4cec4590ade 0x198c2e685cf0cfe)) (q (w 0xe524cfc3fb0cc2 0x153c4cf89a187f6 0x269605880c89347 0xfec33e86d91339) (w 0x6040f589a2933b 0x127401789970526 0x15942e1854f0942 0xe524d1c4510b12))) (q (q (w 0x268c0cd89a7933e 0xfec2a784a1093a 0x11442c485650b86 0x23d604888f49347) (w 0x26744d4c1ff0629 0xec386499d8c86 0x26b648c82889357 0xa044c849af82f6)) (q (w 0x2646269817b135e 0x6024d8c0970e7d 0x12144c781eb032e 0xbc4c5856f0986) (w 0x153c24f84a1093a 0x15942e183fb0726 0x235a4c7c4510b12 0x6c0038321067e)))) (q (q (q (w 0x264446bc483090a 0x152c1e283bf131e 0xc9424f849d005e 0x16242b285c30726) (w 0x1954198498f88a2 0x26ce34089918b9e 0x148c1b489b588b2 0xadc0dd49b787f6)) (q (w 0x57411a85350f96 0x26ee048839c9373 0x9724dcc1cb1371 0xdb437a49bd846a) (w 0x173c36f8573059a 0xfec415839d0cc6 0x11643e28604937f 0xec1b681930f8b))) (q (q (w 0x26fc04b87270dea 0xfec10f81cd137a 0xadc29a421f83fe 0x5ec0dd89af0476) (w 0x26dc4dc821f137f 0x12740b183c5077e 0x5ec0bb849f0942 0x182e2ea860a843f)) (q (w 0x21024dbc5d50c71 0x153c4cb49b985ea 0x7fc3228314932f 0xe54330899f0b9a) (w 0x265c0bb873f05ea 0x15942e184a1093a 0xfec4be84510b12 0x67447f49978a9e))))) (q (q (q (q (w 0x230422c419d832e 0x23fe11c80069183 0xafc4e0c25f0f9e 0x19fc2e686db0ae6) (w 0x24404a84590e22 0x267c291839d06d2 0x267a0cec3fb033a 0x8ac12e8395032e)) (q (w 0x15cc31882bf04de 0xbd44ce898b0bae 0x153c0b18173033a 0x7ac4d3419787f6) (w 0xefc10f81970302 0x127401789970a96 0xfec2a7849f0942 0x11442c485650b86))) (q (q (w 0x5cc0dd4197931e 0x87e17082db033b 0x268c0cb851f134d 0x128424e84510b86) (w 0xfec2a785890aca 0xf141df88d6832f 0x131439b48d78a96 0x265e1768592931f)) (q (w 0xec4cec36b0671 0x210e04b8842933f 0x23aa2eac5d50c5d 0x5544de462f86d6) (w 0x269e1a683209347 0x22a42428487001e 0xa4c46b48a9829e 0x14d42b181b90302)))) (q (q (q (w 0xc841c68239067e 0x120c242801b000e 0xa4c47348d7805e 0xdb43e2818c9387) (w 0xec4a78705041a 0xdac01b88c08f8b 0x1e43e287370de6 0x16c40dd81f303d6)) (q (w 0xd3c29a88d70abe 0x1041c68239068a 0x53c0aa80070642 0x120c242801b0276) (w 0x1cda46bc02f02c6 0x1e43e2845906d6 0xd4c1a381f303d6 0x16c42af84e30376))) (q (q (w 0x2c404749c582c6 0xfd406780cd0122 0x26743dd84d10686 0x19fc4e2873d0076) (w 0x1b6c2e685e10ca6 0x8e429a854d0ade 0x5640038041071a 0x1594017813b02aa)) (q (w 0xdb446049c58986 0x1e401d870b138f 0x138c2d8851d0e7a 0x6040da81f303d6) (w 0x3c00c80151386 0x2714243834d0642 0x159401788d71152 0xec4a7874c8a3b)))))) (q (q (q (q (q (w 0x14944bc824a91af 0x25e64be82cd012e 0xfec4bc497d8e4e 0x1164480867e938b) (w 0x16c43a689c986d6 0x14741fd89c50ea6 0xe4c24f849d032e 0xcc228ec3fb064a)) (q (w 0xdac3a649cb86d6 0x184630881b2939b 0xfec4e7c36b1055 0xbb42d449d18ee6) (w 0x15bc292854d04de 0x175c2e786310dbe 0x11d2331c65f0cc6 0x88429189d38986))) (q (q (w 0x33c01d873d13ab 0x174438585e10d22 0x19941b4836d0b9a 0x1eb41ce882b0cc2) (w 0x128424e89d10b62 0x20ae28e819707f6 0x274617082db0375 0x275e14b89c19382)) (q (w 0x99412f814d11fd 0x13144c5857493b3 0x1c9438d85b10e3e 0x276e15f83fb13a2) (w 0x237e29682b111bd 0x5cc14b89db13b1 0x261c39e49db805e 0xdac01d873693bb)))) (q (q (q (w 0x1ace35a86b293bf 0xdac4da49e18d06 0x16c44c38737136b 0xfec4ed89dd07f6) (w 0x1d324c3c0950122 0x1d4c2d889db936a 0x27144158197130e 0x1ee20cbc3fb0a3a)) (q (w 0x1eea28ec5ab0b62 0x20ae28e87c10b6e 0x3641fb4987936a 0x278e2ae844513bb) (w 0xa5c3a8822d1081 0x58c17681f10302 0xa5c39d48418eca 0x33404b803b0ea2))) (q (q (w 0x9ec42049e58192 0x2c41e7852b0b52 0x17442f2854713ca 0xcc06748418cae) (w 0x42408f809100ea 0x1c24098804b020a 0x6ec0ff8213057e 0x7c417f83150622)) (q (w 0x19542e7864705da 0x279632b85d10bca 0x253c12f821f0e75 0x24404b80c70ea2) (w 0x27942d4852d0732 0x194c2e6866102c6 0x173c34084570856 0x87e1b583310caa))))) (q (q (q (q (w 0x24404b89c10ea1 0x1cec0b9821f0192 0xbc3e087231082 0x195c2e885e50942) (w 0x173c34084570856 0x25441b583310caa 0x276210fc1631056 0x24404b8753052e)) (q (w 0x1cf40b982df0732 0x254410f85ab0e4a 0xcc432985cd0cc2 0x20ac017816306d6) (w 0x87e4c383f907fa 0x1c0dd838d047d 0x178211fc1510296 0x22ca420c6270dba))) (q (q (w 0x1f4c32948b38332 0x5724e0c47b130f 0x245a4f2c25703a2 0x26cc22b4917841e) (w 0x196c305819093cf 0x19841cc49e9932a 0x17844f6c5cd13d7 0x235c04b89ef819e)) (q (w 0x27b433f48d78076 0xdac04b89f188ae 0x235c39b872713e7 0xa4c13f83cf0856) (w 0x1e246bc1630332 0x6c1a2834f0082 0x27de32c833093eb 0x1e40c883690c12)))) (q (q (q (w 0x120c0af800d0026 0x225c106870513ea 0x4ec01d89510ec2 0xff4098870c8c13) (w 0x3400989b500ea 0x1bcc4fa848302be 0x1cdc39488970426 0x6d40f981eb0c12)) (q (w 0x15641a188d70302 0x127c24e802f0a6a 0x151c0cb821f064a 0x58c2db81991166) (w 0x235e1fc89b48c13 0x104445180950e3d 0xfe446b87370076 0x6c24189e50b0e))) (q (q (w 0x1824295838d000e 0xc9424f849d005e 0x58c09d85b70332 0x11ec3e986028c13) (w 0x1cdc3d3803b0322 0xdac4e083309147 0xd0c26c88a31306 0x130c2bb85350716)) (q (w 0x58c0cc88b30c12 0x16dc09d8325093e 0x1c06a81388c13 0x97a09cc01b13ea) (w 0x57c0ae88a3802e 0x4b409781390906 0x15dc2bd85590686 0x1c3209cc4510a6a)))))))) (q (q (q (q (q (q (q (w 0x84c1fe86f311f2 0x190c33e831508b2 0x8ac13786310bae 0x7c40f582f50272) (w 0x60439481b503e6 0x34020413982c6 0xff404a862e82bb 0x1bcc01b88fb0e1a)) (q (w 0x72c22880750706 0xff44da438383a6 0x27aa459c70d0c5f 0x1bcc10983151022) (w 0x23c04888b30262 0x8f414482ed021a 0x27b4329410d800e 0x1c9c46bc331012e))) (q (q (w 0x58c4a8836b02a6 0xe0c03888b291f3 0x5ec4df88f9021a 0x58c22889510272) (w 0xdac0ae83c30b6e 0x18242a583c5077e 0x127c1928197043e 0x97a086c02f093a)) (q (w 0xec4f4413983a2 0x58c08687370707 0x6ea086c5b70276 0x23ce0a3823911e6) (w 0x25c47b888713d5 0xbd4479874d110f 0x5cc0bb81630ec2 0x1734346847891f3)))) (q (q (q (w 0x221a47dc3310ca6 0x1d743a4888785ea 0x208c44c48fb91f6 0x23ea411c22d1086) (w 0x23cc47dc36b02c6 0xbc00388f9047e 0x5cc0bb813b093e 0x1d84411874c847f)) (q (w 0x8fc0a6815111f6 0x152c1df810d02ee 0x58c09d85b70c12 0x4360cb821f093a) (w 0x1d8211fc5b70ee5 0x5dc0b188870b6e 0x1d32304c197043e 0x972304c6090b6e))) (q (q (w 0x2264188822b057e 0x175c2e786310c8e 0x208e17a85df0bc6 0x2544ec82e50e3d) (w 0x8dc29a48f38122 0x1c1410d81bb0ab6 0x33c0198037035e 0x1d841df882311e6)) (q (w 0x182414b85b70a96 0x87c24f802f02c6 0x5cc0bb810d032e 0x15ec29a4609893a) (w 0x18bc388482384ba 0x58c46487cf107a 0x7fc00581ae91e7 0xbc46488f313b2))))) (q (q (q (q (w 0x8ac11c8237000e 0xe3a411c02f1046 0x1ad432b407180e2 0x1c2464c5e5071f) (w 0x1b40d740718262 0x195c4ce406d80de 0x23ce2f2806f8ba2 0x33a47cc09712e1)) (q (w 0x23ee47c88f391e6 0x14d415c82b30251 0x6bc10d81bb0ab6 0x1c403688fb0066) (w 0x1624282845100ce 0x23b429a4067805e 0x22c120406d8ab6 0xcc411689b88483))) (q (q (w 0xace37a86f706d6 0xacc10d804f03b9 0x15dc2bd85590686 0x6ec09782410a6a) (w 0x58c033806d0612 0x772027c8230b12 0x5cc02740678096 0x13e24e849f02ee)) (q (w 0xbd418a89910c8d 0xace46480ce80db 0x1cfc01b80970662 0x13c109837100da) (w 0xf0c1e283bf1046 0x5dc192849f0a96 0x322027c49d02e6 0xdac04b83311192)))) (q (q (q (w 0x255c19843098e7e 0xbd413a863906d6 0xc261e780b10612 0x114400e8071015d) (w 0x1c28285890726 0xff43874071805e 0xd1403f8131136a 0xbc003804900e2)) (q (w 0x1bd4109806c8093 0x221c1a1836b0092 0xdac46b404982c6 0xe2c1e480490e7e) (w 0xc940b18309071a 0x279a024c17302ee 0x149441a406d86d6 0x18c437280719132))) (q (q (w 0x115c33e85d7015f 0x1b22bdc36b0613 0x110c1a146398856 0x151c31c80489047) (w 0x13c0cd819f052e 0x65c10f8609021a 0x4b409886f28093 0x20f40588213009f)) (q (w 0x66e17a822d0fce 0x98c109822b1079 0x4bc09880eb0de6 0x11408440eb825a) (w 0x84c05186f30262 0xf2405c8897000e 0x1c9c17280eb078a 0x1ca2075c9510336)))))) (q (q (q (q (q (w 0x1044075419b92a2 0x19fc2e6898081d7 0x18264a888b2833f 0xd0a3f3c2931379) (w 0x10442c384df13ba 0x221e3238314907b 0x77432a81ff0b9e 0xd0c17680550662)) (q (w 0x14b42bb85590512 0xf141df89bf107a 0xc941b5854b0786 0x127c304817b05be) (w 0xaf21dfc163093a 0x225e0dd883d81ae 0xe2c2c3834309be 0x104616f84110a56))) (q (q (w 0x10441e7842b13cd 0x9ec13f82770a8e 0xdac192817b077e 0x3aa1dfc1630c12) (w 0x7cc0f883090856 0x18241df81810336 0xdac192802f02c6 0x1240868197043e)) (q (w 0x3ae01d88f28093 0x1212086c2930f95 0x4f41c1421f89b6 0xefe04a88ea8707) (w 0x2264208c5250b29 0x9d43f280cc8c13 0x126024823e8fcb 0x2442459c8290bc1)))) (q (q (q (w 0x195c4ca48c9852e 0x33c2f288d78ba2 0x65c024877691d7 0x175c2ef80cc8093) (w 0x2cc1dc81978cd6 0x1cec107882a91db 0x27440b982f5062e 0x25412f8723057e)) (q (w 0x23ce3b280c90122 0x23cc14b803b0e75 0x18dc13a82730456 0x175c2e985df0c86) (w 0x2cc1dc866b0ce6 0x241231bc1630eca 0x27443f3825f002e 0x63a339c2350526))) (q (q (w 0x23ce2e6820f0c06 0xe5c40786611056 0x2446044853491f7 0xa4c4abc3df0a95) (w 0x1241c9849d08a2 0x1d9431b88ec92e3 0x18de024879512e2 0x181a476c7dd0c49)) (q (w 0x26062f289718d6a 0x2cc3f887f50771 0x19842e6897e9323 0x5dc39d897f8732) (w 0x1d4404b89910eca 0x18de02487950c6e 0x4ec09e84870f55 0x26e61fe8454933b))))) (q (q (q (q (w 0x8b4487c90f0771 0xc142d449c18166 0x175c32f839493bb 0xfec05983b90cd6) (w 0x1ca4479866093cb 0x121409d814f072a 0x1d841fd84c31266 0x16a4215892091e7)) (q (w 0x1c44464818103e2 0x15bc15f82d30a9a 0x1d84479893f0aea 0x128424e802f0e7e) (w 0x58c4f283fb093e 0x20446d48f38b62 0x97c00b8007010a 0x236e11a82930fce))) (q (q (w 0xc4405882ed0219 0x17342f086450192 0x209a499c3970cc2 0xe4249fc2350526) (w 0x14d42d4808907da 0x74449f8285128e 0xafc49980911386 0xfb61c9823511b6)) (q (w 0x1d3446dc9510e4d 0x23cc0bb817b07da 0x128401781630b62 0x24ca1f6c3fb093e) (w 0x19cc392809505a6 0xfb43a9876702f6 0xfb61fd802f13ca 0x23ce1cb88b30191)))) (q (q (q (w 0xfb64e2892307d9 0x242a499c29712ad 0x19ca485c5cd0856 0x275c0c0467382f6) (w 0x1241f6876a927f 0x254439e43ed8c6e 0x1d9c4ebc1770c6f 0x16ac2b281631056)) (q (w 0x23a24f2c0971322 0x25c4f289e7902a 0x27a606c834293cb 0x191c4f5c6cb0bc5) (w 0xc544fac0c913db 0x27964f2876a93f3 0x22dc39f817711b5 0x58c3a287530e9a))) (q (q (w 0x244c48d800691b7 0x2c404880c89227 0xafc086825f1237 0x190c18a831705da) (w 0x23a433585d70bbe 0x1c34392871f041e 0x5dc11a82931226 0x22dc3924913805e)) (q (w 0xcc4b649fb8e22 0x1bdc098807d1156 0x19f422b836906e2 0x1d8433585d70bbe) (w 0x114421688b711d2 0x27f431b882a93fb 0x6040f981f103d6 0x244c4fd82e51192))))))) (q (q (q (q (q (q (w 0x236c2b2802f02c6 0xfb42d585b713ca 0x247c47449138092 0x4ec47d49fb885a) (w 0xbec0dd82e30fce 0x1cf447980b1021a 0x27ec3b3817702f6 0x244c1fe80951322)) (q (w 0x279446d856502c6 0x1241f685ab0b6e 0x1982024c0490ed6 0xbc44cc43ed9022) (w 0x16442ca81e909da 0x236e02487689023 0x1daa47dc66b11d1 0xfe41d54913885a))) (q (q (w 0x32422c89e58122 0xd0a4fec5df0cfa 0xeac1a589ff881a 0x107c4ff4a01875a) (w 0x1c00c83a913ff 0xe141e78a010102 0x280e017832507b2 0x254a489c42b1226)) (q (w 0xe141e74a0582c6 0x152c13f8a05140f 0x23ea502c177093a 0x115c33e88fb8bae) (w 0x23a2505c36b1413 0xbec4d780b1032e 0x4220cbc17b0376 0x1c1416f804b0262)))) (q (q (q (w 0x24c1b683f90e3e 0x33c22b84550122 0x283647d85df0cfa 0x1cdc3a6803b032e) (w 0x151c1ec89531416 0x236c48985b702c6 0x19d20cbc17b02ee 0x1c7c474809312ce)) (q (w 0x4bc50681bb01ae 0x282c39b874d0076 0xecc196836306be 0x23ae01d88ea941b) (w 0x244475806d0e6d 0x28144a983c7115a 0x127c0178163141a 0x5dc46d89130b6e))) (q (q (w 0x9dc13d827f02f6 0x1b624e81970a96 0x65e388857b0e3d 0x190c18882cb1399) (w 0xbd405783090bae 0x17242ee80b4815f 0xbdc10581b30c1e 0x324188831705e2)) (q (w 0x173c2e985e30c96 0xdac22b86810d0a 0x1cfc3b082cb0126 0x16dc4898197015e) (w 0x15ec3c840af82c6 0x1ffc1c28759016b 0xbc0b180af0846 0x1d82057c9130b6e))))) (q (q (q (q (w 0x2bc45b81979416 0x236c48985b702c6 0x65c3ac40af80da 0xc261b58790832f) (w 0xf640cb88b70169 0x58c489806d015e 0x115a036c8db0b6e 0xb2c116836b1066)) (q (w 0x22d439280af8126 0x25543cb832507b2 0x27043cb40b582c6 0x2d42158a03032f) (w 0x20ac46d81630ece 0x159403685ab0ea6 0x58c036882b13ae 0x2762036c5ab0aca))) (q (q (w 0x2d60b98297119e 0x15940b1882b0c6e 0xf1e017884d0b56 0xcb41ec83851401) (w 0x172632889948af7 0x174e474866b0bae 0x17760b1818512a6 0x18de0c0823511a1)) (q (w 0x16dc2bd83250bb9 0x1b41e3802f109a 0x10b450445dd91b6 0x15ec1b5832512a6) (w 0xbc42681630e6e 0x21341e385dd016a 0xbc2db88db00da 0xebc007800680db)))) (q (q (q (w 0x9840d785330472 0x21344ec8147039a 0x5341c48006816b 0x23bc42682610a6a) (w 0xd0449f8429016a 0x237c1ec832d067a 0x5cc14b89d90a96 0x213424f849d02ee)) (q (w 0x27ec39e40b5805e 0x6ec15882ad0b52 0x97c38681d107fe 0x60411a86731386) (w 0x20d21e3c4a1005e 0x15ee33785cf0dd6 0x33401b89410de5 0x2cc33585d70bbe))) (q (q (w 0x57417585dd8772 0x1ca4059884d04c2 0x10b42bd83ba8cdf 0x14b42d4873d0a9e) (w 0xd5c1b1873b0cde 0x1ca4059832d06be 0xfe448f457b8e5e 0x6c21683af0776)) (q (w 0x8e42d480070e7a 0x97c132852d0a66 0x5ec39480b30af6 0x6d40dc81f103d6) (w 0x1cbc196835f078e 0x128424e854b07b2 0x2d439d802f109a 0x17721e3c06d08a2)))))) (q (q (q (q (q (w 0xeac131842902ba 0x1cf42d4852b0a5a 0xcf41a0835706be 0x1cbc19680b3116e) (w 0x227439e457b88a2 0xfa429a85a90456 0x1c341a582d30686 0x222c1f383ab075a)) (q (w 0xbc0b18325070a 0x4aa2eec49f0942 0x19be1d580fd01f2 0xbac39e85a90a56) (w 0xcb42bd88b706be 0x7cc0f885dd0e5e 0x251439481b50372 0xf1c2a382930302))) (q (q (w 0x213425081630e76 0x114403680b5005e 0x14ac2a3866e878f 0x15ee017832d06be) (w 0x223c2eec31f090d 0x16a41c4866f800e 0x95c175857b0a6a 0x127c250849d04a2)) (q (w 0x6d4228806d109a 0x7ac0f881f30372 0xcb41af8357067a 0x16a43374251805e) (w 0x984296857b8472 0xd5c19e884d08a2 0x223a337c32d06be 0xe24339c00702b2)))) (q (q (q (w 0xd5c19e85350b52 0x19bc12a832d06be 0x6d40f881eb04a2 0x128424f806d08a2) (w 0xee2128c02f093a 0xec06642558cd6 0x9542eb85df0cdf 0x16c44a987298166)) (q (w 0x2d40b182510ac6 0x6e41e3845100da 0x946017832d0682 0x2c445580ed025d) (w 0xbac3b3842d0fae 0xec0cd87610b62 0xcb41af82510eb2 0x1b405a802f02c6))) (q (q (w 0x6e40da83c708a2 0x3b60bd81f103e6 0xf641c2888b05d5 0x1b401780ed064a) (w 0x2252076c1b9036a 0x173c340845906d2 0xfe405880cd0bc6 0xf9c1d583cf0076)) (q (w 0x114419283d9070a 0x213403684a1093a 0x7c40da83c7005e 0x6c003419b83d6) (w 0x14cc1c4826304a3 0x1a0642683ab0762 0x14cc11c8251075d 0x1a042a3825f04ca))))) (q (q (q (q (w 0x1a06076802f109a 0x14b411c85a90ce5 0x15ea339c25f04ca 0x170a2bdc52d04a6) (w 0x139429585230b52 0x20ce00d8159075a 0x1f1403e80fb00f1 0xe241d684810a46)) (q (w 0x574419800702be 0x151c2bd82630276 0x1a041fc84290ce6 0x127c250849d02c6) (w 0x114403680b5109a 0x7c40f981b5078e 0xd0419e80ed03d6 0x66c196835f06ae))) (q (q (w 0x27b406640ed805e 0x57601d831701f7 0x5720c6c8a50319 0x564272852303fe) (w 0x170c1c480b1000e 0xab42d48535021a 0xd5c1af81bb0562 0xf6415f832d067a)) (q (w 0x270c2a5825f03a2 0x3b40c08293046a 0x114442680b5078e 0x127c250849d005e) (w 0x2cc12a40ed80da 0x76415882ea82bb 0x153c17a89348337 0x1240768768878f)))) (q (q (q (w 0x5cc4e888c881db 0x15ee27685928903 0x266a339c2cd0ae1 0xc5c22b857103fe) (w 0x1a06321867d0db2 0x23da3e2c13d0321 0x206c33c48339076 0x10ac1e746798366)) (q (w 0x20ee22a881b8162 0x17342f0867f0192 0x24c1ff85730db6 0x1d94166888b0e22) (w 0x222c391488f870a 0x2534445c89d0596 0xbc0b1888f045a 0x1d92447c38507b2))) (q (q (w 0x223c292854f1116 0x58c19283d9070a 0x222e46d806d005e 0x223e3ca89590ec9) (w 0x58c036888b129a 0x2276017832c912b 0x162422885050b85 0x23ec34048ad80da)) (q (w 0x10b44568761059a 0x223c2a788950eb2 0x128424e81631116 0x12c03d468180da) (w 0x223e29285729117 0x173431386db0496 0xffc22c867f112b 0xbb43228310915b))))))))) (q (q (q (q (q (q (q (q (w 0x153431385a90b9a 0x24c16688890496 0x222448586269113 0xffc04982cd0496) (w 0x22741ec88b49113 0x20ce1668832916b 0x11640ae83250611 0x1b6c2eb85cd0cfe)) (q (w 0x260a0aec5730db2 0x6bc39b8485098a 0x4ec0c581ff0986 0x92418b85710066) (w 0x189432186d9019a 0x2cc12a85d70bbe 0x151c3b582cd045a 0x15340ae83f90ffe))) (q (q (w 0x20cc17685a90a56 0x127401781630b62 0xb3446d849f0942 0xc940cb835f064a) (w 0x1a0446d8163116a 0x270438b415d8eaa 0xcb2184c163064a 0x206c22b47ff8766)) (q (w 0x206e1c2867d13fa 0xea240ec0b11039 0x14c18d81dd06a2 0x251c003834305d2) (w 0x16a405c855d0abe 0x9d4176844b079e 0x206c2eb8631103a 0x251414c81730332)))) (q (q (q (w 0xf641c2854b06d6 0x1c7c18487ff0e2e 0xbc0b187250b62 0x3b403684a1093a) (w 0x5743aa868111b6 0xe1441d827280a7 0x1e5c318867f07b2 0x189c4e085d70b9a)) (q (w 0xffc444824b0c4a 0x58c16680530126 0x8b434088db0942 0x216412540538eaa) (w 0x2c40aec0c90bce 0x24c057842b079e 0xe1445a87230596 0x8b446d832507b2))) (q (q (w 0x27043ca40af80da 0x58c029882b015e 0x14e3aa868100da 0x2312057c22b0511) (w 0x666469870906da 0x18043e281570f55 0x23a4003866b0bae 0x6ec29a8389073e)) (q (w 0x66414082fb0ac6 0x10b401781630a96 0xc7c1d841578f2a 0x1f1404887ab0333) (w 0x175c2ef8601019e 0x27ec003866b07f2 0x236401d838911d2 0x151c13d8277025e))))) (q (q (q (q (w 0x10b43eb80b102ae 0x254401d851d1056 0x58c1a0836306be 0x236c24f849d005e) (w 0x14c0bb873b02f6 0x177a0abc06d0f2a 0x55c19641dd91f6 0xc643d54157805e)) (q (w 0x181c12787c5133a 0xd0c2e685d10c4e 0x33c45885e10bca 0x9dc16580930a6a) (w 0x22d42a5803b0e46 0x55c19283d9070a 0x127401781630e76 0x5dc46d806d093e))) (q (q (w 0x26043e2415780a6 0xc6401d871b019e 0xfe41ff83a90e1a 0xf9c1a1809111ba) (w 0x10ac2a688b1116a 0x9fc13b83cf0a6a 0xc941ec83850a96 0x127c24e802f02c6)) (q (w 0xb34029817711b6 0xfbc22742e982ae 0x4ba184c35f0b36 0xeac00c80070106) (w 0x62c027439f805e 0xc5c22c824f00d6 0x191433f8629019e 0x1b7c2e685cf0bc2)))) (q (q (q (w 0xfe421485730db6 0xea2027c2cd08a2 0x9fc13d804f073e 0x16742b1404f8a96) (w 0x14ac4df8289036e 0x148c4a9418b8a5a 0xc5c26181ff0772 0x19ac36d86470ae2)) (q (w 0x178c2eb85cd0b9e 0x2c406485df0bc2 0x58c02785470316 0x153429582cd093e) (w 0xd0419e84510612 0xba444e835706c6 0x236c029817702ae 0x13e24e84a100da))) (q (q (w 0xcc21cfc31f11c5 0x148c4a983bb08a6 0x191c32b831703fe 0x175c2e785d10cd6) (w 0x2c42ef85e30bca 0x260c01d898e889f 0xe7e29583af073e 0x26ac08380730205)) (q (w 0x6dc15d82b10446 0xe7c2d885230ac6 0xfe4261844f019a 0x2c42a685730ae2) (w 0x158c0db84e480e7 0xcc2083c5b10a46 0x88e18f810713be 0x4c03c83b90df9)))))) (q (q (q (q (q (w 0x1ac4ef8107090e 0x88c1d783f908b2 0xcc0ff80b7000e 0x194c33f80cd062e) (w 0x173433585e10c8a 0x1cc36c86db0bae 0x1ae29582cd0162 0x10a409780ef0259)) (q (w 0x62c2a3827b0756 0xd5c027809100d6 0x227419e834106c6 0x58c228852b0612) (w 0x127c250849d005e 0x5ec0bb88db00da 0x13e174815700a6 0x1ae22889dd0b85))) (q (q (w 0x4f4039c4870f59 0x153c124873d0276 0x148c26185710a4a 0x190c36c831703fe) (w 0x1c2a083c2cd0c4a 0xbb4106812d0262 0x1ca111c311062e 0x181412487c50276)) (q (w 0x191c2e685cf0c4e 0xee405882230c8a 0x1c9424188d50a4a 0x33c3e280930f5a) (w 0x1b2c36d85e30c0a 0xb3432286470dba 0x2400340738076 0x4c405b807b00fa)))) (q (q (q (w 0x83438581ff0446 0xffc4af4223862e 0x130c11187250126 0x1cc18b81ff0a46) (w 0x58c39e87970076 0x41c373866b059a 0x88e049898480e7 0x4c406680b10259)) (q (w 0x88c37e87170076 0xc941b1835f041a 0x15c436d86dd0bc2 0x12740ff85230986) (w 0xd5c228806d0b86 0x55c2a782cd0942 0xc5c17688e90e5e 0x1b9c33582cd0622))) (q (q (w 0x1b42e18073020e 0xd8c192805308a2 0x127c250835f06ae 0x88e0ab802f093a) (w 0x1ccc21684cb1021 0x1f12184c54f0e5e 0xc24474878d0076 0x18142b884c30906)) (q (w 0x191c36e86cb0db6 0x1cc2a782230c8a 0x1414373866b0dca 0x12340b185c3020e) (w 0x128424f849d005e 0xd5c1af806d08a2 0xb34029832506c6 0x17844d2407382ae))))) (q (q (q (q (w 0x1b6c2a386dd0316 0xffc21485730752 0x153402780e30126 0x1cc2d8806b0a56) (w 0x1b422884a1093e 0xd7c1a0833d11b6 0x1ce0ab82cd00a6 0x13c04989df019d)) (q (w 0xd7c25085b10b52 0x1cbc216873c820f 0xbb408389950317 0x19fc188845908aa) (w 0xc9432285e10ca6 0x1eb2083c157059a 0x16c4242873d0692 0x130c124806b0276))) (q (q (w 0x15d4292854d0a9e 0x189c34686db0ae6 0x127c24e81070dba 0x14c1af806d0942) (w 0x14d2035c157059a 0x1dba083c389047a 0x1c18f872b0706 0x1ac1ff804f020e)) (q (w 0x58c029815700e6 0x13e46d849f005e 0x1ae04f80d5011d 0x1d02039c389047a) (w 0x16a2027c0ed009e 0x55e4a381bb05fe 0x1c3c09880770096 0x1d341b5845907fe)))) (q (q (q (w 0xcc01b85b10dea 0x19f445b80cd0ea6 0x2cc12a86e70bbe 0x14c3a287510e7e) (w 0x58c027817702e6 0xd7c076806d0942 0x13e192836306ae 0x115404889670d11)) (q (w 0xec21583e700a7 0xa5413f8727079e 0xbc19683d9070a 0x1c048889282e7) (w 0x2c405c85a90192 0xc44176881f0896 0x1a1c327864b0bd2 0xdac22c86850d12))) (q (q (w 0xf1c3a985b10e9a 0xe141d9845105a6 0x1cfc3a883ff07b2 0x22d438783ff02e6) (w 0xf642a582e90ea2 0x3b403684a1065a 0x127446d804f0092 0x1b9c3284049805e)) (q (w 0x1b61c58342809f 0x922076c6e70c01 0x13142b74173926e 0xaec15c85348447) (w 0xaee1e5894284ab 0x157c0c082fd0b51 0x2c41dc42e98372 0xc26106831685fb))))))) (q (q (q (q (q (q (w 0x20d21c1c1d105d5 0xf2e216839f8a9e 0x33a1f3c3db032d 0x64c30386b50bca) (w 0x114e3238316889f 0x1eec3e088a70e79 0x1e8c2dc85bd02c6 0xc940cb44e58092)) (q (w 0x24c3c48725116a 0xb340b1824b0fb2 0x1243d185b90f82 0x13940bb8767045a) (w 0xc9403683ce832f 0x2c405987970ff6 0x189c36e863304e6 0x1243d18163032e))) (q (q (w 0x13940bb8767045a 0x15be04b839880db 0x10ec1e783850f12 0x18cc33382730162) (w 0x18b419686dd0d0e 0x1b40cb833d0c4e 0x5dc3b3822d07ce 0x1e8c017816309ca)) (q (w 0x258419b406d8092 0x11d20cbc03b0326 0x65a1f3c6dd0d1a 0x16f43dd820f02c6) (w 0xa5c39e80490f46 0x1b43a9849d0a96 0x166e1ab846c89cb 0x1eec0cbc20f032d)))) (q (q (q (w 0x173e04a89908b9b 0x5dc24087670e4a 0x1e5c3c485cd0e7a 0x1d4c27283db07ba) (w 0x16f4017816300da 0x1e72036c0490f46 0x58c2d88197832e 0x139603685b30092)) (q (w 0x25c38c88b50ef9 0xc5a2e6c0490126 0xec06545d193ea 0x178e1c283ac8baf) (w 0x1d1a2f4c2d3062d 0x18163ad878b1382 0x58c30280b51265 0x1cc40bb85ab093a))) (q (q (w 0x12403685b309ca 0x1314331839c8c0b 0x1e6404a84010786 0x22a43be87190a96) (w 0x58c05a8481052e 0x128424f849d005e 0x16ac3d085b10f3a 0x139439881770eb6)) (q (w 0x12403685b30c0a 0x16cc1cc877c816b 0xe1440e80c88787 0x178433383c307b2) (w 0x189c31686dd0d0e 0xb3411685cd0496 0x16ac3d080b50e8e 0x139439881770eb6))))) (q (q (q (q (w 0x1b42d98605064a 0x1b9c345406d8092 0xf0e200897a816b 0x113a240c3d90a95) (w 0xec0c9444f8076 0x139604a8710893f 0x2542e6c401072d 0x181e1b783388c0b)) (q (w 0x1baa313c4e90b21 0x11bc25346298d96 0x12c0844631895e 0x195e27d81ba8c67) (w 0x15c4331c88d0d1d 0xab4175447b88f6 0x199e00b80a3137a 0x1a0611a88a30fcd))) (q (q (w 0x1a161c584310799 0x1a3605d838d07a1 0x1a5a36dc0bb000d 0x153c1e146e79072) (w 0x125441083b88e13 0x1c2604a87088e1f 0x6dc11b815f04b9 0x1ffe36e86988e7f)) (q (w 0xa2a373c6e7091d 0x1a40dc02d005e 0x97c4de8081002e 0xd84280481d846a) (w 0x20ce4c38336903f 0x1ac241cc46f0949 0x1abc287483b8d96 0x1f863f083b88d5f)))) (q (q (q (w 0x11d2347c6cb0d1d 0x18a434d485990c2 0x1b9640686e48c53 0x198234ec6b50d39) (w 0x3b434b46618ffe 0x1ffe262857081db 0xa2a23dc4c508f5 0x1a42406c3d1093a)) (q (w 0x12bc2a546918d6a 0x97c15683828d6b 0x20ec32a438384c2 0xbb405882888cab) (w 0x21860bd82869077 0x15cc364c88d0d91 0x22362a788898a72 0x281a449c7dd0d89))) (q (q (w 0x13a43c0489d87ae 0x2d433548a38f06 0xf4a05ac3b908f2 0x12b4253466b8872) (w 0x5fc14548a788de 0x22d634c84909153 0x15ca435c30310d5 0x6e417548b78802)) (q (w 0x23260ac8260918b 0xa2a468c1f5050d 0x7c611a87cb03e2 0xce246ac55b0376) (w 0x21e42e643398caa 0x4e609c826091b3 0x16a246dc439079d 0x83438248eb89ce)))))) (q (q (q (q (q (w 0xac429a48ef841e 0x1936327864c9217 0xa1a489c6f10626 0x7cc096491f85da) (w 0x1452499c301051a 0x21ac3e5493586de 0x24fe0e58224926f 0x15ca481c1f11205)) (q (w 0x13a438749418a9e 0x250e04285348e1f 0x13e34b804f066d 0x1434bc0010159) (w 0x25360158286928b 0x1a6a4a8c6290b2d 0x10541d5469b8d96 0x11ee2a7847a8d97))) (q (q (w 0x57a4a9c54f0b25 0x9024aac01303a6 0x15fc0cd42418572 0x1a0614986808337) (w 0x6ca422c22d1089 0x183c0d9460d8c1a 0x6ce30981b28c1f 0x8ca309c6210465)) (q (w 0x187c11946218c46 0x187e35e85268467 0x149a311c6c10a4d 0x1b5c2aa45278d7e) (w 0x187e36e861e8aab 0x17ba2f3c6870bcd 0x1b4c30645ef8c9e 0x193e36a86a28c1b)))) (q (q (q (w 0x8ca307c6d50c1d 0x1b0c2f942338daa 0x17e636185f88be7 0x6ca309c6c30c25) (w 0x19ec2ed41b38d52 0x197633d865c8bb7 0x17d233bc67b0ced 0x19042ff45f58c82)) (q (w 0x1876320861c8bff 0x11da320c9af0519 0x21d418b467b827a 0x4e4006815e8d0f) (w 0x1f4c1a4415f84c2 0x1aa63e984768d47 0x4f426283170c8a 0x1afe0bb84a68d7b))) (q (q (w 0x97a360c383050d 0x14b42af813905d6 0x185e30b824a8d87 0x8e413046d38a76) (w 0x21ac14446d5829e 0x14f443983108daf 0x21ce16586868dbb 0x24d610984c51269)) (q (w 0x9824acc21310ed 0x1af24afc235029a 0x9c235ec20f059a 0x7dc03a49618456) (w 0x5c12e41f783da 0x9944aa810892cf 0x33c459839c92f7 0x260e1fe80951167))))) (q (q (q (q (w 0x263e1b5803b1181 0x264626184e70a1d 0xf424cdc5010955 0x8dc41e499d8a56) (w 0x33413681929357 0x144c2c78456935f 0x27361078316937f 0x2e404749d7857e)) (q (w 0x35411c838d13b3 0x25944d749f5813a 0x1ae44df49af8c16 0x258413149bf8d12) (w 0x27ee4b886cc92c3 0x27f641480910731 0x98a500c19f08a9 0x8d40488a038276))) (q (q (w 0x1dbc3aa839908f2 0xb640d9863a940b 0x18ee0b3849285b3 0x108c503c0a70755) (w 0x282e05483aa9413 0x123a411c4491045 0x22fc4cf4a0d89d2 0x11403f4a0f8c8e)) (q (w 0x9be292826e9423 0x284e02b804b00e9 0x11d250ac13b1379 0x1dbc3bb8a17898a) (w 0x286e2a787fe9433 0x150436387d31431 0x287e118861e943b 0x1c82510c5510ae5)))) (q (q (q (w 0x30c36d4a2385a6 0x7840f18592944b 0x28a604880ce944f 0x99413182350539) (w 0x77c1378a269457 0x183430c426f83c2 0x28be0e284cc945b 0x150436786591329)) (q (w 0x184e30986109463 0x77c13a42a7854e 0x7042ba4a3383c2 0x28861628a20946b) (w 0x77e0f181df0921 0x1b4251bc6910d99 0x14fc0668a3992ca 0x28f622587c09477))) (q (q (w 0x28be51785cb0d49 0x28fe17885530b29 0x19ba51cca390a81 0xe141d74a4192ca) (w 0x150452086d09487 0x291615f83109483 0x1aea523c2f10621 0xdb419d45678ace)) (q (w 0x292e0bd828e9493 0x28d2526c0950e35 0x13c42d44a35838a 0x29460488984949f) (w 0x294e06789810329 0x12a252ac6590d9d 0x29c1d74a5789e2 0x3041474a59870a)))))))) (q (q (q (q (q (q (q (w 0x29762a685a894b7 0x10a252fc5530b25 0x1b32530c3ad0696 0x265a531c53f0d3a) (w 0x58c147499789ce 0x1aac2764a658162 0x291e1628a4689db 0x299e10082070c29)) (q (w 0x29a627a817b0949 0x64a535c63f05f1 0x1dd2536c315114a 0x2fc1e94a6f9462) (w 0x29ce1c283d494e3 0x29d64f586470621 0x33a159c0910565 0x156c2c34a7793da))) (q (q (w 0x29ee076819294f3 0xcee2f2838f0675 0x1f4c0e281bf08ed 0x198e331847494fb) (w 0xc8a53fc6990925 0x2a061d583ad0696 0x1da541c0030142 0x17c1bc84290262)) (q (w 0x22844a043798682 0x1a043238a449143 0x2ec066800713d6 0x1f9a522c0b10186) (w 0x644188813b057e 0x17944f589710c8e 0xbb44818091019e 0xa4c1458163021a)))) (q (q (q (w 0xcda542c0c1046a 0x334543c5e5071e 0xe141ec83cf0162 0xec54287549513) (w 0x153c46e4a8594de 0xeb41fc80529517 0x220c1d640538752 0x252418848838756)) (q (w 0x29bc54487689293 0x2545004a8d8076 0x1dda547c3fd1403 0xe541fd8a918b6e) (w 0x265432988291527 0x235e46b8664952b 0x2a3454aca9514dd 0xe141ec8052951b))) (q (q (w 0x2a5e225878880a7 0x220c0488a87019d 0xe141ec84430892 0x220a543c2f5152e) (w 0xd7c22189950566 0x2a5c1c283d907a2 0x1f8c40086088567 0xe141ec83aa8c13)) (q (w 0xacc30485c8952f 0x10ac54387e50162 0x16c43c445c994de 0x1c05488828c13) (w 0xacc05f84430892 0x18241c283d91506 0x20043e887768567 0x39416c47e58ca2))))) (q (q (q (q (w 0x165422a82070aa6 0x159418a8311019e 0x19344b288010d06 0x196c328838f0fca) (w 0xacc2158243132a 0x29bc2e48a8702ca 0x3965468a850076 0x3920b2c44b0ef1)) (q (w 0x30441340e5952a 0x3322cac2350567 0x2c40c985c99302 0x8d414387cb02c6) (w 0x29b40b1828a8fcb 0xa4c3f282ed148a 0x1e0c3ab820f046a 0xa2a4c0ca890fcb))) (q (q (w 0x191c0b189eb12da 0x28124b6c31514da 0x20a43e98317057e 0x25ac32d86530c9a) (w 0x28163b9820f06d6 0x29bc072803b1302 0x29161b588c29303 0x1c12880a91385)) (q (w 0x1304029880d0186 0x1d8411a82930902 0xe141ec8a83148a 0x281401d81850fca) (w 0x39453789810856 0x196c4d7831480a7 0xdac107896b141e 0x394029803b0ee6)))) (q (q (q (w 0x3961b085a880a7 0x115a3f2c36d1185 0x2402406c0cf0f8e 0x1f8c138490187f6) (w 0xc5a4d7c6431303 0x7d40c04a05913e 0x221a0c0c4a70946 0x259c12f488793d6)) (q (w 0x153c442831492cf 0x27ae1c68006910b 0x2182507c5ef01cd 0x274412f4a6f8602) (w 0x1daa543c0a7150b 0x25438b4a8980a6 0x1a6e34d8646951b 0x1402440c2bf1101))) (q (q (w 0xa44395435b86b6 0x292601b8a48952b 0x15cc43584f714b9 0x297615f82e113a2) (w 0x6ea54aca891529 0x14d411b825300ce 0x13c42cc89d108e2 0x1d52033c52309ee)) (q (w 0x78410a44f7952a 0x132c2b686870622 0x2a562a086d10c9a 0x29f653e82d10d0d) (w 0x116254cc84708a9 0x1140034a9b908e 0x27d403e807f00ae 0x26642774a9d8262)))))) (q (q (q (q (q (w 0x1dc4249848f02d2 0x21f42c48a7d1442 0x150436387e90d8a 0x17042e385050eea) (w 0x77c18a4a9f88a2 0x15043ba4aa185e6 0x2a961ca87689547 0x11442e384b5153d)) (q (w 0x2a7e27b8267053a 0x148c10e821902ad 0x13c4247877082af 0x884261852309ce) (w 0x1b1443e86f908ea 0xdb436387d306d2 0x1504367882d08b2 0x11442e085c70eea))) (q (q (w 0x2a7c27b8267053a 0x18442fc816c953f 0x2a7e54f876e954f 0x2a7638e8a9d0e05) (w 0x148629081a3096a 0x1f4c27889d50df1 0xc8a4eac36d06d2 0x19c0078aa9869a)) (q (w 0x29641108385153a 0x275438e87030f02 0xfe41fd83ff0a42 0x1aaa033c36d06d2) (w 0x11d42778a950c3a 0xdb40338aa1091e 0x19343e985890a0a 0x1504362887d0da2)))) (q (q (q (w 0x1b3c32c8a890662 0xbcc30740678a82 0x2a54188861b05de 0x1b4432684cb0ada) (w 0x4ec0d445218a82 0x19e03387748c37 0x171c03386c71545 0x99c14e84510b82)) (q (w 0x19e3b78a9f09ee 0x6a227bca2d0429 0x2a24395461d8066 0xda44e9815693ab) (w 0x10ac25a84f10fa6 0x11e452e8a1482af 0x20b422a842b0eaa 0x1b1c36787d30fd2))) (q (q (w 0x8ac47a49d38a82 0x10bc550867891eb 0x115453e8a158ee2 0x1fa451086cf105a) (w 0x1934362887d0d8e 0x16240ab853d0da2 0x20b422a84590d8e 0x274c516c53d0d9e)) (q (w 0x4ec13049d38ede 0x1da423c8235014e 0x150436387d30eaa 0x148423a4a5987f6) (w 0x1b1c3e9850506da 0x274c52c8a890a7a 0x14f436786590662 0x13c429145218ede))))) (q (q (q (q (w 0x14843ba49d3896a 0x29660b882868a43 0x1674361891b0f95 0x14d41c28aa49237) (w 0x11540ab84711236 0x1b3c4b28829105a 0x8d42a086d10d8e 0x28b442384590eaa)) (q (w 0xffc38941578ede 0x2754290877502ae 0x11442e385c100ce 0x55e22083cc80cf) (w 0x1292290c0b9000d 0x211e2c484a300da 0x246e20984090685 0xe4215dc02d0575))) (q (q (w 0xdb422b49d58112 0x2976058828c945b 0xed253ec61f0dd1 0xce449a4a958856) (w 0x25dc349433986de 0x198c2ba493588ea 0xeda4bbc2cd098a 0x60a409c4551026)) (q (w 0x2a7601781f50942 0x2a7e1e7835f065d 0x1162550c4e90b2d 0x1a4f0c51313c2) (w 0x24ac2ba4aab803e 0x134c0aa84849257 0x128c02484a4955b 0x2ac63628538955f)))) (q (q (q (w 0x2ace257846f0905 0x1a468c1f911a1 0x2ade05b8ab5817a 0x18c255cc38507a1) (w 0x25340864abb82fe 0x11bc557494d846a 0xdc3034abd895e 0x2b063ee83b8957f)) (q (w 0x268a561c8590731 0x28c46449a385c2 0x2b1e0618ab8958b 0x2412564c0bd0515) (w 0x47408049058146 0x28d418b4115822a 0x202c2c94a3585a2 0x2cc1dc4acb8a9e))) (q (q (w 0x2b3e01b86f8959b 0xdfe1b4837f0666 0x2b34449c8930a79 0x139c176895295a3) (w 0x2b5604b887a95a7 0x92a56bc46f0a69 0xbd43bc4ad9845a 0xb2c049815c95b7)) (q (w 0x1d5411680d90e26 0xfcc1f883cf0162 0x641d5415d8a8e 0x16e43bb4add8752) (w 0x1004570c76d15bf 0x25401d88b31306 0x3643898a0b0ed2 0x37c00383eb07e6))))))) (q (q (q (q (w 0x5743a082970e56 0x2b9606c871295c7 0x1db43b4803b1306 0x2b8c573c3db07b2) (w 0x5743a082970e56 0x2541fe88f282bb 0xb4c20083c695c7 0x16e42d987770ef2)) (q (w 0x3643898ae30eda 0x2b743b480b10eaa 0xfc41e78087000e 0x2b9c574c3f307d6) (w 0x2c45718ae495cf 0x6b432689a895d7 0x260c1ce80330cd2 0x124572809507fa))) (q (q (w 0x2bac1ea832f096e 0xd0457483d90ed2 0x1cac0ae83f107e6 0x5763aa82f515ce) (w 0x5743b683db15d1 0x26a61fd89c882bb 0x1dcc2d589c98eee 0x1db40ae87790b62)) (q (w 0x2ba41ec876907b6 0xb9414b87cc82bb 0x3743a0872b000e 0x1c4c04880970076) (w 0x1ddc57187f1019a 0x19d44b280b31342 0x1dac566866d1052 0xc36a832281bb)))) (q (q (q (w 0x3240498ae48dab 0x2b3433a89650166 0x1fc601d872a8f9b 0x6aa571c297019a) (w 0x8ac48781630a86 0x1cac36a825104c2 0x213406680330076 0x2b3433a896515c6)) (q (w 0x21341d583af0166 0x3743b487cd0e82 0x1dac1f583f3067e 0xf7442683aa81bb) (w 0x32404a8ae48a87 0xfcc1f585430ed2 0x2b3433a89650166 0xf741d546d58eda))) (q (q (w 0x1f3604880970ed2 0x1da2572c5b315b5 0x1f340644ae78732 0x3743b686d50e82) (w 0xfcc566867512ca 0x3763b580b307d6 0xe7604a83fd0739 0x1de421682f50fed)) (w 0x1b5656680b30b56 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(33,261234070107848717),(36,1121523314164293729),(39,2940936),(41,1026938924687958057),(51,623996741613331436603622301782),(53,7859258829189088985235),(54,1121523314164293758),(55,233653804998664),(56,14094708658023879335974),(57,959367336481177747),(87,855785096552300595),(90,55531175968790),(105,18925707291),(110,9187464954683897987127),(114,9408965499558397796542),(117,62128916865044),(118,2941225),(125,21542125576),(131,1126024165952250003),(134,1121500773102297238),(138,8228238735114278961292),(156,828761849185280148),(171,9408825884671951388870),(174,9187464955235465912454),(175,68915560935102388437680265),(178,14967038078),(185,279256165802983460),(192,70126220951332925597876358),(197,9371909852130196578344),(198,11843025890646184722440),(203,1080987062314016806),(204,8449599696438547349637),(205,138004615635100),(206,1040433780048076967),(207,194069977014292),(217,220455974060076),(238,154489907322967),(239,196819493986351),(248,828762948898250902),(251,7047444454062500708488),(271,9335097462319832473764),(273,14020088513050473963612),(281,1769946543018115123),(287,16980582512),(288,100067639189659),(296,108312969494662),(298,124258908332187),(311,14094708658021262041135),(339,2324532976258006761516),(341,3449173),(345,1148536114828992690),(349,14966907031),(364,37478951172067865758367772),(367,139100905914525),(372,77077802650513628523192454),(382,22952468567),(388,175925887311889),(390,169878707732528),(412,563012082606415880),(413,18858246152),(420,195719848173609),(429,1144046262788169902),(444,5111763974927156791784304890970248),(447,180336082034897),(449,76169374120719644240347284),(455,3481929),(462,186923486978077),(463,1720444885033271351),(479,414377900331212808),(481,4612235504315198054420),(483,572025878327296055),(485,14093884498192760496183),(499,27985281125),(502,2793793),(520,1720444882952634419),(551,26391030841364),(553,28186214448),(573,4686036006804832878628),(576,1121523864994226360),(591,162730942472230),(612,14020088513050473570349),(626,819740899793092629),(630,1837530228068237358),(635,33852062992223840661471248),(654,140204443664496),(656,118207634522244),(659,28455157810),(673,75263934296752865527898246),(682,1801509128503255098),(691,1860055372896378930),(695,22817710133),(701,945896811412547764048678600750),(714,1148536114828992693),(717,68010268698602297288614048),(740,19931512840),(741,224854020571180),(742,1531292598487195668),(743,47834460512285),(744,32988570238996),(745,69825498636329),(746,3547445),(747,153934379532308),(748,1017933926738911410),(749,3318037),(750,8560320698775009263749),(753,972895731307806868),(755,3514649),(756,175930249445405),(758,2531613),(759,3547421),(761,3252517),(762,3350821),(764,3252519),(765,3285287),(767,3350823),(770,186925366026269),(771,180327490396168),(772,1121528812594511956),(773,3547433),(774,213858904293420),(775,216057927548972),(776,217707194990636),(777,2140065535520911245356),(778,222105241501740),(779,1697890048424689684),(781,8560081976655522889765),(782,8560081976655523119113),(783,27985395762),(784,1801471740409708595),(785,28723593266),(787,14093884496544566927454),(788,3137895),(791,62128917225501),(792,1121523316177813670),(793,66497856833787026402869393),(794,3137847),(795,626453277144609765429198618758),(796,14966202465),(797,196819494035497),(800,8523251547150365327510),(806,3547457),(807,3219821),(810,3023177),(811,1148549312122667180),(812,3514697),(814,3318097),(816,2941269),(817,25569362021),(819,623979512796944334466520883333),(821,9408852906269715513494),(823,18790817814),(825,1711436586065690677),(827,3318109),(828,192968183365676),(829,1603340847750225961),(832,1121499673590669445),(834,1013430327178879174),(835,8120664112),(838,972895730301067411),(839,3449189),(840,3481957),(843,954848892909928583),(845,2941249),(846,3481959),(849,229254952820777),(852,229255422976036),(855,1607847196761096240),(857,3481969),(858,1121523316177961144),(861,27716960306),(862,563012082606710825),(863,8560329705973257527465),(864,623977397139857511869121265812),(865,77078319289950433189265556),(868,3121529),(869,9335065929974743187604),(873,544968543817842708),(874,1139547601432666167),(875,9408668240540568223894),(877,968374535333134468),(878,8120680508),(882,3137877),(883,25569378407),(900,572025877857533981),(903,4685981958110806589462),(916,5838921769),(927,68915708536079875285778564),(993,626473226892776360600414953525),(994,10920927384338228887560),(995,2892057),(996,828761848849604741),(997,855785096552554646),(999,6936804533563372576901),(1000,1720444885033271358),(1001,3416421),(1002,154487692648470),(1003,51682885156872),(1004,1387155418501275701),(1005,9408812373322977894598),(1006,3383639),(1007,2810185),(1008,56630687612950),(1009,3383607),(1010,53332622319624),(1011,1121499673590669476),(1012,3416445),(1013,3121505),(1014,4612235516962065334364),(1015,1071984270166614182),(1016,1376265),(1017,14093884496544566927422),(1018,2810137),(1019,12655038443398636167190),(1020,123710025089228),(1021,15101321420),(1022,959353042293014660),(1023,14020088513050473963580),(1024,3383679),(1025,3137917),(1026,1387141674136125469),(1027,169328347856925),(1028,981885336094474395),(1029,3137657),(1030,436900846270316552),(1031,4685909894469455093780),(1032,115457101795692542446780460),(1033,436900847076171798),(1034,23019036692),(1035,140200551858348),(1036,3121461),(1037,896317493198864519),(1038,6936804534663689461894),(1039,1144046262788087982),(1040,2941271),(1041,14967038156),(1042,1148519072331514006),(1043,1148519072331612310),(1044,3416405),(1045,136897654390896),(1046,3514721),(1047,2629941),(1048,1013428677844287638),(1049,2924552),(1050,1720444884831944759),(1051,3137857),(1052,1071984270167023782),(1053,828762948696006679),(1054,9224227824150620029085),(1055,837769048171552933),(1056,2531609),(1057,1387155418165714980),(1058,945882303675396962261567692846),(1059,9408961004756541432034),(1060,846777897163399315),(1061,959370087072440467),(1062,117110136283270),(1063,6936804533563641110676),(1064,21476401200),(1065,9335025395928627650708),(1066,121510330744989),(1067,3416373),(1068,22885007461),(1069,2793781),(1070,382835108740366356),(1071,382836208453320724),(1072,8523251547150365376687),(1073,55531041751060),(1074,8781695141206178586793),(1075,9334881264245931221140),(1076,7010591510958125162646),(1077,140200551833772),(1078,25703202864),(1079,4169419057209629024276),(1080,3514709),(1081,66524010643485),(1082,2629753),(1083,8120680496),(1084,2793593),(1085,8120868884),(1086,3383655),(1087,950360688727212182),(1088,7859141737249454137405),(1089,8043753310768959438996),(1090,4686036006804967112752),(1091,18858098736),(1092,563017031751532604),(1093,62870636653085369849487502),(1094,572025880273715260),(1095,1711436584052031539),(1096,21476286524),(1097,2809977),(1098,15385147558008749203476),(1099,75564874335436931207626909),(1100,1396185707164614694),(1101,27649359932),(1102,1013431976379195542),(1103,3121473),(1104,572025878327312444),(1105,8855473099851636269140),(1106,2629929),(1107,1085494519158849702),(1108,8523224525002509566087),(1109,628941247698974383220416757902),(1110,37782510891628420458061844),(1111,83023128215684),(1112,9261251932082275000454),(1113,50583239294984),(1114,228705801396262),(1115,14020088513048594579485),(1116,3449175),(1117,3137879),(1118,25703465047),(1119,3449161),(1120,53332488617992),(1121,53332622835720),(1122,1135011021691650204),(1123,76171182117838041390874820),(1124,8449437547608159715461),(1125,27716730967),(1126,3449129),(1127,139100905971886),(1128,1076461478293684399),(1129,549711270910469350301679886478),(1130,76473819184913246393303190),(1131,2793513),(1132,563016479579283476),(1133,9408852906269715611798),(1134,4612235510914550038588),(1135,75867068878839691840135316),(1136,623994323909329235074650570885),(1137,100615448477828),(1138,1387141674270367780),(1139,828762948898160788),(1140,188025011970135),(1141,1148555358832672879),(1142,2810165),(1143,131951059410985),(1144,9335097462319832735908),(1145,50583239311380),(1146,828761841332543509),(1147,1396149973036736550),(1148,98966516178965),(1149,227057674756183),(1150,7748447747163028619411),(1151,99517815898244),(1152,229256563794005),(1153,828762948898046100),(1154,99516339626118),(1155,1126024165750956215),(1156,1017933926403367095),(1157,1017928977191755954),(1158,3514711),(1159,391843407506751510),(1160,1126024163603177619),(1161,210560637960240),(1162,1720513054888411198),(1163,10920981453922841731110),(1164,100617327853740),(1165,123709890928846),(1166,226505905651804),(1167,828762948696850495),(1168,53332622934103),(1169,572025878663061589),(1170,1396185707164639270),(1171,1139534965237235890),(1172,193521630584926),(1173,4612172460519632535612),(1174,1855551774141415484),(1175,1535796198114779189),(1176,1387177408264028180),(1177,8191183131675536392342),(1178,486444291267928084),(1179,9408668240540769550486),(1180,279256165802983444),(1181,193521630584924),(1182,228706002673756),(1183,1080961229026295973),(1184,1711437685778513980),(1185,1126024163603161235),(1186,116558702747783),(1187,140204578291884),(1188,563017030878871612),(1189,563017030878797872),(1190,9187334333803909259399),(1191,508960086958587912),(1192,1616862092597116990),(1193,1720444885033402430),(1194,125355601207437),(1195,9187523506980572004536),(1196,66528037290001),(1197,62128917299287),(1198,10804756496),(1199,6789226077374068719749),(1200,767579650548917684398436311062),(1201,114852565098909483380736049),(1202,3547417),(1203,846777897163571333),(1204,986407080080064662),(1205,22012362793),(1206,55617340012278741486346248),(1207,1585329197751713809),(1208,3481897),(1209,3121493),(1210,209463139803156),(1211,563012082607030325),(1212,68725651447861),(1213,4624934140076169162931527503552660),(1214,6641584539998488272936),(1215,5704589332),(1216,1860020734655873046),(1217,53332018438152),(1218,18790817812),(1219,2924873),(1220,8191210155471317213334),(1221,25569230933),(1222,116562259910788),(1223,62128917282857),(1224,1657456070417588272),(1225,887308094182588581),(1226,2687017),(1227,1720506462113882234),(1228,201764276387884),(1229,628946084029563746231822696614),(1230,1130522268155822230),(1231,180327491051561),(1232,186925366124629),(1233,8449437548707872874653),(1234,18791718932),(1235,130306356584580),(1236,68727060832341),(1237,9224227824150620053661),(1238,7010591510958058078358),(1239,1445689568937787414),(1240,819754093932625941),(1241,2891856),(1242,7584096348),(1243,3547447),(1244,1585320401457291293),(1245,186926976696405),(1246,846777897297813668),(1247,130568674500334762670415920),(1248,47832447229990),(1249,1121496924677243028),(1250,68725986992181),(1251,53332488101896),(1252,138546049196117),(1253,22012633185),(1254,175929444237353),(1255,508960090381525012),(1256,103915996954781),(1257,77077913394052657503928489),(1258,981902380739747991),(1259,175934544945193),(1260,7933045805483725848723),(1261,1080962873125732404),(1262,1148555359906676919),(1263,1080956276055875593),(1264,4169459609949858037808),(1265,1148538865957093533),(1266,972894631594008597),(1267,572010484829167636),(1268,113263389155483),(1269,118211661054084),(1270,2629913),(1271,5704417288),(1272,436900846606352404),(1273,508960090515742773),(1274,118209647976595),(1275,3514448),(1276,34088081866772),(1277,3088681),(1278,27985616981),(1279,139103053717710),(1280,436900847076155421),(1281,846776247694557221),(1282,25568968752),(1283,8117540287063797440669),(1284,9335025395928627847325),(1285,8117540287063797440645),(1286,196821105123431),(1287,15975294731985484988436),(1288,62870636594536924620849285),(1289,53199119357155448965890183),(1290,7261894989250324290386051245465644),(1291,195721459277925),(1292,195729983045745),(1293,14020097521898996146236),(1294,138553766912113),(1295,229256362156087),(1296,208915598639163),(1297,1116978477884440637),(1298,118209782145156),(1299,1720444884831576111),(1300,18791702536),(1301,9150431836806961201300),(1302,193520556818449),(1303,37480832969650263864754220),(1304,991273),(1305,1396146124343336982),(1306,1711543788650594349),(1307,3088741),(1308,2302073),(1309,8120352776),(1310,1135029716073300092),(1311,210015244501051),(1312,8120508438),(1313,990910129817288852),(1314,62128917299208),(1315,175930384293947),(1316,22012502033),(1317,8523251546600273993878),(1318,1026906483659022357),(1319,9408965510005369061566),(1320,18791702569),(1321,216195324518236168),(1322,3088713),(1323,9408924972660920205478),(1324,7010591510958326538409),(1325,968378385771675814),(1326,855785096552431639),(1327,1720444884026376251),(1328,5111721884059016084216892993274004),(1329,2941049),(1330,855784546460033047),(1331,222105241526313),(1332,8892375605650314944687),(1333,14757962747159199006766),(1334,279249567927812104),(1335,1040432681274720431),(1336,999917878962077831),(1337,999917329072046230),(1338,18858098748),(1339,21542109192),(1340,1139540462862303419),(1341,1616818657256849416),(1342,25703694386),(1343,27918131238),(1344,8412688192243149996164),(1345,8412688192243150266515),(1346,6789217068525882155156),(1347,7859141737249454276765),(1348,1026920227353051177),(1349,4686035998008270356540),(1350,963856087936311317),(1351,53332622876701),(1352,16712081532),(1353,1531360778677657685),(1354,22953058391),(1355,1121517267924459668),(1356,66526963810396),(1357,66526963794000),(1358,131404995559591),(1359,69521204589670402033369222),(1360,14093884491596093440062),(1361,3080440),(1362,22818750556),(1363,3763397025106856575015),(1364,130307430326404),(1365,83022926913668),(1366,8892375604550803300525),(1367,9187550532977523703905),(1368,3375225),(1369,1121526065091354820),(1370,100615448576132),(1371,12282159236),(1372,972895731307823254),(1373,9187519006128649724039),(1374,1121527164602982497),(1375,22012633105),(1376,27716673558),(1377,59380406591508),(1378,8449437547608159789189),(1379,7969961830873688367239),(1380,828762948696850567),(1381,572025880273862718),(1382,22951944247),(1383,1179657),(1384,8120885303),(1385,1720506462113882237),(1386,8120868917),(1387,1126026915805282482),(1388,1387141674270367764),(1389,17046167607),(1390,990910679573217413),(1391,16711950460),(1392,16711123040),(1393,1261144797278019606),(1394,136904297668663),(1395,22818750484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc3b8863b0e55 0xcc41b587730966 0x164a3e6c69d071e 0x1ba436c830f12c6) (w 0xb3430f86bb0c8a 0x258e17a854f045a 0x3763aa815d01b9 0x26e20aec4e71579)) (q (w 0x173c38949b9885a 0x2bae0fd812c95d3 0x2ac243cc8791341 0x640554aed8d76) (w 0xfcc1d583a90106 0x2b443b54aef87d6 0x2bba579c3d715e3 0x19644e54aef81b2))) (q (q (w 0x14f457bc6cf15eb 0x6fc0d9855495f3 0xc5c17982f505de 0x193416583110492) (w 0xc422aac22d0baa 0xafc2d68adb95b6 0x11d43b74afb8b0e 0x2bea57ec4c3099e)) (q (w 0x1f4c57e4aff90ea 0x1dcc57f853d0d8e 0xfac1fa8b0195f2 0xf9c3634b038eee) (w 0x2c163b783e78a7a 0x161c15f85af15b5 0x2c261b48330960f 0x244063814f12c1)))) (q (q (q (w 0x2b541cc83370e82 0x1b444db83d70ed2 0x1b3c32c86c71052 0x4d423649618a7a) (w 0x2b443b58b0912c2 0x83c109872b0df2 0x16bc3bc82f510ee 0x130c1f3876f0b06)) (q (w 0x1b3c3268659160e 0xfc41fa853d0da2 0x1db42dd877307d6 0x11b24b0c7771606) (w 0x25843aa4b039612 0xf9a4b0c0dd0eea 0x1aec44d43e7898a 0x1de42a782f51137))) (q (q (w 0x2c1e166822d0b6a 0x1da45798a0b15dd 0x14f436388290c0a 0x25843aa83eb07e6) (w 0x36438980dd0eea 0x10a06fc0df000e 0xc5c179804380d2 0x3a45108a350622)) (q (w 0x1c4c1ff82d308b2 0x1fa441680d900d3 0x1b1c367864d0bde 0x37c3b6853d0da2) (w 0x1d5406e877512c2 0x10c18b40dd81a2 0xb4c22c80e9146a 0x293c3b8404387fe))))) (q (q (q (q (w 0x1de43b984ef092e 0x125e57c877281bf 0x224c1dc49618b5a 0x282e0ac82629127) (w 0x84c104899901bd 0x82657b877281bf 0x1dba4ccc5571601 0x1b4429e4a3588f2)) (q (w 0xa961528a1e949f 0x24b250fc9cb0ee5 0x24b611682cd0d76 0x14f22cdc4370b35) (w 0xcc19b4aef94aa 0xdd61ba834295ef 0x295629e8a55066d 0x11e21aec35d0259))) (q (q (w 0x2bb251bc53f146e 0x7540ad4b0b8a9e 0x2c3e06a8712961b 0x23fa1bac37b06e9) (w 0x23fe132825f02b2 0x1ddc588c4230b0d 0x130c2a682bf0ad2 0x2c4e3ee8acc8ad3)) (q (w 0x20c58ac0a5000d 0x8b404986d2962f 0x1da258cc71305a6 0x1c4c048884d11b2) (w 0x21c18f80069637 0x1db457988db075a 0x1da43bc8043070a 0x181417982f505de)))) (q (q (q (w 0x20a43f4882d0622 0x1b1c367864d0bde 0x1d0458d853d0da2 0x34438982d31632) (w 0x177246dcad10ed6 0x28ac3b985310976 0x3e43b6893b04c6 0xeb452183d707f2)) (q (w 0x2c660ac8385063e 0x1dc4247850b062d 0x12ec25883310ee6 0x14c430f84870ad6) (w 0x2bdc00e4b1d8456 0x1b1c58e826301ea 0x1b1443e86d10c9a 0x56429e86cf0cb2))) (q (q (w 0x1be207aca310e56 0xcdc1b4803700ee 0xd0c4e880650662 0x3c00a831d0212) (w 0x14f4367865901ea 0x21e43b6813307f2 0x1c58c8769154a 0x1b3c06a8829105a)) (q (w 0x1dac29b853d0d8e 0x1a07ac8db15a2 0x3d40418af78146 0x12ec24540f591b6) (w 0x28c43b984c30e56 0xfe43b6893b0aea 0x4ec1d68a4307ae 0x20b40038249063e)))))) (q (q (q (q (q (w 0x1b3c06a85d50fd2 0x2c5c29e86d10d8e 0xb3456a8769070a 0x236c07a8741045a) (w 0x285207acad10ed6 0xda422a81ff13a6 0xf5c3b683310d0e 0x69a46dc7790ed6)) (q (w 0x16a40b1851b0a32 0xf3c058811b04e6 0x159c3bc816511b6 0x1cac09d813f0986) (w 0x11d42a6854f0aa2 0x21f432c882d0492 0x17543e9861f0d46 0x1b14367864d136e))) (q (q (w 0xe1429d86d10d8e 0x8b41668ad50ed2 0x1dac29b87410536 0x1dbc1f3877315a2) (w 0x9ce3aa80dd01ea 0x3c19b8379159d 0x220c20b842101ee 0x1dac1c283ab075a)) (q (w 0x1dbc1f3877315a2 0x1b3c32c80dd01ea 0x1a8e3aa87770a7a 0x10ec099837f08d9) (w 0x2a9443c83f90eda 0x2b443b586a30ed2 0x3d43b783e70ee6 0x1964363882901ba)))) (q (q (q (w 0x1d543bb853d0d9e 0x16d42b68ada86ff 0x1dcc5798aa508ea 0x20a4368864d07ce) (w 0x1a8e29e86c70fa6 0x257401982211421 0xda41b683370df2 0x1db4544872b0662)) (q (w 0x2b44071837f0d46 0x3d43b783e70ee6 0x14f4367865901ba 0xdfe3aa877704e6) (w 0x10c3bc85b50ed9 0xa8418882f305ea 0xdfc38980e105a6 0x19342f787e9105a))) (q (q (w 0x14f436886c70d9e 0xf9c3b980d10006 0x1d5406e80f50ede 0x2bcc1e740438eee) (w 0x20a438986050ed2 0x14f436380d50876 0x21c0468ad10ed6 0x1fa4416806881eb)) (q (w 0x1b3c06a864d0bde 0x1db429e86d10d8e 0x344021800701ea 0x2c6a021c7770eaa) (w 0x9cc021808315ee 0x28dc3b740438eee 0x25443d4069829e 0xf3c07ac3d70ed2))))) (q (q (q (q (w 0x9ce568876b0876 0x1c4c3aa8087011a 0x4ec03442a181aa 0xafc12f8263053a) (w 0x822034c5370622 0x1a417a87790b5a 0x1d5429e86d10c9a 0x10c150876d00d3)) (q (w 0x2c3a104c08b0106 0x1b44363861f0aaa 0x8243a0822d0a7a 0x82602185650eaa) (w 0x2bc2150caf315b9 0x1054150837f870a 0x53414e42a1800e 0xb94351c25f04c6))) (q (q (w 0x20a41cc80950e26 0x2b5429e87410d8e 0x1b1a46dc5330a6e 0x1da429e88db13fa) (w 0x81410582d891b7 0x1dcc43b83110aa6 0xbd411585bb0c3e 0x16bc0a6877904c6)) (q (w 0x28c417280a30e56 0x1b1c07a864d0e26 0x14f43a0876b0da2 0x274e2b28ad515a2) (w 0x8ac13880b11061 0x16bc3bc82f50d46 0x24404a871305ca 0x1b1c4db88290732)))) (q (q (q (w 0x14f43a0876b0da2 0x236c29b8ad515a2 0xa843aa876913a6 0x82400380430eaa) (w 0x236e0e082d88543 0xc4413789d3854a 0x1de417a88771423 0x20041ce8961142b)) (q (w 0x1b1432689b71052 0x2b5429e86d10d8e 0x8b446d4a378aca 0x2004188826f0462) (w 0x1b1432689b70c3e 0x14f443b86d10d8e 0x1c4c2118b010a9a 0x1a8a46dc2f50aca))) (q (q (w 0x24c30b46a3909a 0x1d04116853d0596 0x38415c82af0d46 0x1da429b80dd01c6) (w 0x1c150876d146e 0x82602187550412 0x236c21189990ef1 0x28dc3b482090e26)) (q (w 0x1d5402182a10eda 0x82622683428087 0x2cc474842d0fed 0x177c11689808543) (w 0x24442680c90e82 0xc94238831f075a 0x11241e783cd0162 0x107c070834304aa))))))) (q (q (q (q (q (q (w 0xf641c28add0846 0xbd400382a10ed6 0x16e43b685ab0ef2 0xe6c1f683108543) (w 0x260a04cc0990596 0x259c14b872b0076 0x1de417a80990e82 0x3842d583fd055e)) (q (w 0x123c0b640998e26 0x25c42188b30312 0x9bc2c5860f0bee 0x23dc2a984550592) (w 0x1aec33f8311062a 0x26dc2ea887d1002 0x19a432f88290c9a 0x5b611682f5072a))) (q (q (w 0x2a221cdc5ab0ef1 0xa5c0ac872b0daa 0xb944b380a304c6 0x11362a686ba87db) (w 0x1cac0d485450349 0xc540b1818903fe 0x16ac3bc82f5124a 0x26dc4b280cf0066)) (q (w 0x217c334813b0c9a 0x1d042a9c0970732 0x1c04c83ed0c2f 0x10c3ba82a10ed2) (w 0x1db204cc75501ba 0x1dd404c82a18b72 0xdc4e340998086 0x217e029872a87db)))) (q (q (q (w 0x1dac05188ff0f9e 0xa5c242885e91b7 0x1dac46d82530a8a 0xb9429885810daa) (w 0xf3a42fc5b90eda 0x5422481090216 0x2a2426c84870686 0x151c2a282970e56)) (q (w 0x1b543b588db04a6 0x16e43b680a30a62 0xb9442f85870a66 0x90415c80e10a5a) (w 0x1dd406e87550132 0x1a5204cc0070086 0x322085c24d0baa 0x97c3a042538fea))) (q (q (w 0x1fd61ec83ce8573 0xf3a129c2530771 0x1da242fc4490a8e 0x109a2a9ca970aa6) (w 0xf3c3fa83db01aa 0xd0c043808d0892 0x217c12f87410aa6 0x22c043808d0106)) (q (w 0x18bc38944278686 0x1da43b6877301aa 0x20c54b85b90b6e 0x1da450087128aa7) (w 0x106420f84250eda 0x151c15c485f87f2 0x10ac3bc83cf02da 0x217c3b687690b56))))) (q (q (q (q (w 0x154c1fc8419083e 0x21c0468083084e 0xbd41cd416d8116 0x92c2f680e6884f) (w 0x173e2e787688aa7 0x8b43a08ae304bd 0x2cc4b289b704e2 0x22c2138acd0cea)) (q (w 0x22e0b6876b0106 0x20c20b6c3dd0b9d 0x107c54b442787b6 0x1914414839c8b9f) (w 0x5943b682f50622 0x1da406a8713084e 0xf441af83430b9e 0x21c0468083079e))) (q (q (w 0xb9430b4087857e 0xff450786688b9f 0x173c3898095073a 0xf6c1ec876d0ed2) (w 0x21e15f80d1010e 0x1f643a082e515d1 0xafc56686750baa 0x5b60b686ca8b9f)) (q (w 0x1db22f6c8cf0e81 0x1da4389816d0daa 0x21c3b580d50b9e 0x264045808d0106) (w 0x10c3ba80dd0eaa 0xb5c04985528107 0xd2c1d64087845a 0x2a5c1ec8a608117)))) (q (q (q (w 0x22c1d54099870a 0x1cac44881ac8117 0xcc3e68ae30076 0x19343388163019a) (w 0x2b3433a80b312ca 0x1d0442680990ed6 0x1ddc1ff80d1010e 0x243a0b6c7130eda)) (q (w 0x1fa4059816d111e 0x2643b58acd0cda 0xffc0438741109a 0x3443bb87130eda) (w 0x21e389877705a6 0x11e204cc7cd0a4d 0xb34124862b0d22 0x1dcc110807e82db))) (q (q (w 0x1be422c893b06d2 0x131427b452787da 0xc5c2ba8a2105e6 0x19fc32687e90622) (w 0x5b409f85270d12 0x8b41668299030a 0x154e1f687550486 0x1cac4c783790ee5)) (q (w 0x3dc2a98741052e 0x22c1a1800f01de 0xfb437c831f0ede 0xeb43bb83ab07f2) (w 0x3740418087162e 0x1c02187750eaa 0x1f340d743798eda 0x1a0c326831703fe)))))) (q (q (q (q (q (w 0x4f439585270d12 0x1d0411682cd02da 0x9443b7837904ca 0x3dc077831f001e) (w 0xeac1d683f901f2 0x21c3bb8007162e 0x37402187750106 0x6a2077c76d0eaa)) (q (w 0xc5c0b1813b03fe 0x8b416689c10492 0x1cac571874102db 0x19c43e6803b0a96) (w 0x33401985d50c9a 0x2cc566867512ca 0x1ddc07783850ed6 0x1d5402187750106))) (q (q (w 0x19340b640ef8eda 0x259406680330baa 0x5b60598acd0cea 0x6ac0d781eb13a1) (w 0x7ae571814d0f9e 0x1cac0f5816d0e81 0x1f3406680330076 0x2b3433a867112ca)) (q (w 0x3bc1ec876b0166 0x21c3b68777000e 0x37402187750106 0x1d5404380d50eaa) (w 0x20c021877501ba 0x16c449d8772810f 0x2a240518a0a81bb 0xa5c169872b0e26)))) (q (q (q (w 0x3be15f877712ce 0x3540b6c2d30e25 0x8b43a080ef000e 0x153c35d85730456) (w 0x21c4370865f0eee 0x7ae2d8877281df 0x1de43b4876d1392 0x1db44d083fb01de)) (q (w 0x1dca077c7690eee 0x16a43bc43799432 0x1dd407787548a4f 0x3be04180870086) (w 0x1de4198836b03d5 0x19943ee838f11d2 0x1da407789a10cbe 0x10c3ba876d010e))) (q (q (w 0x1dca043c0830eee 0xe7a077c963160e 0x1de42a9c54f14fa 0x173e116842b087e) (w 0x13a43f98629091d 0x1dc435a8a188c2f 0x1b563bb854f0c2e 0x1f3e34e86ed073d)) (q (w 0x35457188c9000d 0x8b404887130e82 0xe643028a190456 0x259441487d30c3e) (w 0x2cc56686750cda 0xf6c1ee876b0ed2 0x1caa418c7770a9e 0x1a4c25b8659132a))))) (q (q (q (q (w 0xbd430b86d50ee2 0x20c43bb854f0a96 0x20c632683148dab 0x20c234aca190d2a) (w 0x233424f485f85ea 0x12940b183150c8e 0x217c378859309ce 0x83c2a2869508de)) (q (w 0x1d043b882970e56 0x1b5417a80ef0c2e 0x153c04385bd0ee6 0x10c3ba80830eee) (w 0x2cc1de40838eaa 0x1bac45c843b0ed6 0x3be2158777073e 0xef62a7822d0c45))) (q (q (w 0xde2311c0971029 0x4f40854379895e 0xec419410b8692 0x1a7c4868acc8dab) (w 0xec53d46eb8c76 0x1dc4107863b02ce 0x12e4257872b0ee6 0x20ce2d98778902b)) (q (w 0x10c3ba80870106 0xf3401683ce8087 0x1dc425983788107 0x19443e9887d0c76) (w 0x1d5401d83370ca6 0xf642258082810f 0x16cc3b64379870a 0x1de41bc87691342)))) (q (q (q (w 0x1a4c43e8871141a 0x1dc43b98a190d16 0x1cac25e84b7097e 0x21e3bb8043010e) (w 0x8b429a854d0131 0x10ec3a082410eda 0x11c412a80e11412 0x20c1f880050eaa)) (q (w 0x10c04383d9070a 0x26425e88148133 0x4741e840998eaa 0xf6404180990656) (w 0x25ea04cc043070a 0x1c4c3a082e50a8a 0x2441fc83fd0692 0x194c1cc83950fa6))) (q (q (w 0xdac3e683310cca 0x1d5421d810f0eda 0x1cac2598773010e 0x1da4257876f096e) (w 0x14c3b6410f8132 0x25c085405387b6 0x1dbc0298741045a 0xcac0878a7080a7)) (q (w 0x12dc39580530086 0x1d5404c8769095e 0xabc2a2873e8217 0x98c0798586821f) (w 0xe2c08780e105ca 0x4ec261852b0a66 0x11e423a80830e82 0x143b780530692)))))))) (q (q (q (q (q (q (q (w 0xf4a079c72b0002 0x10641a180bf064e 0x9064e582a0821f 0x3ce07984b90ee6) (w 0x59c215807102c9 0x1f4c32c86ed01e6 0x1a6434f869d136e 0x1c6395863b0d42)) (q (w 0x283434f86590481 0x12fc3b9839b01e7 0x1da4085877100e2 0x10c3aa80870132) (w 0x16dc079877280e3 0xf6404140878736 0x53c51a4099870a 0xafc12e80f38276))) (q (q (w 0x1aec2b987410456 0x151c3bc854f077a 0x199434883fb01ba 0x21c437088290cfe) (w 0x197c43e863b0e56 0xf6c085c76d1342 0x25c49783988483 0x197c43e863a86f3)) (q (w 0x1a4e3b683fb154a 0xbd430b87730b7a 0x1cfe04c87690a9e 0x1cfc3bc85b30d25) (w 0xde43a082970e56 0x21c3bb82410a96 0x18ea043c0990ed2 0x90621581650f9e)))) (q (q (q (w 0x10ac116855302c9 0xf6c08587688aa7 0x1d0414b854b0902 0x21c120872b0aa6) (w 0xbd44a8848e8217 0x16ac3b9877909d2 0x9063aa842b0b6e 0x1dda2a9c2f50c2d)) (q (w 0x1d54043810b0482 0x1402043c0710086 0x129c251817d06ca 0xf4408e80828217) (w 0x1f9437c411d8a5e 0x4840188033007a 0x5e405f83d50856 0xf643b480530e56))) (q (q (w 0x11bc297832b023a 0x3bc3bc411d8eda 0x20c077c5b90b66 0x476297811d07b6) (w 0x19ac1e985bd0215 0xcac253802b07b6 0x2684372839e8243 0x10ac3b485b70eee)) (q (w 0x5f61e883d3070a 0x4ec3bb84cf0909 0x182c41481911342 0xec19b865b0ca6) (w 0x5f41ec876900a6 0x58c25184f10ef2 0xc84243417d894e 0x268409d877711e2))))) (q (q (q (q (w 0xec30588290322 0x1da432d865300a6 0x42a029c3d90662 0xdac02983d30b3e) (w 0x4843b6817d0ee6 0x58c01581790e56 0xcac08e84a70946 0x1d5403880870ee2)) (q (w 0x1d02015c0430002 0x2cc3fb4053877a 0x1c6474842d05ea 0x21e10782f50d29) (w 0x1caa085c7df1599 0x1a5208ec2970e52 0x5f625b872b041e 0x47608e854b0d6a))) (q (q (w 0x90611682f504e1 0xef619889871431 0x287c2db839f0eed 0x19c4486838f0dde) (w 0xcc2349c42d11d2 0x16c43b9836b0216 0xac3b586930ef2 0x142c18a410b8eaa)) (q (w 0xe3c37783310b26 0x19d4338890d0c9a 0x1dcc566854f05ea 0x16e42de87790eee) (w 0x1dac085876d0b66 0x154a015c7550056 0x1de43bb87730a9e 0x42e2d985b90b7a)))) (q (q (q (w 0x332285c8290add 0xf2c3bc4553806e 0x1ddc47488bb0b62 0xf2e2d885b70ef2) (w 0x1d540158ad10ee9 0xc4451989d28ce3 0x1a4e4db864d062a 0x3a421781c30cf1)) (q (w 0xffc16983171532 0x1dcc4ae85ad0eee 0x2fc02b8af9025a 0xbd4179877902ca) (w 0x1be43b582ed05de 0x1b3c57a821481d3 0x8c4306853d0c32 0xc441388a330382))) (q (q (w 0x28c401b80e9062a 0x26dc4b285ef019a 0x19c402180d10c9a 0x293c01587750eaa) (w 0x1dda068c02b0eea 0xac3ba887912c2 0x20a4400839d142a 0x1b1c362864d136e)) (q (w 0x21e456a853d0da2 0x3a63aa802b0eea 0x2bf4116844d15fd 0x9bc15281c105b2) (w 0x26dc3e988010622 0x1b4436386c50c9a 0x159417a853d10ee 0x3820e1c7130846)))))) (q (q (q (q (q (w 0xf5210ac55b07ea 0xfac20f8343064e 0xe1405884cf15fe 0x17140e180e3042a) (w 0x16242e080e90ed2 0x19c43b580d108a2 0x143aa802b0eea 0x28bc23a42718086)) (q (w 0xc4413782cf054a 0x19344db87d31002 0x21dc36886c70d8a 0x70c138876f0a7a) (w 0x17042e285650a0a 0x1dd4228858905ea 0x3a43b487550056 0x1544168860e84e3))) (q (q (w 0x13bc30f83110d4e 0x123c135826d02d2 0x1b14326887d0926 0x1ddc2a086d10d8e) (w 0xcac3b987710b5a 0x9c43bc83d515f2 0x2c40748769070a 0x1dd4338876b01a2)) (q (w 0x3463aa80430056 0x2bfc10a80e30385 0x3a626a8005083e 0x1094400891515fd) (w 0x2a3c29e87130d8a 0x171426a80e90ed2 0x112c1a182f50b82 0x10ac1f881650892)))) (q (q (q (w 0xac3ba804301a2 0x19c43b584510eaa 0x3a61168aec81a3 0x5a61f983eb0755) (w 0x596215839f02c9 0x4b20e1c80b1069 0xd0c05f82b500c6 0x43c231841901c2)) (q (w 0x43e002843b07d6 0x130c1a184d91609 0x3d41e98587064e 0x1c4c07080bf055e) (w 0x43c002843b042a 0xfcc1398712821f 0x1a4a087c0bf021e 0x1de417a8337018e))) (q (q (w 0x20a432c85af0732 0x14f436886c70d9e 0x8561eb876915aa 0x1dac08780e30aca) (w 0x10c01587750ce2 0x9ae068876d0eaa 0x9b617a8a110629 0x1b1432689b71002)) (q (w 0x2b5429e86d10d8e 0x1da41c2808284e3 0x1db42d7877904e2 0x9c6071876b0aca) (w 0x19c43b5810f04d6 0xac3ba80d10eda 0x1db421d87550086 0x43e338876b01a2))))) (q (q (q (q (w 0x10ec1c283d70105 0x85e10b81ba84d7 0x15c03b807d0096 0xcdc01980370df2) (w 0x1964518872b1612 0xa96099853d0d9e 0x1da4302871301ae 0x14f4363882904d6)) (q (w 0x43c3bb8ad10ed6 0x1d54021802b0eea 0x2a92015c0d10eda 0x1daa021c3f9082e) (w 0x1d543bb8ad1042a 0x2c409440d181c6 0xdc18880cd05da 0xa9400380450df2))) (q (q (w 0xafc16d816513ea 0x200409981030202 0x1b44362864d12ca 0x344568853d0ed6) (w 0x2b9a068c7550056 0x20a40688091014e 0x14f456a86c70e82 0x3463aa8af30ed2)) (q (w 0x34436388290085 0x3d41f040d18a7a 0x14dc068871315e6 0xd44f740d18eaa) (w 0x4d438986f9012a 0xeaa07ac7690266 0x1b441c289651452 0xdc568853d0ed6)))) (q (q (q (w 0x4063b481350df2 0x1ddc3bc854f0385 0x11b421585bb0b6a 0x43c5778b08821f) (w 0x70e0998712821f 0x1b1c4148399012a 0x344087853d042b 0x1d5408781010eaa)) (q (w 0x298c31d410181a2 0xeaa087c7710e56 0x12ec087426b8712 0x10c0b6410f895a) (w 0x153c41487e90ae6 0x14f43bb87790d8e 0x4041fc85bb0b6a 0xa960ed84e28203))) (q (q (w 0x40a15ac46f090d 0x854389841d05ca 0xac43d853f012a 0x1da41bf86ca859f) (w 0xb3e3aa80d1059e 0x123c3ed83250ee1 0x15d444685070ef2 0x105c1a1871305a6)) (q (w 0xeac04583f90812 0x59423642d9870a 0x1da4552821507f2 0x1964584833105b2) (w 0x20a43f4887d1002 0x1b1c36286cf0ed6 0xb3c3bb853f15a2 0x4043b980d10eaa))))))) (q (q (q (q (q (q (w 0x32405882728203 0x1f74566876b070a 0x150436886c512ca 0x85604880a70e26) (w 0x24410a887b0ed1 0x1d02080c7550202 0x856080876915aa 0x1b2c56e82710ff9)) (q (w 0x2b343b583850876 0x1b143ee841708a2 0x1d5406882150a7a 0x1ddc2e78b0284e3) (w 0x14f4367865904e2 0x4043a0875501a2 0x3460998215082e 0x856219855d07ed))) (q (q (w 0x344389822d100d 0x1d0429e86d10baa 0x2012068c7550202 0x153c496410185ae) (w 0x1ddc4b1877284e3 0x16cc2dc85bd0ef2 0x1d54068877504e7 0x82c1078aa6859f)) (q (w 0x106c099846c85b3 0x2641c2854285df 0xdfe1fc84010ed2 0x9d41bf80b30ed5) (w 0x12bc2528163078e 0x1dc4273876f08de 0x1fa43f985930ffe 0x190c32288010fc6)))) (q (q (q (w 0xbbc38982d30622 0x1ddc3b982f50a9e 0x16cc2dc85bd0ef2 0x1dd4167874101de) (w 0x1dc2077c75501a2 0x138a13ac4b30c76 0x185c3b942cf83b2 0x5f21bfc7770a9e)) (q (w 0x4743b9417d895e 0x1d0417a837f0ee2 0x16f42d9877904e6 0x3443ba85b90eaa) (w 0x22c407a846c823b 0x604192834307d2 0x1cac043846f0242 0x1dcc0be854b052e))) (q (q (w 0x1d0417a837f0ee2 0x4743b585bd04e6 0x16cc3bc85b90ff6 0x1d5407780d10eea) (w 0xe7e169870881eb 0x102420587690e26 0xd0c1c580f507ee 0x1dac0908181064a)) (q (w 0x1cac043846f023a 0x1dc40be854b052e 0x1d0417a87fb06fe 0x9cc3bc87770ee6) (w 0x3bc2d985b90b7a 0x3443ba802b0eaa 0x1da41df8712810f 0x3be1fc84090816))))) (q (q (q (q (w 0xc3c07ac20f0ee5 0x40c57282bf0b7a 0x181404887130266 0x1dd401587550732) (w 0x20a432d864d01a2 0x21c1b483330ca6 0x14c3bc411d8076 0x1da41c382150a86)) (q (w 0x1d541998659023a 0x3bc06887750056 0x14e04383690076 0xcca077c38b0105) (w 0x3bc3b58acd0fbe 0xda43aa803b00a6 0x19441984053810e 0x1dc43188a18823b))) (q (q (w 0x21f40c9863b02c6 0x194c328860b0fa6 0x84401c83350cb6 0xddc1ab87730df2) (w 0x15941b4834306ea 0x3443ba808700a6 0x3443ba8adf0eaa 0x14c1ac87f880a7)) (q (w 0x16f43ba4053810e 0x152a0bec0d10243 0xdfc14b8771096e 0x9cc3bc8ae50e82) (w 0x1d540be85b30b72 0x14c39580d10eea 0x5f64fb869e80a7 0x191a0c0c4e9091e)))) (q (q (q (w 0x2acc34a4211917e 0x2b94109810b0ee2 0xdf43b986f90b72 0x14c1a2837b068e) (w 0x3443ba8755010e 0x19342d98ada80a7 0xf6c3b58acd0cea 0x42e2de8772810f)) (q (w 0x4cc08182bf010d 0x1c4c1cc80430122 0x20a401587770c0a 0xf6c3b58acd0cda) (w 0x14c1ee87690eaa 0x1dd42dc80d10eea 0x5f431d404381a2 0x474589875480a7))) (q (q (w 0x21e021876d06d6 0x1da2068c20f0a25 0x22ba08ec3d91352 0xf3c0418a9715ba) (w 0x37421583f902fb 0x1da44d9838508ae 0x14142b285c31352 0x1db4043876b023a)) (q (w 0x10c3b6836b0086 0x81416c8898810f 0x164c52f85130a4a 0x11d206ec75505ea) (w 0x2af43b7885f0a12 0x196435b80dd09ce 0x196c4db86511002 0x1dc419886530fa6)))))) (q (q (q (q (q (w 0x10c3b6836b0302 0x1ddc2d587790eaa 0xf2c3b94087810e 0x1d54021876d010e) (w 0x47646b856e81bb 0xa641bc84810ed1 0x1ddc06e876b0e82 0x1d5404387730b6e)) (q (w 0x299c2ed809a842b 0xc4418a80cf05a6 0x26e3268965148e 0x18ec2c9815d0ee1) (w 0x153c17a86a10de2 0x16c43bc85b70eee 0x1db40c282151512 0x21c3b980dd0086))) (q (q (w 0x18ec2bd415d8eaa 0x183c43e88010d4e 0x268416882010cbe 0x26c5238311062a) (w 0x854121815d0c9a 0x1ddc3bc82f50a9e 0x21c3b985b70b62 0xec0c280430eda)) (q (w 0x13c13a409b8eaa 0x1dcc3aa803b0136 0xb3444d404f810e 0x1d0417a854f045a) (w 0x16c414b87770ef2 0x1dac3aa84810b6e 0x13c39584bf01ba 0x33a04dc0870ee6)))) (q (q (q (w 0x2a4c3348965012e 0x10c3b6809b0ed2 0x1aea06ec0870ee6 0x153c18880cf11ea) (w 0x16c43bb877905ea 0x3743a082970b6e 0x2594326865f0eaa 0x26c3b48a930cd2)) (q (w 0x21c3b9804f0e56 0x6ba06ec0430eda 0x1a4425f829701e6 0x8840198a930cca) (w 0x20aa0aec0370df2 0x6a40b18899059a 0x8b442187d90276 0x1be4110815d0e82))) (q (q (w 0x175406e8033006e 0x1da45498669136e 0x13c39584bf0136 0x1db43aa80870ee6) (w 0x2b543ba404f8086 0x16b43bc4087809e 0x20041ce826d0137 0x1b1432689b71052)) (q (w 0x1ddc29e86d10d8e 0x10c3b6875510f2 0x21e043804f0eea 0x12ec06eca310e55) (w 0x15c40e284f682bb 0x1de401b85ad0eee 0xbcc13482f5019a 0x25943f48311062e))))) (q (q (q (q (w 0xafc36886c70c9a 0x149411886a30a7a 0x21c3b485050456 0x13c3ba87551462) (w 0x146418f848a842b 0xbb42d480670a2e 0x153c32687790622 0x14f435d86d10a9a)) (q (w 0x20041d9856502ca 0x1da4518872b029a 0x1d54021876d010e 0x1dda118c04f0eea) (w 0x1a8c15f823100d2 0x21c3b48215109a 0x13c3ba80430eda 0x9a615f86dc80d3))) (q (q (w 0x13da136c04f1545 0x2c4438982c304de 0x9a418883150382 0x1da4282875505ea) (w 0x14b40278775010e 0x2bec1fc83ed0136 0x10c3b68a3115fa 0x14b402787750eaa)) (q (w 0x257402280fe8137 0x15ac38983ed0df2 0x8c435d82bf05a6 0x19343e9809b0eee) (w 0x1a413686d10d8e 0x1f8c426802b042a 0x1db404387691002 0x13c3ba8ab10086)))) (q (q (q (w 0x1c11c89d880d3 0xe14015884d00d2 0x372015c0870ed2 0x1f4c027877501e6) (w 0x159403340698d8e 0x5042fa86a5099a 0x1dbc23a8479038e 0x141402780430eda)) (q (w 0x1b1c3e983b30486 0x124c3b84067830a 0x6a40b181790137 0x292401986f90442) (w 0x1d54033810f14aa 0x10c3b6804f0eea 0x1b3c32c887d0056 0x13c3ba80dd00d2))) (q (q (w 0x2ac402787750a7a 0x1d54578804f0eea 0x1c4a015c04f0eea 0x133c2aa8afb0846) (w 0x19342a687550aca 0x13dc0b180de80cf 0x7fc09d81bf034e 0xc5c12482ed05e6)) (q (w 0x153c2a881650622 0x43c0338777059a 0xa6c04387690a0a 0x2b443b580e90a9a) (w 0x200443e85d50c9a 0x8b429e86d10d8a 0x13c3ba802b0e82 0x69a033c1850eaa))))))))) (q (q (q (q (q (q (q (q (w 0x16a406f851902c6 0x7fc09d813f09ee 0x9243bc82ed05e6 0x15440b28311062e) (w 0x8b428282cd0a9e 0x1a60c2854d0eaa 0x1c4c2118afd15fd 0x1dbc03487770aaa)) (q (w 0xa6c043876900ce 0x2b443b580e90a9a 0x1b1c3e985d50c9a 0x1b44362880110fa) (w 0x1dd401587410a7a 0x1dd406e8755009e 0x10c3b68497009e 0xf32015c04f0eea))) (q (q (w 0xe2c4b44043865e 0x19e1c583ce809f 0x6aa034c2cb0621 0xc14147408782ee) (w 0xa3a079c53301bf 0x8ac147410f90a2 0xbb42c6861f0283 0xbc19741658056)) (q (w 0x70620a83a882f3 0xbf210ac1770515 0x74c0ad42318fba 0x9b622883e284d3) (w 0xac0b181770135 0x139c2c585268137 0x201c389426f8856 0xcb4014812d0266)))) (q (q (q (w 0x12c425284a706c2 0x187c137848f0ee2 0xa3c115852d0a62 0x9be04d842b0056) (w 0x5ac1b9865d0bf9 0xcdc50684eb006e 0x99c24784930662 0x1964362887d0056)) (q (w 0x134c40f42738d9e 0x12c425284a7090a 0x52c139877108de 0xc0417d87790376) (w 0x1cac04d826f060a 0xac136876d1462 0x1b442ea86c70a6e 0xee405883b510fa))) (q (q (w 0x1dac29e86c50fba 0x6a425a87728137 0xac0bb81ff0a1a 0x9142b4861e84db) (w 0x9b443983170e26 0x11e423a80330276 0x2b543b48331066e 0x1b3c32c86d10c9a)) (q (w 0x1b1c3e983490e56 0xaa418842458a7a 0x183c160822f0c3e 0x79c09f816b0bee) (w 0x1dc4249848f08f2 0x26c3b78349048a 0x1b1432687d310fa 0x99c29e86d10d8e))))) (q (q (q (q (w 0x27743bc409b8056 0x10ac015854d0b16 0xa8c309424589ce 0xac13382a70622) (w 0xc540b282f884df 0x17ec31e816b040e 0x9bc0d886210466 0x79c0b1802b04ce)) (q (w 0x123c24982450c3e 0x21f41dc83b50162 0x1b1c362864d0fba 0x26c3b5853d0da2) (w 0xa2c14880dc82cb 0xac04d8741046a 0x5dc06e409b8162 0x5943b8802b0136))) (q (q (w 0x97a04dc76b1126 0x158408341658522 0xc6412881bb0686 0xac24284830296) (w 0x6ec48483428363 0x13d40d884d309a2 0x229c25283250656 0x5dc25a838508de)) (q (w 0x88430d41b18056 0xdc3e986f908f2 0x14f452a86c70066 0x12d40bb81b10ede) (w 0x6c6518872b0056 0x1334119c5650b81 0x14dc23a8479038e 0x148c57e85c0848b)))) (q (q (q (w 0x1624122876f02ba 0x17fc32786ab09de 0x79c1b4816b0bee 0x124c198822109ce) (w 0x21f432c86f9091e 0x1b1436780370fa6 0x1dc42a08a550d8e 0x28c43b9872b0362)) (q (w 0x99c1eb876d15f2 0x26e04d85370056 0x576148814f11cd 0x2b543a081b181ba) (w 0x20a41cc80910056 0x26c3b4853d0d8e 0x8d41728262848b 0x9bc2b342738056))) (q (q (w 0x4ec0f382730eee 0x11d423c848f038e 0x1d04122876f0926 0x1f4c368864d15aa) (w 0x24455286c510fa 0x20a41cc80950e26 0x26c3b4853d0d8e 0xcc1368316848b)) (q (w 0xcc45188a550e56 0x4ec13987770ada 0x2b543a0847908ea 0x19643e986d10c9a) (w 0x1c4c0488aa50d9e 0x1b1c4148399012a 0x1dc404d87690a7a 0x6c43b74245848a)))))) (q (q (q (q (q (w 0x20a41cc8091048a 0x2b5429e87410d8e 0x26e015809b0ed2 0x26aa0d8c2cd0621) (w 0x6ec4a389d105fe 0xf3c19589ea848b 0x7bc280426d87a6 0x124c0c4833684df)) (q (w 0xfec2a787ec8313 0x124c0f3816a84e7 0x11bc35f4275891e 0xa4c05382608537) (w 0xb7c53c42a3846a 0x28447e42a78376 0x2c0d242a98712 0xe2c0ab42c3802e))) (q (q (w 0x52410d81a882af 0x137424442d9807e 0xa6e258829a85e7 0xbe60fd836709fd) (w 0x32217ec42d076d 0xb4c46e43339472 0xadc4a1433587fe 0xdce53a80c886b3)) (q (w 0x11da161c1cd0585 0xb4c36e4375898a 0x53400581aa86f3 0xdfe058833286f7) (w 0x33a1cec17b1071 0x56419043bf806a 0xf2e0aa821e878f 0xfe426182bf0b0d)))) (q (q (q (w 0xdc422c85150d0e 0x25c424f43eb8426 0xfc61b5851287db 0x10262a7842d0b21) (w 0xcb21cbc3fb072d 0x1096252841986c2 0x152a217c4f1108d 0x76c2704433852a)) (q (w 0xf7c219444d86a6 0x125e29583ae88c7 0x20f2266c42d08a9 0x12cc21744d58476) (w 0x153c3718572885f 0x14564df83148a27 0x14664b8862b0491 0xf5e1c283d70d95))) (q (q (w 0x2532152c3530549 0xe143fa45278526 0x15462ab86c28a87 0x89e11381b50451) (w 0x422114c3891505 0x99c015444d889a 0x158642d824e8aab 0x11e22b3c4710a69)) (q (w 0x21f41c786910312 0x6261ca865f0cca 0x24aa2b4c7d50191 0x14d22b5c36b098a) (w 0x6fc0a2456d8aae 0x15ee2cc8534828b 0x12aa2c5c4fb0b51 0x10e41ea458d8cae))))) (q (q (q (q (w 0x17063e9867a8b23 0xc3a0b2c23502c9 0x173e17a822d135e 0xd0a093c135024d) (w 0xeba2edc37d06ee 0x12f421945f58a5e 0x1e1c2db87828bf7 0x181641782488bfb)) (q (w 0x1292309c7ef0515 0x185e23781770962 0x1eda281c5030a45 0x17e40b5452386d6) (w 0x1a441a4416b8c22 0x6b400681a68bf3 0x25c04987148c33 0x18860d98a6a8c37))) (q (q (w 0x246231dc2911379 0xa54146828902e2 0x193e43585a88c7b 0xcb232bc1630955) (w 0xe8429a465d8046 0x14fc4fd81928743 0x19c62a787f28ccb 0x10e04c83850085)) (q (w 0x120a332c03b0cc9 0x199233cc4851326 0xf6c196466582c6 0x1a4e43f83ce8d23) (w 0xf0a34ac235050d 0x2c414743c385a6 0x17cc308469f85da 0xfc441886b88be7)))) (q (q (q (w 0x30443f83d487e3 0x1a8601d81948c23 0xc5a351c2ed14b9 0x153c2b84247848e) (w 0x19f443e848e8d4b 0x10b4274836b08ae 0x1ade414893c8d4f 0x102235dc3f91275)) (q (w 0x1fca204c42d117a 0x1bb43ff850f0616 0x21f434e87e90d5a 0x153c27484c50d32) (w 0x145632485148617 0x25aa34eca77062d 0xc2c50646558caa 0x1b9648986708d87))) (q (q (w 0x4b4376c029065d 0x8bc12446f187a6 0x8f405b806a8e13 0x83c187406b8712) (w 0x1cfe016832c8e53 0x1d2313c54f0c4d 0xbb41884755823e 0x1f3e2748aca8f9b)) (q (w 0x18523eac0c11139 0x66230ac2f705e2 0x58c24a4199814a 0x1f8e43a830e8fbf) (w 0x61e187818711ed 0x7960f281e90921 0x22da0f4c00f0641 0x132c2b847e585a6))))))) (q (q (q (q (q (q (w 0x1fb60638a548997 0x5160c881450325 0x26123f9c8270ea5 0x1fd629f86d112ca) (w 0x14fc3fbc8cb0d89 0x132e16884ca8ff3 0x1c223ffc17f094d 0x16142444709858e)) (q (w 0x4e00982688b0b 0x193a134c4db02b5 0xdac54d480591a2 0x52c2698484900f) (w 0x1494124480b8976 0xad625882b48493 0x1d32402c5571009 0x25c3a44815812e))) (q (q (w 0x162e183858a8e93 0x59409c8805119d 0x27444274805846a 0x209a417c30310d6) (w 0x35c0dd48318162 0xb7c08481030096 0x20e60a7863a81af 0xbee18082fb0375)) (q (w 0x214231dc1470c75 0x1114104483d83fe 0x111611a82148413 0x224a421c2bd0375) (w 0x20a41cc87ed8fda 0x185a427c5390d8e 0xc3a428c29b103e 0x132430a85930a12)))) (q (q (q (w 0x13262a782cd0ae2 0x129440f830115d5 0x27440b245098d7e 0x1b0611a86c090b7) (w 0x4e44e882fb14b1 0x1f2a42fc23504be 0x2744132814705f6 0x21ce4af8ab71266)) (q (w 0x58c0bb87e10e95 0x4cc43987408e97 0x129a447c0910856 0x1c82212c4b7084a) (w 0x53455b4891812a 0x23e444889c31206 0x223e4278091111e 0x1d1c42f80950e31))) (q (q (w 0x223e2168091111e 0x21cc3a785b30ea5 0x5c442d48738266 0x8d43df882f050e) (w 0xc0c05a87ac905f 0x5c40f882870162 0x270c12f813b13a2 0x213c11a815d105e)) (q (w 0x20be4278872816b 0x13fa42dc4bd0a95 0x14d42d483910682 0x122c152801c90e7) (w 0xa1c058874a803b 0xa963a983050fe6 0x2c449d8ac10cf9 0x84c1b889e08e97))))) (q (q (q (q (w 0xbe41a088d30dea 0x2094434817709fe 0x16c4273874d0e96 0xfec152852d0b52) (w 0x1d1c18285ab0ea2 0x20bc42f874f0ea6 0x1c92152c42b109e 0x24444394371812a)) (q (w 0x16c4468817708e2 0x24dc435864f0d82 0x4e41b88551100a 0xe4c11a815d1122) (w 0x10ac048884f0766 0x24444782a511f2 0x1b064278774854b 0x238a3a5c09110bd))) (q (q (w 0x5342b283830a4e 0x1fce48182351386 0x1fcc2dc84790f55 0x1d2c4e1813b02ba) (w 0x2c41db866d0fa6 0x1c623f9c0911206 0x20164a0840107f6 0x21a639189b90f41)) (q (w 0x5c4439c301050d 0x1fcc4028869119e 0x1f743f4867d0e96 0xafc05883b70cda) (w 0x8d4360825f1206 0xa963a082a50122 0xede1da88211419 0x11c429a8089000d)))) (q (q (q (w 0x149c14381770e97 0xdc42a8893710d6 0x22444e18139029a 0x213c11a815d016a) (w 0x10fc41740b58122 0x276a1b8c7530122 0x152c3a884bf07f6 0xecc1c983df0b56)) (q (w 0x1d3c3a983710e8e 0x23e442782a5016a 0x18ea05ac2a5016a 0xa9618082fb13a2) (w 0x67e4dc83fd033d 0xce21b8c54f0785 0xfec4074339806e 0x2740518ab48787))) (q (q (w 0xa94086463b90be 0xbea152c6c10c76 0x1d2a31dc2350272 0x1d2e0b8817711be) (w 0x53431d8527050e 0x8d40ae89c304be 0xb0c17d463b8d82 0x2c43f042c3850a)) (q (w 0x1ee23f9c3710e3a 0x67c3d0870f0b7a 0x233c3f987230f66 0xa1c0b1817102ee) (w 0x20405686810586 0x8d405a83930c76 0x67e05882a50d82 0x13a433886290929)))))) (q (q (q (q (q (w 0x1c642de871f092b 0x1ddc1b8871d0786 0x21446a85348787 0x20e4056814708e2) (w 0xf0c46786810fce 0xa2c17681631206 0x67c222810d03e2 0x1b0411a80b50726)) (q (w 0x218c3d6419f854a 0x57414383c390d6 0x270c09d82350272 0x8d412f815d0e96) (w 0x149a31dc9c3029a 0x4e409d863b0786 0xf0e11a815d1386 0xb0e04082c30159))) (q (q (w 0xa1c1618681000d 0x1dc2161c081046a 0x5dc0b180b10fc2 0x67c05a83c30586) (w 0xb0e1c986c1054a 0xf0c16180810d2d 0xa9436080b50726 0x233c1c142c3833e)) (q (w 0x78c0d943c384be 0x288406985eb0922 0x1b8418980e70ae6 0x21c432685ef10fa) (w 0x10042e686690cbe 0xbb439287c10f6a 0x233c0dd8305037a 0x58c22282bf055a)))) (q (q (q (w 0x8d408681f10516 0x6ec1ac800681a7 0x1f9c41c814708e2 0x5d41e180d30d02) (w 0x111408681f10516 0x1b04152819f0586 0x3fa05ac235016a 0x19740d6405180a2)) (q (w 0x207c1b081bb043a 0x12dc3f786bf03f2 0xa2c11d8531051a 0x2d605a874081a7) (w 0x1732073c6611419 0x87a0cfc3fd0d6e 0xa443a741bd8296 0x2d642780b5052a))) (q (q (w 0xaa0f1c4f50949 0xf450940b5816a 0xb0e1a58320854b 0x19c2189c98b0ae5) (w 0x12121a5c6d91002 0x1ae21acc487134e 0x644d343c38c9a 0x1f4227ac487090a)) (q (w 0x8dc41f45eb85ee 0xa9211bc25f04ca 0x106c1a142a58436 0x21641ca441b8816) (w 0x84c44380cc872b 0xb8413145ef806e 0x197619d80cc8c77 0xd0a32fc321118d))))) (q (q (q (q (w 0x25c05a466189f2 0x131404b8ac28d2f 0x1ddc05a810b0d6f 0x5dc069410b8d82) (w 0x42e085876e8d73 0xbe609682f90b51 0xee23a5c1770849 0xee605880b50c46)) (q (w 0x130c1cc89730ce5 0x1f341444623890a 0x188c32285310f9b 0x142e166854f0a16) (w 0x142c0a582fb0c79 0x1a5c05a8295097a 0xee401585b30ef2 0x42e3bb86c10216))) (q (q (w 0x85414685a10fdd 0x194c19843b982ee 0x2714085876c8a17 0x206c003410b816a) (w 0x18f625b83b88c47 0x2622085c10b0eed 0xc04147469785fe 0x1fce0bb88510fc3)) (q (w 0x2a823a5c0bd0e95 0x13641a146298c52 0x86c10b48058b0e 0x203e19684aa842f) (w 0x14c411d81e30375 0x42a410c2fb051e 0x1de2417c6c10542 0x42c2d5883f885a)))) (q (q (q (w 0x1ae2428c82f0d82 0x8fc36046b9852a 0x20bc42889f30216 0x39c2b7410b816a) (w 0x8fe01c860681cf 0xa32303c13d10c5 0x7ec455482f83ea 0x120c134848690a3)) (q (w 0x216627d84a484d3 0x20220f7c1ef0739 0x20260968125086a 0x217e147817b112d) (w 0x1fbc0dd8851094d 0x161a428c23b04ee 0x210412744e189c2 0x6ec0ce88589083))) (q (q (w 0x217e17d885e90b3 0x6ea431c4110499 0x20dc20844d589aa 0x19e40e584848823) (w 0x205e17f881690d3 0x6ea303c0970c0d 0x221e294855b14d2 0x1902357c6af08ed)) (q (w 0x14c4428488f85f6 0x294a428c88f05f6 0xbec26a4035806a 0x203226ac58709b6) (w 0x3aa406c36b0076 0x20343d34897812e 0x1f860bd87e0901b 0x1a72134c32104d1)))))))) (q (q (q (q (q (q (w 0x2266107869d8076 0x1caa44dc163093d 0x34244ec741023a 0x13ec1ce46558caa) (w 0x22ae27c89dc914f 0xa9e17d8a4b054d 0xe42208c4111271 0xaf4046c08d07e6)) (q (w 0x92a15ec23b120e 0xc3611682f5061a 0x19403081fb101d 0x196148844480c3) (w 0x10a1f9c1c5145d 0xa5431e404387b2 0x1860f98060888b 0x1352152c1310549))) (q (q (w 0x5fc56444d585be 0x203e40d8aba8c7b 0x22ca458c03b14a5 0x16e43d148b38076) (w 0x1cf42db87bb01d6 0x55417d48b78b56 0x1a7615f869c9173 0x121435989910949)) (q (w 0x113c09d85e502c6 0x12bc23788b1019e 0x1cc2227c20f0076 0x1cc4216836b13e2) (w 0x25fc2dc85b70e6e 0x22ee17d82869163 0x22da45ec5b90e61 0x6f40dd48b19162)))) (q (q (q (w 0x6f626a85290ab6 0x33a085c10b1161 0x5dc28444d5806e 0x22c6296828e8a13) (w 0x1cfa085c10b0d81 0x58c08746c186c2 0x200442b8862821f 0xc42431c6430c8a)) (q (w 0x25438944118822 0xac149809110ce 0x22763ba810b113a 0x11bc25784f9108d) (w 0x232e04a870c916f 0x42c04b80b51139 0x6b411d8216816b 0x233c11b410b850e))) (q (q (w 0x2d642780b4842f 0xfca11bc5310511 0x1f4c127867b0582 0x294c2f0820110ae) (w 0x19ee01d813d019e 0x227639e87ad0ea6 0x22740ee87f1019d 0x7762b285050b5a)) (q (w 0x7742db85bb0f3d 0x1fc6058856883bb 0x1854431c8630629 0x4f416082c914ce) (w 0x24841658404913b 0x1dcc437889d0cee 0x101621680b50aca 0x227601d813d14a5))))) (q (q (q (q (w 0x1eec3d688d3841e 0x10b4202880c91af 0x203633d87a6880b 0x83c2d5889d0f51) (w 0x159420288d7101a 0x3ac39344058e56 0x10160ee84050e9a 0x20363db85b90f39)) (q (w 0x1ea444ec5b90f31 0x235c469880c91af 0x22f645e873891a7 0x234c3a785b90e8d) (w 0x7760ee8405117a 0x26fc12685071089 0x182c42b85c11002 0x101609e86030c02))) (q (q (w 0x17dc202816f122d 0xbdc0d9860f0c7e 0x21bc16082c910c6 0x5be216820f027a) (w 0x6ce2db80eb0ee5 0x6cc2db844f1019 0xddc23641b383ba 0x1cac0d9877483bb)) (q (w 0x27c1c488528367 0x115c3e380c8880b 0x141e00b83b0889f 0x1e222e0c31f0bba) (w 0x16a22fbc7830b5a 0x10ac455460189f2 0x20b426684550e4a 0x183e1a1853d0d9e)))) (q (q (q (w 0xbb418280690ea5 0x6ce3fa81b280d3 0x1caa057c2ed015d 0x5ec0dd41b38366) (w 0x211617b88768c7f 0x218e2dd85ad0f45 0x36408c85db00ed 0x10f402f812c8233)) (q (w 0x136418c848890df 0x2b7405583aa917b 0x15641c3810711a7 0x1e1425b846291b7) (w 0x502231c0b50766 0x1114069414185da 0xc4246fc177052a 0x237c3e1824b0282))) (q (q (w 0x1efa0a0c1770c9a 0x10b446f83431156 0x50434484550856 0xecc05885790b02) (w 0x50620f840d07f2 0x1f0e2b2893b1055 0x1a63df80690c01 0x15e43e187210686)) (q (w 0x1a2422a842b085a 0x3242f389650c96 0x108c206841f0282 0x7540b0414187f2) (w 0xbea300c1a70c32 0x161c1438601039e 0x1d2c294853108de 0xecc25b829511be)))))) (q (q (q (q (w 0x278c330460182ee 0x135c2e282090b52 0x814310420989be 0x18043ba4205837e) (w 0x5060d984630282 0x37c17684110f7d 0x92c11587f1051e 0x180613781a88823)) (q (w 0xab40f6c1ed0375 0x1d2c0e68531050e 0x12dc14a88df034e 0x8141b9466182ee) (w 0x37c3db80b10ba2 0x8bc21687bf0b5a 0x5dc12584110456 0x93c09d8661049e))) (q (q (w 0x6cc1d98141057e 0xecc4d288de8283 0x10ac2168068840b 0x15e44ff84550e42) (w 0x1efa034c3f90846 0x16b4291441191f6 0x236a208c4570822 0x82426f834307c6)) (q (w 0xb9c1f188d28413 0x6ec27c82090b0e 0x14c4299823b047a 0xc1406f858b0b52) (w 0x10ac21687bf0aae 0x32405880690822 0x179c4168645040a 0x504312862d10ae)))) (q (w 0x6cc23181770766 0x2adc16c82fa80d3 0xa1c17685ef0dfe 0x34c3a580b10a62) (w 0x16dc14a85ab101a 0xecc034879f096e 0x34c1b302ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(9,98967322140813),(14,5111761501465224958596606862622853),(21,182),(26,216195324518236177),(33,9187514498681872752846),(36,1121523314164293729),(39,120411020517526),(40,56825896815999337094086789),(41,56630217990185),(48,1040455773099253903),(50,1040432131384615062),(51,999919528296767638),(52,42041521157968860613916908859066589204),(53,117110270566547),(54,1121523314164293758),(55,233653804998664),(56,69825498636343),(57,959367336481177747),(65,999917878962176135),(67,70126220762173494038659208),(69,972894631594926228),(70,117661972979867),(76,1121518367436087431),(77,1777785),(87,828762946816958515),(90,16979255381),(104,1657386792661942313),(105,5152348603290450525030832210755734),(107,76472675441732034132869265),(110,1376377),(111,1148518522240155798),(114,9408965499558397796542),(115,572019281995931701),(116,67078329917493),(117,62128916865044),(118,2941225),(119,999919528296767623),(121,1148533915738488982),(122,16106528809),(125,21542125576),(128,1387177408264028189),(131,1126024165952250003),(133,574461608994074213215789785224),(134,1121500773102297238),(135,11806740463772523429927),(138,8228238735114278961292),(140,557121380504181488981495611528),(142,5704687657),(144,16175079544),(147,8302034716959037333646),(156,828761849185280148),(162,89471284000410158097547272),(171,1148538315999994054),(174,1031424932129874068),(175,68915560935102388437680265),(178,846777347407683732),(180,986407079945396372),(181,2140065532221906550823),(182,10470006845),(183,21103786597941049091328881745033764884),(185,279256165802983460),(188,126457663250599),(190,75263823616290072873836754),(192,69826572509264),(195,792375319181330021054232731685),(196,463926293131075625),(197,9371909852130196578344),(198,11843025890646184722440),(203,1080987062314016806),(204,8449599696438547423365),(205,138004615635100),(206,1040433780048076967),(207,4612194978517299208212),(216,175930249560117),(217,9335092931778277203988),(222,626467786025539745885078233245),(224,9335065929974743187652),(225,15100813340),(238,68010268698602297288294545),(239,196819493986351),(241,8892375605650314879142),(242,196819494101039),(244,116561924366473),(245,17114800240),(246,105015844151468),(247,8560329707621518287023),(248,828762948898250902),(251,7047444454062500708488),(264,2695489),(266,8523224525002509721750),(267,9334881263145949929620),(271,9335097462319832473764),(273,14020088513050473963612),(275,131953274978448),(276,1026939476591943827),(280,27717197911),(281,139654621560957),(283,1022421581367271574),(287,180327490592785),(288,1396185707164639254),(290,1148517422460141725),(291,1441181021038223381),(292,1387176309222187044),(296,108312969494662),(297,5838651412),(298,124258908332187),(308,5132024103121443089840328007811204),(309,990910679572709523),(310,8523395679932774531204),(311,1144046262788145329),(312,572025878327255093),(313,4686036004055785652309),(314,1612450301720576040),(333,1040457421293019305),(336,16980582496),(337,9187437916045448609949),(338,779215654804922503),(339,5132034007245998791142273891672214),(340,959366236768223379),(341,3449173),(345,1148536114828992690),(346,1040457421158686884),(348,846777896961998900),(349,14966907031),(350,619038331847659695132846284983),(353,121510263562372),(359,1135039063399170237),(364,8560068465856640852101),(367,139100905914525),(372,77077802650513628523192454),(375,8302034751047790600349),(377,8449626711987856973988),(380,631424986754742959875395158166),(381,12819292332),(382,1540300898059345942),(388,175925887311889),(389,13245334270803194994789),(390,4685743240939995267092),(393,563017029805318204),(409,8120352788),(410,563017030140936221),(412,68727060865041),(413,18858246152),(420,195719848173609),(421,14056991010046415265854),(428,8560320698774942154884),(429,1144046262788169902),(430,8191295734861366821014),(440,572025877857280020),(441,34088887173140),(442,1603350194404761636),(444,68727597416477),(445,70124486754712069675851909),(447,10134429716),(449,76169374120719644240347284),(455,3481929),(458,59380406648917),(459,1531292599292960788),(461,16980582526),(462,8781695141208258961583),(463,69827377668125),(464,9224389969681868800149),(475,572019281996005463),(476,77077581330115492394115222),(478,138553766846544),(479,153934379515921),(481,3023169),(483,8449563661043385147557),(485,9335097462319832539309),(491,1139534415213011092),(499,68727597834341),(501,911230263721344437425042890769),(502,233649442463782),(504,508967237542461488),(505,4575296993365510725678),(514,1139529467276009619),(516,572025879535558743),(524,131406002446470),(525,123709890871453),(530,75264155684703894810968198),(531,1121520016703504534),(535,1148554810352263394),(537,1121523865061089449),(546,9408961000904961892502),(550,594282856124500891624589729940),(551,436900846270332948),(553,28186214448),(573,4686036006804832878628),(576,1121523864994226360),(586,4686036006804967112742),(587,1130524467044843668),(591,162730942472230),(612,1000371018179327176932072497205),(613,1711436586065633325),(614,1585336894333091927),(618,18790645777),(624,626473226597592430477972045996),(626,819740899793092629),(630,1837530228068237358),(634,8560320698774942154901),(635,33852062992223840661471248),(641,5152328797761643523430703074508974),(643,8117540287062857785477),(644,42207857218949957399025034942892736662),(645,3407952),(649,1945624866401779772),(650,130579631929373738161274928),(652,1337602078235050020),(654,140204443664496),(656,118207634522244),(659,1121500773102297223),(673,1121518367436087446),(680,9408969982265559056532),(681,18790662161),(682,55),(688,1535760461839237140),(691,1126026365982359730),(692,51682885156884),(693,4612194980717128286268),(694,1148557008368713906),(695,22817710133),(701,1148549311787319474),(706,76473007717346079250292900),(709,1148555359436914863),(710,77077544414117043620905126),(712,9408852905719624155286),(714,1148536114828992693),(717,68010194893611054185111712),(736,70126147164368727669645445),(740,19931512840),(741,224854020571180),(742,1531292598487195668),(743,4685743240939995267094),(744,32988570238996),(745,69825498636329),(746,3547445),(747,153934379532308),(748,1017933926738911410),(749,123709689569425),(750,8560320698775009263749),(753,972895731307806868),(755,3514649),(756,175930249445405),(757,1720444885033271343),(758,139100905914420),(761,161082346160172),(762,1022438075987951764),(763,1139527262413914196),(764,233652999331881),(765,1121522215793647785),(766,1121512863770214484),(767,3350823),(768,5152326322788259209273290939203720),(770,1445688469291941924),(771,55531041890345),(772,1121528812594511956),(773,3547433),(774,213858904293420),(775,340320752801387181355409468942462952857628),(776,8191322751510926254246),(777,71939646596753318401589398),(778,222109872152620),(779,1071983720276615337),(780,8560118009301034123397),(781,116558701961237),(782,8560081976655523119113),(783,27985395762),(784,4648863265240792809516),(785,7342632904285098229892),(787,14093884498193834369118),(788,13245334264205454065726),(791,62128917225501),(792,1121523316177813670),(793,66497856833787026402869393),(794,3137847),(795,626453277144609765429198618758),(796,14966202465),(797,6678523090535292575892),(798,1040432681274720391),(799,1040433780786299047),(800,8523251547150365327510),(806,3547457),(807,9408965508355497320620),(810,62129789599785),(811,1071983720075411495),(812,3514697),(814,5368889352),(815,623994323909329235074583462020),(816,75264155630646956326723748),(817,25569362021),(818,91817341485097),(819,623979512796944334466520883333),(821,9408852906269715513494),(823,18790817814),(824,14093884498193834369086),(825,1711436586065690677),(827,3318109),(828,71335183677961894102401192),(829,4575296988967128604692),(832,1121499673590669445),(834,1013430327178879174),(835,8120664112),(838,972895730301067411),(839,3449189),(840,9187491977934352736390),(841,67103352950426848959185046),(842,855785096552554662),(843,9408839379524223475862),(845,2941249),(846,103907070386196),(847,824256599484260375),(848,162730942472228),(849,828762947890700311),(850,1711437685778645052),(851,572019281996030039),(852,229255422976036),(855,4169459615997775708196),(857,3481969),(858,1121523316177961144),(859,563012082606972981),(860,76775977064526833899610262),(861,193528878473313),(862,563012082606710825),(863,8560329705973257527465),(864,131406002446487),(865,572025879736934501),(868,3121529),(869,9335065929974743187604),(873,544968543817842708),(874,2924585),(875,9408668240540568223894),(877,968374535333134468),(878,8120680508),(882,38388006967746290587762736),(883,25569378407),(885,56630687752233),(886,126457663250575),(888,569519521424225365397653946518),(900,1387177408666705956),(903,4685981958110806589462),(916,1441214007326769193),(927,117661570228375),(932,1026919677798555669),(933,75264155684703895750516887),(938,57732701861173651116753032),(994,10920927384338228887560),(995,2892057),(996,828761848849604741),(997,855785096552554646),(998,11806744970122809753660),(999,4686036011203685048382),(1000,1720444885033271358),(1001,3416421),(1002,1013431976379195575),(1003,51682885156872),(1004,1387155418501275701),(1005,9408812373322977894598),(1006,3383639),(1007,196823789453415),(1008,1040432131183337622),(1009,66524614721584),(1010,1711436586065502237),(1011,1121499673590669476),(1012,3416445),(1013,3121505),(1014,8120885269),(1015,1071984270166614182),(1017,628946084029577244384978870422),(1018,8120508436),(1019,25300811863),(1020,8120942679),(1021,15101321420),(1022,959353042293014660),(1023,8560329705973257527431),(1024,3383679),(1025,3137917),(1026,76473782494107425654292668),(1027,66528037576796),(1028,557130448407167381872800088206),(1029,1085493419445690537),(1030,1139542655174049888),(1031,75264155698198201958285447),(1032,115457101795692542446780460),(1033,436900847076171798),(1034,1080962874132307989),(1035,17114325164),(1036,3121461),(1037,896317493198864519),(1038,6936804534663689461894),(1039,1144046262788087982),(1040,72846340961463739788607638),(1041,14967038156),(1042,1148519072331514006),(1043,1148519072331612310),(1044,3416405),(1045,136897654390896),(1046,3514721),(1047,8818399452329718177942),(1048,1148519072331612183),(1049,16711950462),(1050,1720444884831944759),(1051,3137857),(1052,1031427681043259561),(1053,828762948696006679),(1054,21476401329),(1055,139644487065687),(1056,1265544484197007380),(1057,75564874335436931207626906),(1058,69827108929583),(1059,9408961004756541432034),(1060,846777897163399315),(1061,959370087072440467),(1062,117110136283270),(1063,8120885333),(1064,42207694957195132044009056860709847190),(1065,9335025395928627650708),(1066,121510330744989),(1067,3416373),(1068,77077581330138582339649705),(1069,1121522215793655977),(1070,382835108740366356),(1071,619039842045572910599080485014),(1072,8523251547150365376687),(1073,139104395182176),(1074,8781695141206178586793),(1075,9334881264245931221140),(1076,71335183677961894102442152),(1077,140200551833772),(1078,25703202864),(1079,8301967182756507205777),(1080,3514709),(1081,828762948696924326),(1082,2629753),(1083,8120680496),(1084,68727597703253),(1085,8120868884),(1086,3383655),(1087,950360688727212182),(1088,7859141737249454137405),(1089,8043753310768959438996),(1090,4686036006804967112752),(1091,76473819441645366543835308),(1092,563017031751532604),(1093,62870636653085369849487502),(1094,572025880273715260),(1095,1040432681274671254),(1096,1116978477548609557),(1097,8120885270),(1098,15385147558008749203476),(1099,508960089911500841),(1100,62126433837076),(1101,162738928484393),(1102,1139547610224033888),(1103,3121473),(1104,572025878327312444),(1105,8855473099851636269140),(1106,2629929),(1107,9408884439714383716527),(1108,8523224525002509566087),(1109,9408965504507206820023),(1110,37782510891628420458061844),(1111,83023128215684),(1112,1130507972356915350),(1113,50583239467028),(1114,228705801396262),(1115,1148554809681158351),(1116,1031429330310701221),(1117,828762948696899750),(1118,9335083949870810767524),(1119,3449161),(1120,53332488617992),(1121,53332622835720),(1122,1135011021691650204),(1123,76171182117838041390874820),(1124,8449437547608159715461),(1125,756690505009790997),(1126,3449129),(1127,139100905971886),(1128,1076461478293684399),(1130,76473819184913246393303190),(1131,1139536058104184928),(1132,563016479579283476),(1133,5132009245120630334746428154740892),(1134,4612235510914550038588),(1135,9187518997881305768086),(1136,623994323909329235074650570885),(1137,100615448477828),(1138,1387141674270367780),(1139,828762948898160788),(1140,188025011970135),(1141,1148555358832672879),(1142,2810165),(1143,131951059410985),(1145,50583239311380),(1148,98966516178965),(1149,227057674756183),(1150,7748447747163028619411),(1152,229256563794005),(1153,828762948898046100),(1154,99516339626118),(1155,1126024165750956215),(1157,1017928977191755954),(1158,3514711),(1165,123709890928846),(1166,226505905651804),(1167,828762948696850495),(1169,572025878663061589),(1171,1139534965237235890),(1172,193521630584926),(1176,1387177408264028180),(1178,486444291267928084),(1180,279256165802983444),(1183,1080961229026295973),(1184,1711437685778513980),(1186,116558702747783),(1187,140204578291884),(1188,563017030878871612),(1189,563017030878797872),(1191,508960086958587912),(1193,1720444885033402430),(1194,125355601207437),(1195,9187523506980572004536),(1196,66528037290001),(1197,62128917299287),(1201,572025879736541237),(1202,3547417),(1203,846777897163571333),(1205,22012362793),(1206,55617340012278741486346248),(1207,1585329197751713809),(1208,3481897),(1210,209463139803156),(1211,563012082607030325),(1212,68725651447861),(1214,6641584539998488272936),(1222,116562259910788),(1226,2687017),(1227,1720506462113882234),(1229,628946084029563746231822696614),(1230,1130522268155822230),(1231,180327491051561),(1233,8449437548707872874653),(1234,18791718932),(1236,68727060832341),(1238,7010591510958058078358),(1240,819754093932625941),(1242,7584096348),(1243,3547447),(1245,186926976696405),(1246,846777897297813668),(1249,1121496924677243028),(1250,68725986992181),(1254,175929444237353),(1255,508960090381525012),(1256,103915996954781),(1258,981902380739747991),(1259,175934544945193),(1262,1148555359906676919),(1263,1080956276055875593),(1265,1148538865957093533),(1266,972894631594008597),(1267,572010484829167636),(1268,113263389155483),(1270,2629913),(1274,118209647976595),(1276,34088081866772),(1278,27985616981),(1279,139103053717710),(1281,846776247694557221),(1282,25568968752),(1283,8117540287063797440669),(1286,196821105123431),(1291,195721459277925),(1293,14020097521898996146236),(1294,138553766912113),(1296,208915598639163),(1297,1116978477884440637),(1298,118209782145156),(1299,1720444884831576111),(1300,18791702536),(1301,9150431836806961201300),(1302,193520556818449),(1304,991273),(1309,8120352776),(1310,1135029716073300092),(1311,210015244501051),(1312,8120508438),(1313,990910129817288852),(1314,62128917299208),(1315,175930384293947),(1316,22012502033),(1318,1026906483659022357),(1320,18791702569),(1322,991240),(1323,9408924972660920205478),(1325,968378385771675814),(1330,855784546460033047),(1332,8892375605650314944687),(1334,279249567927812104),(1335,1040432681274720431),(1337,999917329072046230),(1343,27918131238),(1344,8412688192243149996164),(1346,6789217068525882155156),(1347,7859141737249454276765),(1348,1026920227353051177),(1349,4686035998008270356540),(1350,963856087936311317),(1352,16712081532),(1354,22953058391),(1355,1121517267924459668),(1358,131404995559591),(1359,69521204589670402033369222),(1361,3080440),(1364,130307430326404),(1365,83022926913668),(1366,8892375604550803300525),(1367,9187550532977523703905),(1369,1121526065091354820),(1370,100615448576132),(1371,12282159236),(1372,972895731307823254),(1373,9187519006128649724039),(1374,1121527164602982497),(1375,22012633105),(1376,27716673558),(1378,8449437547608159789189),(1379,7969961830873688367239),(1381,572025880273862718),(1382,22951944247),(1384,8120885303),(1385,1720506462113882237),(1386,8120868917),(1387,1126026915805282482),(1388,1387141674270367764),(1390,990910679573217413),(1391,16711950460),(1392,16711123040),(1404,8121098337),(1412,2687185),(1413,69827377963058),(1414,1067452079008948356),(1416,9335178530960543547549),(1418,959353042293112966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c41b5842d089d 0x16ac3a680d30ea6 0x1d3c3a385b7052a 0x6cc0bb83b300d2) (w 0x34e3ee82fc80d3 0x1dd2034c0690055 0xd6c25241418b72 0xdc1b7833a840b)) (q (w 0x5424b403789aa 0x29422681090b0e 0x1a2104c4150266 0x2d43b440698282) (w 0x1c6426687248677 0xc42208c3f90846 0x8ac226c0c90d3e 0x7fc30e444f8496))) (q (q (w 0x93c09d8317019e 0x125e307871888c7 0x11da266c2bf08c5 0xc54385820307e6) (w 0x22c400382ed054a 0x161c3d6813b0292 0x87426b81bd0352 0x1c944108073036a)) (q (w 0x6f628281770aca 0x80e29e88fb0d89 0xb2c16084110379 0x20b436387d30c9a) (w 0x324058833b0d9e 0x259410180cf0066 0x5dc231853d0da2 0x1b442ea89650c9a)))) (q (q (q (w 0x265c25241bd8a7a 0x161c294854d1162 0x10444d2882109ae 0x1b3c41686c51002) (w 0x1b444b281770676 0xb2c22742c18a7a 0x6f4160886287e7 0x25942ea83f30b5a)) (q (w 0x5dc29e86d10c9a 0x19344b285d5099a 0x1d040bb853d0da2 0x86c1f586fa837b) (w 0x93442c813b0352 0x37c11585310476 0x155c2c481770bee 0x73c4ff85868583))) (q (q (w 0x216427c813b0352 0x14c411d87ef049a 0x37c2ab81770456 0xb04266841182ee) (w 0x32406780b10066 0xcc20842c182ee 0x104606480cf0162 0x104416f8a950b15)) (q (w 0xfcc160877d0e32 0x17543ee882d0d66 0x1b3c366864d12ca 0x2d429e86d10d8a) (w 0x161a160c55702ee 0x7541f18883081a 0xb6410d80ab0352 0x33c1f580330dea))))) (q (q (q (q (w 0x1b4436689650d66 0x1fbc42c84f90a7a 0x14c4299823b047a 0x155c0bb85370766) (w 0x1d1c3a680b50e86 0x1c0d482a503a2 0xcc37a82d90436 0x20b435980cf07d6)) (q (w 0x1b4436786cd12ca 0x8ec11e88590a7a 0x1d341bf80df0a62 0x17142ab82c10e8e) (w 0x1a40bb8537037a 0x107438a41bd8366 0x14a428441d1882a 0x75408285870246))) (q (q (w 0x7fc0d4816103a6 0x1fcc1768209062a 0x48e0998177051e 0x1afc09d83610c01) (w 0x8ac29887ef049a 0x48c389416182ee 0xcc0b081d10ed2 0x2c423182bf0b76)) (q (w 0xfcc05a80c9019e 0x1b442ea864d12ca 0x812091c1770a7a 0x74c2c3807f0a52) (w 0x86c0bb81a903aa 0xbec0a4808682c3 0x2f405b800704fa 0x48e2d7812283a7)))) (q (q (q (w 0x256400382a50de9 0x1fcc17682fb0412 0x1d342d78177051e 0xd340e0407380e6) (w 0x161c284845b0ff6 0x1cc29685310a66 0x1ce09985af082a 0x116c09280f10d95)) (q (w 0x14cc3f7850903f6 0xb7c17d82a70a62 0x4cc039858305ce 0x1ce2d7841502ee) (w 0x256437a813502c1 0xa3c3f082ed05f6 0x3c63a685af02ee 0x11ac09788db01c1))) (q (q (w 0xc040fd880908ba 0x8f43f786bf103e 0x10540bb85310476 0xafc07841258b5e) (w 0x33c0198125089a 0x25942dd837f00e6 0x5dc29e86d10c9a 0x2d40918743082a)) (q (w 0x1ce0de81b300d2 0x125a078c5370b89 0xfe4211840d083e 0x2b7455485868247) (w 0x92c15f81230752 0x155c06f822b0a66 0xfcc0bb89a501e2 0xecc1f187690e82)))))) (q (q (q (q (q (w 0x19340bb8537016a 0x14e436885d512ca 0x12c3aa810481e3 0xbec0d081a305be) (w 0x5dc147828b0fc2 0x11409981188247 0x4cc09186f8808b 0x175432683f303a2)) (q (w 0x25940bb84d5016a 0xfcc38985390da2 0x1b444b285d50c9a 0x1be208cc1770a72) (w 0x70408f846900f6 0x137c0ed8323020a 0x4cc29982fb039e 0xa4030899a820b))) (q (q (w 0x414096800700c6 0x16bc25a81770766 0x116c099823d0a62 0x14cc2588aa90382) (w 0x161c389820909aa 0x8ac296824b057e 0x74425884b50232 0x25942ea864d07e6)) (q (w 0x2d40bb85390da2 0x1b444b28769134a 0x2d403481b30a72 0x12c425a80f10e82) (w 0xac03480730366 0x21ac11d828e80c3 0x1a6117824a80c7 0xc5a030c55500c1)))) (q (q (q (w 0x1ce164824f037e 0xd0a078c09b0ee9 0x24c389410586ae 0x48e12381948233) (w 0xa32092c3190685 0x1fb40304161805a 0x23ec38c41a18eea 0xa1c00781d28347)) (q (w 0x2f421285310bea 0x237c14a8177156e 0x16e41d9875b0367 0x6f63ee82fd096e) (w 0x6f405888df0055 0x2c420dec0910766 0x11e4261813b0cc2 0x14a423788d708ea))) (q (q (w 0x1d6c38c88df0e96 0xa1a0e0c5b90a6e 0x334298803303a6 0xa540bb88df0e96) (w 0x7460d084b70766 0x742102c9290ec1 0x10b410288df0162 0x177c33e868b0382)) (q (w 0x18404983b3037a 0x10b448e41bd8342 0xfe421187190346 0x68c2db81bc8347) (w 0x68403080930b72 0x6b441e810a8347 0x3344b780330df6 0x10b432185df0cfa))))) (q (q (q (q (w 0x17f43be88fb0162 0xa542dc817711be 0x15941d981a30eae 0x42e0d084b7016a) (w 0x6820d1c5c90329 0x10b452241bd8542 0x34e0698773018e 0x177c06689df08ad)) (q (w 0x706069842d0cfa 0x14cc428854910a5 0x35c0da87e1111e 0xdac38f87050262) (w 0x115422b83f906da 0x34c33e81c10162 0x24c2c480910766 0x184015842d08a2))) (q (q (w 0x16dc0de810b0342 0x1d042aa833b0342 0x1c942d7871881a7 0x42e2d787be81af) (w 0x1e7a0d0c5af0ef1 0x6f606981a11126 0x7063b385af0eb5 0xa7a085ca550215)) (q (w 0x74614480df02ee 0xf8c42983050a66 0x2441d9810b0f46 0x31c0e080d700c2) (w 0x24c06981bd0162 0x1df2063c55500c2 0x2d406387890b5e 0x34c3bc40c781a6)))) (q (q (q (w 0x454455834281af 0xec455b80150636 0x14cc2ab830503a2 0xecc1f18853070e) (w 0x464211809108a2 0x31e03080c701ae 0xaa06bc4f90249 0x31e05a8769018e)) (q (w 0x48a085c4b70365 0x267a08ac64d0c16 0xec10781150cb6 0xecc085873d0233) (w 0x1c9421185b90f46 0x159441580910126 0x1860698061018e 0x34c03085550ecd))) (q (q (w 0x1e22030c0c70b56 0x34c05a80610b56 0x1bca030c741018e 0xc2063c20f0426) (w 0xc619484ab06ce 0x13b2069c05700ed 0x244199410b8b96 0x6ce1c385348247)) (q (w 0x6f624980ed0f89 0x24c0e0c841019d 0x20405541d18596 0x82609e81d0840b) (w 0x91e12785f90c55 0xa32126c8ef0d41 0x80418a42a5853e 0x2adc14742a785ee))))))) (q (q (q (q (q (q (w 0xb660e682248583 0x23aa16fc17f050d 0x1de4182848f0aae 0x1504362887d0056) (w 0xb9e3fc842d0856 0x1b1217ec0610ee2 0x1dc42a080650462 0x37417e82e70056)) (q (w 0xd1c1a284828463 0xfca17ec38105cf 0x17cc0a1431b8126 0x1cc12781e1045e) (w 0x24c34383110496 0x1b442ea864d0596 0x4ec23c41438a7a 0xcee1c389e28647))) (q (q (w 0x1db21a3c0bd051d 0xdb62dd82318462 0x1dca0d0c1a10461 0x1504362887d141a) (w 0x1dc41b681a10463 0xd1a1b6c0610343 0xa4434a434782fe 0xb740ce802b05f6)) (q (w 0x594015419d85c6 0x3741b681a1033a 0x2c4032802a82cb 0x150436889650192) (w 0xdb40d081650122 0xc7c244406581ba 0xedc39e416582b2 0x1cc439a818b0e6e)))) (q (q (q (w 0x464075419d8766 0x283407681948343 0xdb6406820f01db 0x58c058887f10a5) (w 0x6f404887d70e42 0xec33d842d03a2 0x1d8c3df829f027a 0x16b43d4873907c6)) (q (w 0xecc2b285050b6e 0x6843db41bd80ca 0x6843b9437f8e72 0xdfc2d5819d0703) (w 0x6f62aa8065037a 0x1ed43d7811902dd 0x1e9439a85ab0b6e 0x155403281bd0f62))) (q (q (w 0x16dc1b687a28233 0x1e7c09e803b0b56 0x4643cd87990e62 0x16ec08cc74100ca) (w 0x4f401d80ec82df 0x1ce43db87bf041e 0x5bc2dc85af0f52 0x1ec2076c11900ca)) (q (w 0x46403280ed0b72 0x3b42dc874e81db 0x1dd2076c0650232 0x16dc3ba411980ca) (w 0x1d8a0dec06502df 0xc14532405380a6 0x8d401d894f0cba 0x1edc2e2836b00a6))))) (q (q (q (q (w 0x194076879f0e72 0xdac3b94053837a 0x1db401d883f1186 0x6f402985ab033a) (w 0x14e03281410ee2 0xa1c0bd884d0c6d 0x18414982350a4e 0x3b602982ed0056)) (q (w 0x1cac01d80f512d9 0x3b401582350526 0x4640de805300c2 0x5ec467881c80a7) (w 0xbb43e5828705be 0x127a076c23512da 0x179c4b8864b021e 0x13fa07ac20f0bca))) (q (q (w 0x1b2429d410f86c2 0x67605488c88283 0xa3a0dec8370b25 0x30414442df9136) (w 0x1314139436d85da 0x77621e81dc84e7 0xd7621e835d08d9 0xcb21bfc3ff0ad5)) (q (w 0xa2c27983c51036 0x14421f5c4a5094e 0xbc14743c38786 0x11bc31f84aa805f) (w 0xcee207833a87e7 0x103627c83250945 0xea2160c2350581 0x14cc04544118826)))) (q (q (q (w 0x3e415782ea883b 0x8f405d808e81f3 0x12bc24342af871a 0x108e35e878685d7) (w 0x5ec32081f90c25 0x83c3724425836a 0x2c40488902887b 0x21a066c0cd019e)) (q (w 0xbea043c295096e 0x140a226c619043a 0x94a227c33d068a 0x100447942538126) (w 0xbbe1be82ee88ab 0xcba1bec4d90911 0x1a8c560445d86ae 0xc52231c8010ce2))) (q (q (w 0x83c4cf84758422 0x11e617681b088ef 0x207a24bc8ed1599 0x12bc31884a50b66) (w 0x11d623a8994899b 0x1402109c213062d 0x7d625384a303ea 0x3fa1d6c3d90759)) (q (w 0x240428544d78096 0x1b4c292888889bf 0x13fe218808289db 0xc9429a83f50685) (w 0x12b4167450388de 0x5640b28a2b090e 0x576237815d063e 0x95c0cdc19b0911)))))) (q (q (q (q (q (w 0x14ac1c388048a13 0x96c12b89ff075e 0x142e05a80610f0a 0x1446154838904a9) (w 0xfcc27e81250a15 0x148e2ad85590376 0x161c27c84150b89 0x12b423f847d0a16)) (q (w 0x1c0bf84ab094e 0x5642378523020e 0x53c14e825702aa 0xb0617d82c0853b) (w 0x6ca20ac00702fe 0x125c3ec41b38aba 0x11fe34d89cc88fb 0xb4c2ba889f1399))) (q (q (w 0x2d41fd87c0892f 0x148e37587b48a17 0x120a283c01b0a0d 0xb340b944d189a2) (w 0x6c00b83ac82e7 0x10441a14017870a 0xd941e643ad824a 0xd941e944118946)) (q (w 0x246c283453b86c2 0x1e408b807e8a93 0x7240e28686822f 0x1b4430586a08393) (w 0x19e21880668af3 0xeaa175c46f05d5 0x24e2218c3890142 0xb4c17a822d0126)))) (q (q (q (w 0xcf41a084288b07 0x162e2168a8a8853 0x88a2e4c2f50dc9 0x88e262854f0cc6) (w 0x197201cc0391181 0x207c30945cb8162 0x852212c3c5084a 0x10ac46145df8182)) (q (w 0x2ae00080aa8bdf 0x2b1a24bc401092d 0x36409545f38656 0x55c077832e8bef) (w 0x55e06083d481df 0xd0a2fcc5170b0d 0xa0c1ea46018892 0xcac1e8460f8a66))) (q (q (w 0x8f405d828a8c3b 0x17be2f783ce8c5b 0x1ff231bc7d3142d 0x22bc2a1463f814a) (w 0xc6441140998132 0x2ae00280aa8c83 0x150436786591491 0x1ee02b807a8cbb)) (q (w 0x5f2330c31f1485 0x11b20bec38507b2 0x7e42804663826e 0x541a783208cf7) (w 0x2040058aaa802b 0xab40e681ec8cfb 0x12dc1bd89c283db 0xdee0a681770522))))) (q (q (q (q (w 0x3440c984e70cad 0x24c38b4657841e 0x1f7c52d46898e8a 0x1a2e06083cf0a66) (w 0x396196835f01c9 0x23f234ac0650eed 0x1a6e11a825f04fe 0xe7434fc1f9051d)) (q (w 0x106425346a382f6 0x10661c6800508de 0x8d4156827b04bd 0x1f2c12b83588d93) (w 0x14ac001846f057a 0x226044838d0712 0x22436484190949 0xcb2044c46f010a))) (q (q (w 0x129414783610176 0x14d415b8005094e 0xaf623782350112 0x2043e5825b09e9) (w 0xadc15e869b0142 0x22429a82550562 0x1c52044c23508de 0x125c3db42bd85a6)) (q (w 0xd663c287210e72 0x76413180a109e9 0x5ec0dd8155090a 0xe26044823508de) (w 0x169424284d30cf5 0xa2c29a81bb04b6 0x20404286a3051e 0x129c1b08089046a)))) (q (q (q (w 0x2162378389094a 0x55424281d904c5 0x6ec05b86a284b7 0x11bc044808504b6) (w 0xe444854085846a 0x134c1a082630376 0x564242832d09ea 0xb0c24140898002)) (q (w 0x233c26788870bf2 0xb419486a30a02 0x8d40bf84a7094a 0x214003846f0796) (w 0x13f419684a68587 0x98c467817b073a 0xb0c000815909ea 0x6ea161c23508de))) (q (q (w 0x96c13184e305ba 0x121c24284f5063a 0x5fc00381590112 0x11bc25284a3073a) (w 0x210a044c085046a 0x13ec435808d119e 0xf2c161856d0aae 0xb0e044823508de)) (q (w 0x138c46383c70909 0x251c29a8391067e 0xb0c042823508de 0x96a194c08909e2) (w 0x8d4237815509ea 0xc8428b84828713 0xadc29a8391067e 0x129c016881f051e)))))))) (q (q (q (q (q (q (q (w 0x21411a846f02fe 0x6ec04280070112 0x138a194c3890652 0x121c242831d0a2e) (w 0x224237832902b2 0x129a161c3890586 0x5ec27e86a30e7e 0x22411a846f0586)) (q (w 0x49426883428113 0xa3c15b8535070e 0x8d4250832d005a 0x11bc5348aad0376) (w 0x1a161c4f30112 0xf1e0bf832982b2 0xf1c1e5c5dd000d 0xb0c25383c782fe))) (q (q (w 0xb0e044846f010a 0xf2e00381590795 0x21423783c70949 0xe8c24343c78112) (w 0x21ac29a815504b6 0x1a8c147881f0b4a 0xf2c0bf84a7005a 0x224042823508de)) (q (w 0x2261e382c3078e 0x96e23780850795 0x138a161c32b0ffd 0x12141a182dd09e6) (w 0x64128831d04c6 0x121a1d1c46f000e 0x6ec2ec83a30652 0x129c251817b0712)))) (q (q (q (w 0xb0c12d8085046a 0x138a1d1c46f0112 0x14d40bd81e30afe 0xd0c2ec838b0376) (w 0x121427a831d04c6 0xe240038159090e 0xb0c12d8085046a 0x2241d1832508de)) (q (w 0x13644358562810b 0x22619f82b709ba 0x1edc2588a310e6d 0x78e04284ad095e) (w 0xdf212dc38b124d 0xdf60ac8343063a 0x37439c820f08e9 0x1c05d828f05da))) (q (q (w 0x8d4237825b06fa 0x21424e84b1095e 0xe260f183250656 0x158c43581550c75) (w 0x23f4147853501b6 0x11bc05d838d013a 0xbec52d40db846a 0x28c13182e10747)) (q (w 0x8d406d800702b2 0xcfc1958085093a 0xd661ac87bc81b7 0x142426182630246) (w 0x14d40ac831d0912 0x2c405d83c9000e 0x8d42378287051e 0x127425684b1095e))))) (q (q (q (q (w 0xe2406d832b010a 0x36c26e82fa81b7 0x56418e84888247 0x8d413e80de878f) (w 0x14d415b85630c5a 0x48c1e38007071a 0x21424e823508de 0x36c1c4833f0656)) (q (w 0x48e167848881b7 0xf1e39c88911131 0xec07dc0fb1399 0x14d42ae85be8797) (w 0x8d423783430716 0xc9404284af095a 0xdca06dc38901b6 0x219c05a8717012a))) (q (q (w 0x97c43582bf0ac6 0xadc17682350272 0x259c00c819a8713 0x20400381590146) (w 0xd044ea85350712 0x206c145832d0162 0x127411a846f050e 0x1cba0cdc0db010a)) (q (w 0xd621c4c84f0fea 0xd661c48793016a 0x28c00c84890986 0xe2220cc1590122) (w 0xe261e3884f151a 0x54007813500ed 0x7f424482270b8e 0xe2417289d1059e)))) (q (q (q (w 0x56420c8263057e 0xd5c1b1833d000e 0x48a1abc02d065a 0x1cba091c25705ca) (w 0x11d642785410af2 0x11bc13e80b706ad 0x126425884af046a 0x36c04284ad093a)) (q (w 0x98a1abc7690336 0xd6224bc09d0246 0xe2415f82630122 0xc8424484c3092e) (w 0xc002832d067a 0x98c20c80ac86b3 0x1d220cc389057e 0x76c3cf87070266))) (q (q (w 0xb0423b8037039e 0x127425884af0e72 0x10d409342c1810a 0x76c03c412781b2) (w 0x25ac17d8369039e 0xdc36786fd0cb2 0xb04427872f0a72 0x2441ab828f05da)) (q (w 0x28c00380290046 0x1da40cd83590832 0x12bc258849d01b6 0x214256846f046a) (w 0x1cbc5188792839f 0x2d406f856283b7 0xe4429a82b703b6 0x73c2448321067e)))))) (q (q (q (q (q (w 0x10641ab828f0146 0x36c3b4819b06b2 0x12b425784b1093a 0x73e2378235010a) (w 0x73c13182e105f5 0x12bc23783590832 0x66c06d84ad0962 0x12741ab828f0ed2)) (q (w 0xa3c45c8235010a 0x21424e823506ae 0x1e4442787b68337 0x12b406d819b0f06) (w 0x238a06dc085095e 0x55417d828f005a 0xf8a0cdc23502b2 0x3841d8812b026a))) (q (q (w 0xc7c0ae81230b0a 0x7f411380b7000e 0xcb419e834106c6 0x96412b82bb005a) (w 0x6e41808287051e 0x12c4257823508de 0x12b424e80db0932 0x57447140e1810a)) (q (w 0x964016832d067a 0x12bc11a8287051e 0x384467849d01b6 0x84419b4123810a) (w 0x1f8c39c803b061e 0x1cec1bc870c839f 0xbb40e7820f0e72 0x3844e888cf0246)))) (q (q (q (w 0x21425884af057e 0x12c406e40e183c6 0x12740cd40dd810a 0x3d40674123810a) (w 0x2440548ab7039f 0x1ce401d812304c6 0x12bc11a80e101ba 0x78c04280db0962)) (q (w 0xfa41a8834281bb 0x1222070c66102ca 0x140c18c80890336 0x1c05d82a9051e) (w 0xe14426853501c2 0x36c06e832b064a 0x21411a846f093a 0x107c22585628113))) (q (q (w 0xfd41c28319075e 0x14441ea83f50c02 0x14d404480bb0552 0x36e2378235070a) (w 0x98c2be8351059d 0x376330815902ca 0xa3c1b285a30cf5 0x30c0bf83d50956)) (q (w 0x37605480dc81c3 0x37400380a101b5 0x11bc1c2853501c2 0x22404284ad046a) (w 0x554171826281b7 0xfcc0bd869e81bb 0x38604482350376 0x17a2091c0c70d0d))))) (q (q (q (q (w 0x1ef4390849f114a 0x48e06381230e72 0x48c3db88890f71 0xfe4232846700fe) (w 0xc24382419b8b8e 0x1b4432681230e6e 0x150409187b683b7 0x11a4235807f03b6)) (q (w 0x58c2e3819b0862 0x7340eb804101be 0x98c2b182bf05c2 0xfd4070815501ba) (w 0x12b411a82a90a22 0xc04284b1095e 0x41c2a680a1000a 0x23441f9400588de))) (q (q (w 0x12091c2b10376 0x157c2c64005816e 0x158c1a085008337 0x7342ae80d6839b) (w 0x594003817f0956 0x98c17081d90a12 0x11bc0da81b702aa 0x22404284ad046a)) (q (w 0x57455a40d7800a 0x140708563067e 0x12bc23782350a6a 0x56455a41d7810a) (w 0xadc131828f03b7 0x2240cd81d70562 0x11bc11a8535000a 0xac419482628337)))) (q (q (q (w 0x66c24d817f07e6 0x14044808501ae 0x35e23782350a6a 0x4941a1841f075d) (w 0x3741f981bb09fa 0x22406b85590ab6 0x35e23782350a6a 0x35c09c812304bd)) (q (w 0x22411a846f0a6a 0x16fc45e834281af 0x98a06ec38704ae 0x234427e80dd03b6) (w 0xfcc07081bb09f6 0x12b4257823508de 0x35c0028089010a 0x214257877481af))) (q (q (w 0xd4404d83b081bb 0x56418c846f0912 0x1411a8347000e 0x48e0aa82f28137) (w 0x66e280886b068d 0x48c06e82fb0135 0x66a04dc46f0632 0x3820cdc2350372)) (q (w 0x5fc255819b017a 0x12b404d80a9000e 0xcf40028089010a 0x26e23783190246) (w 0x19ea091c86b0cf5 0x1dda0cdc3430366 0x1daa0d9c7791596 0x6ce0d981b980ca))))))) (q (q (q (q (q (q (w 0x9f41318091039d 0x8d4076829d119e 0xec06d87930112 0x1ce425687b7041e) (w 0x3b604284af0962 0x1ef42a7886d0b25 0x1edc3df820f01da 0x66c27c81b30e72)) (q (w 0x12c411a82ed03f2 0x12ac273809b095a 0x36c044846f02fe 0x8d41a38085095e) (w 0x136c16e80d681b7 0x5640b2815d04c6 0x26c06d80070152 0x214257823508de))) (q (q (w 0x7642444005800a 0x199c0ac801912ce 0x30445487cb000e 0x22a204dc23508de) (w 0x36e00380d78186 0x26e11a809b1192 0xbb456580df0f75 0x11bc255828f09ce)) (q (w 0x2142568089046a 0x18342008a2081bf 0x5144e885f10e3e 0x4ec0df820104c6) (w 0x58c0bd8191093e 0x3b601d82350486 0x3b452d827d01bd 0x213c3c8823508e6)))) (q (q (q (w 0x1b1c3f486d10c16 0x1cdc00287830a7e 0x28a404284ad0962 0x1e443dc809b0076) (w 0x14fc3688965109e 0x143c184b10e6e 0xf9204dc085095a 0xabc12a85630872)) (q (w 0x14d41ea83ef14a2 0x26c05d838d0d1a 0x1e4429f86d112ca 0x11bc3c18737109e) (w 0x12c425784ad046a 0x26e0028089010a 0x9541fa85910ac5 0x1a34157853507ca))) (q (q (w 0x7e44e840df871a 0x1c5c13184ab051e 0x127c2f4813b02c6 0x8d406f879508ea) (w 0x182c326820f109e 0x11bc05b85390da2 0x22404284b1095e 0x11d2076c09b000a)) (q (w 0x232409d80070186 0x98a0a2c23504c2 0xd1c003815913ae 0x83c11a814504fa) (w 0x26c29c86d10c9a 0x51607680850962 0xafc18782ed05bd 0x576107823504c6))))) (q (q (q (q (w 0xc42558123051d 0x63c003803302c6 0x4ec0ac8155032a 0x214256823508de) (w 0xb8407040318112 0xc40ae412385b6 0x193430580ed028a 0x26c10785390da2)) (q (w 0x3b609182628063 0x8d423780bb01bd 0x140448085095e 0xba421c85c681bf) (w 0x21ac147849b02fe 0x12c4257823501c2 0x1732070c085095a 0x12c4091870d1196))) (q (q (w 0x2b4c1474145810a 0x3840bf873d0956 0x98c0ac8155000e 0x22411a846f028a) (w 0x12c439780df0e76 0x20040608085109e 0x14e436386c51052 0x12c442780310e5e)) (q (w 0x29043964031810a 0x2c404284b1000a 0x1c5409d80ec81c3 0x193430585e90d42) (w 0x83c07085390da2 0x8d4018872d0f0e 0x214258809b000a 0x28c443d872c8063)))) (q (q (q (w 0x24404284b1000a 0x2c42eb40318062 0x26e2a086d112ca 0x23c0aa852b10bd) (w 0x8d409180d504c6 0x1e145118388811f 0x1406f808f0f6e 0x12bc01884b10f7a)) (q (w 0x1052047c085095a 0xf1a06fc15902aa 0x37c13182bf0246 0x143c28235011e) (w 0xc425884ad0f6e 0x3ea047c085095e 0x1edc11a8263057e 0x12c439c803b095a))) (q (q (w 0x2c404284af0062 0x56455b40df811e 0x1222047c08f01be 0x143c03b84c3002a) (w 0x139c09b801f004a 0x1c84255879f120a 0x58c1b4836b0276 0x195c35085e90e0e)) (q (w 0x1acc325823f093e 0x17942f38971071e 0x83c23780b10196 0x24439c803b0f6e) (w 0x1edc11a80f480ef 0x23c0488077019e 0xc439c87bd0076 0x21425884af095a)))))) (q (q (q (q (q (w 0x73a018c0050112 0xb9450140778076 0x1e4438b820f0d42 0x23e04880b5012a) (w 0x182c11a809b0ed2 0x1cba04dc5410da2 0x26c065c72d016a 0x21425884ad0182)) (q (w 0x26e06e8031000a 0x2d404780770f21 0x1b4430582350ed2 0xf92047c0cb0a82) (w 0xe3434683d508b6 0x1406e809b011e 0x12b425784b10112 0xa3a06fc031010a))) (q (q (w 0x1c0bf84ab0cf6 0x26c047825b06fa 0x12c4044800501ba 0x8d40188085095a) (w 0x161a070c0df08de 0x136c17d40ed88c2 0x13f414788cf01da 0xf5429582350936)) (q (w 0x23c070843707a6 0x12b400280310136 0x37404284b10112 0xec477819281eb) (w 0x17c1bb807881f7 0x3ec26a86f280bf 0x244008800b00be 0x56426d8263044a)))) (q (q (q (w 0x5fc467800701da 0x3d4255816302f6 0x150436889650c16 0x10dc1ea83d30a56) (w 0x1406e809b011e 0x21425684b10112 0x37c23782350062 0x12b425785c501c2)) (q (w 0x169c1474011810a 0xdf4003817f0956 0x26c047825b088e 0x12c4044800501ba) (w 0x8d40188085095a 0x37e00880df08de 0x37c1e985af07c9 0x37404d808f0022))) (q (q (w 0x12c404480050062 0x1604284ad095e 0x46209846906a9 0xe141ea85a70549) (w 0x12ac318801107c6 0x11bc244801302fe 0xa3a008c29b000a 0x42018c5350b4a)) (q (w 0x1c05e8343024a 0xa7c43f85908023 0x2f400883e107ca 0x5fc318829b000a) (w 0xa7c1434011800e 0x13740dd886b0476 0x18c425584fb0022 0x5fc002846f0536))))) (q (q (q (q (w 0x120a008c0070686 0x18c0dd4085824a 0x12c415a88a70296 0x18c14f882480c7) (w 0xb400283e1024a 0x442d9817f0656 0x2c345594089800e 0x26e092808f85d6)) (q (w 0x2241f183df11be 0x44016832b000a 0x2d43c94011800e 0x5fc41240898f0a) (w 0x23c14f40dd805a 0x1e0a047c00501ba 0x1cb43a1877d0342 0xfec1b5803881bb))) (q (q (w 0x1d3439387470dea 0x25c42e40398ea2 0x4ec03c80dd0072 0x15ec24288690456) (w 0x12bc42385b30b56 0x141c8846f053e 0x20941a7834d068a 0xcac1a1817f011e)) (q (w 0x1c014802d0046 0xea421080aa8073 0x2aca047c533083a 0x188c435829f09ba) (w 0xe4092808f051e 0x441a1817f000a 0x18a008c007005a 0x52c42c4039824a)))) (q (q (q (w 0xc41a6823b090a 0x185c258846f00c6 0xb400880390722 0x1c1a1817f0656) (w 0xd4c1a78ab28023 0x18e2b083988073 0x21ba047c43b0fa9 0xe2c27f40dd826a)) (q (w 0x386192841081bf 0x113a076c46f0999 0x83401a40f5869a 0x3ee04a8454806b) (w 0x9aa091c1b51189 0x1b0c3ae409f813e 0x121a0a2c7650ece 0x202c0dd41598bea))) (q (q (w 0x68a0aec5310476 0xd220b2c13b0162 0xcb40fa41918daa 0x36420583f68327) (w 0x26dc326818681b3 0x6560bb83ea830f 0xa2a0cdc2930a95 0x10b42f541a3846a)) (q (w 0x73e45f89948367 0xb441038a050995 0xa9c41b81b283af 0x766169837e8367) (w 0xdac55e84e70ca9 0x11141e2829a83b7 0x7f600f88e283c7 0x241a100c8b10b51))))))))) (q (q (q (q (q (q (q (q (w 0x802103c1bb128e 0x123c24984e702c6 0x83620b86628403 0x1e1a108c3630dd9) (w 0x27143a0422587fa 0x17540c388e4844f 0x8fe30e8006830f 0x36212ac5510e81)) (q (w 0x50435240d9886a 0x1c5c42787148283 0x8400f828c84af 0x1a940e3824e8043) (w 0xffc38a41c785aa 0x1943c5425987f6 0x121418c84e280cb 0x9ae257846f05d6))) (q (q (w 0x9f63398819049d 0xc5a135c15b04d5 0x5740ca429d8786 0x11bc2578a69052a) (w 0x5fc0b08aba82bb 0x8f40b9825105da 0x4ec00287410456 0xbb40de81b082c3)) (q (w 0x203c00380b70512 0x6c3bc854f02c2 0x145c2a38483090a 0x11bc557842f09ce) (w 0x1ddc0028741095e 0xeac04881c082c3 0xec0e88717081e 0x1dec3978085070e)))) (q (q (q (w 0x158a042c4850276 0xe3456b83cf07de 0xb0c5128251047a 0x27143bc8409010a) (w 0x121433c801b036e 0x5842fd85170906 0x10bc2798777059a 0x2abc27380050e82)) (q (w 0xa7200dc4af08de 0x1cb43c1836b041e 0x76c3974085863e 0xc7c1a88ab282c3) (w 0x12bc23785c111c2 0x1cb40ed878282e7 0x6c2fd8173032b 0x6f60028741138a))) (q (q (w 0x143a089c50329 0x4bc0558168832b 0xa401680110676 0x65408380071576) (w 0x167c00285fb037a 0x11bc55785990b42 0x6c2e188b7095e 0x5cc003401188a2)) (q (w 0x1cea014c46f020e 0x443dc816983b6 0x237a008c01b0bf6 0x22dc04d41958e96) (w 0x11bc08381cd0aba 0x1413581b7036a 0x6f62a388248137 0x5fc55d802d103e))))) (q (q (q (q (w 0x9ac0da809b000e 0x1144002819507be 0x6c257846f155e 0x138c33c41d18022) (w 0x168c02483d484d7 0x197c19e85010062 0x8f41c686a30a6a 0xf641618a25000e)) (q (w 0x12bc2378aaf03a2 0xa22018c0110036 0x14cc1e081d18a8e 0x11bc453820710d6) (w 0x27143c1429d895e 0x153c3c4429f8f72 0x31c0b489c51296 0x9bc0fd8079053e))) (q (q (w 0x2abc1ec829d0a02 0xcf417e80390022 0x6c23784af08a2 0x3455984dd0986) (w 0xc418e82eb02a2 0x1812137c0050e82 0xb344a583170a4a 0x4ec26180c702d2)) (q (w 0x143a082eb02a2 0xa96018831d1566 0xec477818d0611 0x1ee439b8705059a) (w 0xbac0a8813b054a 0xc740b180050e82 0x419e832d094e 0x9bc00d846f095e)))) (q (q (q (w 0x4440e8418d8062 0x14cc0c6807f00f2 0x5ec103886b127e 0x9bc19684a703ea) (w 0xbac26e8151001a 0xe418e82fd1566 0x1144257846f067a 0xc400080110036)) (q (w 0xb344e280848023 0x2abc273829f02d2 0x21c24284c311c2 0x444638251001e) (w 0xc00d84af08de 0x143a080310002 0x6e45382068023 0xa6c0ca81e30849))) (q (q (w 0x11bc14a81770bf6 0x2a742124031895e 0x2b5c1e0888e8073 0x121410f80858aee) (w 0x1ad41ef82c304a2 0x14134800308a2 0x11bc25780110062 0x2acc26d8084810f)) (q (w 0xcf41b2860f010e 0xf7c01c84a703ea 0x11bc55784510d6a 0xe60188011095e) (w 0x7d413f85470a75 0x11bc01c8aaf094e 0x151c0274085895e 0x13641a1825b04f2)))))) (q (q (q (q (q (w 0xc9440f81b50cf2 0x12bc2378aaf010a 0xe400280310022 0x2160ed80ca8073) (w 0xc404285ab0071 0x9fc29d40398022 0xac01c8772810b 0x21e01881608073)) (q (w 0x160408385c1000d 0x14040da86790aee 0xf64161838501c2 0x11bc25780050062) (w 0x184043879081c3 0x382043c0050022 0x2abc01c80870b56 0xac00884af08de))) (q (q (w 0x4601580110b6e 0x94411e838d15ad 0xe6257846f0586 0xf42043c15d0bf5) (w 0x40c940e184fe 0x231c0ea815b067a 0x12bc2378ab305d6 0x19cc0e786de8223)) (q (w 0x1a84292851882bb 0x1d04166820f02ba 0x5862a7827c82bb 0x1e0c3dd8815059a) (w 0x25c0b041698e82 0x5743bb4161859a 0x56c00b877702d2 0x130c175813b03aa)))) (q (q (q (w 0x1cf20aec0051566 0x1ddc0ae872d02c2 0x5c09d84c30e82 0x1455981d502b6) (w 0xdc37f415d85d6 0xbf404b8079006f 0x7ec2dc879d0efa 0x241c0dd81ef073a)) (q (w 0x13641a185590716 0x5c009874108de 0x2acc0ea815b001a 0xc9425782eb000a) (w 0x14cc1e4828e82c3 0x229c103886b00da 0x11bc0b0815d0b12 0x2acc17581d5095e))) (q (q (w 0x167c13f83d280db 0x128c253829d0d6a 0xd20aec46f095e 0x1cc43be86ff012e) (w 0x21435a403587b6 0xd6c1b38079006a 0x5ec49f815d03ea 0x3403684a70946)) (q (w 0x4c0ea815b002e 0x11bc55982eb0276 0x4e25780050e82 0xd612d80670b85) (w 0xda036c31d0685 0x1e743be8097022e 0x19e40db85630b72 0xe341a6853510d2))))) (q (q (q (q (w 0xc84020898d04da 0x49400a806d000e 0xb0c35a8277006a 0x30400980050e82) (w 0x128c1928847094a 0x1cc200ac46f095e 0x58c00a83db032e 0x56257846f094a)) (q (w 0x207a01ac3db0ed9 0xe40da899d0b32 0x12bc23784850cf2 0x13c1a14037800a) (w 0xd429d8037069a 0x4400980c1002a 0x23409740138056 0xd941b380290a6a))) (q (q (w 0x73455d827704f6 0x6dc40f80ed0a02 0x16e41358015836a 0x1425786b508de) (w 0x1e2c03085c2806b 0xd61a68034806f 0x16e401a80150cf1 0x12bc35a846f006e)) (q (w 0x14943394015800a 0x121412584c3006b 0x21c409d85d50dc2 0x25c1cc80630cd2) (w 0x73c2294039859a 0x1cc43ce820f059a 0x542d585b30f42 0x18c200ac0050e82)))) (q (q (q (w 0x1ad400a827f0d82 0xe4400d8110802b 0x11bc4638173067e 0x7540ad8003095e) (w 0x6e17580051566 0x10603085b90f15 0xa41c880030cbd 0x9ac0db85630a6a)) (q (w 0x9dc196833d0682 0x1294251884702fe 0x1ad4020801b002a 0x5600284af08de) (w 0xa0c140846b0259 0xe442b185350037 0xc841358003036e 0xcf41a0836306be))) (q (q (w 0x141ee86910222 0x12bc252817f0946 0xa600a85c308de 0x7341c8801b15ad) (w 0x9ac32f81b70006 0xcf41a0836506ce 0x11bc25381f502f6 0xe1ee8005095e)) (q (w 0x6d433c834d04d5 0x11bc0888003103e 0xa42e18005095e 0x26c0034003802a) (w 0xe43be831911c2 0x143a084af08de 0x1ac4287401b8eee 0x6c55984c3039e))))))) (q (q (q (q (q (q (w 0x1cc410784e71576 0x419640298f3a 0x2acc17581d502b6 0x6f201cc8b7000a) (w 0x2a7401c801b005a 0xc42380150052 0xc2d984af08de 0xe01580110026)) (q (w 0xf743bd811d0e5d 0x5400180610f16 0x4400287410026 0x16f43b640038056) (w 0xe00880030027 0xac00180870061 0x1afc1e281948007 0x168414380118a62))) (q (q (w 0x10cc0bb82950772 0x441464015896e 0x10cc0bb8295050e 0x5dc3084011896e) (w 0x7e440f867b06ca 0x6e14a80150022 0xdc03083f10f21 0x72c27040298b86)) (q (w 0xa410b825d074a 0xa60ff83df0b86 0x7b412e81cb05f5 0x7e440f86bf0a62) (w 0x12dc14a8011002a 0x40c47c83728063 0x46c0e980070016 0x2c417680bd016e)))) (q (q (q (w 0x7b414a8531042a 0x10cc230846b0022 0x16e43bb8741059a 0x10cc1ee8769096e) (w 0xa40188037896e 0xbb4219829503da 0x14a433d833d09ce 0x7e440f86bf0a62)) (q (w 0x12dc00180150022 0x7f40d6401b8036 0x8540bb801b0c32 0x7e440f86bf0a62) (w 0xa5425b80150022 0x18434489f8802b 0x4e407f80370b86 0xbec311800b0012))) (q (q (w 0x2dc08d811303a6 0x2c417681ff03da 0xa542198011078a 0x18644714009896e) (w 0x12dc0bb82950012 0x184c3f78305005a 0x4400a8865094a 0x2625b829502ee)) (q (w 0xaa00ac9b10731 0x90c14c40098012 0xa601a824a8037 0x25aa018c6bd0e55) (w 0x84c1b78647117e 0xc018876e806b 0xafc23d40318012 0xa4c4e1825f0276))))) (q (q (q (q (w 0x18f44824037846a 0x8d439e80370073 0xde2d982930e66 0x2334126813703ed) (w 0x218417687290c8e 0x4ec4aa82bf13a2 0x8d44e1825f02be 0x8d401b80390526)) (q (w 0xc01887410526 0xe52018c0090056 0xe626280378802 0x10611a82930c79) (w 0xafc48180b10795 0x10400386810152 0x18614983dd0452 0x19242f483750e35))) (q (q (w 0x63c30189710fa6 0xe0c09d828702c6 0x8d414985651386 0x1a743404063841e) (w 0xac0318091041e 0x29b203cc0030062 0x43414582ed02c6 0xec03c80ad0102)) (q (w 0xc107806100c6 0xac14982350062 0xde01b872c80c3 0x193402f80c70bd1) (w 0x25542a4812305b2 0x270c12f815f0dc6 0x213400382d30ae2 0x16cc39e80410a9e)))) (q (q (q (w 0x131401b83dd0452 0x8d403087330e1a 0x2401580030526 0x1c6a01bc0310aca) (w 0x24c44c40418d7a 0xc395804105ae 0xdc3a080310012 0xde04b87688063)) (q (w 0xc63b9803115bd 0x8fa020c30310c1 0xacc2e1405f944a 0x1dcc0d0874080c3) (w 0x24395802b0526 0x454037851480c7 0x1e6107836b0076 0x17ba040c1d90e19))) (q (q (w 0x1dfa042c03b0b96 0x181c3d540878846 0x1caa043c087138a 0x5fc43f408d8012) (w 0x33a02fc05f000e 0x1bc3a085e500f2 0x1e601d87891512 0xec03c83850bdd)) (q (w 0x26e2d583b306d6 0x150c063c44b0b85 0x40e544874081db 0x26c1d980ed010e) (w 0x21429980768137 0xecc544836b0e92 0x194c4fe890280ef 0xdac303896b0e82)))))) (q (q (q (q (q (w 0xc4015809b00ee 0x23400180630ee6 0xecc303810280ef 0xc3b7808d0006) (w 0x1d042d58086810b 0xf640428a8900f2 0xecc3b9800300ee 0x1de01580c1011a)) (q (w 0x1cf422b87eb1435 0x1caa03cc36b0316 0x1c32042c0090702 0x1cec0ec80791102) (w 0x14e397873300a6 0x32c39682730e75 0x1ccc0c5873d00a6 0x24454288ca80a7))) (q (q (w 0x1e441888f280f3 0x20203cc23507f6 0x1cec03c872d150e 0x8d402985ab0082) (w 0x179406640418e66 0x1d04020803b00de 0xc0318077010a 0x263b9802b0012)) (q (w 0x1db2020c4c50d51 0x1df2004c0090062 0x113455b40318c0e 0x4c00440538022) (w 0x18c02480e080c7 0x27143b440498056 0x1e6374881080ef 0x1e442b87090215)))) (q (q (q (w 0x6cc09e840903ae 0x1dbc21687410a9e 0x20642a8adc80f3 0x21627983250951) (w 0x21e11a8a6f150d 0xb0c28d8619000d 0x18c00484b3155e 0x23601582950c5a)) (q (w 0x18c00189c50205 0xbb4060810c8137 0x241438640cb9142 0x32c15f82d304be) (w 0x25f4149823501ae 0x18c1fd802b0136 0x8d41bd80da8137 0xac14a81770c5a))) (q (q (w 0x177c298808c8197 0x18c0658226811b 0x1dba04dc76b0136 0x32e54487410322) (w 0x2c5206bc0630006 0x10ac19a870d00d6 0x30402785431106 0xe1402485f3010a)) (q (w 0x35c396848107b2 0xac03180090966 0x40a027c09b0a9e 0x13c3c6872f0322) (w 0x1ae2027c0630006 0x242d884b300a6 0x2340158177052a 0x13c015829502ee))))) (q (q (q (q (w 0x2043fe8a80809f 0xe1402485f3010a 0x1c8c3c3848107b2 0xec3a082090c0e) (w 0x1eac01584b31512 0x242db87950006 0x5dc046404980c6 0x1e54024873b052a)) (q (w 0x242db802b009e 0x13e54880088093 0x23ec008864308f1 0x13c024802b00c6) (w 0xc24680790e56 0x90c02780090a0a 0xf7a001c0630092 0x152c0318451010e))) (q (q (w 0x24259802b0526 0x14e19a87128023 0x153c00187410022 0x1241d9842d009e) (w 0x20dc3e8400380c6 0xc3bc40118362 0x1dda001c0090b62 0x8b44984009938a)) (q (w 0x2d41cb87768093 0xe141ec83a8809f 0x165c31a824080c7 0xf341e8842b0162) (w 0xdc438f407985ea 0x174183812a8103 0x9144e884d680bb 0x21e04e80d500ba)))) (q (q (q (w 0x17407f804b0489 0x115c020867e811b 0x1e2c4e2877a8083 0x35614b87408137) (w 0x35e31388031435 0x1bda04fc417013d 0x24e206dc7610426 0x1aba070c22d05ea)) (q (w 0x3b610584c7027e 0x117207fc9670e81 0x12c44580750046 0x29c3a040238422) (w 0x29e086874080eb 0x3be1a0844101dd 0x1d02081c2390e81 0xbbc4f4410b8d02))) (q (q (w 0x92206ec0dd0252 0x72418b8673037e 0xb843a0410d8592 0x45e0a987408223) (w 0x1d0208ec1470e81 0x1f243a0412984c2 0x4e63e58740825f 0x1d0209fc2930e81)) (q (w 0x9943a0414784c6 0x28e051874082a7 0x1d0204ec09d0e81 0x2a43a040a18142) (w 0x5360a687408153 0x1d020aec2910e81 0x53c3a0415f846a 0x5560aa8740829f)))))))) (q (q (q (q (q (q (w 0x1d020adc24302b5 0x26f43a0416185c6 0x5ce3f3874082d3 0x1d020bdc9030e81) (w 0x270c3a0417f93a2 0x6361c187408317 0x1d020c7c1f10e81 0x27d43a041919192)) (q (w 0x65654387408327 0x1d020cbc84d0e81 0x16543a041b38a4e 0x6f64828740836f) (w 0x1d020dfc9a30e81 0x239c3a041c9958a 0x73615187408397 0x1d020e7c8d50e81))) (q (q (w 0x90c40a41d1848a 0x75e424874083a7 0x1d020ecc8390e81 0x90c10240cd819a) (w 0x78e425874083b7 0x1d02055c2430155 0x143a0419d833a 0x68e0d18740800b)) (q (w 0x520cdc19b0e81 0x21c3a040158486 0x2360468740810f 0x1e020f7ca070e81) (w 0x23620f8c7850006 0x7240c882570122 0x5fc31981d083eb 0x23402e817e83ef)))) (q (q (q (w 0x215c3f48028811b 0x7ee05a877683f3 0x57c176834b0ce5 0x12440b1828b051a) (w 0x1314274854f0616 0xbe016802e83fb 0x55626981550915 0x45e0888117028d)) (q (w 0x362102c6991419 0xcba06cc55d0716 0xf6c06fc68501be 0xf4a103c0030682) (w 0x131449a420987ca 0x8564f285728417 0x7c20ecc1d90e55 0x123400187bd07f6))) (q (q (w 0x9641128722842f 0x1f044e28788843f 0x1d5c4278758844b 0x6be0d7872a844f) (w 0x1caa0a7c14f0e55 0x1a9c0f8422990b6 0x1fa410a8ad8845b 0x6ac395421590ae)) (q (w 0x8d604a88d88357 0x42211cc0030f1d 0x213c37d4109837a 0x7ea11fc6fd0e0e) (w 0xc02142419246 0x4d609a81dc8087 0x7ea0eec39f03f5 0xb340fc40fb81f6))))) (q (q (q (q (w 0x17e512805e83f3 0x7da046c1310119 0x12fc39541318262 0x86e10d872a83ef) (w 0x1caa10ec21d0e55 0x47439541498292 0x90e25e872a823b 0x1caa122c4bb0e55)) (q (w 0x12d439542498962 0x94614a872a849b 0x1caa110c2210e55 0xfc39542198432) (w 0xf601e872a807f 0x1caa0a6c14d0e55 0x5c4395415d82ba 0x5de0bb872a82e3))) (q (q (w 0x1caa0a5c14b0e55 0x5d4395415182a2 0x35606a872a82eb 0x1caa0d3c1a70e55) (w 0x6b439541a5834a 0x6a60d4872a835b 0x56a0c1c1850305 0x614260415b830a)) (q (w 0x6e0c2801a84b7 0x120c24381d502b5 0x61616684ec82b7 0x6a20eaca2709ed) (w 0x6a61108177049a 0x11c10d803f00fd 0x1fe0ba8006808f 0x94411b828d020e)))) (q (q (q (w 0x14b405181168443 0x46c0888050822f 0x1460518113102e 0x28e10e82190375) (w 0x562088c43b0ef5 0x150a006c00d0016 0x29404c41138896 0x25dc2d8879c8133)) (q (w 0x2e4003831f0f32 0x5f41fc80990bc6 0x44c1c2844b0106 0x1bfc07e805c8107) (w 0xce40a381d101f2 0x16a43ce852d022e 0x2a0402880170b62 0x1d42b2811308e6))) (q (q (w 0xd0c3ed8361088e 0xe1404181ef0842 0x148200bc00301de 0x44c00b8799063e) (w 0x1f6c19380750bc6 0x20c0f784210686 0xe143cf800301de 0x48c0c18286802f)) (q (w 0x17631b86c680a3 0xcba041ca9f1571 0x22e19e808b0156 0x283204cc13d048d) (w 0x2e62a1842b0c52 0x1d6a041c3850105 0x1fa016c02d00f2 0x1e64138825047a)))))) (q (q (q (q (q (w 0x6b203fc14f0395 0x1a2077c177049a 0x21ac0d94069858e 0x3e60a6811d000e) (w 0x3f614381ed034d 0x44e17b84eb12a5 0x45e1978a730411 0x46e122814f0915)) (q (w 0x45a0a3c11d02d1 0xf4c2998361005e 0x112c18283cf13ba 0x14dc1f28557022f) (w 0xac29b85c70182 0x56629b85c70372 0x5740ba80c30345 0x5740b081468187))) (q (q (w 0x5860ae81b6828f 0x5620d6c21b102d 0x5843b241598b5a 0x1dac2aa8879036f) (w 0x1da4427815915aa 0x16bc0db41598eda 0x16bc3bb41b78aaa 0x213c0db876a8373)) (q (w 0xd0a0dbcad502b2 0x1ec03e804d00b6 0x8442c8405b8bb6 0x10e417c812d0a56) (w 0x12c02c81ba8397 0x37c234807b00fa 0xf601e805b0682 0x1c046803f0089)))) (q (q (q (w 0xfe0c98439017e 0x1a5c0e581ad0079 0x30c06d8137017e 0x1b443268439037a) (w 0x117c33540458a82 0x86c011888b0262 0x72c40b8307023e 0x36c09b808d007e)) (q (w 0x114368864d0872 0x72a011c1610a82 0x1160de8133017e 0x8a01fc03f0395) (w 0x8e11a87130aaa 0x1bdc0ec83e70e01 0x76431b87a480b3 0x794310405b8ebe))) (q (q (w 0xb442a086c510fa 0x11401f407b858a 0xddc023403f8266 0x12c08480070836) (w 0x11410d803c808b 0x64c01f881705fe 0x1640b087110266 0x162402d807b12b2)) (q (w 0xb4c15f85410d8e 0x1e9c1918152807b 0x30c0ae81d9037a 0x1f4c01e87610e3e) (w 0xb4c15f85410d8e 0x2b540ac80230aaa 0x7d455b4023836e 0x5740af83050512))))) (w 0x7b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,127008962437172),(4,138544975355957),(6,70126147137343280271925381),(8,572025878461530165),(9,16712081504),(10,1531323934568792117),(11,5172569111358703126964415109202016),(13,101717039816745),(14,5111761501465224958596606862622853),(16,855785096552194183),(17,631421964071191482331667537960),(20,114859316620748507757060116),(21,182),(22,304928894278285110605057369145272345296949),(23,896320791733747847),(24,8265096163674661756969),(26,62126433837073),(27,14227513365),(28,563012082606972957),(30,42373787567345846315989614427340439592),(32,37783101282034715055489060),(33,1121518367436087502),(36,1387177408398270484),(39,1531277205459083284),(40,41875347291908033343314801680727457833),(41,702630269534609502),(46,207266331369573),(47,69823436044559764602110084),(48,76171182081801544971772082),(49,1121517267924459716),(50,1139533865389334624),(51,1013430327178879126),(52,1387177408666705940),(53,117110270566547),(54,1031444175261311109),(55,233653804998664),(56,69825498636343),(57,1441321209106374676),(58,117108525670452),(59,116556621946933),(60,9408668240538688847912),(63,8449437548705657290792),(64,72541305133054627532152852),(65,8486475169637701173382),(66,8892375605649576943782),(67,77077212075463598836686900),(68,1139547059529613432),(69,569517707924792960464345858101),(71,123709488275639),(76,454896551270359060),(77,8265105231898758266933),(78,86321663205428),(79,1013428677709635731),(80,117107988783156),(81,132503634845736),(83,1121500773102043188),(84,117107988668468),(85,85771907293237),(87,828762946816958515),(90,16979255381),(92,616559127185912248388851392574),(97,968374534258720808),(99,1135039062526910679),(101,125350835830825),(102,1261109063014842376),(104,1657386792661942313),(105,7674566190327542120583),(106,136901613223976),(107,38388006967746293205286972),(108,1148541614736203933),(110,557140121031258947366996328593),(112,571990141716307988),(114,9408965495159814340742),(115,572019281995931701),(116,67078329917493),(117,62128916865044),(118,508967237810823213),(119,72846303856306410151280680),(120,2031833),(121,1148533915738488982),(122,628946386297930151885222052014),(124,77078208303230768560635944),(125,47834460299286),(126,574461306762619314506298589224),(127,846777896961876020),(128,1387177408264028189),(129,12013690932),(130,119860794851527),(131,1126024165952250003),(133,1121499673590276148),(134,114859760166774358537576493),(135,1080995317645107374),(136,1013432525932642388),(137,1720444885033345071),(138,15975119085003753037832),(139,5172633493912705975549992082268310),(140,16980574295),(141,8892393618947298459688),(142,95118829191208),(144,16175079544),(145,138551150108828),(146,1031444175731146949),(147,8302021207809422663822),(148,828760198978109492),(151,828757449729155124),(154,1013430876934627473),(156,855785096552300596),(159,136901614297140),(160,572025880273846332),(161,544990534050316317),(162,76776087731462880390602806),(163,1139511322648936488),(164,95118829854760),(165,125905692565544),(166,90718635196456),(167,125905154768936),(168,125905155432488),(169,846777896022474804),(170,8892375604548789968948),(171,999917328870719671),(172,9408875428665696919592),(173,70126147164355527891656745),(174,101717106917416),(175,12282388532),(178,743176954865590280),(180,846777897297674292),(181,2140065532221906550823),(182,10470006845),(183,16980516984),(184,100617059360808),(185,1121499673590530100),(186,100616522227752),(187,127005875298344),(188,126457663250599),(189,828762946817654836),(190,1121518367771648213),(191,103915527053364),(192,69826572509264),(193,1035923583015108649),(194,563016480049242132),(195,15975159623998408925225),(196,463926293131075625),(197,1121496923536261172),(198,76169374120717993496444980),(199,828762948495392820),(200,8449437545956878884916),(201,118208037281844),(202,7859141735599918260276),(203,117107988676660),(204,8449599696438547423365),(205,1121523865061089332),(206,8449568153646620778548),(207,4612194978517299208212),(208,62128916963369),(209,828762947891413044),(210,6789194543930004275240),(211,8560118009300832780328),(212,72846303851792363083071528),(213,8560118003803140194344),(215,8560118009300698333224),(216,175930249560117),(217,1121500773101920308),(219,77077507457537815125598248),(220,17114603644),(222,86321663098932),(223,8449437548707335872564),(224,270245117116448776),(225,15100813340),(227,114859316629765052390809620),(228,8449437545957482864692),(230,9187437916044307701812),(231,76473819184913245789143092),(233,1080925488924762133),(234,7748194942241286418692094512398352),(235,846777895552704564),(236,1031427681042202664),(237,702644564997996597),(238,69824827531293),(239,196819493986351),(241,959370087072161844),(244,116561924366473),(245,17114800240),(246,12819341489),(248,116556286443604),(251,136905372803112),(252,1878069771338424340),(253,8322211925),(254,455617248347862558440222941285),(256,108208269694890486170566759),(257,69827109331031),(258,228706942328935),(259,136904298946775),(261,4612194980716792684564),(262,68010268680586249578455185),(264,15436669071),(265,175929444237329),(266,8458299659202765941071749430304821),(267,9298199461219823001693),(270,132503030833192),(271,1135023664799686749),(272,619045283134129908060538306600),(273,572025879736918108),(274,9372081013107238641717),(275,963886880704634934),(276,1121522215793655848),(278,64077754453064152687239252),(280,131949919150183),(281,139654621560957),(282,68727597604893),(284,136903559790678),(287,1117010369560313872),(288,69825498636373),(289,136904835899432),(290,132506789388328),(292,128108608659496),(294,132506789404712),(296,136901614297128),(297,47832312815638),(298,9408969982263881269300),(299,963886878959804444),(300,954848891298914397),(301,1080992019110461481),(312,572025878327255093),(314,1612450301720576040),(335,9298239993615932465205),(336,16980582496),(341,3449173),(345,1148536114828992690),(348,846777896961998900),(350,954848891298807869),(371,1044961022799651021),(375,8302034751047588880529),(381,12819292332),(388,175925887311889),(390,4685743240939995267092),(393,563017029805318204),(397,96725430024628251178475549),(409,8120352788),(410,563017030140936221),(420,195719848173609),(430,68010194893606654997430422),(438,968375087236792383),(444,68727597416477),(455,3481929),(461,16980582526),(464,9224389969681868800149),(465,968374537145385126),(470,69219305189674169868632270),(475,572019281996005463),(478,138553766846544),(479,153934379515921),(491,1139534415213011092),(499,68727597834341),(502,233649442463782),(514,1139529467276009619),(518,9408884439714182652111),(531,1121520016703504534),(532,1135030266232430748),(542,38388006967746290587762729),(558,126457864577158),(561,8377090783557078043459013709717591),(574,391859900852396085),(575,197369920978985),(576,1121523864994226360),(586,4686036006804967112742),(591,162730942472230),(612,1000371018179327176932072497205),(613,1711436586065633325),(623,68725986992208),(626,819740899793092629),(643,990910679572848773),(645,9371513496330056687701),(649,1945624866401779772),(654,140204443664496),(657,9371981886633818906665),(673,1121518367436087446),(681,18790662161),(682,55),(691,1126026365982359730),(692,51682885156884),(693,4612194980717128286268),(695,22817710133),(705,572025875844210717),(709,4686035998008136097852),(717,68010194893611054185111712),(740,38388006967746290453504048),(742,1531292598487195668),(743,4685743240939995267094),(744,32988570238996),(745,69825498636329),(746,3547445),(749,123709689569425),(755,3514649),(758,139100905914420),(761,8523368657785120546951),(763,8191340761509778399374),(766,1121512863770214484),(767,3350823),(772,1121528812594511956),(775,8191322751510859112615),(778,222109872152620),(781,116558701961237),(783,27985395762),(784,4648863265240792809516),(787,14093884498193834369118),(790,968375087236694163),(791,62128917225501),(795,229256563925093),(796,14966202465),(799,117108525670534),(800,1031446924644491461),(806,3547457),(807,9408965508355497320620),(812,3514697),(814,8120967185),(818,91817341485097),(823,18790817814),(824,14093884498193834369086),(825,1711436586065690677),(827,3318109),(830,10134659209),(835,8120664112),(837,886432171481282706975266553959),(839,3449189),(841,67103352950426848959185046),(842,8322490455),(851,572019281996030039),(859,563012082606972981),(861,193528878473313),(862,563012082606710825),(865,572025879736934501),(875,9408668240540568223894),(877,968374535333134468),(878,8120680508),(883,25569378407),(885,56630687752233),(888,569519521424225365397653946518),(903,4685981958110806589462),(995,2892057),(998,11806744970122809753660),(999,4686036011203685048382),(1001,3416421),(1006,3383639),(1007,196823789453415),(1010,1711436586065502237),(1012,3416445),(1014,8120885269),(1015,1071984270166614182),(1018,8120508436),(1019,25300811863),(1024,3383679),(1027,66528037576796),(1033,436900847076171798),(1041,14967038156),(1042,1148519072331514006),(1043,1148519072331612310),(1044,3416405),(1047,8818399452329718177942),(1049,16711950462),(1050,1720444884831944759),(1053,828762948696006679),(1058,69827108929583),(1063,8120885333),(1065,9335025395928627650708),(1077,140200551833772),(1080,3514709),(1081,828762948696924326),(1082,2629753),(1083,8120680496),(1084,68727597703253),(1086,3383655),(1090,4686036006804967112752),(1094,572025880273715260),(1098,15385147558008749203476),(1099,508960089911500841),(1100,62126433837076),(1102,1139547610224033888),(1104,572025878327312444),(1105,8855473099851636269140),(1110,37782510891628420458061844),(1113,50583239467028),(1114,228705801396262),(1117,828762948696899750),(1132,563016479579283476),(1134,4612235510914550038588),(1137,100615448477828),(1140,188025011970135),(1143,131951059410985),(1149,227057674756183),(1158,3514711),(1167,828762948696850495),(1184,1711437685778513980),(1186,116558702747783),(1188,563017030878871612),(1195,9187523506980572004536),(1197,62128917299287),(1201,572025879736541237),(1202,3547417),(1208,3481897),(1210,209463139803156),(1212,68725651447861),(1226,2687017),(1234,18791718932),(1236,68727060832341),(1238,7010591510958058078358),(1242,7584096348),(1245,186926976696405),(1250,68725986992181),(1254,175929444237353),(1255,508960090381525012),(1267,572010484829167636),(1270,2629913),(1279,139103053717710),(1286,196821105123431),(1294,138553766912113),(1298,118209782145156),(1302,193520556818449),(1304,991273),(1309,8120352776),(1310,1135029716073300092),(1311,210015244501051),(1315,175930384293947),(1318,1026906483659022357),(1322,991240),(1323,9408924972660920205478),(1325,968378385771675814),(1343,27918131238),(1352,16712081532),(1355,1121517267924459668),(1361,3080440),(1370,100615448576132),(1371,12282159236),(1372,972895731307823254),(1375,22012633105),(1384,8120885303),(1386,8120868917),(1390,990910679573217413),(1391,16711950460),(1392,16711123040),(1404,8121098337),(1412,2687185),(1413,69827377963058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4d41bb80f701a5 0x7c2fb812b0686 0xbb406e80c5004a 0x21c177803d0dba) (w 0x95c11f8133087e 0x193429b82350426 0xf9c3c6853f0da2 0x89a012c84f0f22)) (q (w 0x9415f855503b2 0x1e441f3878d07c2 0x213c29b81b70046 0x8e3b48ad502b2) (w 0x8a012c8d90e21 0x17b2011c1590b6a 0x289414380ff02e2 0x5740a386d710d6))) (q (q (w 0x8d438c403d82be 0x1ee401e8760807f 0x962728024808b 0x11e14281ed0349) (w 0x1d6a025c1fb0ed5 0x4bc10f4059938a 0xa1c3d0886b100e 0x5dc316803d00be)) (q (w 0xac1f2815f02ba 0x2b5402280230a6e 0x11611a871e807b 0x21ac0978879007d) (w 0x18b40618287000e 0xac0af815d02ee 0xf601e8ad50046 0x1c0a680fd02d1)))) (q (q (q (w 0x5740bb862d0186 0xf4126802b02be 0xf62aa8ad50046 0x5740bb8305050d) (w 0x8c56a822702be 0x6e401ec555007a 0x1b406c8024807f 0x121c206834d0642)) (q (w 0x14124814f090a 0x8c56a803d08de 0x17438f4025807e 0x4bc11a85410e36) (w 0x30c143800710d6 0x57c0ae81770c5a 0x8c56a80250056 0x213c3b58555007e))) (q (q (w 0x8e3b4803d0b6a 0x6d4181882f0c9d 0x16a4087860e804b 0x14b4012828d0512) (w 0xf60f98182804b 0x8a01fc0c1022d 0x9c01e40239462 0xf61828764804f)) (q (w 0xa2202dc2cd030d 0x3c41e74025804a 0x8c1c285370182 0x304012405d8056) (w 0xec08a87f4804b 0x176225805c80bf 0x1de2036c17714ad 0x2b543b4407b80ba))))) (q (q (q (q (w 0x3040bb882480fb 0x155c2d583e5007e 0xf3c0bb80f2810f 0xf94225803f0182) (w 0x11442ab808704a2 0x1d9a01fc7790726 0xfe01f87630b56 0x1f0401e8a3d0049)) (q (w 0x1d9410b82510eca 0xfec1c9803f0f7a 0xf60c08770804b 0x1dd401fc36b0006) (w 0xac3b98267004a 0x19342ea8072804b 0x21e128802a80e7 0x963b4816f0049))) (q (q (w 0x943b9863902f9 0x961fc877502de 0x19344b285d50635 0x76c0558082811b) (w 0xe141ec8a9715ba 0x2ae12484848107 0xfe40be8451018d 0x3161fd8768817f)) (q (w 0x1ddc0128775017e 0x21c24040bf804a 0x1ba206cc1f7018f 0x31206dc835042a) (w 0x2fe05f877501b2 0x1dda062c2fb1359 0x1dba012c025017e 0x49401d81c1027a)))) (q (q (q (w 0x2a5c22484430122 0x1da4166817d00c6 0xfe401283fb0eea 0x3760018770817f) (w 0x2a5c3b440df8eea 0x3ce3ba83f90122 0x1f4c32083490f4d 0x3ac01d80cf0bc2)) (q (w 0x3de1fc817d00c6 0x3ae07b80eb0f05 0x3aa041c0030105 0x3ae3ba802501e6) (w 0x9407588970ee5 0x9605f87751522 0x1df205fc6410f31 0x289401640eb8b72))) (q (q (w 0x13a407686150172 0x16e444e87a30f3a 0x2b7431f85ab0c82 0x5f403183d9152e) (w 0x3ac0018771070a 0x159420386770b6e 0xb6071802507f2 0x24404c85bd017d)) (q (w 0xb340be8063152e 0x38e2de877c8173 0x153c06d40b98172 0x16f412887a30eb6) (w 0xf6424085b10856 0x7dc166838502fa 0x2fa05cc0b901c6 0x1e7400b87a301ae)))))) (q (q (q (q (q (w 0x1ddc16680030f36 0x18c21d842b07b2 0xd7437840bf82fa 0x44417681330182) (w 0xecc4b1843d0eae 0x35e1ed82cd0006 0x35c06dc5b30f11 0x5d422e40d78f06)) (q (w 0x304349846d07a6 0x1d5c08882510266 0xf6c00183b312c6 0x1e0c3be80d701b6) (w 0x1ddc05c80bf03e2 0xb601283f9005a 0x16e405cc0250ed9 0xefc4f68308817f))) (q (q (w 0x59c1f6862a81af 0x151417340498092 0x166c0bc81050d26 0x109c03383d30a5e) (w 0xf6c23680030182 0x35c37b40678876 0x25c18640d7812e 0x81c2ed88ef01ae)) (q (w 0xf6c23682cd00ce 0x21f434540d78876 0x344176875d0d5a 0x83c274843d0b92) (w 0x262068c7a70f4a 0x26616686bd03a6 0xb3400180d701a1 0x10ec1ed846d06d2)))) (q (q (q (w 0x83c024876681a3 0x1eb43dd8067012e 0x4cc04c80d10f6a 0xfe42de80030b66) (w 0x2e401680bf0eee 0xf4c2cd8178805b 0xc12880c10d26 0x4cc01583db0876)) (q (w 0xb61fc80b9005a 0x1263bb808301d5 0xbb443e81110d15 0x221432188a30eae) (w 0x83c4e6878901c2 0xecc2de87830b66 0x19e1ed82cd0006 0x30411481fd0efd))) (q (q (w 0x1e242c1875704a2 0x19c2de87830b66 0x1df438a83db0c36 0x126041804903e2) (w 0xbb421d847f0d15 0x16f438f843d09d2 0xb341ed85550e22 0x1c9420080030e3a)) (q (w 0x1db42d98ae10802 0x8a40fe871a80cf 0x258c38882510182 0x1c7439285bd0e3e) (w 0x16cc0338ae10802 0xfe4024876d07b6 0x1dd40168003004a 0x3140b8828c804b))))) (q (q (q (q (w 0x14cc013828e805b 0x9e096821102ae 0xf63b9836b0079 0x1db43ba803f0ee5) (w 0x273a01fc77507b6 0x1e8c3dd8789012e 0xf6c1ec8025007e 0x25e43d0403f8eea)) (q (w 0x19e4e787688093 0x26601f85ab0ee9 0x943ba83d900cd 0x1dd41ec8099053e) (w 0xde3ba83d9006e 0xdc3be85ab0091 0x1dd41ed83d9004a 0x25c4594037807e))) (q (q (w 0x944da403f8efa 0x21c11440498ee6 0x18c210808a80cf 0x1dd402482a080c7) (w 0x1e6c047875e8117 0x170c04781448133 0xc03385550132 0x9c404787608133)) (q (w 0x1ddc04c879d0f76 0x10a422580428133 0x1dd43bb80170106 0x22c04c85b3002f) (w 0x1dd401280370092 0x1ed411187a48087 0x1eb404b820a8107 0x25e43c040978f12)))) (q (q (q (w 0x2e64bc87888133 0x2fe4b189790ead 0x31611482510172 0xbb434580150ead) (w 0xaac31386710856 0x1b6436f887d1002 0x25c4a084e912c6 0xc0628083059a)) (q (w 0x22c01b80250eee 0x1e0a00ac0430eea 0x9400a808392f2 0x56021808b0eee) (w 0x16cc04bc9790ef9 0x22c3bb8043002a 0x560248775004a 0x812021c2510451))) (q (q (w 0x23c01540c5912a 0x9a068c0490eda 0x44430d80c10266 0xb3421e80c505da) (w 0x25e41d98099017e 0x1ddc04180b90006 0x124012803f0116 0x560688775002a)) (q (w 0xdc00a85ab002d 0x1ddc04b87750092 0x1243ba80250b56 0x1dd400a85b3002a) (w 0xb3402d8512802b 0x3d40f4401785ea 0x134c0a581af0916 0x1e62013c1b5043a))))))) (q (q (q (q (q (q (w 0x9c43ad40318062 0x31a01bc7a30eee 0x30401640498972 0x1d94128802705f6) (w 0x16dc03b84b90006 0x1dda016c0490aaa 0xb43be85b712f2 0x1b9a016c5bd0092)) (q (w 0x22844a088dd0b1e 0x18a024c2cd0a9e 0x150c55c88230c82 0xf64240801b0182) (w 0xb425c8003070a 0x1dc402487768037 0xc2db82250093 0x16f401f405b8036))) (q (q (w 0x6e016801b00b6 0xb63ab80590ec9 0x3642db80090ed1 0x16f412880368013) (w 0xde0fb84810b6e 0x16dc3bb897901c5 0x52004c009006e 0x12201bc7750b6e)) (q (w 0xdc3ba8003004a 0x16f43ad403f8ef2 0xd2404787988093 0x5c36f868f0092) (w 0xdc3bb82cd1282 0x6c00a8775004a 0x943ba80150012 0x16f43d14017807e)))) (q (q (q (w 0x1dd400a8017006f 0x16f40184017807e 0x2400d803f002e 0x16c40128775002a) (w 0x118a004c775002a 0x56274887d0fbe 0x5e02a84dd06a9 0x28b200dc46f0155)) (q (w 0x392012c5530f8e 0x12943f7802f0a52 0x1ecc35387c0805f 0xc600187950f72) (w 0x1c7c38e86a70e49 0x3743538772807f 0x1de43ba80090ed6 0x1263ba85ab0eda))) (q (q (w 0x1dda02ac0090ed5 0xdac04982cb115a 0x1db438980490ee6 0x16656f87748093) (w 0x189418880af0201 0x20ca02dc2cb0c86 0x94c058805b002a 0xb2c44c825101ba)) (q (w 0x16402a87750126 0x56024802b0ee6 0x1263c081dd0f69 0x1db200ac0150e25) (w 0x1dac1cd80dd0d4e 0x1663bb87750012 0x16e15f80910ba1 0x1dd456f80590ee5))))) (q (q (q (q (w 0xc7c006801c80b3 0x1e2006c0a502a2 0x1aec006401d956a 0xe3c121801d0d06) (w 0xcc41de825100d6 0x1dd41b5802b0ef2 0x10b402c8565002a 0x1db402a895b00aa)) (q (w 0x1dcc3b681a10ee6 0x258c2d98796801b 0x16400687750012 0x1e343618796803b) (w 0x1e3c3ac80430b66 0x18e3ba80030012 0x10ac23683690301 0x1ae3bc83b70266))) (q (q (w 0x5420b806301ba 0x1dd400683dd0aaa 0x1dd400685b300b2 0x16cc2e7852280c7) (w 0xb34107801d0166 0x1dd400680590006 0x1514010401d80c6 0x5c0ad80d305f6)) (q (w 0xd0c092852f009a 0x15c09383ad0bb6 0x2f401a8703026a 0x1e940cc80070266) (w 0xf7404f84170ebe 0x1dd4001800d002a 0x16435e82cd003a 0x105c035401780c6)))) (q (q (q (w 0x15400b83dd0b66 0x1dcc3ba800d002a 0x1e6c4d48780801b 0x11f4021802c802b) (w 0xb3403b877d0f32 0x1adc3b440178aca 0x26c3ba83df002e 0x5e0048059001a)) (q (w 0x5e00b81a10ed9 0x1e405e88e300f1 0x159414f879c803b 0x5e00b800d00b2) (w 0x20ca006c00d0ed1 0x1dd400680dd01ce 0x322006c773002e 0x19142f083111076))) (q (q (w 0x1dd4548800c802f 0x92c47d8624805b 0x15a405882890456 0x7140ea4035885a) (w 0x1fa437783170ce6 0x19d4336890d0c9a 0x153c16683bb004a 0x96216801105e2)) (q (w 0x6ec0a4800f035d 0x5c411083af0146 0xa3429685330476 0x24401280b10512) (w 0x441fc82ed006a 0x7dc282842d0b16 0xac01682cd04a2 0x1db402a8775001a)))))) (q (q (q (q (q (w 0x255c3ba800d0b7a 0x342de81f70012 0x1de43ba802b04a2 0x2600687750b62) (w 0x174c3ba80130019 0x802006c0550012 0x19bc1da80b10856 0x19444b287dd10fa)) (q (w 0x1de44ca83050cb6 0xac004805501be 0x1dcc57c8009801a 0x3e1188008801b) (w 0x22006c00d0ed9 0x18fc38940119462 0x1da41eb831b0be6 0x3c42b7877702ee))) (q (q (w 0x3429b802b0ee2 0x1b442ea89650c9a 0x2429c86c71052 0x83c02f40138ed6) (w 0x2429c80130da2 0xcc428681408027 0x193416683170ef2 0x14e436786590da2)) (q (w 0x15bc3b440258012 0x3c0128012805b 0x4e0b88286801f 0x1daa007c00f0ef1) (w 0x3e007800900ba 0x100a012c0090d2a 0x1b4432684c90cee 0x1fa442786c51002)))) (q (q (q (w 0xd600485390d8e 0xd43da801b0f59 0x130c262813b0286 0xb340fc8185049e) (w 0x1b442ea86c708a2 0x2451880090a72 0x21f450687788037 0x6c00485390d8a)) (q (w 0x6e007800d004a 0x6c01ac7ed0011 0x2afc37c401b801e 0x2429c86cf0cb2) (w 0xa426281428087 0x1fa436885d50126 0x1c4c00485390d8e 0x10ac1064029859a))) (q (q (w 0xa40788b09076a 0x1f7400685370086 0x14e436786590d8a 0x2400d8023001e) (w 0x1dcc0048a31004a 0x3e03e8008801b 0x6e3da805d0f1d 0x963ac805d0ecd)) (q (w 0x27fc2838405000d 0x23437c81a90e26 0x1db432e85f30066 0x1b4429b80f114aa) (w 0x5dc04280090a82 0x343bb8771049a 0x1b1c414802d0056 0xa63b580090a82))))) (q (q (q (q (w 0xa43bb85bb0019 0x2451880090d2a 0x6c41768a5a8053 0x1dac30f81770456) (w 0x1934363854f0ee2 0xac004853d0da2 0x1db2016c0110052 0x14f436287dd11d2)) (q (w 0x70c23640438012 0xed40bb842b011a 0xac3b880f11612 0x1f7436885370086) (w 0x14f436786590d8a 0x24166888d07f2 0xa4004802d1462 0x1b4182802e805b))) (q (q (w 0x5dc03d879709e2 0x6c1268555004a 0xb400680110012 0x188401a80688023) (w 0x6c4343810d03c2 0x1b442ea864d0aaa 0x14f436387e9059a 0x4401680290012)) (q (w 0x240ef88448023 0x5ac2158a3e8037 0x1da42498385079e 0x6c078856f0ed6) (w 0x14dc06480730162 0x1b1c41486d112ca 0x14e4362880110fa 0x6e00885550012)))) (q (q (q (w 0x1ddc389838510a5 0x14dc00780f10ed6 0x6c04980910012 0x8bc086816a801f) (w 0x153c58580e90926 0x1754326800f0226 0x21f436387e90da2 0x4429c86c51002)) (q (w 0x1ec3b5400f8012 0x13ba007c009001e 0x17fc0b586ab038e 0x124c13a806903ce) (w 0x2b4434a8035091e 0x17540068505001e 0x21f436387e90da2 0x2400885390d8a))) (q (q (w 0x1c5a004c0091462 0x1e22006c72500ba 0x5d40cb400f8046 0x57c0ec807f01fa) (w 0x2412180d5029e 0x6e1d381548023 0x4a2012c6eb0eb5 0xa600481030142)) (q (w 0x82016c2ed06f1 0x5740d381ab03da 0xa2a010c00902ea 0x14f43688965134a) (w 0x53c014800702ea 0x1fc048815f033a 0xac518800902ba 0x4600880298eea)))))))) (q (q (q (q (q (q (q (w 0x5ea017c1b3000d 0x2dc017403582ca 0x4fc0af8305104e 0x1d401a402f8012) (w 0xd6004813f039a 0x29c0bd801b05f5 0x67425c819b156e 0xac014813f02be)) (q (w 0x58c48f401b8012 0x25c4325849f062a 0xec06685e50bce 0x4fc0af8773041e) (w 0xac00880290036 0x137c0fd40118012 0x147c0d7401b86d6 0x10e00481288053))) (q (q (w 0x4e2026c009025d 0x2415c40558012 0x166004815280af 0x2a202ec0090141) (w 0x240af405f8012 0x1a6004816880c7 0x29a035c00902e5 0x240bd406d8012)) (q (w 0x1d6004817e80e7 0x42a03bc0090315 0x240c640798012 0x1f600485ec80f7) (w 0x642041c009031d 0x240c940858012 0x23600482548117 0x6ca047c0090329)))) (q (q (q (w 0x2407f40938012 0x26600481be812f 0x73204dc0090391 0x240e7409f8012) (w 0x28e00481d68143 0x78a052c0090199 0x2400240a78012 0x2a600481a2800b)) (q (w 0x65a055c0090335 0x2404e40af8012 0x2ce004813e813b 0x53a05cc0090379) (w 0x240a640bf8012 0x31e004815c818b 0x762064c0090239 0x2403f40cd8012))) (q (q (w 0x346004814680ff 0x46a069c00901f1 0x2406140d58012 0x30e1ed80668013) (w 0x19e00883df00cd 0x1e1206bc2390f25 0x5c407e400f801e 0x1e1c06cc24500fa)) (q (w 0x2fc03180110f06 0x36e01580cd018e 0x18c3db80d90f79 0xac06680c7017e) (w 0x2c432687cc81b3 0x18c29e83330da2 0x1fc04880cd057e 0x1b206ec02b018e))))) (q (q (q (q (w 0x6ec15680df8182 0x5c403e87b9004e 0x36412180fd0a3a 0x14031801101ba) (w 0xac06680c7017e 0x1da206cc0db0096 0x1d402240db8022 0xa340d78171048a)) (q (w 0xc4406782ed0066 0x1b440ff864d12ca 0xccc29e86870162 0x24406682bf017e) (w 0x36c01580c700fe 0x33e3ba804581b2 0x64005802901a9 0xab403680bb015a))) (q (q (w 0x33c2d880270376 0x91407e817100ea 0x2fc00280630022 0xac063807f019a) (w 0x1594063806300c2 0x2502013c02b01b2 0x1fc04882bf12ea 0x5c403a87210802)) (q (w 0x31c05f824501fa 0xa601580cd00c6 0x1edc01485b50f7d 0x36c06c80270186) (w 0x130c06a4027808a 0x1b8400e85750032 0xfec02787bf10e2 0xafc3c9879f13ce)))) (q (q (q (w 0x31c03f8091019a 0x11401380670056 0x1eda00cc0d901b6 0x9c022801900ce) (w 0x26c04e80068033 0xac063807f00c6 0x1eec05c8080803b 0x90c2de85b30042)) (q (w 0x36406d8019019e 0x1fc04880cd017e 0x18200cc02b018e 0x90c07e817100fa) (w 0x28940058046804f 0x1f40b88083050e 0x2fc03180dd0f7a 0xac063807f019a))) (q (q (w 0xa606e87748017 0xa2022c8290b99 0x33405f8063004e 0xac00c8505018e) (w 0xa1c33e8046804f 0x2fc03181710106 0xac063807f019a 0x1e1c1b687ce809f)) (q (w 0x1e14007804f00fa 0x1403180110f02 0xac00c80cd018e 0x19c2027c0270186) (w 0x250436c880106da 0xacc3df406180c6 0x1ec4390840100c2 0x30c027800b01ba)))))) (q (q (q (q (q (w 0x18c004801d004e 0x31c06682bf000a 0x12c005c02b0032 0x2c033402781b6) (w 0x11445a404f8052 0x1863cb871709d2 0x125405882ed00d9 0x11453f40678e1e)) (q (w 0x11603080670e4a 0x11406b80490e39 0x740b1804f0b66 0x14dc121802101fa) (w 0x2c06d80270052 0x2fc00280630022 0x31c03f8091019a 0x28c4005c0190056))) (q (q (w 0x26417d40198eea 0x60c0158011128a 0x1b403980a90106 0x2c00280c1003b) (w 0x8601580190166 0x9e00886090f05 0xa604882bf00ad 0x72010c0210ed5)) (q (w 0xac059800b000a 0xfec01488dc803b 0xac031842d13ce 0x204a014c1fb0a9e) (w 0x1c216809b04b2 0x2c405e80b70efa 0x9c00e85fd0b7a 0x8403180110f06)))) (q (q (q (w 0x4601580190166 0x2adc07d809b0e31 0x16f4014801d0162 0xac00c80b300c6) (w 0x9e3b980210022 0x2adc07d809b0e49 0x18c2d8801d0162 0xac00c80b30042)) (q (w 0x60a014c0270022 0x26c02840458246 0xbc182800100f2 0x2d401380290f76) (w 0x8400c80b30022 0x2c015800500c6 0x1e402d80848003 0x2c405e80b7000e))) (q (q (w 0x83c00c80b3003a 0x2c01580630002 0x29c04b80068003 0x240578072800b) (w 0x406080cb018e 0x314021400b8ed2 0x174039401180be 0x240088a25000e)) (q (w 0x2c0154019818e 0x5d403e80048017 0x34417d828d02e2 0x1daa00ec0c700c6) (w 0x18c00c400b8016 0x2e005876c8033 0xa24003804d05f5 0x31c03180c10116))))) (q (q (q (q (w 0x87c4dd40218012 0x32406882bf00b2 0xa2417682fb0622 0x193441480c10042) (w 0x14f406386d10d8e 0x2c03183930196 0x1dd43b680010056 0x31402c400b8ed6)) (q (w 0x9e053800700be 0xa604880b100e5 0x1dc03980c50db5 0xbe04380090172) (w 0x21ca021c00b0056 0x10c3b5404982e2 0x1c4c16983128087 0x1ddc2a7821f0ed2))) (q (q (w 0x2c0fb80870902 0x5d405740438086 0x1daa026c0730516 0x18bc3dc40438086) (w 0x170a027c7870e46 0x10e3b685890086 0xf2028c0010edd 0x2c02180030b6e)) (q (w 0x10e17680de807b 0x32a01ec03d0ed9 0x32c01e40578002 0x9a01ec76d0002) (w 0x31c0b8817500fa 0xecc00e8088804f 0x18c0088ab7007a 0xf41d98089018e)))) (q (q (q (w 0x155410187bd0ec6 0x762c48233007a 0x22ea02cc0710079 0x9e031802701a2) (w 0x21c54887b90ec2 0x12c2fe801d00b2 0x16e00e803d0766 0x12604780490055)) (q (w 0x21c02480630055 0xf42a7842d00a6 0x1d5a024c05b003a 0xa440940538482) (w 0x1da421683fb13ce 0x12401e808700a6 0x7600e805b00b2 0x7600e85d30079))) (q (q (w 0x4643fb853d0f79 0x2872014c03d085a 0x1dd4024c0010aca 0x1e92014c029003a) (w 0x14e00080030d4e 0x21c00180270ebd 0x16241d980310d4e 0x7401480590a0a)) (q (w 0x9e01e85d3007a 0x27c1b5813b0081 0xcd401f86a70ebe 0x1414216858900a6) (w 0x9c02c854f0006 0x9e01e801d0052 0xa429b804b0459 0x9c01e83b3003a))))))) (q (q (q (q (q (q (w 0x9c2b285c2804f 0x1db42c4801d0a0a 0x9e031804c803b 0x18b405081770acd) (w 0x25c003838d0176 0x18c063800901a2 0x5c403e40098002 0x18c06880090746)) (q (w 0x28c43bb802b0053 0x15401687148063 0x31c00c80c10042 0x84389402d8056) (w 0xc401682350056 0x3ba016c76b1462 0x28ec43b803303fe 0xa1c176828b0162))) (q (q (w 0xc603180c702ee 0xb601681210039 0x1dca019c25b0155 0xf6568802d805a) (w 0x124a016c6950059 0x200443e811302d6 0x153c265803d0d8a 0x193452386c70fd2)) (q (w 0x1dc4028853d0da2 0x1dd4016802b0062 0x742de87751462 0x114002402d8ee6) (w 0x18c0018093050e 0xa43bb40058166 0xbb43328a5a8053 0xb4014820f062a)))) (q (q (q (w 0x1dd443a802b00c6 0xa42b285be8053 0xa601685050b12 0x5a018cadf0039) (w 0xb4c3f280950fd2 0x4031877f0e36 0x153c0b68948802f 0x5c021802d098a)) (q (w 0xc42a78019005e 0xac055825b0166 0x74014800307b6 0x1dac000802d0a0a) (w 0x12401640178d2a 0x1b0c0164017802e 0x5e00b87748033 0x43b780190062))) (q (q (w 0x5e00b80030ee2 0x1e003808d020d 0x4455b80c7004d 0x660158063018e) (w 0x31c03183030025 0x1e05780068027 0x247a00ec0170ef1 0xafc03e831102e2)) (q (w 0x2606380630012 0x1f0411a80210019 0x1b443cb864d0012 0x3c011853d109e) (w 0x2600b802b0032 0x21ac064804700d1 0x5d41458287003e 0x18c008808f000e))))) (q (q (q (q (w 0x1dd2003c013018e 0x67c38d40098012 0x3600087a70f32 0x1d403580a301a5) (w 0xac0098009010e 0xaf410f856a801f 0x3c3c387830efe 0x742d585b1000e)) (q (w 0xac004800308e2 0x7ac00e40118002 0x293400640138012 0xdac22c867f0c6e) (w 0x3c10f804f0026 0xe4c00e85ab0b62 0x400484510022 0x740038768801b))) (q (q (w 0xac004800308e2 0xe438c40078002 0x4c2d980010f32 0x742d5800f0eee) (w 0x1e004800d000e 0x16c43ba40099462 0x32a006c01d0012 0x343b9400f8766)) (q (w 0x1bc3668aa2801b 0x46003803b001a 0x443d080650f3d 0x292005c00b0766) (w 0x1c01d806f0bca 0x1e8c2d587a08027 0xac00580b30026 0x1e7a005c017001a)))) (q (q (q (w 0x1c01d8a550022 0x16741d0807a8023 0x2ac2e18035000a 0x96c01580630166) (w 0xec008800308e2 0x83c282800b0aca 0x1da40008007001a 0x260048774800b)) (q (w 0x5c00488330009 0x1a005c393000b 0x5c01b8001001e 0xecc06587a2801b) (w 0x3e00b8001000e 0x127c301863715bd 0x1ed43d6876702ce 0x343dd820f0006))) (q (q (w 0x1c0008009001e 0x3c1ed8033002e 0x1c0048003001a 0x2cc159400d8002) (w 0x34004802b00c6 0x1e8c2858188801b 0xc3d687b50f2e 0x1c0028009001a)) (q (w 0x242d88001002e 0x4602b8006801f 0x4002801b0f4d 0x1c00283fb0312) (w 0x14006804b0022 0x44012878a8023 0x96c00683df0156 0x1c0048003001e)))))) (q (w 0x1eba000c0010016 0xc0078001002a 0x2c004800d0096 0x20cc0044001800a) (w 0x170002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h58 h59 h64 h79 h100 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),Z2348,Z3508⟩,⟨(R u65 Z434 65),Z1378,Z2586,Z3760⟩,⟨Z719,(R u79 Z1596 79),(R Z2856 u117 117),Z3910⟩,⟨(R Z983 u81 81),(R Z2058 u100 100),(R u128 Z3198 128),Z4117⟩⟩,⟨⟨(R u65 Z117 65),Z1227,Z2373,Z3557⟩,⟨Z495,Z1447,Z2639,Z3792⟩,⟨(R u79 Z765 79),(R (R Z1760 u97 97) u100 100),(R u128 Z2903 128),Z3958⟩,⟨Z1033,Z2147,(R u128 Z3246 128),Z4139⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1282 u81 81),Z2420,Z3613⟩,⟨(R u79 Z557 79),(R u32 Z1501 32),(R Z2696 u100 100),Z3840⟩,⟨(R (R Z904 u2 2) u17 17),(R u101 Z1895 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u33 Z4036 33)⟩,⟨(R u21 Z1078 21),Z2200,(R u128 (R Z3313 u96 96) 128),Z4167⟩⟩,⟨⟨(R u79 Z343 79),(R Z1338 u122 122),(R u128 Z2473 128),Z3708⟩,⟨(R Z669 u69 69),Z1543,(R Z2802 u117 117),Z3878⟩,⟨(R Z934 u81 81),(R u101 Z1996 101),(R u121 Z3150 121),Z4061⟩,⟨(R u21 Z1131 21),(R (R Z2273 u76 76) u100 100),Z3433,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1196 32),Z2356,Z3514⟩,⟨(R u65 Z447 65),(R Z1390 u123 123),(R Z2592 u122 122),Z3764⟩,⟨Z723,(R Z1601 u96 96),Z2863,Z3916⟩,⟨Z992,(R u121 Z2100 121),Z3211,Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R Z1234 u96 96),Z2379,Z3566⟩,⟨Z505,(R u21 Z1462 21),(R Z2645 u123 123),Z3823⟩,⟨(R u79 Z773 79),Z1810,(R u121 Z2939 121),Z4018⟩,⟨Z1038,(R Z2164 u122 122),(R Z3263 u123 123),Z4145⟩⟩,⟨⟨Z286,(R (R Z1310 u28 28) u58 58),(R u79 Z2426 79),Z3617⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u32 Z1511 32),Z2768,Z3860⟩,⟨Z921,(R u101 Z1935 101),Z3098,Z4042⟩,⟨(R u21 Z1085 21),Z2211,Z3320,(R u21 Z1085 21)⟩⟩,⟨⟨Z369,Z1353,(R u128 Z2478 128),Z3715⟩,⟨(R Z695 u16 16),(R Z1549 u96 96),Z2811,Z3882⟩,⟨Z954,Z2011,Z3167,(R u33 Z4081 33)⟩,⟨(R u21 Z1144 21),(R u101 Z2310 101),Z3439,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1201,Z2365,Z3521⟩,⟨Z459,Z1422,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3780⟩,⟨(R u79 Z755 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2883 u64 64),Z3945⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2112 u97 97),(R (R Z3232 u59 59) u64 64),Z4129⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2409,Z3572⟩,⟨Z512,(R u85 Z1482 85),Z2677,Z3828⟩,⟨(R u79 Z805 79),(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52),(R u121 Z2943 121),Z4025⟩,⟨(R u21 Z1046 21),(R Z2169 u122 122),(R u128 Z3295 128),Z4151⟩⟩,⟨⟨Z290,Z1315,Z2435,Z3652⟩,⟨Z618,(R u32 Z1515 32),Z2791,Z3864⟩,⟨Z925,(R u101 Z1939 101),(R u57 Z3112 57),Z4048⟩,⟨(R u85 Z1107 85),(R Z2220 u123 123),Z3335,(R u85 Z1107 85)⟩⟩,⟨⟨Z389,(R (R Z1364 u28 28) u59 59),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨Z703,(R u32 Z1557 32),Z2837,Z3886⟩,⟨Z967,Z2031,(R (R Z3180 u58 58) u64 64),(R u33 Z4089 33)⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3488,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1215,Z2369,Z3545⟩,⟨Z478,(R (R Z1441 u76 76) u96 96),Z2626,Z3786⟩,⟨(R u79 Z761 79),Z1755,(R u128 Z2890 128),Z3952⟩,⟨Z1017,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R u128 Z3239 128),Z4133⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),Z2414,Z3579⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2684,Z3832⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4031⟩,⟨(R u85 Z1066 85),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59),(R u128 Z3302 128),Z4163⟩⟩,⟨⟨Z332,Z1326,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3658⟩,⟨(R u79 Z648 79),Z1525,Z2796,Z3873⟩,⟨Z929,(R u101 Z1986 101),(R u121 Z3137 121),Z4055⟩,⟨(R u85 Z1111 85),Z2252,Z3372,(R u85 Z1111 85)⟩⟩,⟨⟨Z402,Z1370,(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),Z3752⟩,⟨Z707,(R Z1579 u15 15),Z2849,(R u33 Z3904 33)⟩,⟨Z972,Z2047,(R u128 Z3187 128),(R u33 Z4101 33)⟩,⟨(R u85 Z1170 85),Z2329,Z3501,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1190 32),(R (R Z2351 u38 38) u45 45),Z3509⟩,⟨(R u65 Z437 65),Z1381,(R Z2588 u122 122),Z3761⟩,⟨Z720,Z1597,(R Z2858 u117 117),Z3911⟩,⟨(R Z985 u81 81),(R Z2062 u100 100),(R u128 Z3199 128),Z4120⟩⟩,⟨⟨(R u65 Z118 65),(R Z1229 u96 96),Z2374,Z3559⟩,⟨Z502,(R u21 Z1452 21),(R Z2641 u123 123),Z3811⟩,⟨(R u79 Z766 79),(R (R Z1761 u97 97) u100 100),Z2908,Z3959⟩,⟨Z1035,Z2152,Z3251,Z4140⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z1288,(R u79 Z2421 79),Z3614⟩,⟨Z558,(R u32 Z1503 32),Z2753,Z3854⟩,⟨(R (R Z906 u2 2) u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u128 Z3095 128),Z4039⟩,⟨(R u21 Z1079 21),Z2201,(R u128 (R Z3314 u96 96) 128),(R u21 Z1079 21)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1339 u122 122),Z2474,Z3710⟩,⟨Z671,Z1544,(R Z2803 u117 117),Z3879⟩,⟨Z936,(R u101 Z1997 101),(R Z3155 u117 117),Z4062⟩,⟨(R u21 Z1133 21),(R (R Z2274 u76 76) u100 100),Z3434,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1197 32),Z2359,Z3515⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),(R Z2593 u122 122),Z3775⟩,⟨(R u79 Z751 79),(R u32 Z1608 32),Z2869,Z3917⟩,⟨Z1001,(R u121 Z2102 121),Z3225,Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2382,Z3568⟩,⟨(R Z506 u76 76),(R u21 Z1467 21),(R Z2646 u123 123),Z3825⟩,⟨(R u79 Z774 79),Z1811,(R u121 Z2940 121),(R u33 Z4020 33)⟩,⟨Z1039,(R Z2166 u122 122),(R u128 Z3291 128),Z4146⟩⟩,⟨⟨Z287,(R (R Z1311 u28 28) u58 58),(R u79 Z2427 79),Z3618⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1512 32),Z2771,Z3861⟩,⟨Z922,(R u101 Z1936 101),(R (R Z3102 u122 122) u123 123),Z4043⟩,⟨(R u85 Z1103 85),Z2214,Z3328,(R u85 Z1103 85)⟩⟩,⟨⟨Z372,Z1355,(R u128 Z2480 128),Z3716⟩,⟨Z698,(R Z1550 u96 96),Z2824,Z3883⟩,⟨(R (R Z957 u3 3) u17 17),(R u36 Z2028 36),Z3168,(R u33 Z4083 33)⟩,⟨(R u85 Z1156 85),(R u101 Z2311 101),Z3446,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u32 Z1202 32),Z2366,Z3522⟩,⟨(R u12 Z471 12),Z1424,(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),Z3782⟩,⟨(R u79 Z756 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2884 u52 52) u64 64),(R u33 Z3947 33)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2117,(R (R Z3233 u59 59) u64 64),Z4130⟩⟩,⟨⟨Z141,(R (R Z1256 u9 9) u17 17),Z2411,Z3574⟩,⟨(R u12 Z522 12),(R u85 Z1484 85),Z2678,Z3829⟩,⟨(R u79 Z807 79),(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44),(R u121 Z2944 121),Z4026⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,(R u128 Z3296 128),Z4152⟩⟩,⟨⟨Z292,Z1316,Z2437,Z3653⟩,⟨(R (R (R (R Z644 u5 5) u9 9) u15 15) u45 45),(R u32 Z1516 32),Z2792,Z3866⟩,⟨Z926,(R u101 Z1941 101),(R u57 Z3118 57),Z4049⟩,⟨(R u85 Z1108 85),(R Z2221 u123 123),Z3337,(R u85 Z1108 85)⟩⟩,⟨⟨Z393,(R (R Z1365 u28 28) u59 59),Z2541,Z3722⟩,⟨Z704,(R u32 Z1558 32),Z2838,Z3900⟩,⟨Z969,(R (R Z2035 u38 38) u39 39),(R (R Z3181 u58 58) u64 64),(R u33 Z4095 33)⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3491,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1220,Z2370,Z3546⟩,⟨(R (R Z484 u2 2) u9 9),(R (R Z1443 u76 76) u96 96),Z2627,Z3787⟩,⟨(R u79 Z762 79),Z1756,(R u128 Z2894 128),Z3953⟩,⟨Z1020,(R (R (R Z2142 u34 34) u41 41) u58 58),(R u128 Z3240 128),Z4134⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1274 121),(R u79 Z2415 79),Z3602⟩,⟨Z554,(R u85 Z1493 85),Z2686,Z3833⟩,⟨Z883,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4032⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2195 u35 35) u44 44) u59 59),(R u128 Z3304 128),Z4164⟩⟩,⟨⟨Z333,Z1328,(R u128 Z2467 128),Z3660⟩,⟨Z650,Z1532,Z2797,Z3874⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R u121 Z3138 121),Z4056⟩,⟨(R u85 Z1112 85),Z2255,Z3418,(R u85 Z1112 85)⟩⟩,⟨⟨Z403,Z1372,(R (R (R Z2567 u34 34) u52 52) u58 58),Z3756⟩,⟨Z712,(R u79 Z1591 79),Z2850,Z3907⟩,⟨Z980,Z2051,(R u128 Z3188 128),Z4114⟩,⟨(R u85 Z1171 85),Z2341,Z3503,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1191 32),(R (R Z2354 u38 38) u45 45),Z3510⟩,⟨(R u65 Z441 65),Z1384,(R Z2589 u122 122),Z3762⟩,⟨Z721,(R u79 Z1598 79),Z2859,Z3914⟩,⟨Z989,(R u121 Z2093 121),Z3204,Z4121⟩⟩,⟨⟨(R u65 Z125 65),(R Z1230 u96 96),Z2375,Z3563⟩,⟨Z503,(R u21 Z1456 21),(R Z2642 u123 123),Z3817⟩,⟨(R u79 Z771 79),Z1808,(R u57 Z2925 57),Z3960⟩,⟨Z1036,Z2156,Z3252,Z4141⟩⟩,⟨⟨Z284,Z1293,(R u79 Z2424 79),Z3615⟩,⟨(R Z562 u76 76),(R u32 Z1504 32),Z2764,Z3858⟩,⟨(R (R Z908 u2 2) u17 17),(R u101 Z1932 101),(R u128 Z3096 128),Z4040⟩,⟨(R u21 Z1080 21),Z2205,(R u128 (R Z3315 u96 96) 128),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1340 u122 122),(R u128 Z2475 128),Z3712⟩,⟨Z690,Z1545,(R Z2804 u117 117),Z3880⟩,⟨Z941,(R u101 Z1998 101),Z3158,Z4063⟩,⟨(R u21 Z1140 21),(R (R Z2275 u76 76) u100 100),Z3436,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1199 32),Z2361,Z3517⟩,⟨(R u65 Z450 65),(R Z1392 u123 123),Z2594,Z3776⟩,⟨(R u79 Z753 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2875,Z3943⟩,⟨(R Z1010 u28 28),(R u121 Z2106 121),Z3226,Z4125⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2388,Z3569⟩,⟨(R Z507 u76 76),(R u85 Z1475 85),Z2674,Z3826⟩,⟨(R u79 Z775 79),(R (R Z1813 u97 97) u100 100),(R u121 Z2941 121),Z4023⟩,⟨Z1040,(R Z2167 u122 122),(R u128 Z3292 128),Z4147⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),(R u79 Z2428 79),Z3619⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1513 32),(R (R Z2777 u38 38) u53 53),Z3862⟩,⟨Z923,(R u101 Z1937 101),Z3105,Z4046⟩,⟨(R u85 Z1104 85),(R Z2217 u123 123),Z3331,(R u85 Z1104 85)⟩⟩,⟨⟨Z384,Z1358,Z2483,Z3718⟩,⟨Z700,Z1553,(R (R Z2829 u39 39) u53 53),Z3884⟩,⟨(R (R Z959 u3 3) u17 17),(R u36 Z2029 36),Z3178,(R u33 Z4085 33)⟩,⟨(R u85 Z1157 85),(R u101 Z2313 101),Z3454,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1205,Z2367,Z3524⟩,⟨(R u12 Z472 12),Z1429,(R (R (R Z2619 u35 35) u52 52) u59 59),Z3783⟩,⟨(R u79 Z757 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2885 u52 52) u64 64),Z3950⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1265 121),(R u79 Z2412 79),Z3575⟩,⟨(R (R (R Z538 u3 3) u9 9) u15 15),(R u85 Z1487 85),Z2680,Z3830⟩,⟨(R u79 Z812 79),(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩,⟨(R u85 Z1060 85),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59),(R u128 Z3298 128),Z4153⟩⟩,⟨⟨Z293,Z1319,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u79 Z645 79),Z1518,Z2793,Z3868⟩,⟨Z927,Z1957,(R (R Z3129 u45 45) u53 53),(R u33 Z4051 33)⟩,⟨(R u85 Z1109 85),(R Z2222 u123 123),Z3339,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,(R (R Z1366 u28 28) u59 59),(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z3724⟩,⟨Z705,(R u32 Z1560 32),Z2839,Z3901⟩,⟨Z970,Z2045,(R (R Z3184 u58 58) u64 64),(R u33 Z4097 33)⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3496,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨Z87,Z1221,Z2371,Z3551⟩,⟨Z491,(R (R Z1445 u76 76) u96 96),Z2630,Z3789⟩,⟨(R u79 Z763 79),Z1757,(R u128 Z2899 128),Z3954⟩,⟨Z1021,(R (R (R Z2143 u34 34) u44 44) u58 58),(R u128 Z3241 128),Z4137⟩⟩,⟨⟨Z173,(R u121 Z1277 121),(R u79 Z2417 79),Z3608⟩,⟨(R u79 Z555 79),Z1496,Z2688,Z3835⟩,⟨Z898,(R u101 Z1889 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4033⟩,⟨Z1076,(R (R (R Z2196 u35 35) u41 41) u59 59),(R u128 Z3307 128),Z4165⟩⟩,⟨⟨(R u79 Z334 79),(R Z1336 u122 122),(R u128 Z2471 128),Z3694⟩,⟨Z651,Z1533,Z2798,Z3875⟩,⟨(R Z931 u81 81),(R u101 Z1988 101),(R u121 Z3143 121),Z4057⟩,⟨Z1128,Z2261,Z3424,Z1128⟩⟩,⟨⟨Z404,Z1373,Z2580,Z3758⟩,⟨Z713,Z1592,Z2851,Z3908⟩,⟨Z981,Z2052,Z3192,Z4115⟩,⟨Z1180,Z2342,Z3505,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1193 32),(R Z2355 u38 38),Z3512⟩,⟨(R u65 Z443 65),(R Z1389 u123 123),(R Z2591 u122 122),Z3763⟩,⟨Z722,(R u79 Z1599 79),Z2862,Z3915⟩,⟨Z990,(R u121 Z2096 121),(R Z3209 u122 122),Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R Z1233 u96 96),Z2377,Z3564⟩,⟨Z504,(R u21 Z1458 21),(R Z2644 u123 123),Z3820⟩,⟨(R u79 Z772 79),Z1809,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z4017⟩,⟨Z1037,Z2158,Z3257,Z4144⟩⟩,⟨⟨Z285,Z1305,Z2425,Z3616⟩,⟨(R u12 Z567 12),Z1507,Z2766,Z3859⟩,⟨Z920,(R u101 Z1934 101),(R u128 Z3097 128),Z4041⟩,⟨(R u21 Z1083 21),Z2207,(R u128 (R Z3316 u96 96) 128),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1341,(R u128 Z2477 128),Z3713⟩,⟨(R Z694 u16 16),Z1546,Z2806,Z3881⟩,⟨Z945,(R u101 Z2000 101),Z3166,Z4064⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3437,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1200 32),Z2362,Z3519⟩,⟨Z455,(R Z1393 u123 123),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),Z3778⟩,⟨(R u79 Z754 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2881 u52 52) u64 64),Z3944⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2109 121),Z3231,Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R (R Z2408 u15 15) u39 39) u45 45),Z3570⟩,⟨(R Z508 u76 76),(R u85 Z1481 85),Z2675,Z3827⟩,⟨(R u79 Z776 79),(R (R Z1814 u97 97) u100 100),(R u121 Z2942 121),Z4024⟩,⟨Z1041,(R Z2168 u122 122),(R u128 Z3293 128),Z4150⟩⟩,⟨⟨Z289,(R (R Z1314 u28 28) u58 58),Z2429,Z3620⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1514 32),Z2790,Z3863⟩,⟨Z924,(R u101 Z1938 101),(R u57 Z3106 57),Z4047⟩,⟨(R u85 Z1106 85),(R Z2219 u123 123),Z3333,(R u85 Z1106 85)⟩⟩,⟨⟨Z387,(R (R Z1363 u28 28) u59 59),(R u121 Z2516 121),Z3719⟩,⟨Z701,(R u32 Z1554 32),(R (R Z2830 u39 39) u53 53),Z3885⟩,⟨(R (R Z962 u3 3) u17 17),(R u36 Z2030 36),(R (R Z3179 u58 58) u64 64),(R u33 Z4087 33)⟩,⟨(R u85 Z1159 85),(R u101 Z2316 101),Z3458,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1214,Z2368,Z3525⟩,⟨(R u12 Z475 12),Z1435,(R (R (R Z2620 u35 35) u49 49) u59 59),Z3784⟩,⟨(R u79 Z759 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u128 Z2887 128),Z3951⟩,⟨Z1016,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z4132⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1268 121),Z2413,Z3578⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),Z2682,Z3831⟩,⟨Z818,(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52),Z3052,Z4030⟩,⟨(R u85 Z1062 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z3301 128),Z4162⟩⟩,⟨⟨(R u79 Z331 79),Z1325,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3656⟩,⟨(R u79 Z647 79),Z1519,Z2794,Z3870⟩,⟨Z928,(R u101 Z1985 101),(R u121 Z3132 121),Z4054⟩,⟨(R u85 Z1110 85),Z2250,Z3341,(R u85 Z1110 85)⟩⟩,⟨⟨Z401,Z1369,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3747⟩,⟨Z706,(R u32 Z1562 32),Z2841,Z3902⟩,⟨Z971,Z2046,(R u128 Z3186 128),(R u33 Z4099 33)⟩,⟨(R u85 Z1169 85),Z2325,Z3500,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1224,Z2372,Z3555⟩,⟨Z492,(R (R Z1446 u76 76) u96 96),Z2636,Z3791⟩,⟨(R u79 Z764 79),Z1758,(R u128 Z2900 128),Z3957⟩,⟨Z1023,Z2145,(R u128 Z3245 128),Z4138⟩⟩,⟨⟨Z179,(R u121 Z1280 121),(R u79 Z2418 79),Z3610⟩,⟨(R u79 Z556 79),Z1500,Z2691,Z3839⟩,⟨Z901,(R u101 Z1891 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4034⟩,⟨(R u21 Z1077 21),Z2198,(R u128 (R Z3312 u96 96) 128),Z4166⟩⟩,⟨⟨(R u79 Z335 79),(R Z1337 u122 122),Z2472,Z3707⟩,⟨(R u79 Z657 79),Z1536,Z2799,Z3876⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R u121 Z3144 121),Z4058⟩,⟨(R u21 Z1130 21),(R (R Z2271 u76 76) u100 100),Z3432,(R u21 Z1130 21)⟩⟩,⟨⟨Z405,Z1375,Z2583,Z3759⟩,⟨Z718,(R u79 Z1595 79),(R Z2855 u117 117),Z3909⟩,⟨Z982,Z2057,Z3193,Z4116⟩,⟨Z1182,Z2345,Z3506,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 55528894275589) (lf 1925327) (lf 1720444884832075870)) (node (node (lf 92919001325701) (lf 131956697071716) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 52232641372183) (lf 3260715)) (node (lf 86321931657363) (lf 29140480991253) (lf 55531981545509) (lf 3244383)) (node (lf 10537361555) (lf 175926021586976) (lf 69826438291503) (lf 126453501706256))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 1695823) (lf 141304291852528)) (node (node (lf 918828892453707908) (lf 17047683198) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 14564384921) (lf 3424567)) (node (lf 30238247673875) (lf 101717107859607) (lf 130857454854342) (lf 3506535)) (node (lf 846764701413228684) (lf 6778691653) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 1543626759) (lf 15301640259) (lf 1543626759) (lf 1543626759)) (lf 8486322024707295297670) (lf 13893165199) (lf 3244303)) (node (lf 114908697059469) (lf 16040452263) (lf 1567302153985949724) (lf 3342661)) (node (lf 118209782161559) (lf 833265998702641304) (lf 1117020816129425576) (lf 3391859)) (node (lf 999903581619568790) (lf 6912860231) (lf 8892402629997261095088) (lf 10469859356))) (node (node (node (lf 1677795335) (lf 126458065109076) (lf 1677795335) (lf 1677795335)) (lf 8560118009301034123428) (lf 132505178579089) (lf 3178789)) (node (lf 1220629) (lf 97318524493969) (lf 140202699579599) (lf 3178833)) (node (lf 1261025489527685128) (lf 8523341883) (lf 132507057823949) (lf 3408255)) (node (lf 10805813401) (lf 5436399625) (lf 1745077) (lf 15302156388)))) (node (node (node (node (lf 1335429) (lf 139649252048936) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 5436448837) (lf 14093884496544365527102)) (node (node (lf 756688309946753156) (lf 15772467302) (lf 756688309946753156) (lf 756688309946753156)) (lf 7315267629) (lf 1540282755446259734) (lf 3178801)) (node (lf 117108525670547) (lf 169328347742228) (lf 1603340847750348836) (lf 3228003)) (node (lf 12550627475) (lf 175926021586976) (lf 140203907735783) (lf 16644177936))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 6375989319) (lf 3227907)) (node (lf 113809185431687) (lf 7449485359) (lf 16711884953) (lf 3359035)) (node (lf 47832447000599) (lf 101167352037526) (lf 130857387475110) (lf 3309933)) (node (lf 14966595735) (lf 55531042021381) (lf 1657386792662171728) (lf 16644243480))) (node (node (node (lf 9597689991) (lf 876611) (lf 9597689991) (lf 9597689991)) (lf 1333091880732508196) (lf 1712209) (lf 3178773)) (node (lf 7674566190327676371080) (lf 8781505959783715618958) (lf 1576312102422495310) (lf 3408201)) (node (lf 12282159239) (lf 1116994424494424216) (lf 1007723) (lf 3449251)) (node (lf 1318945) (lf 56630687948871) (lf 1007715) (lf 139648446742556))) (node (node (node (lf 1677795333) (lf 16644735060) (lf 1677795333) (lf 1677795333)) (lf 8560118009301034107016) (lf 6107603027) (lf 3227943)) (node (lf 29139004465171) (lf 132503030833321) (lf 17248805081) (lf 3473749)) (node (lf 119309428007063) (lf 69823216705591) (lf 1080994218402152652) (lf 3539327)) (node (lf 319523) (lf 1477224662940811272) (lf 16712016057) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 893005) (lf 140754603065566)) (node (node (lf 95117487743109) (lf 16107044971) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 122609976533143) (lf 3375413)) (node (lf 99516071190661) (lf 846777897163456660) (lf 61029808136231) (lf 3424613)) (node (lf 2214830101) (lf 581699) (lf 140203907735727) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 15772074038) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 7449731087) (lf 3350935)) (node (lf 13892706439) (lf 7449600047) (lf 745555) (lf 3375425)) (node (lf 10268893331) (lf 136901614297269) (lf 132506789404841) (lf 3375473)) (node (lf 14966546583) (lf 125907840311429) (lf 1657386792527724592) (lf 98966515908636))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 5436448785) (lf 3424537)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 1827035) (lf 3539273)) (node (lf 7896026202252887867526) (lf 12685107355) (lf 7584194661) (lf 3391869)) (node (lf 1297054836503805968) (lf 127008023109831) (lf 811059) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 14362173526) (lf 2751602697) (lf 2751602697)) (lf 10994736881380318609442) (lf 1744981) (lf 3408169)) (node (lf 46731190542357) (lf 1080961229026328744) (lf 140752388292768) (lf 3408215)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 1957999) (lf 92368640737296)) (node (lf 1368227) (lf 647245) (lf 1007707) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 12080472116) (lf 1089541) (lf 1089541)) (lf 25841275035655) (lf 15906480325) (lf 140203706269886)) (node (node (lf 112711552868493) (lf 17046683755) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 118761685827734) (lf 3506485)) (node (lf 117108525670533) (lf 1396149973036711958) (lf 1612349146650951718) (lf 3359079)) (node (lf 88521223348365) (lf 1630403) (lf 140203773255855) (lf 13087473688))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 16040730831) (lf 3383707)) (node (lf 26940249612297) (lf 11879702671) (lf 745501) (lf 3506497)) (node (lf 12282175639) (lf 101716973658265) (lf 136904835899561) (lf 3482023)) (node (lf 14966513807) (lf 1026932878448541828) (lf 141303419314353) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 101716168335497) (lf 14027448465) (lf 3195163)) (node (lf 82814444134824463330082835) (lf 7583703081) (lf 17114587343) (lf 3293515)) (node (lf 18143619751945) (lf 103915996946589) (lf 7584194605) (lf 3506557)) (node (lf 10805780625) (lf 963883583311200390) (lf 2040021) (lf 14227767331))) (node (node (node (lf 92918464454791) (lf 139652339056726) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 119311307415701) (lf 3522857)) (node (lf 46732801187861) (lf 3557187603) (lf 6913040483) (lf 3539287)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 69826572574799) (lf 13087408144)) (node (lf 29139809902597) (lf 1695949) (lf 1007725) (lf 116559507521576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771959336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 1794243) (lf 1720444884832075838)) (node (node (lf 92919001391241) (lf 16644866148) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 1540282755446358086) (lf 3309867)) (node (lf 99516071190675) (lf 169328347856932) (lf 1603340847750594628) (lf 3293535)) (node (lf 12550643867) (lf 21475344432) (lf 110620845065368920025317422) (lf 9664552976))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (lf 30239724199943) (lf 5436465223) (lf 3162371)) (node (lf 1171471) (lf 1433647) (lf 136903762043033) (lf 3473719)) (node (lf 47830433718291) (lf 855785096552431766) (lf 130857454854310) (lf 3539303)) (node (lf 846764701413179532) (lf 5704818693) (lf 62129856946257) (lf 10201423896))) (node (node (node (lf 2617434119) (lf 15302418532) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 16040845519) (lf 3457297)) (node (lf 114910844559503) (lf 12819226767) (lf 1826911) (lf 3211591)) (node (lf 12282159251) (lf 1116994424628740264) (lf 893035) (lf 3506547)) (node (lf 999903581619568782) (lf 6912925767) (lf 9445818464107209818288) (lf 15771861020))) (node (node (node (lf 2751537159) (lf 14227955796) (lf 2751537159) (lf 2751537159)) (lf 8560081976655523119240) (lf 16174948497) (lf 3227941)) (node (lf 15944596496403) (lf 132503030849705) (lf 14967038159) (lf 3375445)) (node (lf 1261025489527668744) (lf 4228309039) (lf 132507057823917) (lf 3441023)) (node (lf 10805813393) (lf 5436383241) (lf 17249018089) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 663629) (lf 141304358887647)) (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 12617996332616565440534) (lf 3211569)) (node (lf 86321931657349) (lf 103916265447589) (lf 15638241477) (lf 3342691)) (node (lf 981886983818403986) (lf 21475229728) (lf 132507192058063) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 7449731143) (lf 3252619)) (node (lf 11745239183) (lf 4228243495) (lf 1117012018962530456) (lf 3391803)) (node (lf 47832446984211) (lf 104465886920854) (lf 132506789404901) (lf 3211631)) (node (lf 14966841505) (lf 97926681115943859833552900) (lf 1657386792662171696) (lf 139648178307096))) (node (node (node (lf 10134560903) (lf 1925187) (lf 10134560903) (lf 10134560903)) (lf 1333088032240467976) (lf 7583965263) (lf 3211543)) (node (lf 7674638247921714299016) (lf 1450033) (lf 1576329145188302926) (lf 3424585)) (node (lf 14429642887) (lf 1531963) (lf 1941739) (lf 3187075)) (node (lf 2214830105) (lf 47834057990151) (lf 1007699) (lf 11275624488))) (node (node (node (lf 2751537157) (lf 139652204838996) (lf 2751537157) (lf 2751537157)) (lf 385069) (lf 5704933395) (lf 3309863)) (node (lf 46732801122323) (lf 132503030833297) (lf 17248755921) (lf 3490133)) (node (lf 119307280490633) (lf 69823216672815) (lf 1080994218402152620) (lf 83572547584016)) (node (lf 417827) (lf 180324605132808) (lf 16711884985) (lf 2031651)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 14027432133) (lf 140754603065534)) (node (node (lf 112709673787525) (lf 16108052592) (lf 112709673787525) (lf 112709673787525)) (lf 11879686285) (lf 122060287959238) (lf 3391797)) (node (lf 117108257235077) (lf 1499191) (lf 1612349146651181126) (lf 3457381)) (node (lf 88521223397525) (lf 680003) (lf 140203773452495) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 100949364644900102929432590) (lf 3449251)) (node (lf 13892968591) (lf 7449468943) (lf 6376087579) (lf 3408193)) (node (lf 100615582834835) (lf 101717107875993) (lf 136904835915945) (lf 3408241)) (node (lf 12819062927) (lf 125908377182341) (lf 132507192107185) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 7583965201) (lf 3473689)) (node (lf 1204243) (lf 3288702993) (lf 14967038159) (lf 3162443)) (node (lf 1253401) (lf 12819325083) (lf 62129722662989) (lf 3416479)) (node (lf 10805813401) (lf 127007486173319) (lf 679987) (lf 548899))) (node (node (node (lf 2751668233) (lf 15772336214) (lf 2751668233) (lf 2751668233)) (lf 1433773) (lf 5704933397) (lf 3424553)) (node (lf 29138736029701) (lf 1080961229026328720) (lf 140752388227232) (lf 3424599)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 69826572574823) (lf 98965710602256)) (node (lf 1351717) (lf 745549) (lf 1007675) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 13758931085) (lf 17249067257)) (node (node (lf 95118293049477) (lf 17047576702) (lf 95118293049477) (lf 95118293049477)) (lf 12684992653) (lf 122060220711062) (lf 3522869)) (node (lf 7822230218758660702340) (lf 1396146124410372118) (lf 131407277777095) (lf 3408231)) (node (lf 6936696433977169445004) (lf 1613893) (lf 8855513644349823500462) (lf 116558433779736))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 14027448463) (lf 3211529)) (node (lf 82208726765350394861289480) (lf 16040468655) (lf 696397) (lf 3522881)) (node (lf 14429659287) (lf 136901614280873) (lf 136905372803241) (lf 3506545)) (node (lf 14966841487) (lf 1026937276495052932) (lf 132506789224625) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168319113) (lf 132505178595473) (lf 3326235)) (node (lf 10134659219) (lf 62125695639569) (lf 1827023) (lf 3342667)) (node (lf 10330320810210796666888) (lf 103916332548268) (lf 7315693613) (lf 3539325)) (node (lf 1319065) (lf 1035941177349128326) (lf 2039989) (lf 14228414548))) (node (node (node (lf 92919001325703) (lf 126459138850916) (lf 92919001325703) (lf 92919001325703)) (lf 1433763) (lf 118761551593620) (lf 3162411)) (node (lf 46732801122309) (lf 3959873587) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 69826572574767) (lf 116557896908816)) (node (lf 55528894308389) (lf 1679555) (lf 25502367852) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1053962173398220994) (lf 1720444884831944766)) (node (node (lf 756688309476966532) (lf 139653278580836) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417261) (lf 1540282755446358038) (lf 3326251)) (node (lf 117108257235091) (lf 169328347856916) (lf 1603340847750594596) (lf 3318163)) (node (lf 14698127515) (lf 21475344416) (lf 110621361578709332567638062) (lf 15771762704))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 6376005711) (lf 3187075)) (node (lf 1216014783430647814) (lf 3288719399) (lf 16711885013) (lf 3506487)) (node (lf 30238247673863) (lf 104465954168998) (lf 1071984270166769830) (lf 3178861)) (node (lf 12819112091) (lf 6778560517) (lf 62129856946225) (lf 15771828248))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 16040714383) (lf 3522833)) (node (lf 114908697043081) (lf 16040583343) (lf 69825364451415) (lf 3342663)) (node (lf 14429642899) (lf 1116994424628740248) (lf 909419) (lf 3539315)) (node (lf 999903581619536014) (lf 5839052807) (lf 9445818464106941382832) (lf 131951865233436))) (node (node (node (lf 13745036271621) (lf 15772319828) (lf 13745036271621) (lf 13745036271621)) (lf 8560118005452542083208) (lf 1080978823360118928) (lf 3309861)) (node (lf 29138736029715) (lf 132503030849681) (lf 17114587351) (lf 3391829)) (node (lf 119307280507029) (lf 8523341879) (lf 132507057627309) (lf 3473791)) (node (lf 10805780625) (lf 180325276237892) (lf 17249018073) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 630853) (lf 141304358887615)) (node (node (lf 9887797112474236461060) (lf 16644882534) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 122610110881991) (lf 3244337)) (node (lf 99516339658901) (lf 12416622757) (lf 1062977070777794724) (lf 3375461)) (node (lf 1286173) (lf 1597507) (lf 132507192058031) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 5302181903) (lf 3293443)) (node (lf 13892722831) (lf 7449468967) (lf 1794139) (lf 3277119)) (node (lf 47832446984199) (lf 101717107974313) (lf 128108608659625) (lf 3285391)) (node (lf 10403111055) (lf 125908377247941) (lf 13577312605488510795824) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508168) (lf 5436465169) (lf 3375385)) (node (lf 7674638256168252850316) (lf 3288719401) (lf 14967070935) (lf 3457353)) (node (lf 14429905047) (lf 11585104751532957909018) (lf 1958123) (lf 3219847)) (node (lf 2214830097) (lf 56630687883271) (lf 1007667) (lf 12080021539))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 6107619411) (lf 3326247)) (node (lf 15944596496389) (lf 132503030800529) (lf 140752388292816) (lf 3539285)) (node (lf 119309428007061) (lf 11732696719070832541742) (lf 1080994218401956012) (lf 85771570872336)) (node (lf 811043) (lf 180325276237832) (lf 1153058409375531192) (lf 2031779)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 15906513101) (lf 140754602934462)) (node (node (lf 95118293082253) (lf 2031723) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 999917878962077846) (lf 3424565)) (node (lf 117110136316053) (lf 34638307581975) (lf 1612349146651181094) (lf 3506533)) (node (lf 86322065875085) (lf 811075) (lf 140203773452463) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 16644489270) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 14027448519) (lf 3514795)) (node (lf 927837190414786694) (lf 11879702695) (lf 14899962010) (lf 3440961)) (node (lf 118207768879251) (lf 136901614297257) (lf 136905372803301) (lf 3441009)) (node (lf 14966546575) (lf 1026937276964839618) (lf 141303419363537) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 2031683) (lf 11208417415) (lf 11208417415)) (lf 97318121824393) (lf 12396716465226540220432) (lf 3490073)) (node (lf 1543675923) (lf 7583703085) (lf 17114587351) (lf 3195211)) (node (lf 18143619768341) (lf 104466222637210) (lf 62129722662957) (lf 3441021)) (node (lf 10805813393) (lf 127008023044231) (lf 1666398938913718322) (lf 1335363))) (node (node (node (lf 79790579942186610048679940) (lf 131955757547606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417379) (lf 5704818709) (lf 3457321)) (node (lf 46730922074117) (lf 3691421747) (lf 1153043564894748832) (lf 3473751)) (node (lf 7969822190145161576596) (lf 12819292335) (lf 62129856897103) (lf 100065222246416)) (node (lf 29140078370853) (lf 745551) (lf 8523833435) (lf 11274838056)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 15906480269) (lf 17249067249)) (node (node (lf 112710479093893) (lf 16644964464) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 14564384981) (lf 3359031)) (node (lf 7822230220957683957892) (lf 1396149973036613654) (lf 128108608413863) (lf 3424615)) (node (lf 720662262378037388) (lf 5704884293) (lf 9372026984762365821102) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 14966972615) (lf 3178765)) (node (lf 82209907429036952849072136) (lf 12819226791) (lf 696349) (lf 3547567)) (node (lf 100615582834823) (lf 136901614280857) (lf 1117024664621465828) (lf 3539313)) (node (lf 855771900466610318) (lf 1630279) (lf 9445818464107210014928) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 128105521225897) (lf 16174948557) (lf 3244321)) (node (lf 10403111059) (lf 7583703057) (lf 2089183) (lf 3359055)) (node (lf 1261025489527685140) (lf 1564735) (lf 7315497005) (lf 3359103)) (node (lf 1319057) (lf 5436399685) (lf 1876181) (lf 14362632278))) (node (node (node (lf 84122371432581) (lf 15301697636) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 1761367) (lf 3195179)) (node (lf 83417800140907063963435012) (lf 3691405331) (lf 1876069) (lf 3342685)) (node (lf 1269787) (lf 1144019321196298414) (lf 62129856700463) (lf 117657408552976)) (node (lf 55528088969221) (lf 1695939) (lf 2089087) (lf 125355600674856))))) (node (node (node (node (node (lf 1204357) (lf 16644374568) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1679437) (lf 1720444884026638398)) (node (node (lf 756688309946753158) (lf 15435915366) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288703013) (lf 1540278906820018198) (lf 3522861)) (node (lf 99516339626131) (lf 1387137825643986964) (lf 1603336999258325028) (lf 3514795)) (node (lf 120407060603027) (lf 175926021586976) (lf 110621361574202983892762670) (lf 131951059927056))) (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 7449747535) (lf 3195139)) (node (lf 9731956871) (lf 4228259887) (lf 14564368537) (lf 3522871)) (node (lf 47830433718279) (lf 104465954168982) (lf 127558852591782) (lf 3244397)) (node (lf 12819112087) (lf 55531042086981) (lf 62129722499121) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 8781650092566125265038) (lf 3490067)) (node (lf 6493974569610265067656) (lf 16040452239) (lf 69825364418639) (lf 3375433)) (node (lf 118209782145171) (lf 1116994424628641944) (lf 876643) (lf 3252619)) (node (lf 999903581216882830) (lf 6912794631) (lf 9445818463007429755056) (lf 16644276252))) (node (node (node (lf 22541666164741) (lf 131955623329876) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 5839167571) (lf 3211559)) (node (lf 46730922074131) (lf 97318390276241) (lf 17114587343) (lf 3424597)) (node (lf 101715631349911) (lf 8523341871) (lf 130307497500845) (lf 3506559)) (node (lf 303139) (lf 1477224662940811272) (lf 17249018041) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 7315497029) (lf 141304358756543)) (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 119311441649815) (lf 3309873)) (node (lf 117108525703317) (lf 12685058213) (lf 1892455) (lf 3391845)) (node (lf 1946378261) (lf 565315) (lf 140203907735759) (lf 10939990040))) (node (node (node (lf 10000375941) (lf 12214689846) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 7449862223) (lf 3326211)) (node (lf 11745222791) (lf 4228243471) (lf 778331) (lf 3350935)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 136905372803303) (lf 3342703)) (node (lf 12819062935) (lf 117111747289221) (lf 1657386792661942320) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 1333091880732491784) (lf 7583965261) (lf 3408153)) (node (lf 7674638256168252850312) (lf 7583703087) (lf 17114587355) (lf 3490121)) (node (lf 118209782145159) (lf 12819341499) (lf 1941613) (lf 3375485)) (node (lf 2214797329) (lf 98531217821735768159698950) (lf 811091) (lf 12080930868))) (node (node (node (lf 1677860873) (lf 126458199326806) (lf 1677860873) (lf 1677860873)) (lf 876591) (lf 5839151123) (lf 3375401)) (node (lf 29139004497941) (lf 797232803100295312) (lf 122060287901856) (lf 3359063)) (node (lf 119309428007049) (lf 12819325111) (lf 1067481769849749676) (lf 10939924496)) (node (lf 1351843) (lf 180325276221448) (lf 1040507) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 14027432077) (lf 1153061708313116862)) (node (node (lf 112710479126669) (lf 2031851) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 122060287959190) (lf 3473717)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 1612345298024710182) (lf 3539301)) (node (lf 103914386186381) (lf 1614019) (lf 131407143362735) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 14966989007) (lf 3547567)) (node (lf 1187857) (lf 12819243183) (lf 745557) (lf 3473729)) (node (lf 10268893319) (lf 136901614297241) (lf 132506789388457) (lf 3457393)) (node (lf 14966841499) (lf 954875284410613892) (lf 141303419314385) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 2031811) (lf 13355901063) (lf 13355901063)) (lf 128104984289447) (lf 16174948559) (lf 3522841)) (node (lf 1812127763) (lf 3288670225) (lf 1827031) (lf 3244363)) (node (lf 18143619768329) (lf 103916399665309) (lf 7584194637) (lf 3473789)) (node (lf 1319069) (lf 1035945575865442498) (lf 2040037) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 16644751446) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 1531270608053633044) (lf 3506473)) (node (lf 46732801155093) (lf 3959857203) (lf 140751985574048) (lf 3490135)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 62129856897071) (lf 9664225296)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 8523833403) (lf 13087604776)))) (node (node (node (node (lf 4630585349) (lf 16644472884) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 1062963875027648652) (lf 17249018097)) (node (node (lf 112711552966797) (lf 139654083887216) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 16711885015) (lf 3408183)) (node (lf 1237015) (lf 105015777091735) (lf 131407143297191) (lf 3457383)) (node (lf 846764701413228692) (lf 6778626117) (lf 9372022478413690945710) (lf 125354526933016))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 16040714439) (lf 3211535)) (node (lf 82209907429036952849055752) (lf 11745419407) (lf 630813) (lf 3178821)) (node (lf 118207768879239) (lf 136901614182553) (lf 1080992019110461608) (lf 3359091)) (node (lf 999887088542466190) (lf 5839118407) (lf 9445818464107210014896) (lf 126454307012636))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 6789194545579406164104) (lf 14027432081) (lf 3326241)) (node (lf 84672462880915) (lf 91882494582086001678942224) (lf 17114587355) (lf 3457359)) (node (lf 1261021641035644936) (lf 4228341815) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 88521223381137) (lf 4765294601) (lf 1876149) (lf 15301640227))) (node (node (node (lf 92918464454789) (lf 15772450916) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 52232641470535) (lf 3244331)) (node (lf 83418980732527781374738436) (lf 1482805) (lf 59930162520101) (lf 3211615)) (node (lf 1270064574820999186) (lf 4228259873) (lf 69826438291535) (lf 125353990062096)) (node (lf 55528894341157) (lf 1794255) (lf 69826438225983) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc42451c3c30905 0x83608b820d06b2 0x229608b82090621 0x1212453c5ef0c09) (w 0xa640cd48a988ce 0x172c3024297852e 0x71402b84468533 0x22ae15b82bb09b6)) (q (w 0x1ccc387c7530e1d 0x18e43778488915b 0xc12457c1610c9a 0x22ce17a88b181ee) (w 0x1bba270c4e10925 0x22de36388b58ebe 0x22e61e183eb0912 0x1d4245dc75f0d39))) (q (q (w 0x4a40ae48bd8ea6 0x23062b98602917f 0x1214461c8b50c99 0x18142e68318918b) (w 0x18cc31a87630d4a 0x201a31ac6f30dee 0x1dc03d878905ae 0x136c2688404918f)) (q (w 0x232e2e984849193 0x125a466c2f50631 0x1d7c3ae48cf8276 0x1cca469c74f11a3) (w 0x3bc18248d5917a 0x5e246cc5d311af 0x13e428948db83b6 0x1bbc3af86e291bb)))) (q (q (q (w 0x23863a986b291bf 0x11da471c74d0da9 0x1cfc2ea48df91be 0xcf4403473f8c72) (w 0xdec14143398672 0x239e3a4869491cb 0x23a638f87390de9 0xc8a475c8bb0d21)) (q (w 0xde419348ed86f2 0x23c63a986e491df 0x1a4a479c6390d21 0x1d2437348f591c2) (w 0x23de26b84968dcf 0x120c47cc5cb0c01 0x1fc419f881e91f7 0xd9430243398672))) (q (q (w 0x23fe3af86b091fb 0x1d3a32cc74d0cb1 0x192c09749018ebe 0x192e45d86b0825f) (w 0x240e3e3833f0f5d 0x24163d881150f71 0x1cc2483c1d3037d 0x242e38c89098ebe)) (q (w 0x243640f811510d1 0x1b62487c8ad0b61 0x9c41fb86830e0a 0x10b421888fa9223) (w 0x10c61028310885b 0x1a1613886310d09 0x141a47dc2330645 0x139446749138ba2))))) (q (q (q (q (w 0x4340878810919f 0x1d4c3494905920a 0x1fb442b8016922b 0xccc19f883490af) (w 0x24663838698922f 0x11dc183891b8dd6 0x1ba248fc2f5123b 0x11dc490c7130e72)) (q (w 0xdc414149238a0e 0x23fe47f875c86e3 0x23d41c549258712 0x24a638386ea924f) (w 0x5ca495c91b08ed 0x135c24a492d83c2 0x24c63af8718925f 0x174c23b49338e1a))) (q (q (w 0x1a0e3418270926b 0x24de0ed84dd09e9 0x16bc484c9090eb9 0x24ee48486029273) (w 0x12d249ec185037d 0x4d400b4187830e 0xca43e8493f827e 0x4cc00b494183e2)) (q (w 0x250e42d8837027a 0xc6a4a2c64b0709 0x1d5231cc6390d3a 0x239e182869d91ce) (w 0xc124a3c7490ea9 0x22ec3a7494991ea 0x1e4c19887949297 0xcdc19e880a929b)))) (q (q (q (w 0xd9418b494d929a 0x25463588384929f 0x254e0858101002d 0x25561b28945062d) (w 0x19c23a8c8e10ea1 0x924470c6930ea6 0x255e0fd82d90606 0x1ad24acc10b02f5)) (q (w 0x1d6a4adc6730e92 0x90c1a0495d8c6e 0xfdc471872a92bf 0x1bca4b1c58312c3) (w 0x259e3b189658e92 0x1d2436549698906 0x1a9c4ae85fa92d7 0x1d8c3a486a092bb))) (q (q (w 0x25b630283170d43 0x18a24b7c0710ed5 0xc33f89718e8e 0x19ce3a4867292e7) (w 0xfdc00189710dad 0x25d617a830292e3 0x1b224bbc5c90a09 0xe224bcc6e50ea6)) (q (w 0x174418b497b86ca 0x25fe17a831692fb 0xdf24c0c1fb0a0d 0xd4e0e281bf06a6) (w 0x140a317c6310c5d 0x1c1c37b46318b9e 0x9224c1c6a50def 0xd944bf498583f6)))))) (q (q (q (q (q (w 0x26262e78476930f 0x120a4c5c4e50c21 0x23d41c2498d88ce 0x16f24c8c305131f) (w 0x184a14ac5c5052a 0x1234308499386f2 0x176442e49958bda 0x16f414a856e932f)) (q (w 0x266621e83d8852b 0x94c11e499b8c22 0x1d442fd499d856a 0xc6a4d0c38b133f) (w 0x15642fd49a39306 0x1b3e38386ce934b 0x269e12683ed0cee 0x195a4d4c5a50bf5))) (q (q (w 0x1cc1f646578c6e 0x26b607887b09357 0xa4d7c5d71029 0x2212314c62b0c52) (w 0x175c436462b8bae 0x26ce22485bc9363 0x16fc2e284150add 0x26d60c181c0882b)) (q (w 0xfaa4dbc11f0639 0xe8440a49b980e6 0x26f6342872e9377 0x19e24dfc3a11055) (w 0x18dc35346798c6e 0x270631b869a8d4f 0xf924b9c97304e1 0x55c1f549c38d92)))) (q (q (q (w 0x19fe33f8270938b 0xfda4e3c5c90a05 0xd5c14146d78dae 0x1ce439b435786b2) (w 0x27261d083e48e6f 0x137c4e5c1850969 0x1a4c3a9864e939b 0x274638786c8939f)) (q (w 0xf924e9c2d91309 0x19c24eac3a10d9e 0x18dc39e49d78e1e 0xc1a31bc6bb0b62) (w 0x1ce436649d981ee 0x26b24edc6530d9b 0x25e423b49ad81ee 0x277604781a292f3))) (q (q (w 0xd524efc6b50711 0x1bc3b849e18306 0xe6c23b49e380e6 0x279e478864e93cb) (w 0x188c00149e988ee 0x22d434846238c4a 0x27ae39c86748c4b 0x230c24349ed8ca6)) (q (w 0x268e4d1848693df 0x18624f8c12905ea 0x27044ec49f386f2 0x27d6092816093b3) (w 0x19424fbc1850809 0x27e635a86518e92 0x7c44ce49fb82ba 0xf661cc83d8933b))))) (q (q (q (q (w 0xac42c183611379 0x58a4dec6010c0a 0xbd418d49fd80d2 0x18cc3b188fc93ff) (w 0x174c24346338de6 0xe2c4fc81608de7 0x280e2eb885e9403 0xc9a502c06d115d)) (q (w 0x3cc0b14a078bce 0x282e0fd824a9413 0x67a506c94512fd 0x1641ec4a0f8302) (w 0x284e04a80cc9423 0x57432a89190609 0x276e4ed81609233 0x282a50ac2eb0199))) (q (q (w 0x60406f4a1780e6 0x186250dc1091433 0x1c542844a1d86e6 0x1d7c3374a1f8e0e) (w 0x288e0e981749443 0xc0a4a9c7c912a6 0x12444cc498f931e 0x238c37f44918732)) (q (w 0xd441ad48e387ee 0x266615f80b486a3 0x2202512c2dd070d 0xb5c1c54a278bae) (w 0x260e4c184869453 0x1d5a515c13911dd 0x173433a85fb0e72 0x19d62a8895713a6)))) (q (q (q (w 0x2042467c4a3119d 0x24242d549d38bb2 0x4e41934a2d8c02 0x28c62f788fc945f) (w 0x9cc4ab8415113d 0x8f4404888505ea 0x26742eb8821106e 0x17b42ed8337067e)) (q (w 0x7c410a889b0952 0xe644ca899a92af 0xcdc19f823c932b 0x255c30982bd132a) (w 0x27c24abc05903e2 0x23ac182499588ce 0xe24325831c9337 0x267626e86108c97))) (q (q (w 0x239c2fd49f18a3e 0x21e408f88f69467 0x1bac23b84670636 0x1a643a987070d3e) (w 0xe8407b88b30d26 0x175c2ec888510d6 0x26544354a3585ea 0x28d424f84a510f2)) (q (w 0x176c4104995877a 0x1eac41b8995146b 0x147c4ab89f1042a 0x19c450b49958a3a) (w 0x3dc18486930ea6 0x22144358a1783f6 0x176c41085d70bb2 0x1eac4ca82351012))))))) (q (q (q (q (q (q (w 0x147410a895713e2 0x11044fb49578a3e 0xe6446481c50382 0x202433a862a932b) (w 0x255c30f8215113e 0x17ec2e5847693e3 0x1d2438387550dd6 0x22cc1d086950d32)) (q (w 0x2214435855101ee 0x8d441b85d70bb2 0x255c30f889f13e2 0xc6c08f89528d2b) (w 0x1a4c3a9869f097a 0x1641cc81f1042a 0x119c4d1469385ea 0x20408f893f10f2))) (q (q (w 0x1f240f0817b02ea 0x1a4c18280e101f2 0x202411a883705ea 0x179c442886b0cea) (w 0x1eac25485d70bb2 0xef40f882150d2a 0x255c30f889f0732 0x1a561cd847a8d27)) (q (w 0x28d249fc5c90a06 0x19e412446938d26 0x27c64fd838a92a7 0x1c324fbc1cb0715) (w 0x186c34949fb8ebe 0xcdc517469392ae 0x28be2e8850492af 0x1d2434d8711060e)))) (q (q (q (w 0x1a6e3ad87550d7a 0x16aa51ac0730499 0x1724304493b9276 0x173c28946098a26) (w 0x114c1f64a37890e 0x28ee05580ce9473 0x1d7251ec5730c01 0x24e43004a3f93f6)) (q (w 0x29063a487629273 0x202a521c0950345 0xfba522c5db064a 0x251c3884a478d92) (w 0x124a4a3c5090bf6 0x13342494a4989a6 0x293626e86149497 0x14542fd89010e31))) (q (q (w 0x121a480c4f90aa2 0x1c6a527c51911d2 0x1641944a518ea6 0x10fc2ce4a5380ae) (w 0x295e4e883ea94ab 0x29662bf85811221 0xfaa52dc5cf0a2d 0x1d2439a4a5d916e)) (q (w 0x298638e85ab14bf 0x1452531c7310b5d 0x1340bc4a6194c2 0x17bc2b9890094cb) (w 0x15cc2a88a609203 0x22b42d54a6789f2 0x1c463a4871094d3 0x1d72490c9210a05))))) (q (q (q (q (w 0x290438e475d91e6 0x24e62f7893891e7 0x2326407881b1191 0x1b9238fc7390e3d) (w 0x26ec23b46e594a2 0x115c27a4a4188ce 0x29ae26b84f494a3 0x29b622b84d309e9)) (q (w 0x1c62537c4cd09e1 0x15442fd47199442 0x29c61de85289443 0x29d610a8a738ae2) (w 0x251e1d08551128d 0x1bae2a88a1f0dd5 0x147624c851d0651 0x1c4a50fc11f0651))) (q (q (w 0xa40ba47138e72 0x14bc2f64a7782f2 0x297c3654a798c3e 0x114c1f785b10d97) (w 0x47c1934a5f80e2 0xef42934a7b86ba 0x296c2434a7d842a 0x153c1cd841e94ff)) (q (w 0x2a0e24e84969503 0x2a16014802b0621 0x2a1e433857310c1 0x1bba544c3c310e9) (w 0x121c28386ef93f6 0x27ee27c83c30742 0xfba545c04f0a4d 0x10740504a8d88a6)))) (q (q (q (w 0x18be31780028143 0xca2547c07107dd 0x8ec1944a91809a 0x2a561e185189527) (w 0xdc254bc0ab0389 0xb04192437186ee 0xc9c15e83289533 0x16bc36583ec9537)) (q (w 0x145254ec4530ae6 0x135424b4a9f89f2 0x2a8e2b886189543 0x2a9616c82d70f0d) (w 0xc9235dc6bd0d75 0xafc0e24aa786ba 0x16c2554c3750646 0x118c0684aab88a6))) (q (q (w 0xf0c27c8516955b 0x1bae3758476955f 0x1daa38ec7490e39 0x130c278474988a6) (w 0x2ace2f789469563 0x180a55ac13902e9 0xd7430a4ab78bde 0x287447286149573)) (q (w 0xdcc30a48e58b12 0x1444cc4abb8506 0x167e2a6859e9333 0xf5a2cdc54d0b35) (w 0xe641ed43d78732 0xed61cb83b487b7 0xee21dbc397076d 0xe5c1dd43b9872e)))))) (q (q (q (q (q (w 0x8f60f8823c8777 0x8fa120c1f10481 0x15342ce423f83e2 0x15a62a585688b3b) (w 0x15aa2b6c54b0ad9 0x152c2b7456b8a96 0x8460f782108adf 0x28aa109c1ef0425)) (q (w 0x153452a4abd865e 0x157e2a1855e94ab 0x8b2114c1e90451 0x7a4115422d83d2) (w 0x8ae1c783aa83d3 0x16121d5c391079d 0x15142c343cf8a8a 0x160e2a285828b0b))) (q (q (w 0x80a27dc54709f5 0x1fbc4a1420383ce 0x250e0eb89948b0f 0x297a216c4c70859) (w 0x151452c499585b6 0xae615c88aa94b3 0xa316c62d0005 0x191c06c40038c4e)) (q (w 0x189e33d827081b3 0x9c2323c67d04e1 0x1a1c14642718d02 0x19ee354834c851b) (w 0xfda1a6c6ab0699 0x1b541fb467d8da6 0x1a1e36c83f68d03 0x10ca1fbc6db07ed)))) (q (q (q (w 0x1b7c21946a98dba 0x1aae38484fa8867 0x175227dc70b09f5 0x1d142ea46d38e82) (w 0x17563a185d48dab 0x1aa233dc75f0cf5 0x1d4c1a646a98ebe 0x1b4e3a986d2869b)) (q (w 0x10ca321c7390c85 0x1c1c32a44338e72 0x36638380d88cab 0xa32322c6bd0c89) (w 0x1d2c313428d8d7a 0x19f63a5867c8c4f 0x191a001c74d0005 0x1d3434046478e9a))) (q (q (w 0x198e3a386628d03 0x1aaa334c7470cd1 0x1cb413846ab8e8e 0x1af6382870284e3) (w 0x1a1a316c7050c59 0x1abc32d46878e0a 0x19b6357866c8cb7 0x5a32fc6af0cbd)) (q (w 0xff400b46af909e 0xe5e1cb801687fb 0x5a36cc84d002d 0xe6400b438d871a) (w 0xfee1fd80168733 0x5a201c403002d 0x210c00b46db8fee 0x1b7e41d80168dbb))))) (q (q (q (q (w 0x5a381c85b002d 0x20fc00b470590a6 0x1c2641280168e0f 0x5a385c847002d) (w 0x203c00b472d8f32 0x1d063bc80168e73 0x101200bc7b7002d 0x1f5c2024015802a)) (q (w 0x2e00584048e87 0x1d0a008c0110809 0x1f9c35744058fce 0x1b663f286d88d5f) (w 0x13ea1c6c7d50719 0x7b435544fb83da 0x1b6e3e586da8d57 0x1b7a36ec7e10db9))) (q (q (w 0x1fbc38146df8fb6 0x1c163f487048e07 0x1c22383c7dd0e0d 0x1f8c38547098fa2) (w 0x1cb63c7872c8e17 0x1d0239cc7cf0e71 0x1eb400b47418ede 0x1d0e0fd8508802f)) (q (w 0x1d160fd89130605 0x1d1e17c82f712e5 0x1d2e184830503f2 0x1d1648a870f0e89) (w 0x2c008801510ad 0x4cc42b474d912e 0x28bc1814753827a 0x1d544e087110ebf)))) (q (q (q (w 0x7ec2a885fb0eb6 0x1de611a85268edf 0x1e663b486a70631 0x1eb62b0845d0b79) (w 0x1ede16e85511555 0x18a23ebc3c3102d 0x1214244846f078a 0x20742b988168fcf)) (q (w 0x203e1d088848fef 0x209626c845709d9 0x1c3c45e893f1441 0x20ee3db85510e66) (w 0x20fe09e81330db5 0x1ce2421c6351151 0x148a423c13d0266 0x1c4c282484d846a))) (q (q (w 0x1dbc18185c90d2e 0xc0a427c55103f6 0x17344274853924e 0x11a44b8476f8ede) (w 0x1ad41c5446988d6 0xc12427c1630ca2 0x216e48a88f1126a 0x22ae10d822112e5)) (q (w 0x18a2489c14d064d 0x35c0bf49278242 0x24d610f8a9e81af 0x24fe2b884c30c21) (w 0x16aa4b8c2d90715 0x1cf2517c5430a8a 0x51406f4a5f8cae 0xc62555c1070302)))))))) (q (q (q (q (q (q (q (w 0x4860908abf85fa 0x145a560c0a70389 0x1b2c1f74ac3843e 0x2b1e071862c958b) (w 0x2b2627c85730a25 0xfba565c5cd062d 0xc6a566c0730742 0x443814acf843a)) (q (w 0x31a568c89b0016 0x249a569c0a7012a 0x15442814927824a 0x2b561c783951082) (w 0x2b5e2a185490bf5 0x217c56cc5ef1441 0x2b76271849495b7 0x2b7e0a2814b10ad))) (q (q (w 0x2b8615382a90c05 0x2b2e15382a51596 0x1422344c6270d11 0x19f43704ae38046) (w 0x2b961bc86148dc3 0x2b9e15382a50639 0x58a022c0450a2d 0x144a574c06701ea)) (q (w 0x112575c429085e 0x18a434640458086 0x2bb62e883188d1b 0x140a577c5890b89) (w 0x7f45714af189f2 0x15242a2860095c7 0x2bd6208850295e7 0xe1257bc55b0bf5)))) (q (q (q (w 0x271c2fd4af986c2 0x27d602f89f4938f 0x1b7257dc0210495 0x2bf600580150022) (w 0x2bfe0fe8067049d 0x27b60b189ed049d 0x140a580c14d0655 0x180a581c5430a8e)) (q (w 0x163c3084b058bee 0x2b422d80cc960f 0x1a1c394855e9613 0x2c3639785829617) (w 0x2c3e16682d10d05 0x2c462c682390a45 0x5400580110e0d 0x23443024b1390e6))) (q (q (w 0x1ab41b64b158d62 0xe244ad824c86db 0x256e1b886148d5b 0xe1258bc6bb0709) (w 0x8541254b15962a 0x1ad41c24b198656 0x27e40b14b1b8ca2 0x2c7e38c824c963b)) (q (w 0x92a590c3a507d5 0x13e410f850713ae 0x2c9658e83889647 0x1c8a593c5890c21) (w 0x267c1c24b298d4e 0x226c00a8ad09657 0x2cb6272885895a3 0x13e410f8b1f0a2d))))) (q (q (q (q (w 0x2cbe0a688ee963f 0x126a598c2150651 0x1c3c2814b33877a 0x2cde17280cc966b) (w 0x2ce635888bb0631 0x8f23a8c7510715 0x8f629385210582 0x1ab24efc65113bd)) (q (w 0x23443014b3b843e 0x1844162859a967b 0x17bc3004b3f8c2a 0xa0c1b986129683) (w 0xa525a1c2eb05ca 0x25c0d14b458b1e 0xb9405580cc968f 0x16441bd86129693))) (q (q (w 0x2d3605380c69697 0x17125a7c71d0d69 0x1b141d54b439686 0x2d461cf8af48d8b) (w 0x98a344c68905bd 0x89418b4b538482 0x108c2894b5586c6 0x1cac1e74b57884e)) (q (w 0x33c01380cc879f 0x2d66209874c804f 0xc925adc2d30715 0x1a4c2914b5d845e) (w 0xf6a5afc5fd0a42 0x124228dc51b087e 0x47c191449180ae 0x6fc16180b496c3)))) (q (q (q (w 0xffc2688b638382 0x2d9e369876096cb 0x28b62b985ef1459 0x24ea5b4c8bd1441) (w 0x16a249dc5510bde 0x1eda5b5c6f50e6e 0x1842562c453158a 0xf0c54e4b6d8a36)) (q (w 0x128409d88f6953b 0x2dc62a7850c96df 0x5da545c04d1515 0x5ea5b9c329009a) (w 0x22d44514b7580fa 0x2de60a0849896ef 0x126424b843d07b5 0x2df609b817896f7))) (q (q (w 0x144a5bfc07703b2 0x5ea5c0c5750782 0x144a5c1c1750096 0x2e161e188a3127e) (w 0x1b6a52dca5b1145 0x12125c3c1010216 0xb1454c4b89916a 0x50c0a486da9533)) (q (w 0x2e361e184889717 0x1aa25c7c055047d 0x22d42bc83bf085a 0x23a4289442d91a2) (w 0x145a5c8c4890d53 0x24242d44b9391d2 0x248a484c573147a 0x1d3a5cac4f90742)))))) (q (q (q (q (q (w 0x24c451b4b97967a 0x25ac3b14a37916a 0x23cc3014b9987de 0x248649084769737) (w 0x1412318c63108ed 0x6c40ce4b9d89f2 0x4a424341a98352 0x58403787768363)) (q (w 0xc125cfc1c903c6 0x176c4064ba185ea 0x61425e87b49747 0x25625d2c5d91072) (w 0x76c2784ba78102 0x26a64d486029753 0x1d843a78bab8706 0xbd4369873f0d66))) (q (q (w 0xd942f783950726 0xe4c1c881b0975b 0x2ec648d8304975f 0x7122c8c5910c2d) (w 0x13ba5d9c617058e 0x118c2794bb583ba 0xd9439f8950976f 0x72430e88590bde)) (q (w 0xe541c984ef09da 0x2e9442a4bb985ea 0x2ce05981c4974b 0x185a5ddc05d07d5) (w 0xe325dec58f09b2 0x2efe22b80150016 0x71249bc61d126d 0x3e41824bc18876)))) (q (q (q (w 0xe541c789809787 0x2efe22e8bbe978b 0x185a059c4db0165 0x18745264bc789ba) (w 0x254e4a987169793 0x1c5a5e5c45909e9 0x230c0ae4bcd9382 0x2cd43784bcf890e)) (q (w 0x1cfc3488304966b 0x2f4e51f850297a3 0x5c247bc49f11ed 0x6bc30a4bd58106) (w 0x1a5c389850697af 0x2f6e17a873e97b3 0x2efa5eecb390709 0x21445dc8bbf9096))) (q (q (w 0x2d9c5184bb9975a 0x137442c8bdf8bde 0xbd41ca83930986 0x2f8e2eb884097c3) (w 0x2154254861b1751 0x21645dc8ba297cb 0x2e9442a84a917ca 0x2f844064bb99046)) (q (w 0x208c5dc8be58bb6 0x2f6c3864bb990aa 0x176c2eb8ad5101a 0x26e25edc3950726) (w 0x13ca5f3c7210d9e 0x195c25e87b5173e 0x20e409481b10df2 0xe4424f84a5107a))))) (q (q (q (q (w 0x187c2764b9f8726 0x2efc5f28b9f17d3 0xd943014b9f8c3e 0x2fae22484ee97cb) (w 0x1e5c5cf8bdb10a1 0x21542f78ba51772 0xbd42ea4b9f9046 0x2e962f783950726)) (q (w 0x2f5e55084d517ad 0x2f5c41e88df175d 0xe4c2ec883901ee 0x2ee43cb8823071e) (w 0x21545cf88590c36 0x2ebc07b88de973f 0x127c252883d1072 0x2e7c5d7c38f0726))) (q (q (w 0x2ee43cb8823101a 0x2e7e42a85db10aa 0x125a5dcc1dd09e9 0x127c5ebc49300ae) (w 0xbd45ef8b2c97b7 0x2e8c26183950726 0x2cb65cf882317b6 0x149c02a849f0931)) (q (w 0x784278449987aa 0x2f6e0eb84f0973f 0x186c30a81a509e1 0x22b42d441a589ba) (w 0x22dc0d848ad8a06 0x2e8a5f6c3eb17bf 0x216430f8851175a 0x2fc62618bda97df)))) (q (q (q (w 0x1bdc25e898d0f6a 0x17644068839174a 0x69442c8bef0bb6 0x2cb441e88230722) (w 0x12a45d78796834b 0xc62596c5db101a 0x2ebe17a8ba586ca 0xe3c1c980f708ed)) (q (w 0xf944e88ad497df 0x208a5f9c38f0722 0x6960d28b2d965a 0x253a5fac06f02c1) (w 0x33a4a7c7230d4e 0xbd436942b98572 0x2fe60e5838497ef 0x21525fdc45d09dd))) (q (q (w 0x137427941a5834a 0xe4c4f4815c97fb 0x445df4bff871e 0x15b25dfc4571096) (w 0x72c0ae456d853e 0x2ec65d884769803 0x185a601c6250609 0x2b5221cc4370872)) (q (w 0x2142602c7550e22 0x186c30f8859175a 0x301c5f084ec980f 0x13ba411c82310aa) (w 0x208c5d14be183ae 0x4a45d7482390aa 0x2ee626e8bb89747 0x301e16e84530b5d))))))) (q (q (q (q (q (q (w 0x12d2604c53b10a1 0x2fca0d2c4d1034a 0x2efc5f9c8510bae 0x208c2248855034a) (w 0x2efe4b586b4834b 0x11742248bf310a9 0x21545968823034a 0x208e16c85ae834b)) (q (w 0x2cb6230809701a1 0x1a225f9c9e702bd 0x1502344c8490fa6 0xf6c24945418486) (w 0x212611b82648fa7 0x2152605c23504c9 0x4f45b94c0d8bae 0x303e1bc832a96e7))) (q (q (w 0x130c608c44909e5 0x305618086d29827 0x305e1c7839308ed 0x2f1456a8c090fe9) (w 0x7843da4ad59082 0x305c07080f902ea 0x2f1625481a5066e 0xe440f08bbb02f5)) (q (w 0x12f43da810b071e 0x2f1409e8133071a 0x2b5438a86cf1252 0x30340d283370952) (w 0x176441c85db101a 0x17bc6028a2095ab 0x187c30d885110b2 0xcdc2548ad50bda)))) (q (q (q (w 0x2b566068841034a 0x21525ddc2d7049d 0x8d41944ad595aa 0x30160ed8174978b) (w 0x13ba604c04f16f1 0x7840b84c0d8986 0x30662508aa0982f 0x18741fc84571689)) (q (w 0x306e465831a968b 0x6724f0c37313c1 0x3544b94c1d812e 0xc5c5aa831b06be) (w 0x307e15d859c92e7 0x2abc1e1824707d5 0x104425783f6848f 0xda41b589109843))) (q (q (w 0x145c15682289847 0x3ec3174c258a26 0x543964c2781d6 0x30a63d2800b0022) (w 0x22ec09488cb0631 0xd3c1414c2b916a 0x843178c20985b 0x30be18183050bf6)) (q (w 0x30c6019802904bd 0x12523a3c7470609 0x1de2619c1410942 0x2b3c1014c358a5a) (w 0x19fc3168663025a 0x11142cd4c378d06 0xe8428342c7858e 0x79c0f583028b37))))) (q (q (q (q (w 0x30e6358838283d7 0x5724fdc46713f5 0xb5c5924b1b9636 0x6640654b2580da) (w 0x176c3f54199819e 0x7b40f3859a9877 0x7b61ba832283cf 0x30f623181e5019d)) (q (w 0x58a47cc8f90909 0x90c1a34c3f80da 0xd943508602868f 0x148c21f83d89883) (w 0x4f403d81709887 0x311e09c8bc4988b 0x7ae61d81eb0f99 0x29323e6c58916bd))) (q (q (w 0x12a42f64c3b86ba 0x312e07086949893 0x13da626c4dd09e1 0x14bc3e64437886e) (w 0x79c5e681ea8f9b 0x175c3ef85d90fb2 0x118c53541e78fd6 0x8d4199832883d7)) (q (w 0x79423184f48fb3 0x1e5e56a87968fbf 0x13ea355c3950d55 0x10742b644fb872a) (w 0x1fae5f787968adb 0x3072412c61d1049 0x150c6104a6b83c6 0x2f361998c4495ab)))) (q (q (q (w 0x2d125bdc00d16f5 0x2ffc3cb4b458802 0x2c960e78b2497df 0x222216c4c70859) (w 0x10b2043c087000a 0x13e44c040898896 0x79c0768ac6885b 0x25be039896e81db)) (q (w 0x2e124c0cc1508ed 0x1842563c71b0de2 0xc0a5c2c59309b2 0x141a5ffc2f51382) (w 0x92c5ff871707be 0x307627c821f0a2e 0x2eda610c201060d 0x246c1844bb78c3a))) (q (q (w 0x1b963728aae988b 0x306e45d88b51835 0x313e2378123090d 0x2f641834c518786) (w 0x314e25584f097b3 0x57462ac8c31151 0xb7c344868c98af 0x25f428a468983ce)) (q (w 0x25f61e185128d1b 0x4a40af4c5989f2 0x2bf643f8afc98b7 0x99262ec03d0451) (w 0x47262fc07b0466 0x132a08ec00d000a 0x121a630c6810dfe 0x154c2814c638786)))))) (q (q (q (q (q (w 0x62a632c5cf073e 0x62e0e281c703a6 0x319e09582fd0635 0x79c311864901f9) (w 0x263421283ec81fb 0x4445ba4c69877e 0x4d4081817496eb 0x31b62ca861898d7)) (q (w 0x3f221bc43709e1 0x31be094812b025a 0x13ca638c4d50935 0xab42d74c7388ba) (w 0x73c5ad4c75854a 0x2ce659c838296b7 0x30b263bc36505ea 0x6740cf82c30536))) (q (q (w 0x1802161c1c1120e 0x2442616c5f5098a 0x31e60f384c5098e 0x1d6c63dc6bb0705) (w 0x22c617b88b098fb 0x31fe22f84590015 0x29624dec1e71379 0x79c3a54a5983ce)) (q (w 0x22ae0f388aa8e97 0xa311c1e70c45 0x79c234400383ce 0x18be0f3862e88d3) (w 0x18b2314c1e70c51 0x79c341462d83ce 0x1a160f386848d07 0x189a33fc1e70cfd)))) (q (q (q (w 0x79c323462783ce 0x9c60f382708c8f 0x24423f3c1e70fcd 0x79c587491183ce) (w 0x249e0f38926961f 0x308a4b9c1e712e5 0x79c3a34c2383ce 0x30be0f38c2e8e8f)) (q (w 0x30da613c1e7184d 0x11242e341e783ce 0x14cc29c887a986f 0x40408588569903) (w 0x18b433581e89907 0x321e3168682990b 0x2642644c3c70a2d 0x14b42914c8b81ee))) (q (q (w 0x7ec3fd4c8d846a 0x20c12f4c8f90da 0x324e2cf85c09923 0x199258bcb170ed1) (w 0x5e2332c2030c5a 0x19a41144c958106 0x1ec0bc42298cfe 0x1d4e5d3875310ae)) (q (w 0xf9264bc62f07ed 0x7ec1834c99877e 0x99c01582609937 0x1d263a487a6993b) (w 0x327e07b80ef0f71 0x328614f829d0345 0x130252bca570a05 0x199237dc67d0df6))))) (q (q (q (q (w 0x199618183050042 0x4ba651c20f0a19 0x9c41b6412f8006 0x8dc1ea852684e3) (w 0x329619a832686db 0x325a653c3710c31 0x8545384ca9873a 0xbd4094831894e3)) (q (w 0x32b6286887e9957 0x1482657c1fb049d 0x32c62a6852300b2 0x153411d8a530a51) (w 0x5e406d817a9967 0x32de10f897e996b 0x24ea65cc5ef1181 0x3dc0af4cbb8ae6))) (q (q (w 0x32fe2ac8910997b 0x226a660c5d112f9 0x2e3c19346138c26 0x254c2824b8f864a) (w 0x330e089817a92a7 0x306a662c3c307c9 0x15442d54cc78252 0xc6c2e981b09993)) (q (w 0x333608581709997 0x62a667c12b0909 0x3346006805700a6 0x1a7a532c05514c9) (w 0x17bc40d897f16d2 0x334e43f85db1126 0x187c66ac4630b79 0xd4a66bc54b0a9a)))) (q (q (q (w 0x32b266cc05700a6 0x32b62a5839b0742 0xbc41778cd7112d 0x1f7a66dc27f04f2) (w 0x14bc44b4cdd89ae 0x9fc13c82f119b6 0x336c299889699b7 0x21362a6884c99bf)) (q (w 0xd741b286191135 0x127c1ec4ce18a9a 0x29e42eb8cd299c7 0x226c10a825319c6) (w 0x2d7c2918cb10a42 0x153467088970a66 0x20c2658ccdb0802 0x9745e28cb1029a))) (q (q (w 0x336c6588831109a 0x334c65983d899a7 0x8d4426852904ba 0x10042a68cb11062) (w 0x337c291452999b6 0x25b202cc54d00b2 0x176c40d85ef05ea 0x85444b869306ca)) (q (w 0x130c2a68cdf0a46 0x97428e4cb18a52 0x12346588831109a 0x1004248805907b2) (w 0x149202cc52919b6 0x1482200c54d19be 0x336c2a6840104ae 0x17244be405980b2))))))))) (q (q (q (q (q (q (q (q (w 0x15344c544019182 0x6de0db819e891b 0x14762a6861b1339 0x216c38d4529912e) (w 0x26762eb887e9317 0x228a658c14d0645 0xa6645a88d10532 0x1f0c0d0802f033d)) (q (w 0x69c0d784bd0d5e 0xd6c43281430292 0x176c2ec83250652 0xa061408279066a) (w 0x22cc659c8f50705 0x334e16585db1036 0x334c66dc5d910c9 0x226c140883106ca))) (q (q (w 0x2b52140c8970a52 0x17ec113857f184e 0x25fc30188fd060a 0x22ec4688915117a) (w 0xbd41c186b10d66 0xca2669c5ef06ca 0x206a66fc33f0272 0xb2c42585db19a6)) (q (w 0x992425c0591112 0x20c2669c0810412 0x17644328cdf1096 0x226c44b82810f4a) (w 0xcd419242818a52 0x212e1ae83651062 0x22aa66fc5db1035 0x229a670c2f705f2)))) (q (q (q (w 0x335c1774ce5924a 0x9fc13c828105e2 0x335e5eb87d28503 0x225a673c3a10859) (w 0xf0c52d42818502 0xf340968a7e94b7 0x6f4307890694ff 0x4dc0648171032a)) (q (w 0xde45264195814e 0x120c3778ce68c1f 0x21942ed84671036 0x1bbe43983c30bb2) (w 0x130c483c1dd09e5 0xbbc401847d0dde 0x14d443f85bb0b72 0xa0413f827905e2))) (q (q (w 0xbba2ddc0591112 0xbc42dc849f19ba 0x21cc140827f04f2 0x339c66d45bb8b76) (w 0x7ec12786710e1e 0x21fc02c88890596 0x16ec3d280730a6a 0x9fc13c82f11006)) (q (w 0x32ea2ddccdf0502 0x224c29c887f0596 0x226c14085bb0a76 0x1bbe02c88890a52) (w 0xd741b28cb11061 0x14a444d86ef1963 0x1bbe14085bb04ba 0x25f449887311991))))) (q (q (q (q (w 0x14e443f84f90596 0x16ec29d88930ae6 0x2224294889b0502 0x53424d428180b2) (w 0x16ee09d84948a53 0xa0614086ef10e5 0x225a377c073049d 0x130c45142818502)) (q (w 0x4be075812e99bb 0x8fa5b0c35d16c1 0x244212ac04d04aa 0x176c44b4ce98aee) (w 0x33b6165838a99d7 0x74c677c5e514c9 0x94c4328bc30f86 0x2454189827f0482))) (q (q (w 0xa0417a80590d66 0x176444b8ceb1036 0x7246774bc3912e 0xc4c1208bc319da) (w 0x94c44b805904fe 0x179444b4bc38502 0x42c25e87c28bcb 0x17940bd8cb50d5e)) (q (w 0x8cc13f805904aa 0x2f0c41885d910ca 0x72444b828104a6 0x281c0d584968bcb) (w 0x9540a084a302f2 0xa04129827f00b2 0x6ae44b8bc31062 0xd741c38b4f155d)))) (q (q (q (w 0x85444482cb140e 0x1640d588730bca 0x20c414085d710fe 0x20c409c88971786) (w 0x95c44b8c491786 0x2aba0d5c28104a6 0x1644448cad1316 0xa041288257042a)) (q (w 0x219407b85d710fe 0x33ac40d88970bb2 0x21ca0d5c1ab0f4a 0x225c2f681ab093e) (w 0x6ae140825304ae 0x224a128c5d7112d 0x186c30f889b14ce 0xb2c0d5825110fe))) (q (q (w 0xa0410a80591112 0x275c4c241ab912e 0xb2c29a887f19ce 0xa0410a80591112) (w 0x9e41788803112e 0x335202cc1ab04fe 0xbc4177854b0a9a 0x16413c81ab04fe)) (q (w 0x6ac17888970c3e 0x225c66f827f04f2 0x21fa02cc89719b6 0x206c10a85d70cea) (w 0x224c19a88030bb6 0x152c2a680590b7e 0x2b241ee85ae8357 0x1c3c498873d085a)))))) (q (q (q (q (q (w 0xb64338866f0cf2 0x1642df88930ae6 0xb64377854b0a9a 0x153402c85bf1126) (w 0x226a128c1fb0a96 0x176c40d82511326 0xcd440183370f4a 0x15340d585231112)) (q (w 0x251465541ab933a 0xd741b2861284a3 0x17bc2fd42538a9a 0x14744e0889b0eb6) (w 0x200c19f87a51166 0x21fc43285510ede 0x176c2eb85d91036 0x16fc44981ab1062))) (q (q (w 0x6ae2a5854d00b2 0x216c34f42559892 0x21fc07b8cab0742 0x21cc2ed85d71036) (w 0x1e94252849f10ca 0x94c0d585ed04aa 0xe84233892084a7 0x127c3d2887301ee)) (q (w 0x213444484f90952 0x206c2f6876f1006 0x15442ec88650bb6 0x16fc44985d710fe) (w 0x20c42a5854d00b2 0x19920d5c1ab04a6 0x32dc182831901aa 0x2694510822705ea)))) (q (q (q (w 0x270435385ef130e 0x32e43b088bd0ed2 0x8544c3425386ca 0x153442685231062) (w 0x32e410a884a84ab 0x1a9c12a88891202 0x28843a788d10eb6 0x206c30d889b0bde)) (q (w 0x6ac30f88930bb6 0x9543b7880284ab 0x206c0d5861f1126 0x19aa0d5c99d0bb6) (w 0xc2212acc250c5a 0x2de4439425783e6 0xef41e188310f4a 0x1b3c1f48b23159a))) (q (q (w 0x7ec3c2871500e2 0x200c2248463085a 0x224c29d85c30742 0x6ac02c854b0a9a) (w 0x21cc2338ac684f3 0xe84281870f091a 0x222427c85d910ca 0x14e443f85510a66)) (q (w 0x9fe0d5853b1126 0xa062f78b690e35 0x2f4a177c0f710b5 0x32c44328cb90742) (w 0x2a7c43982150bb2 0x226c2b9828118b2 0x14ec449855104fe 0x222429c887f09f2))))) (q (q (q (q (w 0x25f213fc1ab0a66 0x27441f242f19216 0x17c448843dd8a06 0x200c2f1827e891b) (w 0x339c66f427f8356 0xe841f286c90e1e 0x21cc1e185d910ca 0x21fc297888904fe)) (q (w 0x170c22481ab0a6a 0x1642a588930a9a 0x176c13c881a80b3 0x1642ec8865093e) (w 0x14d443f852f1112 0x5d202cc1ab1126 0x178c02c4279821e 0x154c48840598356))) (q (q (w 0x232c3cc451d8aaa 0xd940948a310c6a 0x15364b48a3c8a97 0x2b222a9c6cb1355) (w 0x1dbc66f45558502 0x16613f805910fe 0x173c13fc71d12f9 0x15cc51e854d0ec6)) (q (w 0x175c02c45e38786 0x17960fd830280b3 0x2882309c3651675 0x23fc1c1463598fa) (w 0x14c1ed46759972 0x6ac2f480588d5f 0x6ae1d0847680b3 0x17a607b83a110b5)))) (q (q (q (w 0x1bbe26b849d09dd 0xf0c23684c50905 0x8406a8c868f0b 0x1e9631387248f33) (w 0x93a3e1c62d161d 0x1152401c1f705a2 0x50c50d44558dc2 0x7f41d485068dc3)) (q (w 0x20c61b08b049037 0x18a2425c07307dd 0x16c2426c67f043a 0xb641c1486585b2) (w 0x48c093862e90e7 0x22262f985fa90ff 0xf62449c32d064d 0x17bc51e489b80ae))) (q (q (w 0x261616a8382928b 0x262e2d782890b51 0x332a4c9c2cf0d05 0x2676094803f007a) (w 0x1a0a4e8c14d1505 0x225a4ebc36706c2 0xcbc193405980b2 0x172428a48978272)) (q (w 0x286e03883ec940f 0x333251ec3331455 0xd7c4884a678102 0x2c8e0968628958f) (w 0x2cee1c1824512fd 0x126a53fc22714fd 0x14c0df4b4f87b6 0x2f0e07d862896d3))))))) (q (q (q (q (q (q (w 0x2f4e02f812702bd 0x32b621784250b5d 0x121a658c12d0c5d 0x332e43f862f079a) (w 0x71402882bf047d 0xafe0eb8c0f06f2 0x1f221d3c3a715e9 0xafa57ac7b3181e)) (q (w 0x10ac5a042bf89ba 0x6aa666c4c70906 0x13745db4cd588ce 0xde430e861699b7) (w 0x33ae2c484dd19bf 0x33b631784b707ed 0x23c40d54cef878a 0x33ce023824a99e3))) (q (q (w 0x57a67ac40b1095 0xf7e23b848707be 0xb742d84cf788ce 0xfdc1e2862e99f3) (w 0x33f6477882099f7 0x314a67fc1fb0611 0x340e2388d0183ae 0x131426384bb07ed)) (q (w 0x21fc1df83f69a0b 0x7fc1844d078722 0x9161228a9e9a13 0x325e1d183bf192d) (w 0x93a57dc01b15f5 0x1cfa685c01b0042 0x16a2686c5490a8e 0xc22687c4230856)))) (q (q (q (w 0x3ec0974d1183ea 0x17d41fb412f8f2e 0x3456144824e9a27 0x148202dc0a700b5) (w 0x12dc36b4d178b12 0x19b41164d198976 0x8b61df83c307ee 0x286a157c2af0149)) (q (w 0x14411f4a1b8892 0xe741e28c9680a3 0x71422286189a37 0xfe01f8cf29a3b) (w 0x121c021803b0495 0x7c4192403f807e 0x36609580d899e7 0xfaa68fc12b090d))) (q (q (w 0x2afa690c3c500c6 0x10941f24abf8256 0xa0e02c82829a47 0xd5a20ac0590829) (w 0x1644a1435780b2 0xa5602c82949287 0xdc2472c05911c9 0x16455d437180b2)) (q (w 0x2e02c800a9577 0x52008c0590021 0x1645a1401580b2 0x256e02c895a9687) (w 0xb0a63fc05918fd 0x16465342c380b2 0x17cc17d873e80b3 0x34960058738994f))))) (q (q (q (q (w 0x1a0a693c1490645 0xf842d84d2986c6 0x308e6118c6087c3 0x1c22581c3a11605) (w 0x2aea695c00b002a 0x121a696c61506f6 0x10a46914d2f877a 0x540088d249a47)) (q (w 0x81c2b1850c9a4b 0xfcc2654d318a6e 0x1cdc2d543f187e2 0x2c00a86da87e7) (w 0x2d2e5a58aba9a67 0xa0a2c8c37b0b21 0x3dc3ca4d3586f6 0x1146124d379016))) (q (q (w 0x34e60478036984b 0xe0a69dc5cd0605 0x34f61818665050e 0x121a69fc1cf0ed9) (w 0x141a6a0c12d078a 0xb1c0e24d4389f2 0x2ece1bd8bb29a8b 0x351e3d380f71039)) (q (w 0x26b43c680f90f25 0x352e0eb84f29a93 0x353640a80f70f3d 0x2aea636c37b18d9) (w 0x20c0bd4d4f9766 0x14262a885089aa3 0xddc1b883570861 0x10c608f88ee86e3)))) (q (q (q (w 0x354e25784bb18c1 0x31a6aac1d71a91 0x8d41634d578156 0x23ee09e88fa9ab3) (w 0x356e17182e90505 0x23b40e28d590c31 0x198633082029ab3 0x35761ba836f0505)) (q (w 0xb0a6afc43f0c21 0x13746804d618302 0x35960ff83029ac7 0x4ba6b3c571180d) (w 0xba42df4d6981ee 0x34ca6b5c5310b12 0x446954d338022 0x2dde5bb870c9a57))) (q (q (w 0x2afc0f4c2ab03d1 0x4dc0b842ab98ce 0x4c46b04d6d80f6 0x32a61d18ca89ac3) (w 0x8341ab8d5d16b9 0x3d43174b5d914a 0x50c3964d6f81ce 0x35ce1c78ca89ae3)) (q (w 0x180a6bac40b07c9 0x4c6b04d778af6 0xee01d83ea9af3 0x35ee61a8a551919) (w 0x35f607081db02e1 0xe0a6bfc28b0605 0x26944eb86030b4a 0x13ca6c0c5ef0bf6)))))) (q (q (q (q (q (w 0x26d41414d8388ae 0x2b841c14d859aba 0x36262bd85aa9b0f 0x3ec6c5c6291a31) (w 0x363e23b8d8d81d6 0x36461e18a5d0905 0x982683cd070905 0x32a26c9cc9d0426)) (q (w 0x286442b4d95898e 0x5c42548d978102 0x7845e6813902ea 0x366625e87c6979b) (w 0x4e46024d9b8952 0x1fb26cecd9b180b 0x36726cfc7cf0bb6 0x50c42b4bcd979a))) (q (q (w 0x35741934da18292 0xd5c18882051b47 0x2d742ed8da11552 0x6bc04d819c9553) (w 0x50c39c83251aba 0x23a45574da58292 0x175c40a8da798c6 0x8d46d5c8171b53)) (q (w 0x119c08f8da5042a 0x369640f81d71b3e 0x119c6d5887f1a09 0x85407a880d103e) (w 0x1e4c6d28bc50652 0x130c0eb8aa9179a 0x149a6d5c0e11b3e 0xfaa621c5331886)))) (q (q (q (w 0x3c43d44dad8d92 0x35242ed8daf8f8e 0x2f360708bcd1b56 0x207c410861b15c9) (w 0x2b966cf81d71552 0x215c14180dd06a9 0xd5c18888a5040a 0x224c192822f0466)) (q (w 0x318a06ec8a106e2 0x1f5c46e835591d2 0x294c2934371902e 0xdc4474c5331886) (w 0x2cd46314dab88fa 0x5d259ac55109f2 0x3726d8c1e10952 0x119c6d440dd8bb6))) (q (q (w 0xda6d4c817103e 0x36a26d9c50d0ada 0x36a608f8215046a 0x20841bc8cfd064a) (w 0x36ba67ecd9f01ba 0x36d62ed88a1157a 0x36d44108a2b1a91 0x2f360708bcd19fa)) (q (w 0x6da554c1d71551 0x368454d832706ae 0x367c0eb8b5d1552 0x5da54dc0e1036f) (w 0xe846c8805d1b36 0x119c09c8bc5111a 0x2a6c6d785df1106 0x5de2ed80e1179a))))) (q (q (q (q (w 0x33b254dc35d1949 0x22a42418127077e 0x229c3b184bb12ca 0x1e4c07380f51536) (w 0x3842338da51b62 0x5dc40f880d179a 0x35240708d9c9537 0x36d20bbc1771536)) (q (w 0x2b9206ec0e101ba 0x37441080e109ba 0x1ec254dcd9f02ee 0x37454d8aa9897a) (w 0xca206ecd9f02ee 0x45c42b82331b42 0x5de6cc81b7020e 0x6de1d0806f1589))) (q (q (w 0x15cc65c88f30a31 0x5de2ed817691e7 0x369254dc2c70385 0x1fdc6d54ae582ee) (w 0x46c6188d5b1886 0x205409c814906de 0xc4c23e85d7148a 0x11c406d811f0f9e)) (q (w 0x2b940bb881f08ce 0xc4c1bc8a4495cb 0x5dc5728821103e 0x291619481771b52) (w 0x175c40a86e51481 0x85406e8817103e 0x2aa40bb8a45046a 0xcb440f40dd82ee)))) (q (q (q (w 0x37606e8177866a 0x1edc196c8d51441 0xb841718789113a 0x8c46d3888c8dcb) (w 0xd5c372825f042a 0x215c10488a50102 0x47c3f68131026e 0x18842db84ee91ab)) (q (w 0x291603787888b6f 0x130c572c5b709e1 0x23543d484ab0a96 0x119c23e847103ae) (w 0x9825aec5ef0bfa 0x1fb418783570dca 0x36c0258150861f 0x226a5e6c31104ca))) (q (q (w 0x223429385230b16 0xc3c5e681f313f6 0x35ba187c11f08fa 0x341437b84771a82) (w 0x119c34f86a511e2 0x30c631084f0979b 0x2f3418e8215061e 0x1ea4255854b0986)) (q (w 0x1f1c0eb88d516ba 0x119c23883a1097a 0x17bc2fe847d034a 0xc3e41a8365023e) (w 0x2356098813710ad 0x5c2187c0dd061d 0x2d760868d6d1b2e 0x163445a8d2f0a49)))))))) (q (q (q (q (q (q (q (w 0x27ec283888d0e1a 0x13c42db826103e6 0x1b9461883a108ce 0x17bc2fe87ed06ae) (w 0x1745f984768b6f 0x1b96188826501c2 0x1c3429388b51a5d 0x7cc4fd8507111a)) (q (w 0x2b941d084670dca 0xc742e882150b6e 0x152c2618bcd0632 0x2d743d484ab0252) (w 0x17f423e84710742 0x20d40d281d706ca 0xc3e6cc830f01ba 0x334c12f82e30a79))) (q (q (w 0x31b44468da7042a 0x824452808106ae 0x47c27e87ed11aa 0x16de30e84f08a7b) (w 0x1b9622c845f0e99 0x2ac0e184ef030a 0x13743f6835706f6 0x348c6304ae583ae)) (q (w 0x12dc45a86cf1152 0x142438687150976 0xb2c1f04bf38742 0x1cdc12f815f0362) (w 0x1540258657116a 0x54437686e30dd2 0xc4407080db08ee 0x1e245728bf303e6)))) (q (q (q (w 0x16dc44e8551036e 0x137429e87a90956 0x694233847103ae 0x47c450847d106a) (w 0x20c3c443e18742 0x2784141453d8f6e 0xc3c06e83e093c3 0x2d760f08b5c87c3)) (q (w 0x714281835d15d9 0x1ba405386a70e26 0x41c23b88570dda 0x2b94452831101c2) (w 0x6dc5f9878903e6 0x13742db889d0aa2 0x12ac1d0846703ae 0x1ea4094847108fa))) (q (q (w 0x22fa576c8a116ba 0x279e233847713ce 0x6c25aec7370de9 0x10a4212842f16d6) (w 0xf845764b6b98c2 0xc3c06e8835034a 0xf865c981b0861f 0x3662576c1071431)) (q (w 0x118c27b430f861e 0x30c626d874c9727 0x1954669c6f719ed 0x33f634f86a511e2) (w 0x215a682c5df1105 0x34be6b681710102 0x2b4a187c30f1a09 0x4c43844ad380f2))))) (q (q (q (q (w 0x364630f85ec9a0b 0x16545af4d978a76 0xd5c4f04d9d8a66 0x318c0108c6e93c3) (w 0x1c3c45a84770a0e 0xf9436486c711e2 0x31be23384f90786 0x5d46d2c1310db9)) (q (w 0x176c1874da99ada 0x36ae35d873c861f 0x301a6d7c1db02f5 0x8541324db58e62) (w 0xf942b889b29b6f 0xfda4d9c3c318b2 0x259c4604db99ade 0x72c4f34dbb98c6))) (q (q (w 0xd9c45340f181e2 0x2b4e1738ad293cf 0x32fa4cec99d02c1 0x7943b94cbf8aae) (w 0x174070845302f6 0x13e452b892107ba 0x205423388170fae 0x36f640f84a91376)) (q (w 0x35b46dfc1310e71 0x37062548ba71b62 0x1ce40f9807b1091 0x370407081010dd6) (w 0x12f43d881db174e 0x20742a88dbd0a66 0x207c23384a91b2e 0xc3c3c989bb102a)))) (q (q (q (w 0x207459a88168dd7 0xc72424c53b0a66 0x4a41b2854b179a 0x36f61328215166b) (w 0x148c13382bb19b1 0x130c0eb8c430a4e 0x2cd42a587b1042a 0x20840d2847d01e2)) (q (w 0x1410942bb9016 0x205a109c28f1886 0x36f40f989fb0576 0x4a44dd8815034a) (w 0x31e2147c80b1042 0x295c25d82bb8ab6 0x36f640b87d7044a 0xbec6de8a8b1885))) (q (q (w 0x8545e683190ba2 0x11f41b28b350a96 0x202c0948849034a 0x174233881f01ba) (w 0x1f5c52e8c62979b 0x2f341474dbd902e 0x1bac09488491042 0x20544dd80dd1016)) (q (w 0xa3e233830f103e 0x27ec6d381f31b6d 0x12dc5b54bcd88ce 0x119c39884bb1836) (w 0x2fca60dc5510252 0x16ac165826903e6 0x154409482151836 0x994109826697e7)))))) (q (q (q (q (q (w 0x21240d28bf28427 0x207c06e880b0252 0x15c4109830f08ce 0x205c3e68b5f103a) (w 0x4a4424847d179a 0x26ec06e880b0dd6 0xa3c2fe8467102a 0x2ff2109c30f103e)) (q (w 0x1dcc2d481e30892 0x3c40db8c1b0f62 0x17f406e880b034a 0x1544187881f0c36) (w 0x20742b88c43042a 0x36f43e68b5f1516 0x11f4147821300ba 0x202c37581291092))) (q (q (w 0x207c40a89bb01ba 0x207c2eb830f08ce 0x2fac6374213861e 0x11f423884ab0742) (w 0x130c6cc818d03ae 0x1ea41b281291086 0x20d41218339034a 0xa3e109833b01ba)) (q (w 0x6141ec805716d1 0x16d422e874d0a4a 0xc3e27781d708ae 0x75c2788b35042a) (w 0x12ac1d080f10f8e 0x210c261847d08e2 0x14c43d4812906ca 0xce40d2828f111a)))) (q (q (q (w 0xcec06e88350486 0x188468040f18426 0x3c423e84711b32 0x17f41b288430986) (w 0xce43d481291106 0xcec06e88350486 0x31d464240f18426 0x1bae26e8bda851f)) (q (w 0x187423e84711ac5 0x212619d8d991142 0x105c22c81850e99 0x2b94277819f0346) (w 0x237a545c1e309ba 0x2dac54588a901c2 0x12ac1d081b70f12 0x4a4233847d08e2))) (q (q (w 0x15443d48d991142 0x69419c84b70976 0xcec06e88350486 0x109c2d54a8b8426) (w 0x2a2c44e4ae58b62 0x90c19c80f11092 0x3c6109833b1106 0x21261df8bdf1a45)) (q (w 0x18624efc9df02c1 0x177c07845998b32 0x35041e28a5c81e3 0xfdc1df8bec94bb) (w 0x2a2e2338a5d1ade 0xfdc4248c2b12a1 0x2a2c0ac80611ade 0x11d425b84bb08ce))))) (q (q (q (q (w 0x90c19c8793034a 0x3c410980dd1016 0x21240348d8a92a3 0x30ac090815f1a82) (w 0x1b8c3538657116a 0x119c1d08a410dda 0x6944a888150252 0x202c12183390f26)) (q (w 0x2126078821301ba 0x2dac2d48b5d1151 0xdc42c4881d0aa2 0x1ec40eb84f30892) (w 0x119c25d84bd096e 0x137440f861b0252 0x137430b85711042 0xd741b288210c36))) (q (q (w 0x1e4c0d288151092 0x37440582430672 0x175c0788213103e 0x182206ec0f1103e) (w 0x1bd437b871f0ece 0xf24263857f0906 0x84e2548d9681e3 0x1d321b8cb271119)) (q (w 0xc62304c4cf09b2 0x1bd4353871f1982 0x2602424cc630df2 0x318c4fd86f111e2) (w 0x254627c83a108ce 0x1b4c23b83010a0d 0x2e524c0c8f10e1e 0x2a2e1fb81f3184e)))) (q (q (q (w 0x1745ab821504be 0xfac1f28aaf008a 0x25444c086c90e36 0xf0c27c84bb096e) (w 0x14c42dc888d0742 0x2cd642a80dd08ce 0x2d5c10a8a8b04c9 0xf94557804500ba)) (q (w 0x2604364871b07d6 0x119c27c89510786 0xc3a022c3a101ba 0xc3e37888a90986) (w 0x311c3d484ab05de 0x75c23e8471046a 0x1bdc6a08d8e9303 0x1a7c35284c711e2))) (q (q (w 0xbd41b283191086 0x119c4c088351517 0x228425e87c710aa 0x80448f49818c3a) (w 0x34641fb8629184e 0x263248fc4b70976 0x131c1df8a3112ce 0x4ac096891f12cf)) (q (w 0x47c5e2883516bb 0x12dc022888d1302 0x215423383a10976 0x187445085ef166a) (w 0x2a2a4c0c88301ba 0x17a41874a8b88ce 0x245c11a87a90956 0x75c2988a8b106a))))))) (q (q (q (q (q (q (w 0x11f42388951111a 0x12f43e383a110aa 0xc3e30e88a10bde 0x2cd61d0846716b9) (w 0x1d1c5aec3671b0d 0x27041848d090402 0x2da635987610dda 0x3dc09385e908ee)) (q (w 0xc3c59a89170f52 0x17bc42a84670742 0x2da2187c61d1142 0x3725b4c47710b6) (w 0xc3e4418981061e 0x343c1e280eb19d9 0x1b9c39b848708ee 0x1d3c3aa8757116a))) (q (q (w 0xe844a38a210402 0x260623385510976 0x1ccc2438d0f19dd 0x3ec386870f116a) (w 0x1724490850301d6 0x119c1d084bb1302 0x37442a89818aa2 0x22a46878d5296d7)) (q (w 0x1a5c45a8737090e 0x2f525e6c3050d22 0x1edc23b878901c2 0x1b9c23381e10742) (w 0x2f563ab87370eaa 0x1ea409484311069 0x5c25efc11f17aa 0x1c3c07087330a7a)))) (q (q (q (w 0x7841d085031242 0x356229ec55108ce 0x20d41bc84dd03ae 0x172429e87a90252) (w 0x2dac08f8bdf0bf6 0x22742a884bd0f8e 0x22a46878c608a7b 0x2dae45a8737090e)) (q (w 0x18ec63487b700e9 0x3ec2808003123e 0x25ac39b83050606 0x1d5c4e088b50e7e) (w 0x28843ad874f0eaa 0x54c23388550486 0x2752280c0dd05ea 0x247c38a844b077e))) (q (q (w 0x154423383a10a06 0x4b428085c90e2b 0x215448b89810256 0x2dac3ab450181ba) (w 0x2f3239fc4670e9e 0x119c39f85fb0b9a 0x37425b84bb01ee 0xfdc2be85aa922f)) (q (w 0x7fc3a3887f059e 0x1a6c4e087370402 0x15f6093875b0eae 0x18a416a82cf0cfd) (w 0x15c41d487370b56 0xc1430c89210d2e 0x17ec44485cd0b92 0x49c1bc84dd0afa))))) (q (q (q (q (w 0x12ec25b89170246 0x14043d4834501ee 0x37442a82ff08ce 0x14f4280c5fd0aa2) (w 0x220c187889d0c42 0x2e0c0988704861f 0x2df248bc4a91b62 0x245c080870500f6)) (q (w 0x245e0ed87c5174e 0x26024eac4a9097a 0x3740ed8175023e 0x2dae0a987970952) (w 0x120a5bec2cf1b11 0x1d1c63c89110796 0xf2e18282f716fa 0x1b9c5b580e10355))) (q (q (w 0x119c4ea8a210eaa 0x5d4070892093ab 0x161e5d385870742 0x2604095812d0e29) (w 0x12f43e481e10b0e 0x17242f7889f0aa2 0x54c254879713aa 0x57a2c3c0dd08ce)) (q (w 0x193c4eac12700c2 0x119c1d085e916d2 0x1e9c5b5c5ef16d3 0xbfc6a38851113e) (w 0x2df606e861f0c36 0x2cd409783c50075 0x1fac4b583a11302 0x288407b87550dce)))) (q (q (q (w 0x37407b87ab0077 0x1eac2be873e825f 0x342425b83a90796 0x1fac09784bb08ee) (w 0x270445a86e70e6e 0x1d6c3a787550eae 0x3742a884671442 0x3dc4078920825f)) (q (w 0x4bc2e485ef0f56 0x119c2c38b7d0aa2 0x15f606e861f0c36 0xd9445988eb1955) (w 0x227c3d388330e7f 0x3742f7803a8fd7 0x12dc10083ca8077 0xec25d869b1a12))) (q (q (w 0x1d5c4e088b50e6e 0x17bc510875b0e9e 0x15440d280dd08ce 0x1eac09489808077) (w 0x6943f5803b106e 0x3742be8335067e 0x14921e5c61f0c36 0xf0c564457d8ae2)) (q (w 0x131c1e48b908fd7 0x2df643f83f691d7 0x1b721e5c3cb061d 0x4e408088db00f6) (w 0x12a40f08ba71b52 0x310a5e6c4bd0f7a 0x8d44744bdf8292 0x22f465f85fa91d3)))))) (q (q (q (q (q (w 0x1bc41b38361098e 0x17bc6318dbb0bc6 0x2fac474887a97d7 0x2fae442884108fa) (w 0x1da448889c11161 0x32e40788285059e 0x119c1ae8d5d0cea 0x2202078c4b70976)) (q (w 0x186c25b861f17d6 0x3c41934bf388ce 0x21ec06e87e11082 0x1e7c5f9811f178a) (w 0x221430f8881179a 0x2e9c6d240f18c36 0x35346d88d6d0952 0x2eaa5f9c1d701c2))) (q (q (w 0x270446886b30eb6 0x2fcc1828691122a 0xbd41b284bd0f7a 0x220417f80f11056) (w 0x22142f780dd0c3e 0x33f465540f18c36 0x35343cf83650252 0x3c419a833f1056)) (q (w 0x37417f83cb110a 0x34ba078c30f0c36 0x3572187c7ed1ac2 0x215c47d8c5f040e) (w 0x4e418781010216 0xf2e0f084e90fda 0xf2c3a981011809 0x14dc25e87c703c2)))) (q (q (q (w 0x17ec1cd8b708797 0x22323a9c8bd05de 0x57c631805d1816 0x82c3a9864f0de2) (w 0x3dc233811f1b42 0x270412b875296e3 0x95e07b86f90de2 0x32a422482ef1385)) (q (w 0x49c26184c709de 0x1d4e6318c510906 0x2f1444683c304ae 0x11f423884ab16e2) (w 0x12dc29b85ef10aa 0x37425e87c703ae 0x1e224e1c4670f52 0xf2c4e14b71839e))) (q (q (w 0xf2e07885fd0c42 0x168c6c7803d149d 0x11d41f283eb0896 0x22f447883c30bf6) (w 0x318c37a86cd0de2 0x2e0465445a388ce 0x1842e882f91387 0xbbc38f815f060a)) (q (w 0x1bc437a86571382 0x119c4468c630df2 0xf62527c0f710aa 0x323402b8bf38b26) (w 0x11f408f8a4f186a 0x71416386189817 0x22742188a4e9837 0x323430683228863))))) (q (q (q (q (w 0x22746058431046a 0x28ac3d484b70c3a 0x37407883cb1142 0x119c1e187528797) (w 0x16d460684828863 0x223461a8c8d077a 0x14dc12b81d70862 0x119c45086210bde)) (q (w 0x1f1c25b885501e2 0x12ac06e87a9097a 0x11c41e5833308fa 0x13740eb8c1a84af) (w 0x1834195443186f2 0x302c2188235191a 0x3c412b861d113a 0x1ea425e87c7096e))) (q (q (w 0x95e06e83cb0666 0xc121e5c18110ad 0x318c35544319196 0x131436986f70dae) (w 0x1a7c352839d098e 0x119c18c8a8b1086 0xe761b285ef05ea 0x5d469784e91ac1)) (q (w 0x11da2dac1d70fda 0x23444948a311b2a 0xc1425b86910d32 0x4ac3d485b501c2) (w 0xe7408f8129025a 0x12f43e3885508ce 0x2e046c7475385ea 0x172411388f10e3e)))) (q (q (q (w 0x168c4d186f10dea 0xbd423383c318c6 0x268c1df8cfa9197 0x22342968265042a) (w 0x12ec25b84751196 0x3ac17a885508ce 0x1c7c4e14a2b81ba 0x1bd42e485f1044e)) (q (w 0x318c2d188cb1346 0x3ac17a84670786 0x22a41df8c608b47 0x1a4445a88cb890e) (w 0x119c18284bb096e 0x2041058a2a9387 0x3dc07d87a911aa 0x37417a88551386))) (q (q (w 0x16d43d44a2b823e 0x1d22dac0e101ee 0x31a4217863b180e 0x325c6548003131a) (w 0x1cdc49484770746 0x4ac527c8b50d9a 0x1a5c34c8129025a 0x270c25d84b70d22)) (q (w 0x227451585b5060a 0x119c3a988a10c3a 0x215417a84bd0f8e 0x16d612180dd09fa) (w 0xa3a3a9c4671195 0x1cdc18d83ef007a 0x1be437a86a70d9a 0x11d427784490ea6)))))))))) (q (q (q (q (w 0x1c02147c4bb096e 0x35041df84cb0c52 0x2a2e23384871152 0x137444e85a3051d) (w 0x6445080eb0c3a 0x5a446a839d1386 0x90c42a81d7023e 0x37417a84bd0f8e)) (q (w 0x1aec4e08d3c851f 0x363c25b8ca89703 0x4ac4b38b810dda 0x119c1b2839d025a) (w 0x33445f94c0b85ea 0x8541ae85230a4e 0x1be4353831b0632 0xb0c5458183030a))) (q (q (w 0x2234296847d096e 0x168c07080eb01f6 0x12f43e387ed1386 0x215460588a105ea) (w 0x168e12180dd09fa 0x19944c682d51959 0x1b3c4e088b50e76 0xefc1f286d10d8e)) (q (w 0x309c23a83f70896 0x1cee06e82f50486 0x1a4434b8a4f0d31 0x12ec25b873b060a) (w 0x37417a824308ce 0x168c096873b8256 0x187426e889d0b47 0x54c1478c0b1142)))) (q (q (w 0x90c0eb85b5068a 0x1f1c42a84fd05fe 0xa3e06e8835097a 0x22d432a892919ed) (w 0x16d645986910d32 0x95e0788257051d 0x1d8a147c4bd0f65 0x3574652427f84fe)) (q (w 0xbbc0348dac949f 0x131c68c8ca90c52 0x12dc2f783c30bc6 0x309c27d86d49517) (w 0xd94129812d1702 0x119c0758d3705ea 0x2fce2f781a505fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,7674638256168252850309),(29,450661256101739097906926510165),(31,103374078441400680801665031),(34,2587136918934022222529667577226295099293007938),(40,1035923583082487951),(44,9408911456361258516642),(45,7305658333200229924999),(67,92369178460297),(68,1860056472676393039),(80,1067447680156934276),(89,932349588215693462),(107,1270064574820999191),(108,1062178850868946647605405974547),(110,761166616981053492),(118,14942159953224739758086),(120,9482653367517596803157),(126,163423802254450952530827460612),(142,954862087519248519),(144,1396149973036507155),(151,5152150509004485406090450287910997),(187,101717107875892),(195,122060488810643),(197,549711270910478341008260219022),(202,42706621894078026427078628511581274247),(204,62870636581021727692275848),(210,1491011),(212,1004389038701052044),(213,1531279404348096532),(216,12617964804669589348377),(219,508962288934526993),(243,28317776298909169624835092882556359134184931999748),(244,10847144917140509089798),(245,9445818452011172233361),(246,828762948495523990),(257,10773348923201055662084),(262,828761848849604741),(264,810742502202318980),(265,1121528810715816089),(276,262460819745340580137078677510),(277,11953940565911115702276),(278,17614096576439003012277370320161398790),(286,8560329690579020873862),(287,1035923583082487942),(288,1035927981531652230),(290,108202919603131817482592293),(291,886464203846024866999950450725),(296,3210012722242485747737),(297,4685981958109397442613),(298,59485042142221567771490256506192969732),(299,9482743439510144213077),(312,38085074311363111413989420),(316,65289853400915678606860438),(319,1724939137335443543),(320,197370860937317),(321,102266259734690),(326,15975366782983526973452),(327,100066027806774),(330,77380144857964065150599372),(331,6383316631413488566420),(332,15237582618667923464254),(341,767611684168205080125381959686),(343,1216014784571498502),(348,515045624710964332880672653447),(349,21103705478206154725143263955883868206),(351,9408875406122756055190),(353,549694344842068487938004664468),(355,131957436235919),(375,1878047778421514265),(376,1661888742552256599),(391,5030587282699880396413091705962644),(406,202868083531877),(412,101715093651496),(419,1116994424628510761),(422,15385134030717125541914),(424,103915929829531),(425,76774980719648480066453646),(426,1616848896913981462),(427,851279847053607069),(438,1044962121572753543),(440,9445881519999886803046),(454,80273342496835),(459,887298196832829572),(460,896305396087570564),(462,2576128493178446251136390258925590),(467,1603336999258464333),(469,12027736550504854511622),(474,125358554316997),(475,116561924366468),(476,125358017388676),(477,125358554259588),(485,1116979029653635204),(487,14462814868921438027822),(491,126458200178887),(492,117661570228358),(493,126457663250566),(494,3984951637365066612804),(495,6937425968303602832920809016836116),(496,255045269985471697525504524313),(504,192422991355981),(505,1914091971422289968),(507,15053020595190753755202),(509,923326993851793540),(510,932334193106534532),(512,945894393560868001294238539838),(513,986377388634980484),(514,119860593524899),(522,77380144857964065150337196),(534,13134545706772720951337),(536,103374521194786396806758420),(537,128452427041132916653998094),(539,140751985565856),(540,1153061706366836926),(554,277330608654923736974124138512),(564,262468981064678267941168398340),(582,304565289076457720656460890156),(584,14966907031),(588,1121523866067984519),(624,1148536666665377990),(637,224307217989731),(640,5172628523109716172361450990002261),(644,1603343596529418276),(653,131407277514886),(654,2292182188181463838263381710028846),(660,122060220711095),(670,5172628539732999846586392561508437),(672,1117020816129425449),(677,572008835561480217),(678,314473646385412919117069566022),(681,1661872247662780441),(682,572019281996062790),(687,13429734148748914294828),(692,131957302001868),(693,131957302001836),(694,16108069005),(695,130307430383788),(702,1044962120431878255),(705,13503521126143398363182),(706,13503584176538181550126),(707,42208039780429223911004847860798382165),(712,1153061708514443439),(716,1148539964663251119),(717,1603336999258464292),(718,1144046262788145326),(719,1144045712428351662),(721,1520406954963155369938526981765210020515797575148958572568),(730,26297272770837833415049236),(731,1148550411030560928),(733,999917878962077849),(746,1927607717301207090),(753,4686022496006085263447),(754,1387164214124494889),(756,1878056575655387161),(772,140204377366732),(775,17181958327),(777,38387195049768031000723464),(785,1751936540138848260),(786,2810165),(787,1751958533056086060),(788,1787965337157812228),(789,139654687866980),(790,1823994134176776196),(791,1842008532686258180),(792,107606942218116409841975316),(793,1544804499364495415),(794,549501283724673072),(795,1445717610041311280),(796,1860016886029533206),(801,3481873),(802,3547409),(803,1769972931565568044),(805,2287643989510319243286),(808,3449113),(810,3514649),(811,3547417),(812,3219739),(813,3350811),(815,3350817),(816,14315123785353289572356),(817,3252517),(818,6247229765881803170348101124898822),(820,3252519),(822,3350823),(825,3449129),(826,572019281995743280),(828,3547433),(829,15237560078127449128986),(830,14352044320389790793794),(831,1783483730447679532),(832,14499618272979467206722),(833,1819512527466643500),(834,1842030525603495980),(835,14942340130748496445506),(836,18610368442077862137924355328336510980),(838,108210298332287599078989862),(841,1121523314164293758),(842,118761551200325),(845,14056905428455328612372),(846,3121461),(848,3137847),(851,3547447),(852,1544795152240623686),(853,218259904036963),(854,2287612460464636952584),(855,126457663250575),(861,3547457),(862,3318111),(866,15053002578593220976646),(869,3023177),(870,3481929),(871,3514697),(873,1878068121400131634),(874,1945622115810689074),(875,14610298737421724516418),(876,80273342496875),(877,756685010740740136),(878,1026900988382969956),(879,954843394345042004),(880,117110270566547),(882,136354073288849),(883,3449173),(885,140754602885277),(887,118211795878048),(889,1540278906014556182),(891,3514711),(893,32039855012066195602423836),(897,1143994578694602878),(898,1080944183911415920),(899,963850593599782998),(900,819735405523927094),(901,1035908187637710950),(903,3416421),(904,3449189),(905,3481957),(906,153825244167974368134552765733791261147142),(908,2941225),(910,3449191),(911,3481959),(918,684627416702812184),(923,3481969),(924,810728206269186100),(925,230049657534177895530152962270518992625670),(927,4685864854622742945817),(928,657604719426961424),(929,13134568224770857803817),(930,1878056574514536489),(931,6247244621162274576897000062631940),(932,1080947483116970008),(933,6247244621162274576897001472032774),(934,136354073264332),(936,25568870432),(937,6936896077378626226400077294354454),(942,3137845),(943,13135468948546837192740),(951,62129185398825),(956,1044962120432017577),(962,1540300898462031959),(971,548888),(972,2150098843603384418180325745795078),(978,1643872141999194156),(982,9445818464106941554893),(987,202317723639825),(993,262463237744567271133242507268),(998,140204444623079),(1001,8486502191785355886726),(1003,1035926876180766772),(1004,1040432130579177622),(1007,9445818455309774168209),(1011,119998505593084561080893444),(1013,13208440776058035019863),(1019,8855473082259450224692),(1025,1333121018059104264),(1031,1144039658134085701),(1037,13134536697925339521029),(1041,1657386792661942313),(1042,140203907547343),(1048,210015244632123),(1053,7969952787934600798225),(1055,6752265019837868179496),(1057,38386863152510234679238678),(1059,6752319063033396625460),(1060,33249260460539738191224854),(1061,1477224662806372377),(1062,17613609726801645310645872814238875652),(1063,216190375977713672),(1065,238718271262851104),(1067,136349240836228),(1069,1878047778421514260),(1074,1657386792527724585),(1081,175929444253737),(1087,15089828501747556081668),(1092,25502253115),(1097,855784546662424726),(1099,104465887043737),(1101,117661570228375),(1105,1540287703718486098),(1106,6936804533563372576901),(1107,210015244501054),(1108,1540282755446382614),(1109,2150190453584585897409895756611588),(1110,34156213174253781957345348),(1111,28412966809682178847457288),(1112,1387155418434150425),(1113,1387155418165714969),(1114,3383639),(1115,2810185),(1116,3800452665382459850760),(1117,3383607),(1118,3416445),(1119,10330568524683647590420),(1120,14093884496544566927422),(1121,2810137),(1122,1265563178176757782),(1123,1116976829422428209),(1124,122609238179892),(1125,56827052665885706046669436494558019606),(1126,1396149973036736534),(1127,140204444410009),(1128,3383679),(1129,3137917),(1130,136349710737540),(1131,1387137825643929625),(1132,1387154318519672857),(1133,972878684850667656),(1134,1612349146651205702),(1135,1544781406935744532),(1136,2531625),(1137,12950091770787864870978),(1138,77380661380308377741394082),(1139,209460522270740),(1140,9187518997881372991657),(1141,38387453520385335926317078),(1142,1148519072331514006),(1143,140200082071702),(1144,3416405),(1145,4685981958109665935398),(1146,2629941),(1147,16711868566),(1148,115465033918161135642271766),(1149,7010591510957722378375),(1150,1720444884831944759),(1151,3137857),(1152,572019281996062758),(1153,833251703238492188),(1154,689132662241525788),(1155,140752388227217),(1156,38387896287284599861264464),(1157,3023207),(1158,1116976830227316788),(1159,1607847196626649136),(1160,262470492037476332793191841836),(1161,118210252177591),(1162,3416373),(1163,616566683083118449743209824284),(1164,1955580069388444942356),(1165,2793781),(1166,25692699239112873404039188),(1167,144296506802132555124763569462914515615750),(1168,32644723813297375276466196),(1169,30528992889958886600376340),(1170,210560637861920),(1171,14647012062339038109700),(1172,3514709),(1173,1391659019605147668),(1174,7969700589106730533000),(1175,118761685827734),(1176,3383655),(1177,2941285),(1178,13208364209366676987945),(1179,1148550410627842201),(1180,4685981961959567392816),(1181,4685981961960037007408),(1182,8191340745016902598798),(1183,140754602025055),(1184,101166009729078),(1185,918843738142515350),(1186,1720444884228038750),(1187,549501283724861476),(1188,176475173437460),(1189,3121463),(1190,1121498015665127448),(1191,1616862088905768998),(1192,36876037982436770821087254),(1193,32644723813277031559643172),(1194,571987392601571360),(1195,136901949841561),(1196,65288783381671362859958405),(1197,9445881505702342918306),(1198,20871856236),(1199,833265998702510121),(1200,13540387581146570522690),(1201,2271904730338006202848682145497134),(1202,3449175),(1203,572004987136761911),(1204,1724930340168548422),(1205,3449161),(1206,38387896201690914952200230),(1207,83572547723273),(1208,175929444081696),(1209,421967749342159458715783104809592705564676),(1210,169328482099236),(1211,1603349094557589540),(1212,1481731012152557588),(1213,1441221703438303264),(1214,1612349146651181143),(1215,1396149973036736550),(1216,279806489139349892590916247574),(1217,1400667318371532822),(1218,175929444253741),(1219,1396185707164639270),(1220,1531278304836354068),(1221,1657386792661942317),(1222,1540282755446382662),(1223,279252317310844960),(1224,279252317310812180),(1225,14905478176593219559468),(1226,508966136084504593),(1227,136903559659604),(1228,113260906021007),(1229,170977615298580),(1230,6937351691901245574968838457573383),(1231,21542944876),(1232,67077457444896),(1233,26297162157928486757777430),(1234,208915397484589),(1235,2951794330158475034632),(1236,115466435870717335912824881),(1237,1477224662940590105),(1238,810733700538114069),(1239,136901278072884),(1240,136903559774294),(1241,59489606075623129662998997338180739140),(1242,8191210155471317213334),(1243,1396198901773951014),(1244,1477219165248233497),(1245,1026919676791791668),(1246,7748194942241286634894017040072748),(1247,1026920776303419446),(1248,3547445),(1249,2555846079645711794413063270219796),(1250,12101379401712991936535),(1251,1711563578719117380),(1252,1477236208819634246),(1253,14899962013),(1254,17114554525),(1255,2531609),(1256,122060220833975),(1257,136901277941812),(1258,1261055726097432583),(1259,1819524075560099884),(1260,15975263202941212065817),(1261,1481701871268839432),(1262,6936696433976766767237),(1263,2287612455515962130440),(1264,9408654724793481052317),(1265,92368640614409),(1266,1531332180906229780),(1267,210015244501039),(1268,1265558230038773780),(1269,3481897),(1270,14508622630536774728974344),(1271,1265559329550417942),(1272,216190375977730068),(1273,140203706269879),(1274,10330424401798990340103),(1275,175925081907225),(1276,2629913),(1277,3800484190580992409622),(1278,1261025489527668741),(1279,1396146124611698710),(1280,216190375977730056),(1281,136903425556564),(1282,232759024104956945363508576273),(1283,1612356293946564646),(1284,10330415389651463372805),(1285,10920927384338228887560),(1286,279253417023815712),(1287,846764701413179539),(1288,117661570228391),(1289,62870636653085369849487502),(1290,72845455256526777146785932),(1291,3726625137997465829401),(1292,86321730322579),(1293,1477295581440581649),(1294,140203706269883),(1295,101167352037399),(1296,208915397484645),(1297,7969822188495894134932),(1298,1441214007326539793),(1299,136905304703076),(1300,175924612169745),(1301,337598160869332135419314077512488731713591),(1302,4685981960860659859504),(1303,202317723689008),(1304,210015244501047),(1305,549498531724279828),(1306,1333091880732508185),(1307,15237506057473788264470),(1308,1477242804882251784),(1309,7674638264415596716168),(1310,140200014848153),(1311,3137893),(1312,102767107193236858792738836),(1313,6936754982421794029713),(1314,136349105725449),(1315,228703787843592),(1316,118761685901510),(1317,120411020517574),(1318,17181958334),(1319,9187302802008508219542),(1320,9445818455309774610592),(1321,109413756493959),(1322,1144046262788087982),(1323,3984951637364395507720),(1324,314470321470415540720478142508),(1325,13209409044479757443110),(1326,3210102801381992759303),(1327,3023129),(1328,34156213174254881468710950),(1329,1855545176266244144),(1330,7969822193993922060423),(1331,55616823422432118175875205),(1332,1607847196761096240),(1333,923324245609709713),(1334,9445818452011172618400),(1335,1153041915627364512),(1336,130857386434599),(1337,127004733988935),(1338,127001042673703),(1339,7969822190145161576581),(1340,1121528813870317752),(1341,101167351193623),(1342,127558851551271),(1343,13209409044479287418887),(1344,936861431831044165),(1345,122060220833942),(1346,846777897163235461),(1347,8855473099851636269140),(1348,1080981565830127687),(1349,172882219891467661308541740502531883286534),(1350,1477242804748034056),(1351,1477224662806372369),(1352,828762946817564807),(1353,1040432681274491015),(1354,1612349146651090982),(1355,8191210148874247389329),(1356,131403989049519),(1357,72544367756494956485935258),(1358,38387564200843728251920392),(1359,1612349146651205670),(1360,140202229817494),(1361,140202632265839),(1362,131951059410985),(1363,101167352037439),(1364,98966516178996),(1365,118209647976595),(1366,8892123365033083240584),(1367,1612345298226176038),(1368,140751985180767),(1369,572019281861713956),(1370,7969822202790015082644),(1371,210015244632126),(1372,140754602934335),(1373,9445881505701738938530),(1374,140200014946457),(1375,1396163717401862163),(1376,8191210140627239051399),(1377,13208332681418425950249),(1378,508962287793610760),(1379,2150158270771006118244576951386156),(1380,13208440776058035019846),(1381,14094708658021262041135),(1382,12101519022650443505689),(1383,11437229051169969717255),(1384,1144034165945630846),(1385,6383334645811997974663),(1386,1837528577726857282),(1387,3113067),(1388,208915733028965),(1389,14020552433291055997012),(1390,972895730905170070),(1391,136353871487108),(1392,1720444884831576111),(1393,13134568224769045602309),(1394,1657386792527716400),(1395,1396146124343336982),(1396,10330559509787811454981),(1397,1612345298024915023),(1398,99516339634323),(1399,77380661380308928101482672),(1400,1603340847884836932),(1401,210015244607582),(1402,6125021676485269176348),(1403,208915397386285),(1404,175930383753248),(1405,1333088032240345093),(1406,1026940575633997924),(1407,10920927381589449711621),(1408,118210252169382),(1409,195720251220053),(1410,1720444884026376251),(1411,1153061708514443471),(1412,8892262985418631422092),(1413,2271899778577775274351287710793772),(1414,15053047628335000698926),(1415,1819512527466668073),(1416,1085495069048758447),(1417,981902380337037398),(1418,572024229194088480),(1419,25703202848),(1420,89467521238471766490513416),(1421,279240770760917012),(1422,1445673074249859080),(1423,31133566412661804285370376),(1424,1477236207812411397),(1425,119989097627488584571437060),(1426,279245718563225617),(1427,1153061708514517214),(1428,2941239),(1429,67077457559584),(1430,72845344589573134576918664),(1431,140202162454711),(1432,101167351906343),(1433,122060220317767),(1434,2576128493480677706040047552602135),(1435,72845455265533976401526924),(1436,279253416822571030),(1437,96725502829749450922336293),(1438,1860056473280561214),(1439,9445881515601102094542),(1440,210015244632158),(1441,633902378027517761154865971345),(1442,1148550411701747919),(1443,7564011834922329342097),(1444,8892267488468502978700),(1445,9445881516150320627874),(1446,6493974569610130817159),(1447,8486502191234995634310),(1448,195719848542285),(1449,4706088535477877643381044008779910),(1450,1396172513025081391),(1451,1612345298024800335),(1452,1117012568382750917),(1453,175924880547857),(1454,1720550988039798831),(1455,1148554810150944999),(1456,828762947890700311),(1457,67102983767830900373586054),(1458,8080394564897625735302),(1459,1724945734069534770),(1460,21103969149531001901701857393112195092),(1461,2576128493480677706040047418155028),(1462,9445881511752274337926),(1463,1761433),(1464,136349105791001),(1465,7969822202789545279623),(1466,65288783476248604302254213),(1467,1607841698129043538),(1468,972895730301067417),(1469,1035946675980648595),(1470,2150158273491163044391430960373764),(1471,972878684850626695),(1472,8782530966338594028248931724574726),(1473,7969822190145161560199),(1474,140754603008207),(1475,6198813158030546354216),(1476,1860038328989663254),(1477,824251100920053800),(1478,1540287703718486038),(1479,8486358059002946240680),(1480,33249260510085932839911446),(1481,1153054010254819473),(1482,3800484189481279455252),(1483,1715941285204705342),(1484,210561845985288),(1485,1616862093402554430),(1486,1603340847884836900),(1487,1153043564894331033),(1488,169328482099220),(1489,11437553330685045284889),(1490,1396185707164614678),(1491,65288783422205409042309253),(1492,140752388292761),(1493,115466436739914813378797630),(1494,572019279579766837),(1495,1396185707164639254),(1496,3136315825087020679188),(1497,9445881505701805949078),(1498,122060287901841),(1499,1148550411030102161),(1500,1153061706836607121),(1501,1333088032106094600),(1502,1153061708514320574),(1503,2695489),(1504,8191295734861366821014),(1505,119989023840511190087385094),(1506,1040432681274646678),(1507,140754603065534),(1508,17114734782),(1509,9445732883617715323025),(1510,616563055125063481538646933589),(1511,26297162157915840696205332),(1512,4501446951832146821140),(1513,10330568516986596392967),(1514,518631536987761388971412535446917106819157),(1515,122060287959175),(1516,30528992813381748808515604),(1517,140752388292765),(1518,279253416822439958),(1519,75264155630643656852291735),(1520,122060287901853),(1521,16710926403),(1522,1720444884832075831),(1523,1616830753696718873),(1524,1121528813266338000),(1525,23204115245773395476962965017570077579814579617814),(1526,26297162157935633918795784),(1527,382842804113686548),(1528,140751985156191),(1529,247750821026508939141918132997563598692373),(1530,1261025489527685137),(1531,15385134050509878386741),(1532,175926021431321),(1533,1085489570484166816),(1534,140754602819744),(1535,238047958835236),(1536,1261023840260243476),(1537,188569801342996),(1538,972878686863958164),(1539,202317723713553),(1540,7969961814377993674887),(1541,2576128493178446251136390258925608),(1543,140200014823574),(1544,140752387833937),(1545,140748226551889),(1546,126035018141776923609833493),(1547,6789108968389319229576),(1548,140202162200726),(1549,77077876473537963310186646),(1550,886454532439467932373360123940),(1551,1144046262788145329),(1552,11363649242107861958661),(1553,2150170653798250262905154383044652),(1554,886453927976544622506294968343),(1555,15089819494550180372486),(1556,981897982155882520),(1558,1720444884026613847),(1559,517280375472380627374134697397609155411974),(1560,136354408906956),(1561,999917328065290393),(1563,9445818463007429492817),(1564,27649359920),(1565,17181958207),(1566,8892123361184792559752),(1567,10330361346455935025169),(1568,1400689311288770615),(1569,9187518997880366219398),(1570,187470289600532),(1572,1153058409375269017),(1573,118761550553109),(1574,140754602885280),(1575,1540278906014343187),(1576,1540287703248216083),(1577,77380403040313606367608984),(1578,1265563178176782358),(1579,28412966877236173258014740),(1580,1612349146651205719),(1581,10330568524683177787400),(1582,10846928735012546469897),(1584,38085074455495893286748226),(1585,1540287703248683030),(1586,1603343596529541197),(1587,1396163716931960851),(1589,65289927187903518518485139),(1590,140203236507823),(1592,140202162569366),(1593,1153054010657841312),(1595,571987392802979862),(1596,2576128491667288936085707345477676),(1597,29058646064),(1598,25568985136),(1599,119860794368133),(1600,1121524411662123108),(1601,1116979029519540358),(1602,252559716987521837668862312452),(1603,262463237744553761983627837444),(1604,1612345298024448007),(1605,3136225744847934586905),(1607,8412679160296561352741),(1608,55617081717386495296479377),(1609,5152328797761643523430703074508974),(1610,65288783422205408773849233),(1612,1477228511902687300),(1613,11363649242107862130708),(1614,8560118009301034123397),(1615,954848886466486293),(1616,1067448230181314708),(1617,8707908163811694452869),(1619,1860040527677186103),(1621,11437373172956055117849),(1622,1657386791655301168),(1623,10920927384338698674184),(1624,123615875086332472095555588),(1625,20737146928),(1626,7969822190145161552008),(1627,11437445230550093045801),(1628,1720444884228038718),(1629,4685981958111746310192),(1630,10330559516384411435016),(1631,279807396018195551250484248622),(1632,1612349146651090995),(1633,65289853400915678338285701),(1634,1477237308465479748),(1635,15237433991081509568537),(1636,1657386792662114352),(1637,8296352310013454361379438493581316),(1638,14094852773211485651023),(1639,12617996332616565317651),(1641,1062255322732092060519150829588),(1642,1531279404482338836),(1643,1035949974583173326),(1644,76774980796214072717869191),(1645,140203907088529),(1646,1540353675020132434),(1647,1148550412104351927),(1648,2150190453584401461496005454520324),(1649,1121515618052923526),(1650,572008833883701280),(1651,13134545706773861802025),(1652,18777597050402363529304283675741339692),(1653,140203907670199),(1656,1878056575655624724),(1657,104465954168995),(1658,1477223013538930713),(1660,1657386792527724561),(1662,11474266673745844420628),(1663,1387164214124421140),(1665,77380403040313602676555861),(1666,6715303976595386040374),(1667,56826646987983072070398316851113418756),(1668,1387164214124453908),(1669,1333091880732368901),(1670,227056332455986),(1671,1657386792527716423),(1672,1387137825308483604),(1673,123315119627687931564097602),(1674,10920963408737201324040),(1675,1148550411701772486),(1676,1783483732259881026),(1677,262470492369558261266127536146),(1678,9408839390521353044118),(1679,12617964804669589348371),(1680,1477228511097069575),(1681,180326282944580),(1682,981897982156111924),(1683,855785096552431751),(1684,14905446627756328017964),(1685,981897982156128310),(1686,1153061707238965410),(1688,1085493417432424617),(1689,981897982156013608),(1690,1148522920823586978),(1691,6715425574331791884309),(1692,59243416400319521383055493),(1693,169333045501988),(1694,53175367061162517051377537936527605766),(1695,702640708921819161),(1696,1540278906819895303),(1697,1603338098971279396),(1698,72544367756494956485935254),(1699,8855247886883912065045),(1700,810733705034899477),(1701,140752388227229),(1702,8412526029114077519893),(1703,77380661294707545201705110),(1704,65288783422205408773832849),(1706,810736453813968917),(1707,6494042131851214160008),(1709,1085469776657326242),(1710,105015642783906),(1711,1153061707239252167),(1713,77380661411824228612939928),(1714,1387164214124494893),(1715,202326179454993),(1716,3136189716049103593478),(1717,77380661380311127124451497),(1719,15089819494548301324294),(1720,6752192961143177773080),(1721,32039855016569794759639046),(1722,180325074911300),(1723,14093884496544566591535),(1724,8191075030989351846035),(1725,76775645023141753464930473),(1726,828746454143139861),(1727,1387168612171005997),(1728,122115602805093649527742570),(1729,1153054010657857696),(1730,549700692219197857197966205078),(1734,32039670517597262129045510),(1736,1121528813937426616),(1737,574473093789347045242760929446),(1739,1121528812863422633),(1740,16644276309),(1741,119307481849941),(1742,1148554809680715945),(1743,1335348),(1744,136351724003460),(1745,828762948294164630),(1746,8412404431376664789092),(1749,3023169),(1750,228703116754952),(1751,972878684850651272),(1752,9187307297360724541588),(1753,594281345004011761899538546821),(1754,226506979524625),(1756,2150158272886700134584116373004294),(1759,6641517000300547833908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c3b486b31755 0x4ac1828b81122a 0x17bc17a8365025a 0x2eae09485b49703) (w 0x175c0784c0d81ee 0x4dc68240f184ae 0xc0c27f85fa84af 0x30ae48a88bd0da6)) (q (w 0x112c1df86c91391 0xe842e4891f1856 0x4b417a84670e2a 0x247e5cd8a9e8e2b) (w 0xf1452e803d1345 0x99415a8240807b 0x85418d4a5d84d2 0x12ec25b8910986b))) (q (q (w 0x1e963d2855e988f 0xf0c45185c90d51 0x2e5444646a98bc6 0x14dc29881f31106) (w 0xdbc6ad826704be 0x40442b88fb0466 0x299c3f681711afa 0x286262fc33303c2)) (q (w 0x317c03d88570202 0x317e19981e114ce 0x12f43e38bd51441 0x2f562f783330272) (w 0x1d943c48737180d 0x97c2b988c105ce 0xdd46bd8207111a 0x23ec119835d1aba)))) (q (q (q (w 0x1fb40b8810110ae 0x22741998a670bfa 0x2f1454e888c91f7 0x174041878905ba) (w 0x22745ea888311f6 0x12f43e381e118be 0x17bc19984670272 0xc64615869e91f7)) (q (w 0xbd42f78467073a 0x2cd4605439d86ca 0x23ec41a8b35873a 0x23ee06e88550486) (w 0xe844a885f90a05 0x318c378870f09f2 0x28f4450495188ce 0xdc251ec7a911f6))) (q (q (w 0xba4472437192a2 0x14dc1058a5d04d2 0x4dc04083711106 0x47c3f684dd11aa) (w 0x14f4515888286e3 0x3c406e8371113a 0xdc641a88fb1142 0x3c41b881691899)) (q (w 0x1f1c0f088fb1142 0xdc63d48a3d097a 0xc3a4a8c3731369 0x220c1d08bb101c2) (w 0x11c453383b71a62 0xc3e0f08c7308ce 0x6144dac4570e99 0x31cc3f682c309e6))))) (q (q (q (q (w 0x16dc187816d03c2 0x13745d989510506 0x220a187c7ed03c2 0x78429e85a38b46) (w 0x13743d484bd0f8e 0x14f644e88a110aa 0x227429e85010b45 0x215407884dd061e)) (q (w 0x78417a88fb1142 0x28f441a84bd0f8e 0xc3e1b887a901ba 0x1bc1b8c2dd109d) (w 0x22743c48501839e 0x13443a6845d08be 0x12ac27b84f1086e 0xdd4195453d82a6))) (q (q (w 0x1f1c0eb853c8b47 0x3c423e8471097a 0xc3e06e830f01ee 0x2f7a29ec45d09ed) (w 0x23a43d045b7846a 0x17bc25d84b7008a 0x11f43cb879f0f56 0x2da43bf4045866a)) (q (w 0x167a3bbc0f70eee 0x136c2488a990ef2 0x118c17684f30b8a 0xd9c1698c7891f7) (w 0x2c6c4f88c5706c2 0x3dc3bb81cf17de 0x11406e811f11f6 0x175c19a8d970952)))) (q (q (q (w 0x17bc187853b01e2 0x2c741c248fb8976 0x28f60e7806f1457 0x25427981bb0199) (w 0xba451e877708c6 0x12a402280f7149e 0x37429d85d71b2e 0x23ec193835d0bde)) (q (w 0x7c418780f1066a 0xc3c19a88fb0652 0x26cc474888e8eef 0x1c6c2e889210a9e) (w 0x203c1778bb10d92 0x14ec233847d110a 0x23ee07b85d7066a 0x12f43da8b690f79))) (q (q (w 0x23ec2eb85ef01ee 0x1ed606e80f1061e 0x12a402288fb0eee 0x37419a85d71b2e) (w 0x116187853b01e2 0x3741218b350f29 0xcfc1094777834a 0x23ee2eb882a8427)) (q (w 0x6941218b691816 0x37418780f70bde 0x11418782130eee 0x28f6094839c8eef) (w 0x1ddc3d58c0d106d 0xc3c10980dd008a 0x67c14d819c808b 0x6145d88b4b01c2)))))) (q (q (q (q (q (w 0x2d143cf8c290742 0xa6e26e8c730f1e 0x309c3668c9907ed 0x1d4c01e84490dea) (w 0x12ec25b847509e6 0x345a01ec2f508ce 0x318c24387a1077a 0xf62fe803c8ea7)) (q (w 0x35ac002802d16a5 0x34c41038563076e 0x2ecc4a88abb1ab6 0x1d4c01e8c028eef) (w 0x11c414d8777023e 0xbd43c781a50a76 0x1e5425e878d18e6 0x84c23380dd0c1e))) (q (q (w 0x11426e80f1061e 0x20b46b588e4807b 0x1744490854f1366 0x17a45d886c90e36) (w 0x3dc233882b137e 0x1c6c4be429b8fa2 0x14ec2eb829a8ea7 0xc3c5d5860f09ba)) (q (w 0xf406e80f701e2 0x1c6c557403d808a 0xa6e25e878c808b 0xf4187821303ae) (w 0xf40eb87b50eef 0x12f451e87c88f6b 0x1ddc3da81a5051e 0x1ed601e81d701ba)))) (q (q (q (w 0x183c0eb8c0d051d 0x37401e87b50eee 0xcd4474403d81e2 0x1eac2f7812e851f) (w 0x1e7a3bbc5870f4e 0xf419a8777179a 0x183a3bbc30f0bae 0x32023bbc77701e2)) (q (w 0x2204442882b04a6 0x12a42f685390b0e 0xc3c07880dd067e 0xe7401d8bf28b0f) (w 0x90c3d387ab0f2a 0x161a3dac79701ba 0xec5c045878f2e 0x1eac3ca87b5073a))) (q (q (w 0x37412185870f4e 0x76c626403b8f2e 0xc3c078839d8952 0x1e5c38a89808b0f) (w 0x1ed62eb879e8e2b 0x1e9c18780eb0e2a 0x350439d471581ba 0x1a4445a83a11386)) (q (w 0xbd438a8bb1060a 0x17f42c387a70f2a 0x1e5c06e84670076 0x220201dc03d0eee) (w 0x3dc428889f16d6 0x4bc2e489208b0f 0x4be23385510742 0x49c5e28a8b10f5))))) (q (q (q (q (w 0x22145f5811f0246 0x12dc2c3812f1082 0xcd407b815308ce 0x17445d8412f81ba) (w 0x161e2a883a11242 0x175c01e860f025d 0x3c601d80f1061e 0x119c2c38c0d1065)) (q (w 0x672097c0dd01ee 0x303447d4587830a 0x3c409780dd061e 0x255a01dc03b007a) (w 0xa043f5403d86f2 0x4be3e6883681e3 0x153c61b430f905a 0x15f61de857c8e2b))) (q (q (w 0x16a231bc6370705 0xb3c2d8473b8d96 0x2396678864e8eef 0x268a3bbc7770d05) (w 0x321a474c227079a 0x34a247dc35f06c6 0x3574195492186be 0x260619a8bc492af)) (q (w 0x13d24d9c6a7175d 0xb7454e49c38952 0x1aa62b986a8947b 0x23a2527c005076d) (w 0xf144d148e9825a 0x10d42794a67843a 0x14c1ec443d887a 0x110c222835280a7)))) (q (q (q (w 0x1c454645978b2e 0x14bc29a887a9517 0x2a762e88922951b 0xfda58ec9c10611) (w 0x273c0af4b35898a 0x2be05782829697 0x307202ac0550a4d 0x7ec35189eb0e3e)) (q (w 0x2da6286888296a7 0x28ea5b5c9cf0611 0x27c3a64a3b85ca 0x2e060cf81a3030a) (w 0x2d4e1b28b53196d 0x29622bec2150af9 0x2966302860106c2 0x23f21b9c3731a69))) (q (q (w 0x76c27b4bab91a2 0x131c6b78ad49763 0x35740e24bb3824e 0x29a65348b9c979b) (w 0x5e25eac4d11a65 0x27b25efc3370272 0x2ad24f6c06d039e 0x1bc401f4ab5866e)) (q (w 0x15cc1f9403f8ce2 0x12a40f084f687e7 0x168e11c85a297d7 0x2fbe03981cb109d) (w 0x151c51782f1110d 0x15e453142f18a8a 0x208a044c44b0112 0x15d46744a2f8aa6))))))) (q (q (q (q (q (q (w 0x4e46a289f294c7 0x7d41814bf386f2 0x277608589dc9807 0xbd41b28cb30609) (w 0x30ae03b88569817 0x95a533c12d14cd 0x77466d42578272 0x1bbe0eb86ee986f)) (q (w 0x3f2234c39308d1 0xbf406c40fd8f2e 0x317e1c88d1a81b3 0x32fa2cbc5930b2d) (w 0x150c28e4c698a86 0x298e2a28a628a3b 0xaaa161c1d30585 0x7ec60e40018002))) (q (q (w 0x6560ea81948557 0x26f2116c3c50459 0x11bc06c49bd95e6 0x2b4e0ea8ad281b3) (w 0x65260ec1011af1 0xe44116419580ee 0x316e0398c5a845b 0x372558c1c91561)) (q (w 0xedc2864c6f9032 0x320644c803a98eb 0x323619f83350f29 0x58a64bc7a30075) (w 0x312264cc1cf00de 0x329664b8c49867e 0xaae49889eb0555 0x30c2654c08f1b41)))) (q (q (q (w 0x2a5c6c24c3189a2 0x2ca428b4a979aba 0x18e631c864c997f 0x2442668c1850381) (w 0x17444d145f58bea 0x277a1f0c12907c2 0x19c24efc06d039e 0xdec2cc4cdb8e8a)) (q (w 0x1f40b9459989ce 0x33b622c84f299d3 0x13ca677c0f90f7d 0x2302678c1d71862) (w 0x19444ce4cf7940e 0x1ac435a88bb116a 0x151c5b38602933b 0xd9401d85490a8a))) (q (q (w 0xb54167868496cf 0x4760f0811c99f7 0x2eba680c1371b7d 0x17644354d05823e) (w 0x48c462815c9a2f 0x8043a348c588de 0xe12684cd090612 0x17644334d1b93ae)) (q (w 0x34be16689109a53 0xca2698c45909dd 0x2cc41264d3583e2 0x354e69a8da29a8b) (w 0x356604781190345 0x6140d68c7f0191 0x356e05681c4835b 0xadc1414d6189b6))))) (q (q (q (q (w 0x35b647f8d769ad7 0x275a6bcc5d9104d 0x75c0d64d7b85aa 0xbe418241ad811e) (w 0xe146bd838a9b0f 0x11b463286d69af7 0xee26c4c4850fce 0xbdc18243b98826)) (q (w 0x122453988f89b17 0x283a539c8b511a2 0xa1c1c54a0f8212 0x7ec3af4d8f8612) (w 0x4400a83968ebf 0xe5e1d983ad080a 0xe4e1c883930905 0x49c03083c5115d))) (q (q (w 0x7ec0fa81e68767 0x10160e78bf483cf 0xe2c1c28361161d 0x69417a81e697eb) (w 0x61c00a41e78626 0x17fc28e85aa9b2b 0x14761b3836106fe 0x1e5c311864901fd)) (q (w 0x333e2378cce8bff 0x2b3a6d3c0a70191 0x312c1844acf825a 0x1a145864c4b8e8a) (w 0x93c4708308961b 0x32ce65985e491c3 0x2e826d4c2f50bc9 0x10c26dbc15d139e)))) (q (q (q (w 0x193c3268915116a 0x1c64505443182ba 0x2dac0b14a0b955e 0xfb26ddc0ef16d7) (w 0x173c65f49db93b6 0x149a4d1c9a30636 0x174c4d14c35986a 0x133c59343e187c2)) (q (w 0x36f610f8aae997f 0x141e0fe83a50a0d 0x18526dfc1291b6d 0x3bc64c4dc1899e) (w 0xf8609483e09b87 0x32aa6e2c21f0786 0x7ec6dd499b9336 0xb341c44dc78396))) (q (q (w 0x2eee0388bba9b93 0xa0a6e4c3671b91 0x172c35442e585ca 0xb5449045e38bc6) (w 0x32c2354c38b070a 0x2822658c393199e 0xf2446e4ccf80ce 0xac42c14dcb8aea)) (q (w 0x188c35f4dcd8c02 0x36261df8d888d7f 0x7bc0f88c910e81 0x32460098009001e) (w 0x221a591c12b1645 0xf3a6e7c54518b2 0x31645578681055a 0x11bc68f43cf9b9e)))))) (q (q (q (q (q (w 0x1d603a863b0006 0x11be1de84811869 0xf941f6801f00e9 0x7e3cb83c314fe) (w 0x1d607980e50c5d 0x11fe2e7847f0a25 0x26e2289caa30a25 0x524195463b8786)) (q (w 0x2c860348b2094ff 0x9561e18c5104a9 0x24c451b83150a31 0x24c44688400862b) (w 0x3b44fe44018ae6 0x347e333866b0006 0x28462908a110a45 0x18b26c4cd890911))) (q (q (w 0x29fa076c0ed13fa 0x72c45f49fd8476 0x22d4498825494ff 0x1fac38c824e84ab) (w 0x2ca418c471985b2 0xc0a23fc5d308fe 0xc640968c850402 0x1a9c4e0897f157e)) (q (w 0x78c2794dcf85ea 0x2f642e989229ba3 0x124a491c1fb0742 0x50460c4bd9893a) (w 0x374e2c585209833 0x22546eac14d11ed 0x244a6ebc82f10e2 0x85c426491386ba)))) (q (q (q (w 0x346425c85fe909b 0x17fe3cb86290dae 0x2704468875b1351 0xbd41828c0b0d22) (w 0x10c64249a98bde 0x27040f383029bb3 0x34c26edc2f50d4e 0x2f042774d3189b6)) (q (w 0x103c2af4bc189b6 0x24041098866881f 0x21ac10a85d710be 0x1f6443088ef0652) (w 0xf623ecc3350272 0xca42c5848f14a6 0x247a529c5230a4e 0x334a1b5c36b044a))) (q (q (w 0x247248fc6551252 0x16b2669c1f90746 0x18c440a4ddd9b56 0x7746294ddf9376) (w 0xdf6162837c9bc3 0x2bc26f1c70f15e1 0x22ac1264de58742 0x37a626b84f29bcf)) (q (w 0x14825e5c4d31795 0x19926f5c59307a2 0xf826f6c5590aa2 0x2ce21f0c227079a) (w 0x2ddc6f24b399242 0x9142824b7788ce 0x1d843b1870f0e3a 0x13e44a28573145a))))) (q (q (q (q (w 0xe6424942458aa2 0x1d040ee81ea928b 0x3dc2f4864f1932 0xc0c3ae860283d7) (w 0x1b6c17a836503f6 0x1cb419b833f0e12 0x15c42f7873903d6 0x148c2ed86dd0dbe)) (q (w 0x14bc53c85d70bb2 0x18d20f5c49f0c3e 0x204231ac3650bde 0x175c42f85db0ede) (w 0x1fe26f8c8671bdf 0x37be09c89811bde 0x29e26f9c4a91809 0x37bc4338df58952))) (q (q (w 0x4745324def866e 0xca415e823f16e6 0xcdc2548213064e 0x176c6f78139023b) (w 0xaf63ec87f91be2 0x24c4245893f18b1 0x19d2245c3c3116a 0x176c40847d985b2)) (q (w 0x17942838ce0927f 0x19bc348870d1006 0x186c3074a6589f2 0x28a60e78a2896e7) (w 0x37be2b884c31681 0x1dec23185bd09e6 0x1d7c2a781d71452 0x245438788d10d6e)))) (q (q (q (w 0x219c338866f13d6 0x1c443af4df18ede 0x17ec3ad87551382 0x1dec23185c70a9e) (w 0x37c412782cb05ae 0x1dbc43385ef03f6 0x1dbc433852f0c3e 0x1ee23afc79b1022)) (q (w 0x20443cd875f1b8e 0x1cc5b9886b0bb6 0x1d7e42f82bd0f36 0x18bc2bf878507ed) (w 0x141c6288c59073e 0x1c3c45a8931085a 0x10b627c86710cde 0x1c5c67089c10bc9))) (q (q (w 0x13e452b8b9d074a 0x1cc50581fb0786 0x31644988a64874b 0xe942a785c30ae2) (w 0xb2c16b877b08c6 0x187c2168803049e 0x282c110871910ce 0x1cc431883903f6)) (q (w 0x217c3af8861127e 0x2dcc43582bd0f36 0x21840788866874b 0x131c46c86fa885b) (w 0x2d442448c63098a 0x1c844e0870f0dee 0xf0c27c87230e36 0x32741748d5c8a0f)))))))) (q (q (q (q (q (q (q (w 0x141c5578215064a 0x1f6c4318839085a 0x218419a82bd0f36 0x230428e8160885b) (w 0xfdc31780610a3b 0x314463185cb18ca 0x1c3439886f70eca 0x1c8438f84c50c9a)) (q (w 0x1fac5c888eb146e 0x10b429d8867150e 0x1e6c43188390032 0xf0c27c811f057a) (w 0x52436f45c390c2 0x2dcc435885f0b86 0x176c40883a50ff2 0xe943fc847d051e))) (q (q (w 0x131441c851c8b87 0x318c2e5871f0eca 0x1e6c3f587210dee 0x184317451d857a) (w 0x31941fb851d00d2 0x1cc437b8c5118c6 0x1c84262864d0e1a 0x1fac5c888eb146e)) (q (w 0x218c41c8867150e 0xf0c27c82bd0f36 0x10b436f451d90c2 0x147429d83290466) (w 0x131c56a442d866a 0x18bc28ec5fb114e 0x1c7c00c88bd0eca 0x8cc55786df0e36)))) (q (q (q (w 0xca42f7835d042a 0x49c19a8839064e 0x2604430842d0246 0xaf43cd885f0b86) (w 0xe943fc8b7310d6 0x1472216c5db1022 0x1c7c45e87650bde 0xd7410a8aaf0e36)) (q (w 0x20e40a183270652 0x2dcc435885f066a 0x147621683a50ff2 0x2c822e1c1431301) (w 0x1b3e61287210d9e 0x19b41e184f910fe 0x218c41c85068e33 0x8540a183288a0f))) (q (q (w 0x147438c8507155e 0x204421685c310c2 0xe943fc83350bb6 0xc4c41c8b7310d6) (w 0xe9642f82bd0f36 0x324a216c49f1b2d 0x266a283c3f90826 0x2364631451d85ea)) (q (w 0x193c3268915116a 0x6aa2e1c0ef1802 0xbca38cc9230b9e 0x9d41308a5d0106) (w 0x9ec0f881ef001e 0x9d62eb87e083df 0xb7464842f38ede 0xbcc3f447218596))))) (q (q (q (q (w 0x1b6c5a986dc85e7 0x1c1410985d70e47 0x176c39c87d504a6 0x1d7e0098009001e) (w 0x10c06a80211909 0x1c2419b8940927f 0x250600780090026 0x149c29181eb14a9)) (q (w 0x3c00480130fc6 0x1d7c3f7827b03e2 0x233c3f7813b1282 0x1c240a0894083d7) (w 0x1d7e00780090026 0x1c1429a853b0e45 0x3c004801304a6 0xbcc36d47238faa))) (q (q (w 0x1f8c297853305e7 0x3c00480130e46 0x1c8c2ed87ce8e47 0x1d7c46787ef03d6) (w 0x32dc5948dbc83d7 0x1c8c10987ca8e47 0x95c69a472386ca 0x240098709066e)) (q (w 0x1fbc391875f801e 0x176c39c81eb0fba 0x1c8e0098009001e 0x1c6c1e78aeb1145) (w 0x1d1425d84b70de2 0xe84233803b0db6 0x1f943ea85d90fb6 0x4c004800f0e72)))) (q (q (q (w 0x17f427c850f0b42 0x176c0f587dd0e46 0x148c2c583d8879f 0xf3c3f1852f0a4e) (w 0x3c3f681eb03e2 0x1d7a1e7c7ed04ea 0x176c39c87d504a6 0x4c004800f0fda)) (q (w 0x296a391c3cf0fd2 0x22ec61c475f8986 0x1fb42ed8739196e 0x3c004801305b2) (w 0x268a467c3cf0fd2 0x300c0fc867f1646 0x1f5433786910492 0xd8c10f82f50fca))) (q (q (w 0x185a4a0c3c306be 0x24c428c85710ebe 0x250430d83c3116a 0x87c16c88cf06ba) (w 0x7ac3ee83cf0fd2 0x176c39c87230e06 0x24009878f0fda 0x186c5e34519801e)) (q (w 0xd744988c590ae2 0x16ac2f88a628ebf 0x1cc42fd8d6516a2 0x1d7c3a786910e1a) (w 0x1fa43ea835f0aa2 0x12323afc4f905ea 0x2d546b285fb1112 0x245445e844f0896)))))) (q (q (q (q (q (w 0x1ac435986371176 0x1f943ea83830aa2 0x176436f448d85ea 0x1b743af848c919f) (w 0xcfc39081ef0a72 0x1f7418985190f96 0x1fa42ed873903d6 0x1c8c381850f079e)) (q (w 0x2400780130f1e 0xf438441ef8fda 0x1fb4391870303de 0x1e3c0098009001e) (w 0x7c40078c42807b 0xf3c01e87e305e6 0x1fb40f585db0e72 0x3c00480130f1e))) (q (q (w 0x7ae22f8be0807b 0x1bea0f7c40d1ae9 0x238c26442f38822 0x2d5c1e083e4879f) (w 0x13260758bc2891b 0x28da28cc43507b5 0x23442b98cb916c2 0x1c0e07b87188a73)) (q (w 0xaae34882ab0d2d 0x2a0a312c6250361 0x69c278471989aa 0x186c26a8615092e) (w 0x148c2938a55034f 0x127c13d81f10b42 0x176c3b7873884f7 0x1b6c00780090026)))) (q (q (q (w 0x1b7413d85330e43 0x3c00480130bae 0x175c39086dc84f7 0x310c00780090026) (w 0x9ee00781f104f6 0x15cc2f7832d0b55 0xd7458247218aa2 0xcd4679822911a2)) (q (w 0xa9416a80470e9e 0x1c8446e8a210e12 0x15cc2f782531202 0x1c2c3f287d50502) (w 0x4c3b787cb04f6 0x3792391c00f0012 0x1c2c45986970e26 0x1d7e00780090026))) (q (q (w 0x1f6c3af860f0e11 0x1c8c3f7861b0bb2 0xf42a885db0e72 0x3c004801304f6) (w 0x534607427584ea 0xb740e7838a84f7 0x1d7e0e78c3e8e47 0x215a21ec43d07b1)) (q (w 0x3c009800904ea 0x1e3e0a68a9684eb 0x24ba3eac49f0925 0x215a3eec4a10276) (w 0x135c13a83990faa 0x1f9617a8bdc8fc7 0x1fbe07380f50c59 0x149c29082c10b39))))) (q (q (q (q (w 0x238e0398cbc8583 0x34ea497c4d50fa9 0x1baa4a0c9a503fe 0x239462d499b8c36) (w 0x308c18c48e588ce 0x119c68c8b23090a 0x2632505c4b70976 0x282c52dc3bf1a46)) (q (w 0x140c0fe81f70ba2 0x22d436687130a12 0x1bb437186e90d4e 0x1b6401d41fd8742) (w 0xfec1fe87e31626 0x2bf236cc2750806 0x1b6436d876f0bae 0xfec1fe85db0e72))) (q (q (w 0x1b6646782750806 0x120a4bec57312f9 0x11ea236c46d095e 0x1b6442b4a0b894e) (w 0x297630e8b268db3 0x299608181110e0d 0x2a0e099813d0e0d 0x1c1a543c10d182d)) (q (w 0xa575c07d00ee 0x73c502400381ca 0x119c31288b2940b 0x116422f8ad08c4b) (w 0x2c8625f89109627 0x956034806104a9 0x254e10f84f912a5 0x27fa5abc1cb1b75)))) (q (q (q (w 0x10ec06349ff843e 0xb64124443b81a2 0x87c1e189a28493 0x89c31c816096c3) (w 0x1734510463980c2 0x27043ab83031723 0x15445ce87170e26 0x14842218492973b)) (q (w 0x18402181608887 0x15602a823c9787 0x125a524c3d11491 0x74c60e4c17899a) (w 0x6741a881a2983b 0x30e6204822a86a3 0x2fa261fc1cd0715 0xaac2f24be988ae))) (q (q (w 0x43c5054c5b85ea 0x72c07789909417 0x10bc3014c6585ea 0x10c46885ff1462) (w 0x12fc358802101d2 0xe144c7899117ba 0x31942f782f512aa 0x187457740e986ca)) (q (w 0x331c53e8488931f 0x19d253ec129116a 0x23242784aef86ca 0x76c2548c658a7a) (w 0x2322649c61f1923 0x14fa65ec4f708ba 0x1164692453f8bae 0x15c45e34cc788be))))))) (q (q (q (q (q (q (w 0x18d409c880a978f 0x34d62eb881505b2 0x34ee6378b6f1025 0x1dcc01981e502f5) (w 0x20416582dd04d2 0x34d469d87f084d3 0x1cf269ac5d91022 0xb6461d8cc918f6)) (q (w 0x2d7c2f685710672 0x12a469a88210c36 0xfa263dc5d7102a 0x324c40e43e992d6) (w 0x18d263dcc7b1a6b 0x35d64a68d3b85b2 0x175c40a81530672 0x365c0ed8a769b2f))) (q (q (w 0x324c40e8c7b0952 0x36ee1ec823c9b2f 0x2a842f68c49066e 0x365c410861b170a) (w 0x2e1600284a918f6 0x130c26a8b771025 0xb6453085710c22 0x31ee40b84f90aa2)) (q (w 0x87c63d8c911039 0x17b44088339129a 0x12a40a9861b0bb2 0x2e1440b85d7102a) (w 0x24d65cd893498f7 0xd9449a8c930fed 0x20540a98339129a 0x17bc5c288170bae)))) (q (q (q (w 0x24ea49acc7b1042 0x87c16c880b154e 0x20741408a9f042a 0x205425485ed0c3e) (w 0x7cc5344aa78bae 0x1fc4040826904ca 0xa0454f8215154e 0x187c40e87f70aa2)) (q (w 0x31ec41089350bda 0x205c2eb88150952 0xbc0684269970a 0xcb42d847f782f6) (w 0x1f43b982db08a6 0x5ea16dc5ef0aa2 0x12a40a982db1aea 0x42c0f085d7102a))) (q (q (w 0xb6c4cd882085b7 0x12f440842db8952 0xb6c196c7b10bb2 0x13545b6892e85b7) (w 0x176440880dd1026 0x9a400288190c36 0x379451f8cb8925f 0x2f64405881106ca)) (q (w 0x1fac1de88131866 0x20542a882811592 0x9a429988170bae 0xb6c3f8892f1042) (w 0x1dcc0f287f6926b 0x28b422484530596 0x17bc49a84c31212 0x20440b892f1042))))) (q (q (q (q (w 0xb6c3f883390a66 0x175c40a84a90aa2 0x2082134cd3504d2 0x135c40942db89ba) (w 0x26ec4ca87f08fef 0x1ce403b807b0ee6 0x36c40bc8101120a 0x175c254818d03c2)) (q (w 0x202c4238153129a 0x1544196884784d2 0x311a482c5d7102a 0x34ec48249098af2) (w 0xb6e2eb881505b6 0x1fc440c80dd0fed 0xb6e2ec881105b6 0x34d23fbc1e51725))) (q (q (w 0x12a45d482db85b6 0x1ce609a8738920b 0x19bc24a88bb136d 0x4fc39c4495877a) (w 0x9a46804739892e 0x7f442387b0925f 0x290406e87f1097a 0x76c0ba80e113a6)) (q (w 0x204c2a88819101a 0x241430f881d0e72 0x175c40a826905b6 0x36c20fec92f0952) (w 0x179c0fe42698202 0x2c242cf41fd920a 0x52c0a2894485b7 0x1c743464739892e)))) (q (q (q (w 0x2f9c28b468d8d4e 0x1174692451789f2 0x146427a471d88ae 0xcb426b8bda89eb) (w 0x1b2e3658864865b 0x2132423cb3d0dc5 0x1a343b1490585f6 0x364a346c6030ed2)) (q (w 0x6140e1492f84e6 0x1a40308628926b 0x253654d8618928b 0x207a21ac43509c1) (w 0x79464a44e18bb2 0x28fe04e841e936f 0x369a534cdcd0c09 0x7543c74a9b80ee))) (q (q (w 0x2a9e0a383288f1f 0x1544584cde30e65 0x43c4964b3d8f6e 0x2cce59983ea925b) (w 0x13ba5b6c0a70199 0x251436b4b8583c6 0x2ea620b84ee9737 0x2f6638788bd138d)) (q (w 0x30ce2a885a90e66 0x16aa162c2c50b39 0xeda2cec5731612 0x377a1dbc0310836) (w 0x1c3c47888150aa2 0xe842a886309613 0x1a1a318c70f11e2 0x17ec26389d70822)))))) (q (q (q (q (q (w 0x1d6c6168b410c06 0x17bc34889c111a2 0xe079800298f7 0x32461a782911ad5) (w 0x60c19589990379 0x278e4f1815e9927 0x107a64ac14d092d 0x1c12049c3af0126)) (q (w 0x9d43f447058db2 0x1fa616c8bee84eb 0x340616782d504e1 0x349608381170e09) (w 0x32e05684590195 0x34d643384bd0f89 0x30fa319c6331319 0x174c6a0498d85ae))) (q (q (w 0x35d62318dd09ad7 0xc6a5dbc1e3176d 0x31fa0f4c31903d2 0xa242fd4c7f982e) (w 0x12a45ef4d938706 0x311423b4d9783b6 0x4a44c1831c988b 0x60c0e1498388ce)) (q (w 0x2a0e0a08a829b7b 0x27724e8c4d713a1 0x7746b049dd83be 0x371e2958dd29ac3) (w 0x94a496c4a71259 0x139c68e4253975a 0x110e1e88442975b 0x353a586c5451619)))) (q (q (q (w 0x15fc4754d1d84ea 0x2a5e0ea8a9691d7 0x1f9a20cc4190a0d 0xb5c4f645078726) (w 0x277e16b89de8fcf 0x18e24f6c0fb19a5 0x1cc12a4639824a 0xe4e1c98d8884ab)) (q (w 0x15b62b68ca106a1 0x352a65fc61d197d 0x2b5c1fb4cd389a2 0x137452e4d4f90fe) (w 0x362622b844694bb 0x6046e6c00b0e09 0x13145344dd1830a 0x1cbe689872f07ee))) (q (q (w 0x29a61cc8b790e11 0x2de622e845715f9 0x2bf25c9c61f1725 0x159420f4d1388be) (w 0x51c5a74565813e 0x12944cd4b4f801a 0xcdc6fa811c9ba7 0x377e26a8bd6823b)) (q (w 0x72c1b28b1717c9 0x12142148c22962f 0x22ec45a81b11956 0x3d40af4c238252) (w 0x118c59b4de380ce 0xfb461c83ea966f 0x37c60e98cd09873 0xeec20f4df789be))))) (q (q (q (q (w 0x37ee26884f09bf3 0x237e23388df18c5 0x21226fec11f11ed 0x354223fc36508fe) (w 0xb744bd484983ca 0x1b2c5664d51839e 0x37fe54881788d97 0x238a3eac4d70fa9)) (q (w 0x230e2338c631186 0x25e623389790c75 0x380626284c71ae5 0x248c37685d113b1) (w 0x1c0e07b81fb0e06 0x247235fc6bf1871 0x1aec59d49d9953a 0x6144a64a9d8d4e))) (q (q (w 0x128409a8aa0929b 0xf045f388dc9543 0x12dc3404b3b8afe 0x10c28883ab0d86) (w 0x57c4dc844f0896 0x1ccc2d88a350b56 0xb6432786710d92 0x1cc1d086310aa2)) (q (w 0x12dc25d84548757 0x204c2ed88768d03 0x35bc36246c38e06 0xa7c20e856e8d8b) (w 0x15be16e8c3e883b 0x234457b8c791681 0xd9c1b088bd0976 0x332449d87330e62)))) (q (q (q (w 0x31f44444be78bde 0xf8c4014c3986c2 0x1c4439b85090b62 0x1d6c3aa87570cf2) (w 0x17bc2a889a503ee 0x31e62708810987f 0x332263ec55117b1 0x1ccc51a89b914ea)) (q (w 0x31f416c86710d92 0x13f44dd81fd0f26 0x29d640b881f18f2 0x274a63cc1fd103d) (w 0x2bc6578881f0742 0x14562bb821b0a29 0x12bc214840d0d0d 0x2b2465d824513ae))) (q (q (w 0x29d44068819187e 0x15442ce828105b2 0x2d42122c2d914ea 0x243e2a8844f121e) (w 0x207a564c71715e1 0x28d410f880b16e6 0x9144108ac90cf2 0x29d463c879305b2)) (q (w 0x3d445542458aa2 0x29d62ad851701ce 0x205c24f8dc51025 0x202c1a087cd0bda) (w 0x187c0a9824316e6 0x2b26122881d103e 0x26ec24983bd0a2d 0x204c40884d5093e))))))))) (q (q (q (q (q (q (q (q (w 0x202c10f8dc50bb2 0x295a405c81f09fa 0x20644dd897914ea 0x13e403984fd101a) (w 0x205c5b9880a94eb 0x207440f8ac90a5e 0x1a544dc480b848a 0x1ad45f7896b01c2)) (q (w 0x1ec43b9898d05ae 0x3194564c1d703ba 0x1f5c53a8811094a 0x91440e881f0c3e) (w 0x86c6234af18a1e 0x1cc52b85170ab6 0xef43ea421b89f2 0x20444dd8b3b0436))) (q (q (w 0x2064578881309c2 0x208440f84fd101a 0x127c196421b9016 0x12dc697432d8c3e) (w 0x1da433c8a351006 0x19dc401451780e6 0x35bc1b38911123e 0x1cbc3018c2d0902)) (q (w 0x15c410a85171682 0x17bc03985210a4e 0x203440c83c5077a 0x353a28bc817048a) (w 0x12dc520848701ea 0x1b1c47888bd116a 0x203428b89b90d92 0x119c25d84fd1376)))) (q (q (q (w 0x26e445b84828a2f 0x119c28b83bf098e 0x20444dd832d1026 0x86c40b852f0bb2) (w 0x13f440f880b1042 0x26ba10dc245103a 0xbec5ee4245848a 0x19de094899c8a2f)) (q (w 0x22ec45a86f30631 0x1f561d7847a8de7 0x204463782450fe1 0x3744e942458bb2) (w 0x2a645c748039032 0x22de6b7891e9017 0x2c946728bb31655 0x17bc0e782d713be))) (q (q (w 0xbac172499d86c2 0x15c45cb888885cb 0xb942e385c50a9e 0xd844ce877308c6) (w 0x1e4c40687cf0696 0x91440e861f03fa 0xd2e2f788030fe2 0x20441a5821b135d)) (q (w 0x14bc3e685d91042 0x91440e81fd0f26 0x24f210dc8030fe2 0x26b46aa88c90146) (w 0x276c3af80bd023e 0x73c16b86570c8a 0x1c744d587730da2 0x1cc224846308ba))))) (q (q (q (q (w 0x352a051c7d70f26 0x2ba46f346459192 0x1aec32b867916b6 0x208437c81230696) (w 0x130c26e88a3140a 0x20640eb864518e6 0x205c3eb861f101a 0x91440e80a308ce)) (q (w 0x1cc0e78aa905ae 0x7f440187f10f26 0x167c3d688148c8b 0x25c1a58b4914ea) (w 0x137446484db1042 0x91440e80a30c3e 0x205c322877303ba 0x1fc43c98aa90fae))) (q (q (w 0x77427981fd1006 0x204405186450ee6 0x91440e861f0bb2 0x86c40187f103fa) (w 0x22d466e84f28697 0x18ec4bc86c71aaa 0x187c23380a31376 0x200c3f881fd0f26)) (q (w 0xd2c29a821b102e 0x32f2051c245103a 0x7f43c9861f1592 0x86c3eb88030fe2) (w 0x20442528245103a 0x2b243c9434b8146 0x1f5c40187f103fa 0x12941a584f10436)))) (q (q (q (w 0x207430f80a31022 0x75c27b40a3848a 0x28c19688128437 0xcb63f78682848b) (w 0x67436480e11611 0x1ce41de808f1392 0x11246638a4b030a 0x1f3c26b81dd09de)) (q (w 0x1dcc25e87b1102a 0x1e4c2eb8815036e 0x91440e849f03fa 0x28c40984e11022) (w 0xb443a88af68147 0x174c1aa8ac283fb 0x2852122cb610ba2 0xb465142d1812a))) (q (q (w 0xd561ed85288697 0x189a270c10b19d1 0xa7c050462786c6 0xa7e1ff8b3e8143) (w 0x1aba051c0a3103d 0x13646c144418882 0x1916361885c89b3 0x17dc17d83690699)) (q (w 0x17de6b58ace86d3 0x7540e181971691 0x162466f41978156 0x5d404183428b13) (w 0x4dc6d246af82e6 0x1c762ec88828d87 0x1d4626884db15f9 0xae2062c0c5088d)))))) (q (q (q (q (q (w 0x13c06242b988b2 0x1dce04b8750818b 0x29c57e81870db9 0x1dcc0478097015a) (w 0x1b7402582b8830f 0x6140c0828315fa 0x61c0e18dbd038a 0x25c04a81d50fc2)) (q (w 0x33a0c3c773011e 0xdf415b80c508b2 0x1f841b98d5d0506 0x12ec45b83f6818b) (w 0x111c2b886030ece 0x17bc2a58459098a 0x1b0c0a5879f10da 0x9f466c8353023e))) (q (q (w 0x210443e8421018a 0x22146ae882b06ba 0x31601c87e106e6 0x2bf40c287730969) (w 0x364c623427d812e 0xc6435c875905f6 0x9f215bccfd123e 0x217c04781d5018a)) (q (w 0x2540c387730e3a 0x220c2ed8d4c818b 0x180c15682b684fb 0x33f418e891f0ece) (w 0x17bc2a584c704fa 0x1b0c0a2879f10da 0x1b740c081bf023e 0x754420887d018a)))) (q (q (q (w 0x1dcc047871d10be 0x22146ae882b06ba 0x1f8404a818706e6 0x6cc25a8afc818b) (w 0x1dcc0c380c5015a 0x10bc62340c5812e 0xe0c453860315c2 0x1d6c3a786bb11a2)) (q (w 0x24446bb8b0a830f 0x9f64538603085e 0xade48882cf1615 0xadc2638d071151) (w 0x9444188f710da 0x1aec42d89650706 0x9f43b487610ec6 0xc142e981870bf6))) (q (q (w 0x12ec420887d1162 0x10bc2d28b0a830f 0x229c30183830bf6 0x270446886b30eb6) (w 0xc2213ec691122a 0x21f425d827d030e 0x2b46ca41879082 0xa746fc41bb8376)) (q (w 0x117c0d0834f0506 0x7543f081090376 0x6ee0558181018a 0xade4e08a9d12e9) (w 0x3140ea81bb0339 0x117c3a841bb8302 0x6fc0d08c91019a 0x3140ea87e10376))))) (q (q (q (q (w 0x36c0ce41bb8302 0x3140ea81bb01b7 0x75406d41bb8302 0x311206dc181018a) (w 0x317c34389d703ea 0x23442418ccd114e 0x11da15cc467116a 0x1d3c37185fb1502)) (q (w 0xc9c19a87fd0572 0x152c44184b71056 0x101c22f84670bde 0x13743a8886d110a) (w 0x40442f879f09ae 0x28c0ce80e10212 0x6f426180ab06ae 0x1f8443e80db0382))) (q (q (w 0x34c06281d51082 0x6040d081bb0302 0x15aa069c0c503aa 0x2a6c20f811b1942) (w 0x3140ea83bb08be 0xbfc23880d30dba 0xd4206dc7510b42 0x2a6c1dd85650236)) (q (w 0x36c440875108c6 0x34c36e80c503aa 0x2412062c2ff08e2 0x42438240d385fa) (w 0x13444e540db8232 0x53c0a387048237 0x6f60fd8b1c8377 0x12e026804b0645)))) (q (q (q (w 0xe0a15cc0f710c1 0x37741c542fd933e 0xd4e15e879a869f 0xdf618280e50cc9) (w 0x2a1ddc4df19a1 0x17342fd43b18762 0x159621f8ce289bf 0xd421ecc00507b1)) (q (w 0x18342f646c383ae 0x10fc2db82c5091e 0xc943bc8523178a 0xb1611a83350a66) (w 0x10fe6ac8a0f0db1 0x127c413803b1051 0x1c76162882f094a 0x1dce69b89bf08ed))) (q (q (w 0x1eca3bcc9d51a11 0x8dc36c84bd174e 0x20c0f28265196a 0x1edc2e787750ee6) (w 0x1b9c38887370a06 0x2b640f987550eae 0x154441b8ab3137e 0x176c2ec861b104e)) (q (w 0x175c41585330bda 0x29bc22f8d2a8a07 0x20a40f18a4909ee 0x1dd425e803b0f66) (w 0x17642f38827036e 0x32342eb882b105e 0xb14419871d0a06 0x140e22f84f6858b))))))) (q (q (q (q (q (q (w 0x19e41468aff0119 0x7f40fb875b039e 0x19f4488863d134a 0x2f9c61c85790af6) (w 0x154425e82d90bde 0x28a046c4b70976 0x179e2ed828d8ede 0x176c2eb828d1055)) (q (w 0xa3641982c50fe6 0x24a43898759138d 0x1b9c66a463d8dd2 0x3352373cad90eaa) (w 0x2dbc3fd83a10c7a 0x1ba63b78551058a 0x1f43b883a11589 0x36c40bd883f00ba))) (q (q (w 0x38407c87af03c2 0x1dbc3c883370dd2 0xa342ec8353058a 0x1c462ed80a28dd3) (w 0x9a436c46e98dd2 0x78419b8a9314ee 0xd4c25e87bd0272 0x175c374879f0bb2)) (q (w 0x179c3c846e9851a 0x175c37484a90f3e 0x172c51945e7858a 0x18f40d546e98ba6) (w 0xc1231ec5510742 0x2dcc40444df89be 0x1ba431e471d95b2 0x1fe231ec55101ee)))) (q (q (q (w 0x1dbc31e87598bb2 0x275c6b683828ee7 0x1e4e34385ef1222 0x1e4c4d2869d1a21) (w 0x34643558bd105ee 0x22143c9c5ef0112 0xb6443e88411336 0x12dc25d846701ee)) (q (w 0x31424b47ad8a1e 0x31fc27740c58376 0x21b406284d7029a 0x176442f81e30f5a) (w 0x73c0368370818b 0x1b4062877e80db 0x1b62ec885f01ee 0x12dc25d82d90f25))) (q (q (w 0x116468940c588ce 0xde426e84f31b82 0x78c06288850c36 0x127c43685010efe) (w 0x176442f80f700da 0x1dcc420887d0ffa 0xa3416285d70a1e 0x1fea036c7110bce)) (q (w 0x27dc167877913a2 0x200435d86571382 0x1c72062c0ef0fea 0x1ff43d780c50eb6) (w 0x6ee3b787bc818b 0x3140dd80ef0fd1 0x179c162828d0bae 0x3162ed80a300da))))) (q (q (q (q (w 0x217a1b8c4bd0ff1 0xdc43b785e7897a 0x1c740dd87ae8e3b 0x1b42ed80a3018a) (w 0x34ca036c2c50bae 0x336c65740c588be 0x1c1403e878705ae 0x2e0c0bd813300ba)) (q (w 0x1f1407081e11b62 0x21d423384bd13b2 0x1e9c19b84a916de 0x28c0fd87030742) (w 0x1c7643388051102 0x1dce0fd89151895 0x1b42ed85d90e39 0x1b614682c50bae))) (q (q (w 0x126a146c5d906a5 0x1ef2162c3d109c6 0x1f436c471d8e06 0x5d40bd8b830266) (w 0x248c2e789d88db3 0xfe422b82948f27 0x175c290829599c6 0x1b453c861f0a5e)) (q (w 0x12f438e878c8a43 0x31cc04e81a88f5b 0x6a608d81d70016 0x28a1d2c3a510b9) (w 0x23e43ce47b18f5a 0x195c45a88d102be 0x17ec4b7875b0e9e 0x6e42a785b30332)))) (q (q (q (w 0x1174639841f0986 0x38401780350052 0x46c0eb81a90016 0x15c42c583a50f62) (w 0x37d453c849f0a42 0x1408f85d90bae 0x1b430f85db0bde 0x187c2b28294805f)) (q (w 0x75c21e8526806b 0x187c0178321000a 0x6660a6806d0a5e 0x175c0a687ad0749) (w 0x6642ed80a30bb2 0x13c2017c02f066e 0x17b44af81670922 0xbc2ed823d006a))) (q (q (w 0x1b4297861f0bae 0xf62017c243000a 0x148c293858b029a 0x666036852f0642) (w 0x72423184c309e5 0x22d40ae89e31152 0x335437686e30cae 0x1ff43c887fb01ee)) (q (w 0x29e424f828f074a 0x176c05181991bea 0x47c30f85d90bae 0x1eca0ccc06d005e) (w 0x127c26b84bd17b6 0x1fcc413821302a2 0x187c2ec802f0332 0xbe002800700da)))))) (q (q (q (q (q (w 0x4be017812f00d9 0xcd411a8a5314f1 0x1b429787cd1012 0x1eaa0a8c12f005e) (w 0x6a644281998e06 0x1f3443583370331 0x8f62ed80a30bb2 0x21ac11e8df50331)) (q (w 0x28c0a887cd110a 0x175c017812f0bb6 0x2022017c06d0bb2 0x15c01a412f8352) (w 0x20bc01d8340806b 0x176441385db02a3 0xd401d80548333 0x175c417819914f2))) (q (q (w 0x1b429785d9104e 0x514384403b9052 0x14bc017803b0932 0x115c4e1403b80da) (w 0xe6409a8dbb0922 0x37d40b3805500ae 0x14bc3e8803b0426 0xee017806d0c3e)) (q (w 0x1b7c02ac7030e59 0x226c0a386dd0db6 0x149c29180570b16 0x28c01785d90bae) (w 0xcdc036852f0bb6 0x1b7202bc321066a 0x35c40a18b8b142e 0x85411d849f074a)))) (q (q (q (w 0xd424f85b70a4e 0x28c02b8df514f2 0x175c017803b0bb6 0xbe036852f0bb2) (w 0x12dc3b481bd030d 0xd746a982850c06 0x15c407b85ef064e 0x26040978a930a42)) (q (w 0x29e424f83a50f9a 0x28c2ec802f023a 0xd62eb806d0bb6 0xe8430187450ec1) (w 0xc9c1ae80350f3e 0x1f344c0812f0bde 0x47453c849f074a 0x175c2ed80a30bb2))) (q (q (w 0xbc54985210ae2 0x211c66a403580da 0x1fec3c887fd01ee 0xd742f78571006a) (w 0x2a4c193812f0a42 0x1f3424f83a51302 0xbc08e85d714f2 0x1b42ed80a30bb2)) (q (w 0x2d74675812e806b 0x27043bc83050b9a 0x1bb4359864f0ec2 0x1fd43fe8cd50bd2) (w 0xee07b87fb1002 0x28c2eb87cd025d 0x61a02bc06d0bb6 0x3dc1ae8d5d050a))))) (q (q (q (q (w 0x33420b3c4b70bde 0x75c22e8b790ea2 0x61c2f584f6830f 0x15c3d681d702ce) (w 0xcd41d280a30076 0x176c017811d006a 0x175c036861f0bb2 0x175c1d2803b0e06)) (q (w 0x28c2ec802f023a 0xd419a806d0bb6 0x1cba01dc02f11ee 0x311402bcccd184e) (w 0x1e742338d210976 0x1e5c2d0850f11ee 0x1bc436481fb0f46 0xd4c1d087450ec2))) (q (q (w 0x1e442eb879f0146 0x176c2ec802f023a 0x1eac01a833500da 0xbc08e803b0f9a) (w 0xee03685db0bb2 0x1f2c3f087030fb5 0xd419a803b007a 0x17642eb85db0146)) (q (w 0x209c0a88828806b 0xbc2ec815311ee 0x2d743bc403b806a 0x17bc051882f034a) (w 0x1aec32b89c111a2 0x20a466a86ed0dc6 0x1fcc01d830f085a 0x143c0518d370e06)))) (q (q (q (w 0x209c0a985d71056 0x176c03685d9006a 0x1d8401f80568077 0x27643a284bb0de2) (w 0x15e23381fb0742 0x34ac0a8c45d17d5 0x1ecc4148a49182e 0x28c41b84bd00ae)) (q (w 0x12a42ed87f30f9a 0x209c01d87950426 0xd40d2882f1056 0x143c30f85d9005e) (w 0xbe03685a10bae 0xd61d081fb0f25 0x8c1f782cb0e29 0x6e00d8d0b15c6))) (q (q (w 0xe92011c5d910bd 0x16d201dc5d70bb2 0x320443c405781ee 0x112c1e28db880db) (w 0x18aa0b3c6cb17da 0x28c0368809006a 0x36a401741878bb6 0x12dc52d86d68333)) (q (w 0x1a5c45a86cd0976 0x203c26481990d22 0x61c2eb8a67110a 0x20242ed80a305ea) (w 0x69443c846700da 0x1b644c802f0626 0x2924537815115a1 0x14240f0889f0c3e)))))))) (q (q (q (q (q (q (w 0x128c1d086970e26 0x12f43e485e500da 0xbd427e81fb025e 0x4be315802f0486) (w 0x18aa0a8cb6f00d9 0x5460a887ab0c7a 0x12f45c981e30f91 0x17a43278c990f16)) (q (w 0x127c44287ab01ee 0x54444f85d70426 0x1c44036812f1012 0x1f54005406d9a2e) (w 0x5461af8516825f 0xcfc0c3c5d90f35 0xb74424877a8333 0x34a44d4863501c2))) (q (q (w 0x175c42f802f06ca 0x12a40cc81870bb2 0x61c62481870c3e 0x31240c341998a66) (w 0x8431641878a66 0xc146b28921025a 0x25fc18d8c670606 0xc4c0d286a71382)) (q (w 0x186c0c3402185ea 0x4b6388819900da 0x1e7443a833f1be9 0x12a46fa8916830f) (w 0x4b425e8c97067e 0x186c6524187830e 0x1b20ccc12d0a66 0x4b4233819916ce)))) (q (q (q (w 0x666051802f05ea 0xb7407088490ef9 0x1b41b286351352 0xcfc62484a90c36) (w 0x66401785330f3a 0x1ef20ccc0a3030e 0x2e0c6d241a98bae 0x7846d885d7174e)) (q (w 0x6a43da80e1067e 0x3e609680a301f2 0x3e607c84a90f69 0x3e40dec3651351) (w 0x3e6051802f00da 0x3e430d8c490f69 0x176c0c385330332 0x3ec1528dd881f3))) (q (q (w 0xe0c5d7898701d6 0x1d8435d86a710b6 0x15c45f283a10ed2 0xc4c0d2850f0a46) (w 0x1e9a0c3c3650486 0x22f42788ad90c3e 0x25b434f81c90986 0x61c10a898712aa)) (q (w 0x17bc1b285d70f3e 0x4b429980f9093e 0xbc2ed80a305ea 0x61c4cd806c830f) (w 0x4b424f84bd0f1a 0x724429418781f2 0xb2c0f9803302f6 0x1c140408c9d04ca))))) (q (q (q (q (w 0x124c24b8693026a 0x1b43e68b5f0c16 0xcfc2f6802f05ea 0xce299836d0946) (w 0x295460f851f125d 0x169421789628333 0x17ec1c18b5d17ca 0x22f4358876915ae)) (q (w 0x25b434f88bb0d4e 0x6642918215130e 0xb042f784bb096e 0xbd418981a50a1e) (w 0x17f429985d70146 0xcc30f802f06ca 0xcfc25185ed0886 0x14cc2ed80a3030e))) (q (q (w 0x1d22019c0f9025a 0x1adc39b886503ba 0x1e9c2a881c912e2 0x2a3c5df838281f3) (w 0x1124231876b05ae 0x32c400d8cd4825b 0x23c4387896512d6 0x1d843b183f70cf2)) (q (w 0x28c442183bf0ed2 0x4b427984c30c66 0x12f425b878d03ae 0x127c3ce83a10976) (w 0x187c3d18313034a 0xd0200dc5ef06ca 0xbc18985ed0bb6 0x1b2096c61f0a5e)))) (q (q (q (w 0x4b400d81878f9a 0xcc3c8802f0a5e 0x175c3cf85d90f36 0x30a41ae8dc08037) (w 0x112422c845f0c6e 0x1dac07c84dd09e6 0x186c1d08551132a 0xbc16c863500da)) (q (w 0x6c01987910f4e 0x17643cd85d70f3e 0xc64069831c8037 0x1b2069c313034a) (w 0x13c207cc02f06ca 0x36ac3db412d8952 0x186c1ce41998ade 0x3e600d80f90477))) (q (q (w 0x8f62a883a117b1 0x9ac1668cb30abd 0x10bc34389630e52 0x28c430184af0822) (w 0x2a941c0428f8bf6 0x1acc62681c903ca 0x1f344408da9122a 0xa56254802f0c36)) (q (w 0x1d6c3b48ad7051d 0xc4c0d285ef056e 0x12cc33d428f85ea 0xa962178b0d12c6) (w 0x3e4147829500d9 0x175c00d850f005e 0x13c422e8bd4852b 0x240c0f08beb086e)))))) (q (q (q (q (q (w 0x187c2ec87f9097a 0x12a414a88051bea 0xa5638880330036 0x7243538d0502e9) (w 0x15445108b2b0eb6 0xb064d480e10bde 0x261c2bc821d185d 0x22ec48a8a3117ca)) (q (w 0x1d6c3b480d5059b 0xadc63b86b10d66 0x21f43fe82d910e6 0x28c17a89a90582) (w 0xc4c0d285d70bb6 0x17bc01782950952 0xb06019801b01f2 0x1da406a85430599))) (q (q (w 0xbf435886b30eb6 0xb6443982b718ee 0xbd42f78313034a 0x175c3fe42cd9352) (w 0x35dc49f430f95b2 0x23445d789870606 0x1d6c3a786a71382 0xbd44d482cd061e)) (q (w 0x17bc160833d0146 0xbc18981a50a1e 0xcc00d80f9052a 0x1fec26a84f08583) (w 0x1d6c16781c91b9e 0x69451082fd1656 0x1e62166c5510626 0xc0c18282cf0086)))) (q (q (q (w 0xe0c4c2897f0632 0x69435d86a71382 0x312021c2f50626 0x13c427b8437099e) (w 0x1edc3b840c583ca 0x17cc021873d018a 0x143c40087fd059a 0x186c2ed80a30bae)) (q (w 0x2132021c02f0952 0x17cc4bf831901aa 0x31617a8313034a 0x329c0c7847301fd) (w 0x188c27d834d0c92 0x87406a862f109a 0xc4c0d2897f0632 0xc1418181f9018a))) (q (q (w 0x22ec17a89151806 0x1dbc35886b310fa 0x176c051804310e6 0xa54160806d0bae) (w 0xcc07c802f0a1e 0x1784051401b8036 0x10e09d8adc8067 0x3162a8869517b1)) (q (w 0xa3a06ac1d91535 0x2b3c47d40f986ca 0xc4c0d286a7056e 0x25dc2fd40ff85ea) (w 0x2dd45c187e2831f 0x128c19e8c6b021a 0x6ee2eb81ba852b 0x1fe2021c3d10085))))) (q (q (q (q (w 0xa5405142c18742 0x2ac1bd81c2852b 0x34e6f180d2859b 0x21b217ec0111b99) (w 0x5417e430f8c8a 0xc860f1850285fb 0xc845378bcb05f9 0x343c1f2434183c6)) (q (w 0xdb639986c90896 0x37440ce808f08c9 0x10bc1e74399800a 0x27d45748c8687a3) (w 0x195c57c8dc90242 0xc4c0d286bb0d4e 0xd940c343d986ca 0x273c6104187805e))) (q (q (w 0x32121f7c0691412 0x11ac18c897f024a 0x1a7c34c89290356 0x6941af85e91166) (w 0x1c0c07b82f50626 0xfbe07983ee885b 0x2eaa21ecb4b1935 0x247434884c30b96)) (q (w 0x641008c210e72 0x31045d7444385ea 0x11bc53e44658bde 0x189445986911176) (w 0x19c21e446b85ea 0x37f4600446f81e6 0x195407784bd10ba 0x1c4417a88d70d32)))) (q (q (q (w 0x12462ec801b005e 0x2704389875b031d 0x10f20c7c3030d2e 0xa945f2430380e6) (w 0x28c425d8b5d15ee 0x1d6c0c3806d0bde 0x270435987610f9a 0x22cc2f487c50d22)) (q (w 0x1ef42ec87b90c7a 0xc4c0d2850f0f82 0x1c4400d802f05ea 0x10f60e484f0854b) (w 0x125c08f83650fca 0x1c44017861f09ae 0x10b43444499893e 0x2b2c57b8443024a))) (q (w 0x1d6c1d08baf0242 0x220414788bb11a2 0x26a434889c1039e 0x3dc4598c8b1816) (w 0x9d42f782f50a1e 0x28f86ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,14499438108649850052614),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,16711999512),(15,59489890207579233004888679977465348112),(16,130870131137938629398536230),(17,136904499298388),(19,7674638256168252850309),(23,16711999542),(25,1744948),(26,454910295165706260),(29,136903560454228),(30,1335320),(31,15348082927576656674823),(33,1040450275608486041),(34,1873554076613664806),(37,855785096552194183),(40,1035923583082487951),(41,117661570228367),(42,376377902679493479970225168425),(43,3210116305033915211798),(44,9408911456361258516642),(45,7305658333200229924999),(54,139654688727166),(58,15089733919008555704326),(67,92369178460297),(68,572019280922140720),(70,2576145826152901493733891829473305),(73,8707822583874506072197),(80,130302598029444),(81,1474612),(87,837764099563708551),(89,932349588215693462),(98,15385557452101199470693),(101,932341889620869256),(105,51513264173823492832552645276297535510),(106,936832844864520327),(107,1270064574820999191),(108,15827698258648691277843),(109,1080981019094589574),(110,761166616981053492),(116,4685950406522854178845),(118,1002816059063645395572853194758),(120,572019281996062807),(124,4685977453959276044329),(126,15717068780756244143063044),(127,8782545827965667751368703279775748),(141,1794205),(142,75264524556517932526674070),(144,1396149973036507155),(150,1153058408703983769),(151,8043753310768690528389),(168,32439284269078),(179,5675162086191057068454745268194332319471794935889564222529544),(187,101717107875892),(195,136905372786751),(197,549711270910478341008260219022),(199,486444288650395684),(202,636378256888360177224578637959),(203,596754201993243226928542097553),(204,62129185202193),(210,1491011),(211,140204444418263),(212,136899667460124),(213,1531279404348096532),(214,5792975780109901430917),(216,12617964804669589348377),(219,508962288934526993),(221,9187181172375190577180),(222,572019278774444052),(243,421967749017621098016838501415330152333316),(244,767611684168060962188527058950),(245,999917878290653329),(246,828762948495523990),(247,22012338246),(254,549494682896637984),(257,10773348923201055662084),(262,828761848849604741),(264,810742502202318980),(265,136905372278937),(269,140751985574045),(276,262460819745340580137078677510),(277,11953940565911115702276),(278,262470492369517728868474404903),(285,17114800281),(286,229255758520405),(287,1035923583082487942),(288,1035927981531652230),(290,3800421130838347161622),(291,886464203846024866999950450725),(292,1333127614860410916),(296,3210012722242485747737),(297,572019281995685941),(298,1022569605905532871670086443017),(299,84122774044726),(308,9187307297360724541587),(312,38085074311363111413989420),(314,1966243),(316,65289853400915678606860438),(317,140202162446502),(318,51344007505301449162660144247002873900),(319,1724939137335443543),(320,197370860937317),(321,102266259734690),(326,136901479268376),(327,39881525674731867564046694533611036697),(330,616559125230588916068829241396),(331,6383316631413488566420),(332,15237582618667923464254),(333,85772108210200),(335,9445881515601102094555),(338,1121523316110360604),(341,11400551763843150684201),(343,1216014784571498502),(347,1950092727203307561),(348,8486457093106046279701),(349,21103705478206154725143263955883868206),(350,1121512867729973332),(351,9408875406122756055190),(352,954855486757838888),(353,67101360440841615252308116),(354,127008023109782),(355,131957436235919),(358,9408839372927153684625),(360,72845455256526777952116878),(365,5152328798668263857952305454391436),(370,1085469776657268881),(375,1878047778421514265),(376,1035890043883544624),(377,32947139699612422622429212),(382,131956026753228),(385,30527332525343722908598292),(391,8412679184485817065497),(394,124825649622825273462874167),(400,1153040265621250193),(406,2150145887743171632728846970822662),(412,101715093651496),(416,9445813948411544838289),(419,1116994424628510761),(421,8707908163810150654085),(422,15385134030717125541914),(423,4169459615996366422048),(424,6641602573642813833356),(425,1121512867729408024),(426,8486502191234995904646),(427,851279847053607069),(436,1878070867561734170),(437,38387896273771052065546287),(438,1873559574641500228),(440,116559507161117),(441,140200551743650),(446,6247229765881803170348101124956166),(454,80273342496835),(457,7221384604042931439805398318759940),(459,1031444175731146949),(460,594274392832034776989744398469),(462,140754603155609),(466,9187505487084369928276),(467,1603336999258464333),(469,2292174759029517426616637675741204),(472,1031444175261311109),(473,423386195876323335),(474,125358554316997),(475,14228693133),(476,125358352932996),(477,9408825870374608806038),(485,1116979029653635204),(487,32040039506532928642973762),(488,33551602631941034418470978),(491,126458200178887),(492,8782597827190822194161359450800153),(493,126457663250566),(494,3984951637365066612804),(495,6937425968303602832920809016836116),(496,463918594066161671),(500,1896059428286267400),(503,3726481021159518445573),(504,192422991355981),(505,15680304481935450497072),(507,15053020595190753755202),(509,923326993851793540),(510,932334193106534532),(512,15237582624166085582910),(513,986377388634980484),(514,153933305790481),(519,13429734148748914237484),(522,77380144857964065150337196),(524,628946386297930151885222052014),(526,15906668685),(536,28412966733120985182158868),(537,128452427041132916653998094),(538,1148536666665394383),(539,140751985565856),(540,1153061706366836926),(541,7637744768020833730696),(542,140752388292641),(543,64382236590912980118454385),(544,15436669071),(554,277330608654923736974124138512),(562,572017629507002390),(564,32039670540121858879045636),(565,70126220325270446462640153),(566,188022595969094),(567,30527332525343722908598277),(575,38387453520383686658678806),(581,1022615853110482847218524635158),(582,13209345994085242626116),(584,136904700510237),(586,735403486688466248008510922790),(588,1121528813870309503),(612,14647097636781151133702),(620,1153061708514320544),(623,1711537190439657492),(624,65287897924442826694860933),(634,77379738957528051462963334),(640,62124084854801),(643,14648255077280829849604),(649,108208269694890480801431622),(650,13208377720165357707305),(652,126457864577158),(653,131407277514886),(654,3210012722242485690388),(660,122060220711095),(668,8377090783557078043452415968731206),(670,1153054010255188128),(671,1121528264248836264),(672,1117020816129425449),(677,572008835561480217),(678,314473646385412919117069566022),(681,1661872247662780441),(682,572019281996062790),(687,13429734148748914294828),(692,131957302001868),(693,131957302001836),(694,8855504607459056787604),(695,175929443983377),(702,1044962114592628775),(705,13503521126143398363182),(706,13503584176538181550126),(707,986376289861664908),(708,1148550411634589879),(712,1153061708514443439),(715,8818584112558756855958),(716,17114456239),(717,1603336999258464292),(718,38387564223370526038982704),(719,1144045712428351662),(721,127005875363990),(733,999917878962077849),(737,3800421121490753363990),(746,1927607717301207090),(753,572019281996005463),(755,125358553464861),(756,1878056575655387161),(762,2576170584952838601561957374214188),(763,12618969110134265290759),(767,262466865185996300688509943812),(772,140204377366732),(775,17181958327),(777,38387195049768031000723464),(786,3210116313280386867225),(787,14352044305545041469484),(788,1787965337157812228),(789,139654687866980),(790,1823994134176776196),(791,1842008532686258180),(792,1878063173799157780),(793,38387896201704660860977207),(794,572019281861468208),(796,3800277004653611393031),(797,12101528030948404568089),(798,508962288934756377),(801,3481873),(803,1769972931565568044),(805,2287643989510319243286),(808,3449113),(810,3514649),(811,3547417),(812,3219739),(813,3350811),(815,3350817),(816,14315123785353289572356),(817,3252517),(818,6247229765881803170348101124898822),(820,3252519),(822,3350823),(825,3449129),(826,572019281995743280),(827,11843201538727830822919),(828,3547433),(830,14352044320389790793794),(831,1783483730447679532),(832,33853834041803747099164688),(833,1819512527466643500),(834,1842030525603495980),(835,14942340130748496445506),(838,38387896273771049448300582),(845,14056905428455328612372),(846,3121461),(848,3137847),(851,3547447),(852,14906410425567597223968),(853,218259904036963),(854,2287612460464636952584),(855,5030572426815351890409900714655889),(861,3547457),(862,3318111),(863,6652877963395630028434681800736772),(865,810742501463982220),(866,2069018730951779147328130038013958),(869,34156139355743492426244121),(870,3481929),(871,48851218183378343652283336667714215941),(873,1878068121400131634),(874,1945622115810689074),(875,14610298737421724516418),(876,534845714311215542739106144369),(878,1026900988382969956),(879,954843394345042004),(880,117110270566547),(882,136354073288849),(883,4685981957011295346708),(884,59379198369812),(885,140754602885277),(887,118211795878045),(889,15237402456538739040278),(891,3514711),(893,32039855012066195602423836),(897,454910295165706265),(898,131951194325124),(899,963850593599782998),(900,819735405523927094),(901,1035908187637710950),(903,3416421),(904,2039860),(905,3481957),(908,140202162692246),(910,68914527485019968474677273),(911,3481959),(912,572019281996062768),(913,175929443950609),(918,684627416702812184),(923,3481969),(924,999917878961782916),(925,1481746407194722384),(927,4685864854622742945817),(928,657604719426961424),(929,13134568224770857803817),(930,1878056574514536489),(931,6247244621162274576897000062631940),(933,6247244621162274576897001472032774),(934,136354073264332),(937,1873557925038669911),(940,136900472635432),(942,3137845),(943,1261030437329993745),(951,62129185398825),(953,15385557452098044862505),(955,1000366777087442415700165476396),(962,1540300898462031959),(967,67103315912816914985099409),(971,548888),(978,277331515939669825596911108140),(986,136899399024664),(987,202317723639825),(993,262463237744567271133242507268),(998,140204444623079),(1001,8486502191785355886726),(1002,972894631258914949),(1004,572019281995743273),(1006,14430027929),(1007,9445818455309774168209),(1010,279253417023766550),(1011,184667377609375761),(1013,13208440776058035019863),(1015,14942245541958624911366),(1019,1153054010254762129),(1029,8818579599613415055528),(1031,1144039658134085701),(1037,13134536697925339521029),(1041,1657386792661942313),(1042,140203907547343),(1048,210015244632123),(1053,7969952787934600798225),(1060,7969822195092963885201),(1061,1477224662806372377),(1063,216190375977713672),(1067,136349240836228),(1069,1878047778421514260),(1074,1657386792527724585),(1081,175929444253737),(1087,15089828501747556081668),(1092,25502253115),(1097,855784546662424726),(1099,104465887043737),(1105,1540287703718486098),(1106,6936804533563372576901),(1107,210015244501054),(1109,2150190453584585897409895756611588),(1110,34156213174253781957345348),(1111,28412966809682178847457288),(1113,1387155418165714969),(1114,3383639),(1116,3800452665382459850760),(1117,3383607),(1118,3416445),(1119,10330568524683647590420),(1120,14093884496544566927422),(1121,31133049971380634846961686),(1122,3468379716618840866835),(1123,1116976829422428209),(1125,56827052665885706046669436494558019606),(1126,1396149973036736534),(1127,1121476580557750356),(1128,3383679),(1129,3137917),(1130,136349710737540),(1131,1387137825643929625),(1132,1387154318519672857),(1133,972878684850667656),(1134,1612349146651205702),(1135,3800421139085556629524),(1136,1955571067137730707464),(1137,10330559516385485201430),(1138,30528587061574419771236372),(1139,209460522270740),(1140,3800421137435417001991),(1141,4685936919365754150934),(1142,1148519072331514006),(1143,140200082071702),(1144,3416405),(1145,4685981958109665935398),(1146,2629941),(1147,16711868566),(1150,1720444884831944759),(1151,3137857),(1152,572019281996062758),(1155,140752388227217),(1156,2576145827664243226675270241337388),(1157,3023207),(1158,1116976830227316788),(1159,508962289807368240),(1160,262470492037476332793191841836),(1161,118209849516095),(1162,3416373),(1164,1955580069388444942356),(1165,2793781),(1168,1819512527802261548),(1170,210560637861920),(1171,14647012062339038109700),(1172,3514709),(1173,1391659019605147668),(1174,959353042561581192),(1176,3383655),(1177,2941285),(1178,8191340761509778399374),(1179,1148550410627842201),(1180,4685981961959567392816),(1181,4685981961960037007408),(1184,14020912666833674739757),(1185,918843738142515350),(1186,1787965337627672585),(1187,549501283724861476),(1188,176475173437460),(1189,3121463),(1190,631421964071223011381980954781),(1191,1616862088905768998),(1192,9408839379524223475862),(1193,32644797613767974040444964),(1195,824253300950188182),(1196,65288783381671362859958405),(1197,9445881505702342918306),(1198,20871856236),(1200,13540387581146570522690),(1201,2271904730338006202848682145497134),(1202,3449175),(1203,572004987136761911),(1204,1724930340168548422),(1205,3449161),(1206,38387896201690914952200230),(1208,175929444081696),(1209,421967749342159458715783104809592705564676),(1210,169328482099236),(1212,31133049971388881184170004),(1213,1441221703438303264),(1214,13208440776058034995287),(1215,1396149973036736550),(1217,26297272838396777641328665),(1220,1531278304836354068),(1221,1657386792661942317),(1222,175924612145169),(1223,9408924972660920287408),(1224,279252317310812180),(1225,14905478176593219559468),(1226,508966136084504593),(1227,136903559659604),(1228,113260906021007),(1229,140204444418205),(1232,67077457444896),(1233,31133049903827740552118294),(1234,208915397484589),(1235,2951794330158475034632),(1236,4685981935568670859284),(1237,1477224662940590105),(1240,136903559774294),(1241,1950128461331210262),(1242,1117025213370474700),(1243,7969822195092963901585),(1244,1477219165248233497),(1246,945824577910313307724025806892),(1248,3547445),(1250,12101379401712991936535),(1253,14899962013),(1254,17114554525),(1256,14430150839),(1259,1819524075560099884),(1260,30528513261094473681895444),(1261,2951794321361308139528),(1262,846763051877277829),(1263,279245718563242001),(1264,9408654724793481052317),(1266,1531332180906229780),(1267,210015244501039),(1268,1265558230038773780),(1269,3481897),(1270,3136315816840482070533),(1271,1265559329550417942),(1272,216190375977730068),(1273,140203706269879),(1275,175925081907225),(1276,2629913),(1277,3800484190580992409622),(1278,127006345191559),(1279,11437445226701668032534),(1280,216190375977730056),(1281,136903425556564),(1283,1612356293946564646),(1284,10330415389651463372805),(1285,117111142981785),(1286,279253417023815712),(1288,1071984270166900942),(1289,62870636653085369849487502),(1292,86321730322579),(1293,1477295581440581649),(1294,140203706269883),(1295,101167352037399),(1296,208915397484645),(1297,7969822188495894134932),(1298,1441214007326539793),(1299,136905304703076),(1300,175924612112401),(1301,279240770760900616),(1302,4685981960860659859504),(1303,4169459600602532487193),(1304,210015244501047),(1306,1333091880732508185),(1307,15237506057473788264470),(1308,1477242804882251784),(1309,8892267488468502978696),(1310,4685981958110806417416),(1311,8707800064226497896581),(1313,6936754982421794029713),(1314,136349105725449),(1315,228703787843592),(1316,127008090284239),(1318,17181958334),(1319,116561924366471),(1320,9445818455309774610592),(1323,3984951637364395507720),(1324,7748194942240954539450896461873196),(1326,17114734823),(1327,3023129),(1328,34156213174254881468710950),(1329,279808000370424893023302664236),(1330,7896021699202881994838),(1331,3210102794234831904775),(1332,534855082711522775972787028022),(1333,923324245609709713),(1334,9445818452011172618400),(1335,1153041915627364512),(1336,130857386434599),(1337,124830114018639879542071318),(1339,7969822190145161576581),(1341,101167351193623),(1343,10330568524683446263828),(1345,824242854582845526),(1346,846777897163235461),(1347,6789217056979600720008),(1348,1080981565830127687),(1349,1477242804748230673),(1350,1121528814003601508),(1352,828762946817564807),(1353,1040432681274491015),(1354,1612349146651090982),(1355,67102135271651103778979985),(1359,1612349146651205670),(1360,140202162200723),(1361,140202632265839),(1362,131951059410985),(1363,968375087236694163),(1365,118209647976595),(1366,8892123365033083240584),(1367,1612345298226176038),(1368,140751984648225),(1370,9187451426842921345172),(1371,210015244632126),(1372,140754602934335),(1373,9445881505701738938530),(1374,140200014946457),(1375,1396163717401862163),(1376,8191210140627239051399),(1377,13208332681418425950249),(1379,2150158270771006118244576951386156),(1382,12101519022650443505689),(1385,779215654804922503),(1386,1837528577726857282),(1387,3113067),(1388,208915733028965),(1389,14020552433291055997012),(1391,136353871487108),(1392,1720444884831576111),(1394,1657386792527716400),(1395,1396146124343336982),(1396,10330559509787811454981),(1397,7895895594564756512854),(1398,99516339634323),(1399,572019281995685936),(1401,210015244607582),(1402,6125021676485269176348),(1403,208915397386285),(1404,175930383753248),(1405,1333088032240345093),(1408,118210252169382),(1409,195720251220053),(1410,1720444884026376251),(1411,1153061708514443471),(1413,2271899778577775274351287710793772),(1415,1819512527466668073),(1416,1085495069048758447),(1417,1144034166146474110),(1418,572024229194088480),(1419,4686022494353596063769),(1420,89467521238471766490513416),(1421,279240770760917012),(1423,31133566412661804285370376),(1424,262470492037431292398066303005),(1425,14647106643980540108804),(1426,279245718563225617),(1427,1153061708514517214),(1428,2941239),(1429,67077457559584),(1430,72845344589573134576918664),(1431,140202162454711),(1432,101167351906343),(1433,12102064029678308982792),(1434,1010197459362780702218998349890),(1435,8892118861433455886476),(1436,122105418738546643587923990),(1438,508963389520248849),(1439,9445881515601102094542),(1440,210015244632158),(1441,633902378027517761154865971345),(1442,1148550411701747919),(1443,7564011834922329342097),(1444,8892267488468502978700),(1445,1391626030229389320),(1446,6493974569610130817159),(1447,8486502191234995904659),(1449,4685936921012873895977),(1450,1396172513025081391),(1451,238710573406298120),(1452,1117012568382750917),(1453,175924880547857),(1454,1720550988039798831),(1455,1148554810150944999),(1457,67102983767830900373586054),(1458,8080394564897625735302),(1460,9150648037628500541540),(1461,1955517018993661739016),(1462,7674638256168252833927),(1463,1761433),(1464,136349105791001),(1465,17114800311),(1466,65288783476248604302254213),(1467,3984960646214528458837),(1469,1035946675980648595),(1470,2150158273491163044391430960373764),(1471,972878684850626695),(1472,74961001721437225607209108),(1473,7969822190145161560199),(1474,999917878491979921),(1475,6198813158030546354216),(1476,1860038328989663254),(1478,1540287703718486038),(1480,208914793406515),(1482,3800484189481279455252),(1484,210561845985288),(1485,262470492037476332790977019913),(1486,508963389520125988),(1487,1153043564894331033),(1488,169328482099220),(1489,11437553330685045284889),(1490,1396185707164614678),(1492,999917878290677901),(1494,1148531717184946326),(1495,1396185707164639254),(1496,140751985574041),(1498,122060287901841),(1499,1148550411030077585),(1500,1153061706836607121),(1501,162730472669201),(1502,1153061708514320574),(1503,2695489),(1504,972891331717496982),(1505,1261029338288168967),(1507,140754602672239),(1508,17114734782),(1509,9445705861470195286161),(1510,67102135271651103980306574),(1511,26297162157915840696205332),(1512,4501446951832146821140),(1513,10330568516986596392967),(1515,122060287959175),(1516,229255422976068),(1519,9187451426842921345160),(1520,122060287901853),(1521,16710926403),(1522,1720444884832075831),(1524,1121528813266337999),(1527,216195324048515092),(1528,140751985156191),(1529,77077876473537962840424601),(1530,14906410433264178503712),(1531,15385134050509878386741),(1532,175926021431321),(1533,1085489570484166816),(1534,140754602819744),(1535,238047958835236),(1537,1387137825644060713),(1538,972878686863958164),(1539,202317723713553),(1540,7969961814377993674887),(1541,571987392802979860),(1542,391859900516835353),(1543,140200014823574),(1544,140752387833937),(1545,140748226551889),(1546,126035018141776923609833493),(1547,120411020517526),(1548,140202162446489),(1549,77077876473537963310186646),(1550,122056328028307),(1553,562164084249966782458080325710832329916441),(1554,886453927976544622506294968343),(1557,9150274191577006022788),(1560,16644825292),(1561,508967237811044420),(1562,93700311349824331536810006),(1563,17114734737),(1565,17181958207),(1566,8892123361184792559752),(1569,9187518997880366219398),(1571,32039670517597262464794668),(1575,1540278906014343187),(1576,1540287703248216083),(1577,77380403040313606367608984),(1578,1265563178176782358),(1579,28412966877236173258014740),(1580,1612349146651205719),(1581,463926290647785513),(1582,10846928735012546469897),(1583,32039855025580842439712786),(1584,38085074455495893286748226),(1585,1540287703248683030),(1587,1396163716931960851),(1588,34156176199688194714189870),(1589,65289927187903518518485139),(1590,140203236507823),(1592,140202162569366),(1593,1153054010657841312),(1594,71335183677954199131553924),(1595,571987392802979862),(1597,93394205533679064938201132),(1601,1116979029519540358),(1602,252559716987521837668862312452),(1604,1612345298024448007),(1605,3136225744847934586905),(1607,8412679160296561352741),(1608,105016045478050),(1609,510088727061914898414886371472),(1610,122060287959223),(1612,153933305774097),(1614,8560118009301034123397),(1615,954848886466486293),(1616,1067448230181314708),(1619,1860040527677186103),(1620,9150409305613543809165),(1621,11437373172956055117849),(1622,1657386791655301168),(1623,10920927384338698674184),(1626,7969822190145161552008),(1627,11437445230550093045801),(1628,1720444884228038718),(1631,140203907670235),(1632,1612349146651090995),(1633,65289853400915678338285701),(1634,1477237308465479748),(1637,8296352310013454361379438493581316),(1638,14094852773211485651023),(1639,10330415394599735599109),(1641,140752186900637),(1642,1531279404482338836),(1643,1035949974583173326),(1645,1337624619230076969),(1648,2150190453584401461496005454520324),(1651,13134545706773861802025),(1653,140203907670199),(1654,1153043564290375825),(1655,8486204891529061244949),(1656,1153057858009006237),(1657,104465954168995),(1658,1477223013538930713),(1659,945894393560868001294238335014),(1660,1657386792527724561),(1661,1842034377115516977),(1663,1387164214124421140),(1664,38085332759437676372213809),(1665,77380403040313602676555861),(1668,762603104460553606615871422470),(1670,227056332455986),(1671,1657386792527716423),(1672,1387137825308483604),(1674,10920963408737201324040),(1675,139654687866964),(1676,1783483732259881026),(1677,14906410433264178528288),(1678,77380661375799826956157078),(1679,730469250420861735095045865478),(1680,1477228511097069575),(1681,180326282944580),(1682,1080963426908545158),(1683,855785096552431751),(1686,1153061707238965410),(1688,118761148645521),(1689,981897982156013608),(1690,131955623690352),(1692,59243416400319521383055493),(1693,572019281861468201),(1694,53175367061162517051377537936527605766),(1695,702640708921819161),(1696,1540278906819895303),(1697,1603338098971279396),(1698,89467299877542882445697032),(1699,8855247886883912065045),(1700,810733705034899477),(1704,11806488226452887248913),(1705,101167352086678),(1706,810736453813968917),(1707,6494042131851214160008),(1709,8191286718314249896081),(1710,105015642783906),(1711,1153061707239252167),(1712,113812205387921),(1713,77380661411824228612939928),(1714,1387164214124494893),(1715,202326179454993),(1716,3136189716049103593478),(1719,15089819494548301324294),(1721,32039855016569794759639046),(1722,1153054010657448081),(1724,136901412159542),(1725,14906410433264648798240),(1726,828746454143139861),(1727,1387168612171005997),(1728,122115602805093649527742570),(1730,549700692219197857197966205078),(1731,169328347611155),(1732,8892402622299001897102),(1733,169328750534676),(1734,32039670517597262129045510),(1735,11807303344999421444116),(1736,1121528813937426616),(1737,1711543788449021997),(1739,136901479833736),(1740,16644276309),(1741,119307481849941),(1742,1148554809680715945),(1743,1335348),(1744,136351724003460),(1745,828762948294164630),(1746,8412404431376664789092),(1747,7674566190327542120583),(1750,228703116754952),(1751,972878684850651272),(1752,9187307297360724541588),(1753,594281345004011761899538546821),(1754,226506979524625),(1755,2029380556482165260308),(1759,3209981195944173182996),(1760,140754602909886),(1761,1261037034668236817),(1762,463918594066292761),(1763,1085494519158923462),(1765,13208377720165559361615),(1768,8855365009064546492550),(1769,140204444393629),(1770,16711868599),(1771,7181353014),(1773,71946615422695656987404639681611186180),(1775,140202229817479),(1776,77380403040313606367543441),(1778,1603340847884836949),(1780,140751918465184),(1781,1148545463832207567),(1782,6247261965319256779952525995556870),(1783,210022761750655),(1784,8191340761509577040022),(1785,1121497474567184532),(1787,9408825870374407446678),(1789,140752186966176),(1791,65288783485255803557036167),(1792,314468810017979611403778146310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cac3ad81551365 0x219c2a889a915b6 0x12641b2828f10be 0x1c4400d802f0bde) (w 0x1cdc3db428f893e 0x1adc42f88670ef6 0xd740e483851916 0x1f3430a84f10682)) (q (w 0xa3c036861b09aa 0x6c017871105ea 0xa3e2ec82a5093e 0x9f4359875b1b25) (w 0x12ec25b89151382 0x17bc18981a51166 0x175c147427d86ca 0x180c036428f8922))) (q (q (w 0x61c2e2898f0ae2 0x14cc30f82ed08c6 0x6ac3fd88750b96 0x175c436830f0c7a) (w 0x19544948c990efa 0x22cc348869911a2 0x6c017885d01ee 0x61e2ec828f0e22)) (q (w 0xa3e2fd869d1741 0x1cdc4a088890eed 0x1a7c3518915117a 0x1aec35442a58aa2) (w 0xc6c5e18c84885b 0x1d6c07286a70cae 0x15241378ad7051e 0xbd418981a50a1e)))) (q (q (q (w 0x61c388802f0252 0xf8c5ec426f8036 0x199c0f4869f054a 0x57403080030c5a) (w 0x154418981a502c2 0x308a152c2f507de 0xe7c2e5831b8be2 0x22f45ec89411442)) (q (w 0x694327864d122a 0xa921f1c5510626 0x4a41f1815d01ca 0xfbc3b7826f0ede) (w 0x6c0c382f50a1e 0x9be2a88711005e 0x1c446db80f70045 0xbc00d81870252))) (q (q (w 0x2572011c26f0bae 0x31dc5d184650b4a 0x217a137c5ef0252 0xbc09485d900ae) (w 0x175c00d81870e22 0xa3c18d8690854b 0xc4c0d286e91742 0x16a4010873c851f)) (q (w 0x13cc6218449042a 0x186c55d857115a6 0x1b426e8b5f1b3a 0x73c13787b90ef6) (w 0x6c017846b0396 0x168413a818708fa 0x154401181c90e22 0x11ac4314021854a))))) (q (q (q (q (w 0x61c388802f0042 0x1d62010c5d90036 0x1c4400d802f08d6 0x1b2010c021030e) (w 0x9bc3d787f91ba6 0xbc38881cb0c7a 0xa9401181870036 0xbf2010c0210a66)) (q (w 0xc842788437099e 0xa943b780208047 0x12bc36b40218e22 0x299c2438629077e) (w 0x1d0c282839f0b9e 0x2ffc37c87170726 0xc0c23781fb01ca 0xbd418981a50aa2))) (q (q (w 0x35fc2fd426f8252 0x1bc449483de854b 0x1b5436985d50cae 0x176443180f708ce) (w 0xbc09482f50a8e 0xc0e00d81870e22 0x22f44b184110bf5 0x1a7c26284c70552)) (q (w 0x31dc5d1854b08ca 0x17bc0948313034a 0x8401787110a1e 0x1b42f783030036) (w 0x219a036c7cd030e 0x4a403685d900ae 0x84017801b030e 0x357c66b401b8e22)))) (q (q (q (w 0x28a010c4d50926 0x234c56c402f8676 0x2f6423a830480af 0x343c46e406d922a) (w 0x12dc25d8c4714c6 0x298a0c3c5511112 0xc0e2d585b10816 0x1b218dc5ef1341)) (q (w 0x1b62a888bd1722 0x34fa19dc3650fc9 0xd944c843938396 0x87c124439f85ea) (w 0x6c29f85ec8493 0xf8e1af862687bf 0x4b21f7c4a90dd5 0x20242f786330986))) (q (q (w 0x6c3ff83c307de 0x17e46f2412d83c2 0x1bc4180870f0da6 0x47c46f848713f6) (w 0x1ff408e84f90582 0x1fcc19b85d707be 0x119c23884a9025a 0xbfc00d87ff0786)) (q (w 0x29dc6ff8704825b 0x1fcc19b813904d2 0x187c404880504a6 0x1ffc254812d0c36) (w 0x4b638881e10036 0x2f2c53783211a65 0x29b46994269893e 0x6c267829e8603)))))) (q (q (q (q (q (w 0xf7e2738d5a853f 0xfbe03480f302bd 0xcb611282270659 0x110e06780270109) (w 0x284c063804f0a31 0x132a027c441012a 0x78c134446b895e 0x11be2698be884d3)) (q (w 0x2e6a248c4e51a59 0x434051449998a2 0x71c0c981c4821b 0x129c08987d48327) (w 0x72c0778d8e838f 0x134e2ef80a28967 0x28a1acc3590145 0xcf40514205840a))) (q (q (w 0x83610680a2867b 0x28a198c3310145 0xc440514115822a 0x139e45280a28623) (w 0x28a08bc1170145 0x40c0514107820e 0x44608880a28207 0x28a186c30d0145)) (q (w 0xcbc05142098412 0xd2617f8348865f 0xd0a1a2c2ff0689 0xbfc108434385fe) (w 0xd6e17f835a8423 0x28a185c30b0145 0x2a14051435786ae 0x140e55e80a289f7)))) (q (q (q (w 0x28a282caab0145 0x2dd4051450998d6 0x146644980a28a2f 0x28a290c2ff1a91) (w 0xbfc6a3452393c2 0x14ce57680a28a5f 0x28a29fc8970145 0xbfc1a84565950e)) (q (w 0x169617f8d5486a3 0x15b22d9cd250145 0xbfc08e456d85fe 0x28e53280a2823b) (w 0x1b0a2dac2ff0d5d 0x6c43042ff85fe 0xf4445345b790d2 0xfb22e7c5ef0c06))) (q (q (w 0x34e22eac24d14e2 0x104c28645db8216 0x15ba2efc5610b8e 0x290c291456f8d66) (w 0x1a740c345e186ae 0x2e740ff85cd060a 0x61e03687330e36 0x1d34053818107f5)) (q (w 0x25341ef81c50382 0xf7e13a83791b42 0x227440382d913ed 0x16ee27285ba8bcb) (w 0x2eda2f5c1ff1739 0x38c462460b899e 0x245445e84de81c7 0xa3e147887689bf))))) (q (q (q (q (w 0x146c1ed851f1939 0x12746ef849315be 0x10841a2828f0e32 0xb5413889110626) (w 0x186430e889d0bca 0xb2c1ae8153149a 0x1acc1c289f7054e 0x15240e580ef09be)) (q (w 0x215425f85f30be2 0x228426e84bd10d2 0xb5c30942718bde 0xa9e0eb8c72851f) (w 0x24c418b85d11585 0x146e0f2851687b7 0x3452221c4630885 0x10442af451f83ea))) (q (q (w 0x31442e45498bf6 0x1edc59e87330742 0x21722afc8490efa 0x42c08987bb097a) (w 0x1796254833f1b5e 0x20a2309c4a91b5d 0x184c19b833d18b6 0x17943fd801b10de)) (q (w 0x1c4c67346139362 0x21b430accff0d2e 0x44c051885d0bae 0x17943fd861301c2) (w 0x28e002801b10de 0x179605180291be5 0xbd46b28973060d 0x21b441e8871191e)))) (q (q (q (w 0x22ec38887fb043e 0x19c433783c7122a 0x6416b824d163e 0x1c575877d00ba) (w 0x20a410f85d710da 0x28c04087fb0bca 0x25d2003c01b10de 0xcf44148c8f0556)) (q (w 0x1fec4368007066e 0x21bc05180810bae 0x47443a40078036 0x20a454185d90ede) (w 0x6c43787fb18b6 0x1df2051c86d000e 0x137c39987b7136e 0x2a0c2a8855f01c2))) (q (q (w 0x1c254801b10de 0x1e1098875067e 0x2f4442e8b55030d 0x137c37485d90d3e) (w 0x21c42a8855f01c2 0xcfc27c84a9107a 0x6c437821310ea 0x28c003882905ea)) (q (w 0x17d2003c87710da 0x113c46888c1160a 0x1c3416782d50896 0xe846f2859d115a) (w 0x1c42051c57309f2 0x2a7a003c877000e 0x4762b982811662 0x281a02bc0571971))))))) (q (q (q (q (q (q (w 0xd9434685cd129e 0x21dc2eb8006830f 0x84e1f18660800f 0x1d1a140c10d02f5) (w 0x7d40fc85d10a2a 0x120a155c309060a 0xe5c1dc430791b2 0xee62668cd6872f)) (q (w 0x13ba1e3c61d1779 0x176440343e389ba 0x133638d897c889f 0x270463d875b1349) (w 0x186c40445158bde 0x5e46048b868abf 0x1fcc0a083370db2 0x201a14ac29504a6))) (q (q (w 0x11c114459d8bae 0x8a62318906808f 0x17822f2c0f71931 0x45c0d145f598da) (w 0xa1c4ba4613811e 0x16a622585a8850f 0xfb2311c49f0771 0x10bc418462798ba)) (q (w 0x301a319cb0b0f4a 0xffc311463794be 0x51c24d46238036 0x19163888806828f) (w 0x78413482950abd 0x18f459e87910ee2 0x113c16087f9093e 0x167400d87ff0ffa)))) (q (q (q (w 0xc02134c645100e 0x187c26b81d7054e 0x127c3118269100a 0x251468c4269900e) (w 0x33541f5848d01ce 0x1bd447886cd0e3e 0xa561e184f90de2 0xfdc33686cf1995)) (q (w 0x202426284c70976 0x318c62787f316e6 0x1e4414a81b10906 0x2004160812d0786) (w 0x1ffc27c84670fea 0x113c3fc88070036 0x16743fe82690ff6 0x1ebc2278370825b))) (q (q (w 0x136c676412d825a 0x9a65c688768363 0x8a214acb0310f9 0x11fc2f142c18986) (w 0x2fd2180c1290ae6 0x215a1b8cccf0c5a 0x113e096807f00f2 0x11fe16582d9018e)) (q (w 0x33da246c63314b1 0x157e2b9893111a2 0x3222150c5690541 0xbe40fc82ab1156) (w 0xc1418485d105ee 0x22842f1888c8557 0x23a4355456990ee 0x12dc36b84ff0bfe))))) (q (q (q (q (w 0x12ec5fb89750bf6 0x119c2f78915117a 0x13fe07580fb05ea 0x74422880b907cd) (w 0x120432e86d71ae6 0x350447e8b23098a 0x1d841c28383175e 0x1acc34f86c90de2)) (q (w 0x119c07d80eb09fe 0x2e64b385ef097a 0x11dc2fd8d93081d 0x1acc3ad87250356) (w 0x24544e0867d1252 0x26a425b84bb0d32 0x17bc4b380b91742 0x19c5b540b988ce))) (q (q (w 0x3dc48c40fb81e6 0x11462298cf8881f 0x215a240cb291585 0x2b0227fc135027e) (w 0x21a22cec85711aa 0x1ec09645ff86a6 0x191610f89a680f7 0x128c00d813516f5)) (q (w 0x1ecc62d87bc826b 0x198662d86dc8c93 0x99409646678e12 0xf2e05383ca84cb) (w 0xd5a336c1c50382 0x5dc6798325045e 0x19f646885ce8cf7 0x140c344c7110f51)))) (q (q (q (w 0x146405580508d1b 0x2bd426e8379038a 0x17f40e483130726 0x14615f868d0396) (w 0x146028817711dd 0x19ec2738bc90e09 0x1c1215fc37902ee 0x2a1c9c741186e)) (q (w 0x18741e382a71b82 0x26c0d144e789ba 0x166429183570a33 0x16660e481170012) (w 0xebc20f84d30ad5 0xebe04e8be10956 0x117c2098087006d 0xc2c04e8117075e))) (q (q (w 0x2c04e81a306b2 0x45c15f83310b32 0x50c1c984e7129a 0x14426e814d0292) (w 0x7243468153039e 0x202c4f9408786f2 0x5240a182bf010e 0x14602884dd06f2)) (q (w 0x72c02887110f8d 0x72c3e340518d1a 0x6c3d480510036 0x17d43c4408780a2) (w 0x16242d9801b04ea 0x73c1bc89fd09ba 0x72409c80870f52 0xda04ec0510036)))))) (q (q (q (q (q (w 0x146438242bf8826 0x36141ab85b30302 0x13740f885890382 0xde44fe85a3181e) (w 0x21c028809d0392 0x4e454840518a06 0x12f44864087865e 0x21c0b88d970f8e)) (q (w 0x21e09c832f0392 0xff420187110e99 0xf4088810307f6 0x366c2ff409d82a6) (w 0x21c04e8c05094e 0x368a043c153065e 0x28645488857041a 0xcbc09c8db10aca))) (q (q (w 0x21c0868153007a 0x13ec0d6819a810f 0x1346d3409d811e 0x40e22f8398809b) (w 0x23c0138b3708b2 0x1c12013c0ab022e 0x8bc15a80270886 0xc9405581430292)) (q (w 0x45c04e402786ea 0x2743888da0813b 0x7240138d9f06ae 0x21c3444027810e) (w 0x73c3888788813b 0x9e013819b813a 0x12c61880971b4d 0x29c1688d5d152e)))) (q (q (q (w 0x215a0f8c4630fda 0xad66ae820d0a66 0xc2e3f681f1064e 0xad619387ed0569) (w 0x254441847f1275 0xc9c1ae8d5d09a6 0x2a4c053888d0ae6 0xc2c44e82b5001a)) (q (w 0x66c38887ed1142 0x3602881c9004e 0x9e3e381cb0f51 0x36043800d0e22) (w 0x341988087004d 0x1e3c04a819c8337 0x6142018b65022e 0xad626b8505029a))) (q (q (w 0x19b454b83590c25 0x184c02688568617 0x30c404b8b4906ae 0x136231832b0616) (w 0x25416881b30341 0x118c1ba8d5d06ae 0x184c6d0804c8367 0x25c618404d8366)) (q (w 0xd5c0cb80ab166e 0x41c0cf419788c6 0x6cc0cb804d0302 0xc7c0df404d8f12) (w 0x73c02641978386 0x34198819b013a 0x3419887ed0392 0x65c05382b4809b))))) (q (q (q (q (w 0xcc40c284d118a6 0x117c6f484aa832f 0xcc40cb82fd0642 0x21c0e481b104ea) (w 0x13402886210336 0x1e24019800d0662 0x2740e7800d0662 0x13630d829e801b)) (q (w 0x1362028c1df09c1 0x50c50c40878c3a 0x4be08c812e813b 0x176a0cbc1dd1a61) (w 0x7740d8419b80fa 0x6ce00d8b3e8363 0xdaa0e1c5430f49 0xe4436242758b02))) (q (q (w 0xad62a28962853f 0x10fa185c5431615 0x78c011431f83aa 0xcc61b78c928047) (w 0x17821b5c5ef16b9 0x7e40f3436f83aa 0xe4617a8b3883cf 0x305219fc33f0259)) (q (w 0x13e41c9cde50bf2 0x1b34123812d01ba 0x13f414a86f50e3e 0x1bc43878d4311be) (w 0x3761d0846718c6 0x4b2123c53b0259 0xba4096429585ce 0x816102812c85cf)))) (q (q (q (w 0x4b2174c5370259 0x14c409643af8a5a 0xcd619a812c87f7 0x4b2176c2ed0259) (w 0xb8409642e385c6 0x97612e812c85c3 0x4b2041c0830259 0x1fc09640818102)) (q (w 0x1e603c812c80ff 0x4b2104c2090259 0x5dc09643338666 0x8be117812c82ef) (w 0x4b2118c2310259 0x8d40964237846e 0x81e103812c846b 0x4b2105c20b0259))) (q (q (w 0x96c096425984b2 0x8ce119812c84b7 0x4b2017c02f0259 0x97c096426184c2) (w 0x99e133812c84bf 0x8fa096c2630259 0x90c108423f8486 0x21612180848423)) (q (w 0xd0a131c2430691 0x175c42b42438486 0x2abc499859a8687 0x12a46c8434989f2) (w 0x1c141fec33f048e 0x12a442b440390ae 0x1c242eb86608827 0x6c3858337067a)))))))) (q (q (q (q (q (q (q (w 0x104c6c8840310ae 0x215a19ec8570e0a 0xfc6b4443f8e22 0x119c06e874513b2) (w 0xfe5a981fb0742 0x276408f80e11b61 0x12f423380dd002e 0xcdc2ec86df0742)) (q (w 0x7ec00d870b0cce 0x14d436e8403087e 0x5e42b8705067a 0x5c0038c5b14d1) (w 0xcf429a86dd087e 0xf438584030826 0x1c140a988570036 0x1b7201ec055002f))) (q (q (w 0x103a01ec03d0686 0x23dc26b811f087a 0x17b419a870905ea 0x5c396861f093e) (w 0x215c382803d048e 0x15642b803d919e 0x8624e861d0041 0x346a19ec5d910ad)) (q (w 0x18921a1c1cf16b6 0x6c38584038786 0xcf436f80550e0e 0x36b2207c0170e5a) (w 0xf0c209c6e304aa 0x335427c83a10bd2 0x1c2c20785d70dba 0x1b7c07b838d0036)))) (q (q (q (w 0x1cb402a8707067a 0x10fc02ac857002e 0xe360f18aac867b 0x10f6047840f85da) (w 0x117c38281190731 0x31c06580d1014e 0xb9c103812c818f 0x96c553833c8197)) (q (w 0x347c612402b8056 0xa5403f80d084b7 0x3bc6db40918122 0x10fe3d487c7004e) (w 0x221a221c2e90b81 0x33d223fc8950036 0x215444a8911081a 0xb9c171828289b3))) (q (q (w 0x139e4a486a889c3 0x47c19d81c909e9 0x130c5eb84970926 0x187c00d87111462) (w 0x2c19e4493893e 0x13c2005c0150022 0x11ba008c49f0c3e 0x135c42e4015893e)) (q (w 0x1e245228a3888df 0x88401286be892f 0x19cc6288a35049e 0x18ec03983c312ca) (w 0x2efc39144f592d6 0x96a27dc789092e 0x1944628815d14fe 0x1ac435a88b51262))))) (q (q (q (q (w 0x15d42d4425b8786 0xa601480848a33 0x32d40bc813d0679 0x14b4025833c8a5b) (w 0x8d450f8a728097 0x14de03d833c8a63 0xcf229dc08302f1 0x79a2c4c1370262)) (q (w 0x319c5aa824906be 0x1a5c45d89eb062e 0x79e10f82f50d22 0x32da124c2cb04bd) (w 0x330c29643178902 0x44410483108903 0x14b649286028223 0x2cf22ccc92b1741))) (q (q (w 0xd9405c459b8742 0x60c057833c8173 0x2be0e081c50302 0xcf22d4c40b18c1) (w 0x115209ec13d0266 0x15cc28a44558812 0x176e10582648b67 0x178624384290909)) (q (w 0x70a2fac2350651 0x1e45a645f98822 0x2a5c19e8295012a 0x2ada2ffc1d50dc2) (w 0xc222c0c3670b02 0x27bc5e946039696 0x23821e6c127079a 0x22aa033c06703f2)))) (q (q (q (w 0x1ac4468855f1062 0x15cc16c89d70706 0x93c0ab83708abf 0x24544f586550d66) (w 0x7d468886970d32 0xb64033862d0abe 0x158c17385c68abf 0x377c3e945c785d2)) (q (w 0x136c005466189aa 0x20402a46679bf6 0xde460d466d80f6 0xca233dc14d09ca) (w 0x53e0bb8233029e 0x322344ccfb07ed 0xcf4224808f00fe 0x15c4163814b0b5e))) (q (q (w 0xd741bf86191836 0x1c9a064c4e50392 0x272101c2030cc6 0x2fca0b5c66d02d6) (w 0x2a417e42c789ba 0x2a65b680cf012e 0x2a422f845905f9 0xbf626a8c1a8153)) (q (w 0x15641588575158d 0xb742288c070706 0xb1e0ed82c68563 0x1522228c2151529) (w 0x370400542038406 0x2a1e3c61d078e 0xbec1a644e5815a 0x1964323817f0be6)))))) (q (q (q (q (q (w 0x2a0bfc2df0d16 0x1874153811b160e 0xc522d7c4d5069b 0x31d218ac35d178e) (w 0x37b428c45f38ac6 0x362c0e184de8c8f 0x28842f883028cb3 0x84e1af82130aa2)) (q (w 0x922140c1e10501 0x8d41954249842a 0x9ee11a827a8607 0xcae30e84d5164d) (w 0x4c60bd81310cd9 0x3422c2c9610b09 0x198e0ea8095052a 0xfec171823104cd))) (q (q (w 0x8d41bc832484cf 0x1e40a5805a8d1b 0x18a211bc3d5046e 0xb22000c6690002) (w 0x8c41bd80ab05c2 0xd7443942c98b2a 0xf560eb867a86f7 0x16122cac1df168d)) (q (w 0xb6457285ab0976 0xfb421588228b0b 0x12a215c0730896 0x16a4242404b94ee) (w 0x172c2f8886515ca 0x121616c89a50ab2 0x70a235ccad08d5 0x300a2d4c5fb0976)))) (q (q (q (w 0x1fc38245ab85ea 0x60402a469380f2 0x25c03c807f033a 0xcf202ac2ed165a) (w 0x260098009001e 0x5a007c32b0041 0x139406740138226 0x2a00bc1d5165a)) (q (w 0xbb4596801708b6 0xb442718bcc8043 0x7540a6845b015a 0x88412541138012) (w 0x8d4476406380c6 0x2541b980ae8443 0x363a22dc009011e 0x82271c6bb1382))) (q (q (w 0x1a24427402183aa 0x1b5c17c82f7128a 0x13962ee888285f3 0x316c50146958aa2) (w 0x2c22e821a8d3b 0x127c00a861f0c46 0x209c2378c948437 0x127c23e82530d57)) (q (w 0x13b421a81b28d5f 0x21ac0d9c61b09aa 0x16dc433849f0d5e 0x179221ac21b0bb2) (w 0x27e451446378c6e 0x1d7a35fc5e50d5f 0x167c2de46af8d5e 0x118404b85611692))))) (q (q (q (q (w 0xe8c101446183aa 0x216c35c8d8f0407 0x195448a88bd0bd2 0x167e2f28b6b0c9e) (w 0x31a22dec67d0d21 0x15cc51689390896 0x10a42a98cac8d87 0x10a636183cf0896)) (q (w 0xa0c1b980ab0325 0x240ea895106a2 0x116422f800a8157 0x2bbc64a882a88b3) (w 0x154e440887b05b2 0x1dbc445852f0c29 0x6c2eb85528a5f 0x14bc31584d7093e))) (q (q (w 0x86c24f801b1336 0x22ca297cb6f086a 0x20cc2a9c3650b7a 0x16f60d288910f4e) (w 0x188c22c86370ee9 0x16f42b982530f2a 0x135c277821b08fa 0x16f60eb8dd5093e)) (q (w 0x222c41680f70379 0x6c6ea85bd0f42 0x188c58941bd8436 0x245435987230f16) (w 0x375427788371166 0x135c0eb889f0f56 0x86e10d849f1336 0x86a0d9c49f0365)))) (q (q (q (w 0x11cc5d041bd837a 0x1da43b089c117ee 0x11ce65a833c8437 0x5ec09f810b0079) (w 0xcfc09a866d02f2 0x127c29781bd03c2 0xf621a84b70976 0x2c22e846f09d9)) (q (w 0x11f400a861f0c46 0xe7c3554135893e 0x11f409a81b310d6 0x1e6c64f81cb093e) (w 0x1c7209ac5d90f72 0x69a09fc4bd0bae 0x4fc3c641a7893e 0x86c249413f897a))) (q (q (w 0x1ef419a84f90f66 0x91c2eb861f0bda 0x17bc00d87bf093e 0x6ce0d384bd0f92) (w 0x5342eb811d0f79 0x1f1412987b3066a 0x12f43df87c90366 0x6c09a81a7027e)) (q (w 0x1764430403d807a 0x2c22e8bb0823b 0x128c00a861f0c46 0xf65b7803c802b) (w 0x139209ac9d11069 0x69e44e813f8ede 0x209430e8b270cc1 0x115c1dc874c8367))))))) (q (q (q (q (q (q (w 0x127428786ef08ba 0x4ba0dec03d10d2 0x292426b87391396 0x21a424e81bd111a) (w 0xc6a097c009007a 0x1e240e782dd0d2a 0x4bc44e86210682 0x21a424e87a90bfa)) (q (w 0x2734372412f807a 0x1c8c3c48b85037b 0x177444180c50d66 0x377c00780db113a) (w 0x127409788a109aa 0x3e01e87a910d2 0x198c02781470d25 0x316004878f052a))) (q (q (w 0x10ec054808f0679 0x2a054c69303c6 0x1b9405480d1012e 0xd52054c69303c6) (w 0x135c0a681f10226 0xd2c04240db83ae 0x158c053838d0a56 0xb44175809501b6)) (q (w 0x1e2441a84630f1e 0x1c0c35f888304fa 0x1ea444a84d703ae 0x2401e8263001e) (w 0x1e2408d86e481b7 0x75c27986bf025f 0x3c06d862109ae 0x36e01e85fd0f52)))) (q (q (q (w 0x198c04880790679 0x24089878f169e 0x13e410d85ce8227 0x12ec25b827d06ca) (w 0x118c08941478bde 0x167a089c1d709ae 0x3dc3c48a45039e 0x44c0a388348437)) (q (w 0x215444a847d111a 0x17bc06d85a10436 0x44e01e87a9001e 0xf9c30384250d01) (w 0x51e17786c90ec2 0x51c1cd83a116d1 0xd7414e85c10ae2 0xef40c08b010342))) (q (q (w 0x126c015805d067a 0x8d43318091012a 0x215444a814d0f1e 0xbb423180b709ae) (w 0x86c089823707f6 0x3c2f785a103ae 0x2406d803d0f52 0xac2a988348057)) (q (w 0x1ea442a889508fa 0xf400784bb096e 0x13cc280812e8057 0x3c07b84d703ae) (w 0xac310889d0f52 0x2a015c5fd007a 0x75c043861d054e 0x9340ab8970816f))))) (q (q (q (q (w 0x22ec4f586b313fe 0x22cc3488697122a 0x223433d8835043e 0x36e44e82d903ae) (w 0x10ac26c851f0b09 0x143c42a889500e6 0x1cdc36689eb096e 0x21cc1b1835f0d2e)) (q (w 0x227445989150d66 0x2dc06d8b2f106a 0x98c3d4800f0236 0xf401588a109aa) (w 0x5140648db681b7 0x20d41ae82fd023e 0x135408d86e5018a 0x2274280878903ae))) (q (q (w 0x2ac0278c708193 0xe0c08f82cb08b6 0x1cdc35980c90632 0x1a4434b89151176) (w 0x31441a82f51166 0x3dc28087890dca 0x2dc44e81d70f52 0x30d2027c4d50236)) (q (w 0x25fa062c11f091e 0x60410a81c106ba 0xa5410380a904c2 0x1a4445d80c50156) (w 0x20d41a282f51166 0x13bc005809704f6 0x1e241d786e51bd6 0x220c07b804f0a02)))) (q (q (q (w 0x2dc44e81d70c7a 0x36c3d484d50236 0xf401588a1001e 0x4d4434400f96de) (w 0x1f1c44a84bd01d2 0x21a2015c03d001e 0x1f1c24e804f897a 0xaa055c03d001e)) (q (w 0xae01e800f004e 0x2ac01581b31141 0x1d1a055c03d09ae 0x56c4e0801d00c2) (w 0x1d6c34d82d5059e 0x137c2fd89a10c9e 0x1774441855104e2 0x12f44348719023e))) (q (q (w 0x2ac44e802b1142 0x22543d4802701de 0xf400787c710aa 0x760f2853a801f) (w 0x193a007cb6f001d 0x355a015c1630bd2 0x1b342ea403d85c2 0x15ec48440ab93d6)) (q (w 0x7e46c3862e818b 0x28d41278c470432 0x24544f58d111b16 0x1cc07b864f0ca6) (w 0x32625d84b707ee 0x36e1d085e9148d 0xca2089c29b0f35 0x110429441358466)))))) (q (q (q (q (q (w 0x51e0048282828b 0x2aea0abc00906ad 0x245a141a18012 0x86600482c28367) (w 0x357202cc00900b1 0x24291421b8012 0x9860048d84849f 0x2a5a138c00912ad)) (q (w 0x241b9427b8012 0xa0e0048c9084fb 0xb9214dc00912b5 0x24248429d8012) (w 0xb96004836e8587 0x17fa057c009015d 0x2427043418012 0x936670824c8013))) (q (q (w 0x19b20a2c1450389 0xccc2fa4345820a 0x5d4080866c8697 0x1cdc4c5435582f2) (w 0x5160a6814486af 0x1e8215ec2bd104d 0xd9412989a90572 0x21ec38188608573)) (q (w 0x209c381882a86df 0x21ac381888486e7 0xc5c2e4896c873f 0x4240c08a6a862f) (w 0x14e2084c0a90e9a 0xf0c2b9893108a2 0x102c39d81ee8773 0x32447143e78822)))) (q (q (q (w 0xf24263854c8193 0x3bc17c88d6884b 0x340c37d42f98396 0x130c25782f90f8e) (w 0x16cc1e185e307ce 0x225442a888d0ae6 0xf9e3d4800f10ee 0x72c17c88f51af5)) (q (w 0x4ba17cc6870df6 0x1d6c67886bb0e46 0x104425f85fb0f8e 0x215425782f9080e) (w 0x18842f7889d112a 0x304063412f9142 0x1b9434989350186 0x229c425878906ba))) (q (q (w 0x1aec468896b0e46 0x30c40eb86e119e2 0x1f1c3ad874f0eaa 0x103425f840b0bf6) (w 0x17bc44e84070822 0x3c43b854b106a 0x42412e85248183 0x1e241de85710362)) (q (w 0x14c439184831682 0x1d3c35d88b511a2 0x17744418ad90eb6 0x20d4310889d046a) (w 0x1f1c09f88a10a96 0xbe425684b90962 0x2154434812f0182 0x1ea40078877112a))))) (q (q (q (q (w 0x2274450862107ce 0x37841908c308183 0x12ac28087c70f12 0x30423880f7097a) (w 0x22743d4800f0c42 0x174c4d5837c8183 0x10cc24484830082 0x21dc42a83bf0896)) (q (w 0x25ac4d28a21001e 0x1d8c3b288bd12ca 0x131c28a8b410ec2 0x21542f780c10af2) (w 0x228444e87a9112a 0x2ed2020c00f10ee 0x159c20f40c19862 0x22d4236409f813e))) (q (q (w 0x276c326844b0df6 0x18b44a283c502c2 0x63c0ff89210cfe 0x225442a84e50aa2) (w 0x394079815108e2 0x1f941b182f51232 0x20d400788770252 0xc33b86a88187)) (q (w 0x30a063c6ff0d7a 0x4a448c80c707e2 0x3c43b883505ea 0x7a2061c855112a) (w 0x1ac450088bb00e6 0x19fc33586a905aa 0x30c1d986290c5a 0x1f9407980e506c6)))) (q (q (q (w 0x225442a81511232 0x21dc41a812905ea 0x11e420f40c7801e 0x42414a82ff0ad6) (w 0x25c2ee888304de 0x3c43b88950e9a 0x284a084c459113a 0xc7c1ad812f8522)) (q (w 0x2b450e844707a6 0x11645c281090b26 0x227406381cf0f12 0x63426e888d0bfa) (w 0x10fc41a89cd03ae 0x20d43d481290082 0x1be2063c00f10ee 0x394134862d085a))) (q (q (w 0x215448c80c301e6 0xf8409482f5112a 0x30e41a800f10ee 0xc26f86c903dd) (w 0x132c63086ff0aae 0x7a61e183e1095e 0xfac36081ef0455 0x84c0ac80750bd6)) (q (w 0xfbc5d0897506fe 0x1b3439b8cab0427 0x1a9c32b89c1117a 0x9a437c86f10dea) (w 0x13bc084842103d2 0x30c0e7878908b2 0x225442a8dc50786 0x22741f0812908e2))))))))) (q (q (q (q (q (q (q (q (w 0x21dc41a81d7031a 0x17f421f89cd001e 0x1ea406384dd0252 0x1040078877106a) (w 0x27c417b8d008187 0x2a2063c9191636 0x276c1a78a450596 0x22741df844b085e)) (q (w 0xb7405487888213 0x318212ec89d0596 0x26842e485f1121e 0x1dbc2a8810904ba) (w 0x1b844e685dd1106 0x215406380ef0f8e 0x17f444e8877112a 0x1d32084c313001e))) (q (q (w 0x9ec2c98da10126 0x2a414a856b00b2 0x11642ee88830ede 0x73c37089cd0f12) (w 0x30c44e87a9004e 0x1ac202cc04109ba 0x26841c585cb1712 0x220c3b7855104ba)) (q (w 0x1f1c37089cd0bba 0x164063810901de 0x17f444e8877112a 0xc4c00787a90082) (w 0xc0a02cc88d0186 0xde42ee88830ede 0x10444e8059023e 0xd4202cc88d0186)))) (q (q (q (w 0x116408c808f0122 0x77426e89cd07be 0x137c38d85128153 0x154405487c701de) (w 0x177444184f90ede 0x21dc3d483c309f6 0x227402c850f001e 0x10426e80c306f2)) (q (w 0x13bc0de878880b3 0x3dc44e84ab0a02 0x1f1c0eb804109ba 0x16443487a9097a) (w 0x113c0104041801e 0x245445a830680b3 0x3bc0b1864f0c9a 0x3c43b87c7004e))) (q (q (w 0x12cc59040a98f52 0x234426284c706d6 0x362c32a86b90c9a 0x30e327891501de) (w 0x15c42e38c591105 0x22341e3861708ba 0x297430e829b06f2 0x193449880c31142)) (q (w 0x130c020889510aa 0x1f1c0778dbf106a 0x1ea4007802710ee 0x131c25f86d6818f) (w 0x2641e34109898a 0x228430e829b06f2 0xbb44a280d10212 0x48c02e81dd08c6))))) (q (q (q (q (w 0x370c0ae81630f12 0x10444a8855018e 0x3bc6df88350986 0x3c01388770f8e) (w 0xd3445040c78f52 0x21dc41a81290676 0x4263d4800f0082 0xe2c56a82890d09)) (q (w 0x17ec2c08af90233 0x195445e88d10d72 0x6f62f7864f0c9a 0x2caa134c3750165) (w 0x98414289d715aa 0x101c4e5874d04d2 0x49c43f862d07ee 0x58450480e5023e))) (q (q (w 0x1ea444a885502c6 0x17bc261810903ae 0x3c43b84c7098a 0x2be41b5811884df) (w 0x22f446886b90bf6 0x9bc327864d0caa 0x225442a85ef098e 0xf1a08cc00f10ee)) (q (w 0x9be30e8379054e 0x198c51d8da104c1 0x291421e84630513 0x9bc450811900ba) (w 0x130c02087a90212 0x5fa14dc0c703ae 0x245445e80e5054a 0x119434f851d0552)))) (q (q (q (w 0x4a45d1836518ee 0x1620bfc5ef05ea 0x3dc43486e11396 0x1a1202cc0410f52) (w 0x362c56a828b06d6 0x245426f88d10d72 0x180c327864d0caa 0x12ac27742a582be)) (q (w 0x24613d80910682 0x20d402c82a5023e 0x215426284c702fe 0x3c2d08877112a) (w 0x31c0eb818d0986 0xa6c0e7878908c6 0xa22154c0410f52 0x5fc02e8835087a))) (q (q (w 0x2edc45084c50552 0xa6c0e7878908c6 0x3c43b889503ae 0x130c02085a10f52) (w 0x58a063c0c7031a 0x1f1c01380ef0186 0x3c43b889510aa 0xa263d480c700e6)) (q (w 0x17ea14dcdc501f1 0x9ea154c5ef05e6 0x212165c3511952 0x2b4053874d0126) (w 0xbac5098ca1002e 0x3dc43489cb0596 0x118c0eb84c301c2 0xa2408c81cf0f12)))))) (q (q (q (q (q (w 0x31c14d883500e6 0x21dc3d480410b42 0x28fc3a64017801e 0x32840ce802d030a) (w 0x2b41c68029010a 0xa61758a13012a 0xa9408f827b03e2 0x118c14d8835002e)) (q (w 0x75c08c81cf0f12 0x225442a84c70512 0x3c02085a110ee 0x98c3d480730986) (w 0x183c41a4017818e 0x1f1c01380ef1b7e 0x18743d4800f10ee 0x10400b802d9142))) (q (q (w 0x2edc5b88108810b 0x2284042809384de 0x130c02087a9002e 0x228414289bc802f) (w 0x8d467583bf04e2 0x228c2e6888d0152 0x22d446888d911ae 0x47c327864d122a)) (q (w 0x36fc2188163106a 0x21dc3e3802701de 0x1ea400780410b42 0x34242fc4085802e) (w 0x245426f86b91b1e 0x2a60b1864f0caa 0x2ec05f8427055d 0x1adc46886431682)))) (q (q (q (w 0x1a0c1a182d30d62 0x17bc58a836106ce 0x16402a8c30815b 0xd4404580ad0f12) (w 0x18b431f8683050a 0x38407980e50006 0x2c541b383610152 0x168444a88550766)) (q (w 0x17bc04281d70082 0x1ea400b854b106a 0x10f202ac00f10ee 0x1660a18da1089e) (w 0x80a045c1d70121 0x216c2f483090516 0x24648a88bd09be 0x228c66682b51681))) (q (q (w 0x1acc378876106d6 0x2b40708090815b 0x6744348467096e 0x33422781b50dc2) (w 0x30c42038097165a 0x118c17680590116 0x20d402a81cf0f12 0x21dc42a85ef0a96)) (q (w 0x1ea400780410b42 0x15604281d7002e 0x2284045c4dd0125 0x21402087a900aa) (w 0x2161b087c280ab 0xecc58a8bef03f2 0x9c0778b5701c6 0x1ea444a88550f8e))))) (q (q (q (q (w 0x3c43b8055002e 0xfd42c140938bde 0x8ac2608b410c76 0x7f42ae88d112d6) (w 0x275c18d86b10d6a 0x1b0437e8b0f17ea 0xc03a862d0e56 0x2a407b80f301ca)) (q (w 0xecc58a836706c2 0x7ec32c40758bde 0x3444184841113ce 0x193448a84df11a2) (w 0x75c01440a98c9e 0x7c46a9802988c6 0x2a40af40bb83ae 0x2a4070819c8153))) (q (q (w 0x23c5a481470306 0x47c0a48da10052 0x73c3c484630176 0x24c0c681d700ea) (w 0x225442a854b106a 0x3c02085a110ee 0x15413180170f52 0x156020802d0053)) (q (w 0x2284020808b0f51 0x110a014c0550052 0x2d042a788830ae2 0x1d6c3b485fb15ee) (w 0x2c5431689d709c6 0x1f1c01380ef01c6 0x18400b889510aa 0x2914176846300d2)))) (q (q (q (w 0x1ea401480730082 0x1562f7800f10ee 0x198c02c84d104f5 0x152c41a80550042) (w 0x17400b800f10ee 0xa4522846300e6 0xb400bc0410f52 0x1824279402d8082)) (q (w 0x187401681e3165a 0x118c17680171142 0xa402e8a4500e6 0x268a00bc0410f52) (w 0xc5a014c2f5043e 0xb617a83c3043e 0x1672020c9690c01 0xf2a02acc1d13ba))) (q (q (w 0x1660e281c100a2 0x29c009c1050025 0x1a603e8c2a80c3 0x7640b98061019d) (w 0x6444d4407d8272 0x1f1c44e889501d2 0x20d4045c8a106ca 0x18b44448992811f)) (q (w 0x1ccc06c875b0b62 0x137c01c86991382 0x24e07080131742 0xe6c0d78aa31865) (w 0x5f4049847b0b6a 0x13bc2248459096a 0x7fc25384dd03b6 0xbd42a8818f0402))))))) (q (q (q (q (q (q (w 0x215444181990f12 0x21a400b889d112a 0x3c3e38877097a 0x2352047c08f106a) (w 0x177404740938102 0x23e3e384bd10d2 0x37ec27b843716b1 0x282c25381e10c42)) (q (w 0x220a054c017011e 0x1b942ee87891076 0x22744e684dd09de 0x5c08784a703c2) (w 0x1782054c08f0152 0xd7c623867f1646 0xe0a05dc46706c6 0xe8c05d897f0492))) (q (q (w 0x22d449486b308ee 0x245414282071176 0x2e8468e86910d32 0x119c070816502da) (w 0x2afc6a08664817f 0x1acc45d88b5122a 0x31e17a83830d62 0xa140c2825d1572)) (q (w 0x30742338d1d0432 0x54c05c88a109ba 0x3c43b889510aa 0x7840548869106a) (w 0x33627e8017011e 0xc146a080eb1a79 0x22ec48a86f70d62 0xbd418c869f0d4a)))) (q (q (q (w 0x105c15f40cf88ce 0x33c1ae84390732 0x33408f88d50416 0x78427984fd017e) (w 0x228426e8c1d0cda 0x225442a81530172 0x21a441a800f10ee 0x2fe00b808f0152)) (q (w 0x350468c82010001 0x1bc41b6818f198a 0x8f42a8869f0d92 0x112405f88830742) (w 0x78444e82f509e6 0x228426e8467011e 0x215400b81530172 0x20d40078877112a))) (q (q (w 0xe0a000c0a910d2 0x24543c486b305ba 0x320c0b68ba1032a 0x2fe275801701c2) (w 0x2cc51f80051ba1 0x9f40a383b7015e 0x974063828505fe 0x2fc2b68219030a)) (q (w 0x2274067811f12a2 0x3074275846703c2 0x2e445084dd0002 0x225442a801702a6) (w 0x21a441a800f10ee 0x27a05fc08f0152 0x1a643a6892913ca 0x2e840578df70162))))) (q (q (q (q (w 0x42c64181650326 0x119c00b81e101c2 0x31e26e800f10ee 0x2cc0a38285188d) (w 0xd7c1b1835d0842 0x28fc04f80ae8167 0x19fc2648598815f 0xd4442b82850072)) (q (w 0x2bc1cd83b70762 0x25446fb80b30e9a 0xd8c26e8c1d08ce 0xd74063856d06be) (w 0x228427584fd017e 0x225442a81530172 0x78441a886910ee 0x2a40478001002e))) (q (q (w 0x318428340b3801e 0x12ec25b8d19116a 0x3632066cba10d22 0x36623382f511d2) (w 0x36444685930c31 0x228426e8421019a 0x215400b81530172 0x20d40078877112a)) (q (w 0x1782071c0a910d2 0x2e840668691116a 0x46c1d840cd88ce 0x42610583af1b66) (w 0x112c2ba83570cfd 0x318c06c84c90dea 0x334084888d11d2 0x47c46a801901c6)))) (q (q (q (w 0xd8c1af80c70166 0xbd427e80bf06ba 0x19b42758467113a 0x228426e8001183a) (w 0x225442a81530172 0x21a441a800f10ee 0x600b808f0152 0x8042648b230199)) (q (w 0xdb40c78d191a82 0xe8411e85510de2 0x119c44e82f51106 0x21dc00b81530172) (w 0x2ce42a8895001e 0x16b41c185591241 0x120c0e8842f05ba 0x35cc62f865d09ce))) (q (q (w 0x3340958b230c5a 0x24a435984770746 0x245425b88b50e6e 0xe434886970d32) (w 0xbd40708c831742 0x54c05c8467031a 0x22540078877002e 0x2ea415f40bf90aa)) (q (w 0x82c1ae80e30732 0x47c46a80cf0032 0x19b422480bf02e6 0x78444e8c1d09de) (w 0x2e445084dd011e 0x225442a801702a6 0x2cc00084fd10ee 0x20d400780a910d2)))))) (q (q (q (q (q (w 0x2b644a58ba48003 0x12ec25b88ca8033 0x23e23384df0de2 0x20c61e80610b69) (w 0x1860ed84a705da 0x24dc29e8dfb1369 0x2a60ed84a70c3a 0x30f403081b909dd)) (q (w 0x1e2423182ed0106 0x2a445080e9039a 0x441a889503b6 0x13ba030c017094e) (w 0xc46188587136a 0x282c0f084a7038e 0x28643364031821e 0x43c01888d5125a))) (q (q (w 0x403087c7002e 0x904527850c80c3 0xba406582070ac6 0x2e8448d8cd48167) (w 0x32e0c28218818f 0x31c07084dd016e 0x25440a380b31106 0xa9c2c88a5d03b6)) (q (w 0x2e4450861d09ba 0x225442a801702a6 0x20d425e87c70002 0x3c43b806110d2) (w 0x220c17485da8167 0x4dc0b480dd0482 0x2234059811f11aa 0x187426e859114ba)))) (q (q (q (w 0x5c0a980b91142 0x3c43b889510aa 0x40308869106a 0x2cc60e866c8167) (w 0x228426e84bd0f8e 0x215400b81530172 0x1844348835112a 0x1874375800f10ee)) (q (w 0x2e425e88a10f8e 0x225442a806110d2 0x3c00b815310ee 0x1202000c001106a) (w 0xccc0ed8c05068a 0x44348061894e 0x33e25e80b3802e 0x1e242b984011b69))) (q (q (w 0x97c1d78295111a 0x220a071c20704ca 0xd7410d80e30dce 0x35f464182330646) (w 0x3c43b833302e2 0x400b813903c2 0xccc09c835502d6 0x228400b81e10002)) (q (w 0x4e411082c681c7 0x33c3e380e30666 0x227400b80010166 0x5c03080008167) (w 0x81c5ca888280c3 0x86c173825f03e6 0x5c464182330646 0x12f40ed8d7d0f8e))))) (q (q (q (q (w 0x18443484670666 0x4059834b111a 0x4e40078877002e 0x37a059c0170002) (w 0x12f43e381811906 0x4cc03d806110d2 0x5c00080b30cda 0x1862ef85f28003)) (q (w 0x78443484a704f1 0x2284121808b0172 0x54c43b889510aa 0x3c41a8001002e) (w 0x2ce12180008117 0x1a448a856f0f11 0x5d407081051742 0x129c44e81db11b6))) (q (q (w 0x33e41a80b3002e 0x33c3e381e104f1 0x33e00b84a70166 0x112c071cb231a31) (w 0x215407080bf019a 0x1f1c23389ed112a 0x20d417a8001097a 0x191205fc00f10ee)) (q (w 0xadc39e40e98786 0x29342b8835d1046 0x1e2422984dd0c22 0x444e88350116) (w 0x21cc2d580ba8213 0x2ac35b86f50d2e 0xbd423389ed0b2e 0x31b405a40bb85b2)))) (q (q (q (w 0x2ac35b40b58092 0x7141ae860d10e6 0x223408480bb016a 0x21543c4845301d2) (w 0x17444a84dd05b2 0x22c2fe80bf02e2 0x12f43e381e1113a 0x33c43488350002)) (q (w 0x5c059800f10ee 0x2d460e8068816b 0x2cc26e80bf02e2 0x21a425e87c703c2) (w 0x5c04585fd019e 0x31dc450408b913a 0xb64045811f106a 0x2059c89d0002))) (q (q (w 0x1d6c24240b5834e 0x9ac6ed86f90e7a 0x3ac316839104da 0x119c4f68a67019a) (w 0x2cc2fe80b510d2 0x2274045811f05b2 0x443b889510aa 0x22e41a82f5001e)) (q (w 0x302a059c1db002d 0x5d40708013118e 0x412180b302f2 0x2d600b84a7106a) (w 0x1a7c05dc77309c9 0x405a811f174a 0x5c253883505ea 0x22840548016816b)))))))) (q (q (q (q (q (w 0x1d32054c08b016a 0x228205acc310196 0x54c44a88550172 0x2a44348835002e) (w 0x223205fc00f10ee 0x112403882d701d2 0x2dc2798789197e 0x32e26e861d186e)) (q (w 0x12f43e381e1017e 0x20d404580a910d2 0x400b800f10ee 0x21a409f80008117) (w 0x133c22c40a9913a 0x2a4a05fc4f109ee 0x223400b8c8302da 0x12ec25b8686819b))) (q (q (w 0x1adc3ab87651b02 0x22346b380aa819f 0xb640388453147a 0x304441140ab8e6e) (w 0x22342b485730986 0x4bc1a840e99142 0x25c2ca84f3036a 0x33405a845f14d6)) (q (w 0x1e240d880e90a1e 0x22406787370156 0x215409c862105b2 0x1f1c0f0808b112a) (w 0x444e88a1097a 0x5c00788770152 0xc846188b9e81d3 0x22406780ab0f12)))) (q (q (q (w 0x1f1c074862105b2 0x225442a88a1097a 0x2a4000889d002e 0x2a2a055c00f10ee) (w 0x27c39a839b12d6 0x2eb42b8874d1046 0x183c22984eb13e6 0xde41dd84dd0f12)) (q (w 0x15414880d0813f 0x27c372806908b6 0x13740e081810776 0x227409c837903c2) (w 0x7144cc8c0e80ab 0x1645d6813906f2 0x2fcc636826100aa 0x78409c84dd06f2))) (q (q (w 0x12f43e3876f1106 0x227400b808b0156 0x13a02ac0010152 0x123202cc017094e) (w 0x160428f84b9097e 0x1ad446887730ce6 0x263418d86b10d66 0x21a42f782d7039a)) (q (w 0x168444a8855097a 0x2284446805900aa 0x1e2400080710f8e 0x220c3b98044813f) (w 0x8542dc82110a1a 0x1f405080990836 0x4c03480d500b6 0x22c0078877020a))))) (q (q (q (q (w 0x3040e387f70002 0x11600b805508c6 0x106406f81890539 0x106c2a080691692) (w 0x11423d85dd02e6 0x3c0cb80c107ae 0x27c23180590002 0x5c44680b300aa)) (q (w 0x12f443481390f8e 0x11600b808b0f8e 0x12f435980bb10d1 0x1640008789131a) (w 0x5cc02e8b1880b7 0x18141ae89fd0026 0x7ec3b986710ec2 0x13bc2ee84c31106))) (q (q (w 0x21a423181390bde 0x22840458055097a 0x16c0f280590002 0x4e00b87c7008a) (w 0x21a435984a70175 0xb5c00b84bd0716 0x1163e381cd0002 0x16665787730ce1)) (q (w 0x129c29e86090fbd 0x1e2402781e50c3a 0x4c3e38017008a 0x115c277401380aa) (w 0x4e41d68c31016a 0x282c08780591106 0xb5c03881e1094e 0x22c02a80130002)))) (q (q (q (w 0x142c2e04045802e 0x5bc0d180370522 0xcf4191809b041e 0x2c42228c83047e) (w 0x307422b83ff0316 0x136c130856304ee 0x220c0f0813904d2 0x22c02a8013007e)) (q (w 0x22340228869002e 0x3c43b88a10002 0x1e1418585fa806f 0x1acc45a88bd0976) (w 0xdc1ae83830d62 0x136c1348261050a 0xb5c0f085a10842 0x21dc2f78855007e))) (q (q (w 0x4e402a8013001e 0x4446804510d2 0xde04580171142 0x216c45a8d6918c5) (w 0x215c36486c70072 0x2bc1cd83b107d6 0x37c43a6845d0ac2 0x119c1e181e10626)) (q (w 0x4e402a800f10ee 0x4c00b8c1d0116 0x160431985fa8073 0xa6445e84bb0f0a) (w 0x1ac435988b511a2 0xd7410d8383050a 0x598bde 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16643432488),(1,14499438108649850052614),(3,14362550358),(4,132503634845736),(5,14631420108),(6,12281348129),(7,1761333),(8,1121528813266329760),(9,16644276277),(10,136905372655769),(11,16644243509),(12,4685981957009147576342),(13,2040039),(14,7969822186296669511720),(15,59489890207579233004888679977465348112),(16,8892312514568165326888),(17,9445881515600162037905),(19,136349912072225),(20,31133049903827740753469462),(21,30528513130470291399671816),(22,314467903286721399639155056681),(23,136901613223976),(24,9150670545178659594373),(25,1744948),(26,454910295165706260),(27,76775940166536737730240529),(28,5030604625346590872215669403197448),(29,136903560454228),(30,6457081081462711713832),(31,38387195256955057289469993),(32,38387896273766103323918406),(33,1040450275608486041),(34,136353736466449),(35,262464748901864310168371920935),(37,534847527736942039470343110802),(38,140204444614875),(39,16644735005),(40,7969700589106730508421),(41,117661570228367),(42,16644964405),(43,572019281996062782),(44,260006136994143916309507643161907638583344),(48,5192893615759910283117138451660932),(49,1333122117302255623),(51,1955571067136992509957),(52,1116976830026489993),(54,1878063173799157813),(58,1416249784221252855993544342351941183954165768),(60,79723788034088),(61,84121834545192),(63,79723788017704),(64,84121834528808),(65,84122371432488),(66,2576128482901691178553171251347460),(67,140203907473568),(68,572019280922140720),(69,16644489269),(70,2576145826152901493733891829473305),(71,2555851037148340451655486231724052),(72,1032478869133958903074706890772),(73,1116976830361968680),(78,100615851245715),(81,2576145826757548943048334918565950),(86,8437796865742464725419155922714690),(91,1148550411030577309),(92,314468809722822688578870878232),(95,1153061706836213905),(96,1117011468803997841),(97,5699671567436137368730134955401241),(98,314470926228545315756258574380),(99,3726634162789846261780),(100,2150145891370244271005311336390678),(101,631424382328411352993269997609),(102,614083850463478188575258624053),(103,128150822861110452458995778),(105,51513264173823492832552645276297535510),(106,936832844864520327),(107,1270064574820999191),(108,2150190459932442727702811539578901),(109,3726625152841678004232),(110,463926292795531286),(113,262469585601375046052297760772),(118,1002816059063645395572853194758),(120,572019281996062807),(124,4685977453959276044329),(125,1955539539191291650053),(126,15717068780756244143063044),(127,8782545827965667751368703279775748),(129,594274392831836616956268650629),(131,86321663205428),(134,86321931657268),(136,6936804518167793008680),(137,116558702772248),(138,117108257234996),(139,86321663090740),(141,1794205),(142,136904633532500),(144,1396149973036507155),(150,8560081975006121230376),(152,534845713462633789051562795048),(154,828762946817548328),(158,100615582834820),(162,8486502191233922162848),(163,12483674284),(167,968374534258720808),(168,32439284269078),(171,103915527053364),(179,5675162086191057068454745268194332319471794935889564222529544),(187,101717106917416),(191,172882053737936001751929344441137617903632),(195,572017632728244262),(205,7231862353554964619397),(208,1153061707238981804),(210,1491011),(212,136899667460124),(213,1531279404348096532),(214,5792975780109901430917),(216,17181565073),(217,77380661380312226703474833),(219,508962288934526993),(221,9187181172375190577180),(222,695760689384330145589686190112),(225,33853944789819433645621292),(243,765081100343942785382335553577),(244,171521090423783909872613722328702365638681),(245,999917878290653329),(246,828762948495523990),(247,22012338246),(254,549494682896637984),(258,95118829191208),(260,90718635196456),(262,828757449729155124),(265,10491894739615188081825843923586534067625990227677715003276341179349909510),(269,12819292332),(276,140753663410321),(278,262470492369517728868474404903),(279,100617059360808),(280,127005338427432),(281,100616522227752),(282,127005875298344),(283,1040449721154461736),(285,17114800281),(286,229255758520405),(290,3800421130838347161622),(291,136905372803112),(294,402911936794586904157408128491944904032260),(295,1148513574035103796),(296,3210012722242485747737),(297,572019281995685941),(298,1022569605905532871670086443017),(299,84122774044726),(300,101716033871912),(301,436939674924822280552287897471365385715718),(302,74962256235133429644402728),(303,6789194543930004275240),(304,67102135280663800793243798),(307,8892371076208741384232),(311,1148550411030290589),(314,4686022490508392587311),(317,8191178622027387027601),(319,1724939137335443543),(320,7969822188495894020148),(321,12819341489),(323,1387138925357047853),(326,136901479268376),(327,38387195049764182105923592),(330,97318390079528),(331,6383316631413488566420),(335,252565763055637102942576877574),(336,594280135155818921386615013516),(339,1153054010657841309),(340,940872817162776887177243017244),(341,59489200073339399239978217400858648596),(344,61150978456985787901261162630141632529),(346,277332120254960645426268094510),(348,69521056731945400327921717),(349,21103705478206154725143263955883868206),(350,1121512865716142134),(352,140753662779487),(353,140754602877100),(354,127008023109782),(356,1148544910317723688),(358,9408839372927153684625),(360,72845455256526777952116878),(365,5152328798668263857952305454391436),(368,97318524297256),(369,132503030849576),(370,9408623190248629870644),(371,132503030833192),(374,132503030603816),(375,1878047778421514265),(376,1035890043883544624),(382,77077876473534115019489430),(384,4685981958110806728729),(390,12416491572),(391,8412679184485817065497),(392,846777896022474804),(394,1022615853110482839520802234423),(405,140203907670231),(406,17614360242809067532637432951517421589),(407,101717107744820),(408,62266579616683673146015888),(410,136901614297128),(412,101715093651496),(413,571987392802848790),(414,9798992004),(415,136901614051368),(417,14906410433264178372625),(419,1116994424628510761),(420,3800484190580992426020),(424,6346400623618061074485),(425,1121512867729408024),(426,534845713462651804549718122536),(428,103915459944500),(436,1878070867561734170),(437,210028196782127),(438,1873559574641500228),(439,69521647297957988753809433),(440,435607955214782188189993338397725831610374),(441,68916593957205938360623129),(445,175934679162921),(454,8892123363383815798920),(457,69293230073153816955460163753384124437),(459,8043739797770785562756),(462,140754603155609),(463,76775202215658957941579801),(466,9187505487084369928276),(467,1603336999258464333),(469,2292174759029517426616637675741204),(473,423386195876323335),(474,125358554316997),(476,124828380101258145784717399),(486,31133049957863237821300743),(487,32040039506532928642973762),(488,33551602631941034418470978),(490,9408920467960707342493),(492,8782597827190822194161359450800153),(493,1022632168001088806074351689766),(494,3984951637365066612804),(496,463918594066161671),(497,140202229760160),(500,1896059428286267400),(505,15680304481935450497072),(507,15053020595190753755202),(509,132506789404712),(510,136905372147752),(513,3800421139084684468249),(514,153933305790481),(519,8892037788393490415656),(521,69126772337535740596030186378469228569),(522,77380144857964065150337196),(526,15906668685),(530,38387896287281850008354895),(532,11601929382714598104002697415535598861303882784793),(542,8892037788393221955624),(554,277330608654923736973654376464),(556,14631444625),(557,77077212075463599038013581),(560,42540448193913860576834161008826359953),(564,32039670540121858879045636),(565,13578379967396626292784),(569,65288783381669162695835780),(575,876646),(581,1022615853110482847218524635158),(586,735403486688466248008510922790),(587,12102181084233474818073),(588,56826647010265992777517147403539652617),(612,14647097636781151133702),(614,15348263088608342982743),(617,1876020),(623,229255422582804),(634,8539149489011801638991632645038105),(639,1117010915356762244),(640,62124084854801),(641,140200014716980),(642,118208037281844),(644,65289927187891973176582196),(650,93394205547192064118808642),(651,65288783381669163299807284),(652,1657386792527913039),(653,7969822186296333869108),(654,3210012722242485690388),(655,10920963413135516311560),(656,702645110458195989),(662,4686022494354065981472),(665,86321730314292),(667,689131016531509288),(670,1153054010255188128),(671,104465886814260),(672,1117020816129425449),(676,14021164873361348395052),(677,572008835561480217),(682,572019281996062790),(687,1416251145350903029436419959190547034301153286),(690,6789108968389319131188),(702,1044962114592628775),(708,10268893316),(712,1153061708514443439),(717,508963389520388113),(721,127005875363990),(722,725163108595048469),(724,940871306226908334319976431660),(725,1387138925357015081),(727,140203907539101),(729,93394205547189864894226498),(731,14227914836),(733,1148536666665304217),(737,3800421121490753363990),(743,945824577319918409376216924222),(753,572019281996005463),(754,1261054628464893969),(755,125358553464861),(756,1878056575655387161),(763,12618969110134265290759),(773,1148550410828750993),(775,17181958327),(777,6936696433976565342260),(786,3210116313280386867225),(787,812177524770745469035511873575),(789,139654687866980),(790,1823994134176776196),(791,1842008532686258180),(792,1878063173799157780),(794,572019281861468208),(796,3800277004653611393031),(797,12101528030948404568089),(798,508962288934756377),(801,3481873),(803,500946821677626462218645911278978802532358),(804,68915487035494863510773788),(805,2287643989510319243286),(808,3449113),(810,3514649),(811,3547417),(813,3350811),(815,3350817),(817,7674624743720103247912),(818,6247229765881803170348101124898822),(819,1153044114650529952),(820,3252519),(822,689131016530862120),(826,572019281995743280),(828,3547433),(830,1022576859755611986419962626110),(832,33853834041803747099164688),(833,1819512527466643500),(835,14942340130748496445506),(836,279806488733480985624857493553),(838,1148544910922014760),(841,1080944184649654312),(846,75263454154414863774294057),(848,3137847),(851,3547447),(852,14906410425567597223968),(854,2287612460464636952584),(855,22541666254865),(861,3547457),(863,382835108136296465),(869,34156139355743492426244121),(870,3481929),(880,117110270566547),(884,59379198369812),(889,15237402456538739040278),(891,3514711),(903,3416421),(904,2039860),(910,68914527485019968474677273),(911,3481959),(912,572019281996062768),(913,175929443950609),(923,3481969),(927,4685864854622742945817),(933,6247244621162274576897001472032774),(937,1873557925038669911),(942,3137845),(951,62129185398825),(962,1540300898462031959),(971,548888),(986,136899399024664),(987,202317723639825),(1004,572019281995743273),(1006,14430027929),(1011,184667377609375761),(1013,13208440776058035019863),(1015,14942245541958624911366),(1031,1144039658134085701),(1037,13134536697925339521029),(1069,1878047778421514260),(1092,25502253115),(1105,1540287703718486098),(1107,210015244501054),(1111,28412966809682178847457288),(1113,1387155418165714969),(1114,3383639),(1116,3800452665382459850760),(1117,3383607),(1118,3416445),(1119,10330568524683647590420),(1121,31133049971380634846961686),(1126,1396149973036736534),(1128,3383679),(1130,136349710737540),(1131,1387137825643929625),(1138,30528587061574419771236372),(1139,209460522270740),(1140,3800421137435417001991),(1141,4685936919365754150934),(1143,140200082071702),(1144,3416405),(1145,4685981958109665935398),(1151,3137857),(1152,572019281996062758),(1157,3023207),(1160,262470492037476332793191841836),(1161,118209849516095),(1162,3416373),(1168,1819512527802261548),(1171,14647012062339038109700),(1174,959353042561581192),(1176,3383655),(1185,918843738142515350),(1187,549501283724861476),(1192,9408839379524223475862),(1193,32644797613767974040444964),(1196,65288783381671362859958405),(1202,3449175),(1203,572004987136761911),(1205,3449161),(1212,31133049971388881184170004),(1213,1441221703438303264),(1217,26297272838396777641328665),(1220,1531278304836354068),(1226,508966136084504593),(1227,136903559659604),(1228,113260906021007),(1229,140204444418205),(1234,208915397484589),(1237,1477224662940590105),(1240,136903559774294),(1244,1477219165248233497),(1248,3547445),(1250,12101379401712991936535),(1253,14899962013),(1256,14430150839),(1259,1819524075560099884),(1261,2951794321361308139528),(1263,279245718563242001),(1268,1265558230038773780),(1269,3481897),(1270,3136315816840482070533),(1278,127006345191559),(1280,216190375977730056),(1285,117111142981785),(1286,279253417023815712),(1288,1071984270166900942),(1293,1477295581440581649),(1297,7969822188495894134932),(1298,1441214007326539793),(1299,136905304703076),(1301,279240770760900616),(1303,4169459600602532487193),(1306,1333091880732508185),(1307,15237506057473788264470),(1314,136349105725449),(1320,9445818455309774610592),(1323,3984951637364395507720),(1324,7748194942240954539450896461873196),(1326,17114734823),(1328,34156213174254881468710950),(1333,923324245609709713),(1339,7969822190145161576581),(1341,101167351193623),(1348,1080981565830127687),(1350,1121528814003601508),(1360,140202162200723),(1362,131951059410985),(1367,1612345298226176038),(1368,140751984648225),(1370,9187451426842921345172),(1371,210015244632126),(1375,1396163717401862163),(1382,12101519022650443505689),(1386,1837528577726857282),(1387,3113067),(1391,136353871487108),(1392,1720444884831576111),(1395,1396146124343336982),(1396,10330559509787811454981),(1401,210015244607582),(1403,208915397386285),(1405,1333088032240345093),(1408,118210252169382),(1416,1085495069048758447),(1418,572024229194088480),(1419,4686022494353596063769),(1423,31133566412661804285370376),(1425,14647106643980540108804),(1426,279245718563225617),(1429,67077457559584),(1433,12102064029678308982792),(1434,1010197459362780702218998349890),(1438,508963389520248849),(1440,210015244632158),(1442,1148550411701747919),(1457,67102983767830900373586054),(1458,8080394564897625735302),(1461,1955517018993661739016),(1465,17114800311),(1467,3984960646214528458837),(1470,2150158273491163044391430960373764),(1471,972878684850626695),(1472,74961001721437225607209108),(1473,7969822190145161560199),(1484,210561845985288),(1486,508963389520125988),(1487,1153043564894331033),(1488,169328482099220),(1490,1396185707164614678),(1494,1148531717184946326),(1500,1153061706836607121),(1501,162730472669201),(1504,972891331717496982),(1511,26297162157915840696205332),(1519,9187451426842921345160),(1521,16710926403),(1522,1720444884832075831),(1527,216195324048515092),(1528,140751985156191),(1530,14906410433264178503712),(1532,175926021431321),(1533,1085489570484166816),(1534,140754602819744),(1539,202317723713553),(1542,391859900516835353),(1544,140752387833937),(1545,140748226551889),(1547,120411020517526),(1548,140202162446489),(1550,122056328028307),(1560,16644825292),(1563,17114734737),(1565,17181958207),(1571,32039670517597262464794668),(1578,1265563178176782358),(1579,28412966877236173258014740),(1581,463926290647785513),(1585,1540287703248683030),(1588,34156176199688194714189870),(1590,140203236507823),(1593,1153054010657841312),(1601,1116979029519540358),(1619,1860040527677186103),(1621,11437373172956055117849),(1623,10920927384338698674184),(1632,1612349146651090995),(1637,8296352310013454361379438493581316),(1638,14094852773211485651023),(1641,140752186900637),(1642,1531279404482338836),(1645,1337624619230076969),(1655,8486204891529061244949),(1670,227056332455986),(1672,1387137825308483604),(1675,139654687866964),(1676,1783483732259881026),(1680,1477228511097069575),(1681,180326282944580),(1683,855785096552431751),(1690,131955623690352),(1693,572019281861468201),(1698,89467299877542882445697032),(1704,11806488226452887248913),(1712,113812205387921),(1713,77380661411824228612939928),(1719,15089819494548301324294),(1721,32039855016569794759639046),(1722,1153054010657448081),(1724,136901412159542),(1725,14906410433264648798240),(1732,8892402622299001897102),(1737,1711543788449021997),(1740,16644276309),(1744,136351724003460),(1746,8412404431376664789092),(1755,2029380556482165260308),(1759,3209981195944173182996),(1762,463918594066292761),(1763,1085494519158923462),(1765,13208377720165559361615),(1771,7181353014),(1783,210022761750655),(1789,140752186966176),(1792,314468810017979611403778146310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2eec25b81f514b1 0x1be437b86790ece 0x130c61888a3080e 0x21a42f7846710aa) (w 0x3c43b8001008a 0xe401b8bc080b7 0x4e4441807103c2 0x4c16b803f00b2)) (q (w 0x22c02a85a1002e 0x215444a800f10ee 0x4022886900b6 0x24b201bc8a1111a) (w 0x22c09c86e100d2 0xe3201cc0170026 0x9ec034809505d6 0x1a0202dc139183a))) (q (q (w 0xe6c1f28601084e 0x1bdc20f86cd0ece 0x228c04b85610dea 0x220c02d84c31862) (w 0xe44348467007e 0x17bc2d0889510aa 0x5c04580131142 0x223400788770786)) (q (w 0xdc3c484630002 0x115c1cb403780aa 0x282c01884ef1396 0x15400981e1094e) (w 0xa0c0d14031802e 0x3342e089430526 0x7842958dc70ac6 0x5c09c850f0026)))) (q (q (q (w 0x162c22b83f90116 0x336a01cc03700aa 0x13ba03eccaf0742 0x2c4413084570072) (w 0x78401b80550a56 0x22c00b81390026 0xe0c47f8ab68073 0x14c4cc85268133)) (q (w 0x15c404c835d038a 0x220c29580391422 0xdc018886900fa 0x1e2409c82d700e2) (w 0x154009800f03c2 0x22c00b88a10002 0x1d8445e85a88063 0x2645a0836706c2))) (q (q (w 0x28440a38571050a 0x1f4441852b1622 0x136c198804510d2 0xdc2f785a10986) (w 0x1e2409c82d700e2 0x154009800f03c2 0x22c00b88a10002 0x6d416840018062)) (q (w 0x3546418a6b06a2 0x22c02d8c31012e 0x118c00b801303c2 0x9ba000c0550002) (w 0x4c000801789ba 0x170a000c08b00aa 0x3ea009c8330252 0x11645dc403183f2))))) (q (q (q (q (w 0xe630d804d006f 0xda022c0070f39 0x1c8c42e877d094a 0x1acc30d804d097a) (w 0x2e84129891510f2 0x6c007886f1052 0x20b201bc0ef0002 0x96c6bd40539b7e)) (q (w 0x235c06185d101da 0x3bc2d985e30abe 0x170c09381230396 0x15401c883680ab) (w 0x20bc4138775094a 0x3bc25e8dbf0a02 0x14c00081a50396 0x3bc000801b006e))) (q (q (w 0x4c43a40378396 0x6c00780371116 0x175c1d240138002 0x3c25e803a806f) (w 0x472009c0130002 0x209a01cc01b097a 0x21aa029c253097a 0x14c25e879b0476)) (q (w 0x4c00080390bb2 0x24c468882aa8073 0x14e35989150d62 0xe400084bd0519) (w 0x176469a40138026 0x1a42009c0130002 0xe65d0851d062a 0x1e3202ac5d90001)))) (q (q (q (w 0x1efc1e18625073a 0x1f2430d87b90036 0x6c3df87c504a6 0x1ee431e81a880b7) (w 0x2cf400e876c8117 0x1ef406e83a1023e 0x22c3c684a90bae 0xcd43dc801b0f7e)) (q (w 0x1eec02a805b0f66 0x4c3e28001001e 0x31a41f980ce803b 0xd9c1b08089098a) (w 0x16e16c85e30fb2 0x72045c45917f9 0x400987c50376 0x74c09883548027))) (q (q (w 0x25e0e98ab4803b 0x2666e5890b0a31 0x1b1c5d0815907d9 0x112c2ba8a370d22) (w 0xf0c129812903d2 0x1cdc10988cc813f 0x195c4e088bd0d9a 0x1be437886f50d4e)) (q (w 0xf0c09483e10912 0x2a645e82a88143 0xcec26281cf02fd 0x209a055c1290a96) (w 0x175c43d4037806e 0x23bc0a1833c815f 0x332c6e583f68167 0x1bc438d82010246)))))) (q (q (q (q (q (w 0x15440368b9d011e 0x1b625b84bb08ce 0x2ca047c0e10039 0x26c2059c8ef0292) (w 0x1c3ce80010c7a 0x1e007805510ba 0x1ac204fc09f0141 0x27c12886a9062a)) (q (w 0xe407980e50c5a 0xae41f0886b0c36 0xf0c41c886302a6 0x3c01b801b10c2) (w 0xde00380550002 0xe600d863d015d 0x33c182871f1981 0x1094417809f8a2a))) (q (q (w 0x119c12985ef0ae6 0x22c3ba40a1834a 0x140430d804d03ae 0x3dc0508403106e) (w 0x15cc07b809e8117 0x27e23385ef084a 0xe3c1ca82ef0999 0x151c26f84cc8143)) (q (w 0x3dc050809f0a86 0x3dc036862a813f 0x1b601c809f16e6 0x1d4a050c63d17c5) (w 0x150c2a2854709be 0xe404580a100da 0x4c000803701ee 0x122c3484037800e)))) (q (q (q (w 0x15440478ba10dd2 0x21ac30d85d710be 0xcfc1aa8253023e 0x1e6c41384a903c2) (w 0x400d886106a6 0xdc00380550026 0x2e409c882c8073 0x1b63d088870f2e)) (q (w 0x1ccc3db80bf0f01 0x186c2eb887b047a 0xcfc1aa806d111e 0x6c3d084a903c2) (w 0x7408582568117 0x12a40f0833f06aa 0x169c313401d8f2a 0x275c4798387059e))) (q (q (w 0x2b5c68c86690d0e 0x301c56a865f03a2 0x1cc42fd89a503de 0xee4358874f0d8e) (w 0x1094262801d066a 0x1e5c0c683c30bc6 0x15cc2f7825308ce 0x1c01b80390116)) (q (w 0x7a00ec0010026 0x1cdc35984490562 0x13cc45a89310d9a 0x12dc3488697122a) (w 0x7e3cb8ba10976 0x1e7c2a880991a31 0x186c00f84c90bae 0x1e5c3d581d709ba))))) (q (q (q (q (w 0x7e23382f511d2 0x2e84075864701b1 0x1be437a89c10e6e 0xcfc1aa811f090e) (w 0x23a400f84a903c2 0xf0c233879705ea 0x47c06e882a803f 0x78419f83550bae)) (q (w 0x2b5a047c7950952 0xbd400f8d0d0e9e 0x166c3cf401f88ce 0x7840f1876b0bae) (w 0x18ac08f80dc8133 0xcd43d584a906aa 0x304c1ee40a1811e 0x154427c83a116ee))) (q (q (w 0x19b44ac40b58786 0x12a41aa8133027a 0x186c2eb80b50f3e 0x23c19a80990142) (w 0xdc01c808b003e 0x740008013000e 0x12ec25b8428800f 0x217433a836706c2)) (q (w 0x3c41e887110de 0x6c00382d900aa 0x2df4064401d8002 0x22425d84b700ce) (w 0x2114443886101ee 0x13143aa82a8803f 0x20e42f1808909ea 0x7400f809f10c6)))) (q (q (q (w 0xb6402a8013031a 0x400d80070ede 0x11640f18bfc803b 0x186c026877d003f) (w 0x3c42e88790d7e 0x1c02a80130002 0x7c3c04037803a 0x223c35f861b009a)) (q (w 0x209a00fc01b10c2 0xe64358dc516e6 0x35cc2258575145d 0x230c4bc82f10246) (w 0xf3407b82d90786 0xe423380f7096e 0x4c00e8037003e 0x400d800700aa))) (q (q (w 0x27ac02e8d44803b 0x20b40678bdf066e 0x78403680b90112 0x221c43087a10952) (w 0x1c16c80550026 0x1143cb80010036 0x1e6a00fc00f003a 0xbc402d4037857a)) (q (w 0x7c129803705b2 0x400d800700aa 0x3c00e80450f2e 0x400d80ae803f) (w 0x136003876f0073 0x1e6c43584a91335 0x1cf423588a280b7 0x16ac07f87010df2))))))) (q (q (q (q (q (q (w 0x27b40f3812b1646 0xb641e182f10052 0x1e5c00d82f508ce 0x11400f804d00b6) (w 0x154003801d001e 0x12a014c0010026 0x384080805306f6 0x78404b8139066e)) (q (w 0x1e5c3d588370952 0x12a45b9879480a7 0x6c17880531336 0x7c026802905b2) (w 0x4007801d008a 0x3352003c0070026 0x13e41d085e90826 0x2a2431285d71102))) (q (q (w 0x3dc428801b1116 0x3c43a805510ce 0x289a00ec001000e 0x47c00d888b01ba) (w 0x784254833f06aa 0x2a9402c401f8f4e 0x42c19e804b16fe 0xcdc04b81390202)) (q (w 0x214405c803f1066 0x1e9c00d888b1122 0x7c3d381e10952 0x21d402a8867003a) (w 0x40098007001e 0x1c403e8a268053 0x186c0118787154a 0x12a400f8029113e)))) (q (q (q (w 0x21d4433801d0f4e 0x3c0098055000e 0x3c4cb40078002 0x37bc2e240138002) (w 0x1df423182ed1aea 0x1eec32787610bca 0x16842f784bd0122 0x3c30f824701ee)) (q (w 0x7600980070002 0x19542f28c370ef9 0x4c00388b30d32 0x7e00e800f10f2) (w 0x21e400f860f1051 0x4007861f003a 0x1184005401d800e 0x35d40d884d1003f))) (q (q (w 0x27ac12683048047 0x193c32981f5122a 0xb5c2f287e70062 0xa603980f7039e) (w 0xc3a025c61f0c1d 0x4c238801d0bae 0xb7a009c00f0002 0x10143328aaf044a)) (q (w 0x1934348871f0702 0x32ac37986a30d62 0x18e41e181291242 0xa1c1c0401d85ea) (w 0x30ec37986b10d22 0xc316868b003a 0x18e46db80f301ca 0x218c09482f50b42))))) (q (q (q (q (w 0x163c00540038786 0xbb430585c5003b 0x1dec26e82a708c6 0x1ee44358003039e) (w 0x218443185c30156 0x1c12385a100aa 0x4a4000801b034a 0xec0008d790026)) (q (w 0x1262001c001001e 0x1bc43b08163199a 0x3dc23380910c9e 0xee25b84bb0bde) (w 0x73c26182290ee9 0x20bc048803b015a 0x12ec25b873f105a 0x1684000801b0bde))) (q (q (w 0x4c07b8467000e 0x1b8a01dc003034a 0x7cc030404d84aa 0x36c5b580051056) (w 0x614224806f16c6 0x2dc04384f30eea 0x137407b8471186e 0xb9c25e87b303ae)) (q (w 0x47c26e85910342 0x1c12383c3179e 0x20dc41680f708ce 0x4c001801b181a) (w 0x72029c0010076 0x118c30581b318e6 0x73c3d9877509ba 0x20dc02981c90396)))) (q (q (q (w 0x91c009803b181a 0x760018001000e 0x193c1c28a7b02b9 0x16842f780910d66) (w 0x1c19a800301ee 0xaa01dc001003a 0x221427c8cd5009a 0x2dcc07b8859111e)) (q (w 0xc01d83130036 0x400e85d70026 0x2b42618d748057 0x168442287bf0f02) (w 0x2abc114877e8077 0x47c2618329042a 0x1c6c01d8c631146 0x168400d80910de2))) (q (q (w 0xcd42eb80f708ce 0x12ec2f781cf0396 0xac0098003096e 0xee0008007003a) (w 0x17a406e86c91389 0x223c442880f0786 0xac01d801b16e6 0x4c001801d0bae)) (q (w 0x1c000861f0002 0x199c528800a8007 0xdba00ec53d1bf6 0x400d85d70bb2) (w 0x17641b9402b8006 0x40158dc50bae 0x2bca01dc0030026 0x1362a2854704fe)))))) (q (q (q (q (q (w 0x18ec5fa84090d0d 0x194c32a86cd0d72 0xf0c03989db02c2 0x28aa029c4c7098a) (w 0x3bc5f78031010a 0x2a4359403180e6 0x48c09383710062 0x13142638053037a)) (q (w 0x1d4091803080a7 0x1cc02983b3115e 0x11544d540318786 0xaa43aa896b0c76) (w 0x14e1e184c5098e 0x229c28f83610385 0x1d9c2fd840d06d6 0x1bdc35d8679117a))) (q (q (w 0x22e424486f90de2 0x16fa02cc5ef0786 0xbac2b1809505b6 0x174c473405b84e6) (w 0x1863c288a30552 0x1d9c28f836b0e95 0x1aec33c89c109be 0x19e37c86f10dee)) (q (w 0x15fc182875d1681 0x19c45180610ba6 0x72c039812702aa 0x72c0e7805300b2) (w 0x20e41d284fd0062 0x6c007886110c6 0xec00385a10002 0xc039801300aa)))) (q (q (q (w 0x1e0430f80228063 0x6c1b787bf151a 0x1542fe80070002 0x3dc3578035097a) (w 0x228a011c0030062 0x14e2338e0100ce 0x1343c1861f0581 0x1341c78052809b)) (q (w 0x230c4bc83cd0246 0x119c07b86af0046 0x1c00080730062 0x102011c0030026) (w 0xc6263857f0792 0x345a020c5d70001 0xec00380230096 0x358400f404b8002))) (q (q (w 0x118c02d8cd30436 0x14d430f81d70f16 0x22641cf87c90052 0xec00380010036) (w 0x230c08f84710046 0x4c07b8979071e 0x5c38e40138006 0xc00380010bae)) (q (w 0x12f401580130076 0x316c3da40038096 0x223a009c0030002 0x1684000801b01f2) (w 0x2ac4506401f800e 0x8e10f8365005a 0x6c430869d006d 0x4001879b07fa))))) (q (q (q (q (w 0x4b2014c055000e 0x2d9414b89990092 0x240c2860b037e 0x16444a8800b0342) (w 0x148426e8b4518e6 0x31c3d580e10b4a 0x91c30f87970172 0x1e7c06e811f0f46)) (q (w 0xff43d080450082 0x400d8007001e 0x216a004c0290006 0x2abc38d870f0726) (w 0xcd419482150692 0x37408f80090f2a 0x1043cf83a109f2 0x119c00d83fd0f42))) (q (q (w 0x3c00180450052 0x1e82004c0070002 0xc000801b0026 0xae26e8b9e8027) (w 0x8c02088850c92 0xc4c003861f0072 0x4c2548045097a 0xc00080290012)) (q (w 0xac00f4023801e 0x8c01a8c5b19de 0x187c00d80130952 0xa400480070002) (w 0x22f468885488027 0x1b4436489c1003f 0x245400f40238bde 0x286c279401f8bde)))) (q (q (q (w 0x2b45fa84c303a2 0x1684011801f0d66 0x12f43c681d70786 0x197c003861f0012) (w 0x12dc343872907ee 0x6c3d084670062 0x1e8c3cb85ef0002 0x3c00180450976)) (q (w 0x7d42a4401f8052 0x1b2433c88bd00c6 0x11d42648d210da2 0x34643438729003e) (w 0x1c2d084bb096e 0xc400487a30f2e 0x400d87a108ce 0xc02280290bde))) (q (q (w 0x5c089401f801e 0x1e54014800708e2 0x4e3d580030026 0x4a00fc003003e) (w 0x6c3d0801f007e 0xc02280290002 0x72001c009001e 0x12a4003861f03b6)) (q (w 0xc92000c0010006 0x1dc19e4003845e 0x260008032800f 0x134a007c0010e21) (w 0x22ec1ed40138002 0x7e1e18244803b 0x1ac125802507d5 0xcf2011c6c70cde)))))))) (q (q (q (q (q (q (q (w 0x4340ef8b830a2e 0x41ac40258002 0xae000820c8053 0xc32016c0010621) (w 0x40ab40338002 0xde0008502806b 0x3f201cc0010a09 0x4284403b8002)) (q (w 0x106000824e807f 0x14fa024c0010a65 0x42b2404b8002 0x14e0008106809b) (w 0x43202ac001065d 0x408a40598002 0x186000811680b7 0xb92031c0010c25))) (q (q (w 0x428d40678002 0xbe000802e80d7 0x822036c0010671 0x4006406f8002) (w 0x1d60008176801b 0x44203bc0010409 0x4140407d8002 0x6000814e810b)) (q (w 0x1640b98051000d 0x7610f801c800f 0xd9400e802301c5 0x119c10f85ef0062) (w 0x362200ec01f0786 0x136c2c580b107a6 0x8e45e8d92803f 0xf62018c0610679)))) (q (q (q (w 0x1da43b086bb0046 0x12ec2f783650b9e 0x7ac0604023896e 0x152c3c484c308c6) (w 0x12ac6cc812913be 0xd940a9886910ee 0x18630e8d6280a3 0x2e9203fc07f0879)) (q (w 0xbec1b4865b01ae 0x2cca043c91107ee 0x18845f840898746 0x17f42d08d990a96) (w 0x21dc43481530956 0x18b4032815a8117 0x17344d28683065a 0x22f432883190242))) (q (q (w 0x1ad411282271176 0xe2432586b10d66 0x1960e7815105ba 0x116c331803d0081) (w 0xf60eb869308b2 0xf0415986410149 0x125c05e8c07124e 0x25ac32187370112)) (q (w 0x114c1c486b50d6e 0xf45228789039e 0x97426a811f024a 0x2262d080390236) (w 0x2b7c02081ad0599 0x1a4c22c803d0cc6 0x46c0eb803909aa 0x1e240448064807b))))) (q (q (q (q (w 0x168444a888d007a 0xbf408f8a0080cb 0x1e240e7806506ba 0x46c12e803d148a) (w 0x1962d0803903ae 0x22604182e104bd 0x3662047c1cd1449 0x614010409180b2)) (q (w 0x52c0538079037e 0x24434402183aa 0x12dc25d85ce80f3 0x266015821a812f) (w 0x53401c8327067a 0xc2000c00100ea 0x262440d403180a6 0x234404b40538752))) (q (q (w 0x15cc10f8186813f 0x29600988828143 0x29e03a822f03d9 0x2a603a82331a4d) (w 0x220a055c4bf0575 0x2042c440ad801e 0x76c0ba817b015f 0x16e02d84a700da)) (q (w 0x2c601782470bd9 0x14da056c0130159 0x4ec01f817914ee 0xfe250806d03b6) (w 0x22340218bfb0015 0x1743c482d7163e 0x305c01c8173000e 0x135c00a84a100b2)))) (q (q (q (w 0x1f741de813b03b6 0x1f1c25e80788087 0x2b400a8043016b 0x3c44e4015807e) (w 0x288a00ac0150087 0x21a46cc80b780b2 0x20d4004814100aa 0x5400780b98942)) (q (w 0x2ee24a8b1e802b 0x11400a800f0f51 0x1fc010833c802b 0xb5c05d8a348043) (w 0x87c03981dd0ef6 0x21a42db849f0022 0x19f4326407f89ae 0x58c05dc4b70976))) (q (q (w 0x2f61b28313034a 0x34642e7844d1731 0xc4c0d284b70976 0x2f407a892706ca) (w 0xc4c0d28789148a 0x2f643483a1112a 0x8601c84d70041 0x73c05e80bb0809)) (q (w 0x2443480210f12 0xd9444a8313034a 0x860568015016a 0x8e18981a50045) (w 0xfac566842308d1 0x1c3c4b580530356 0x173c3b0876311e2 0xc4c0d284b70976)))))) (q (q (q (q (q (w 0x4940aa83a100e6 0x34a011c02306ca 0x1a9c32b88bd1b26 0x25c3b487610d76) (w 0x6942f788690046 0x8e1898365112a 0x2b400a80210012 0x1efc147876c8043)) (q (w 0x1cc1b2807f097a 0x7240eb81dd0bb2 0x187c05884d70022 0x2b4010801b093e) (w 0x17bc58a4011802a 0x8602787c6802b 0x1b1a029c00d0029 0x14c1e78d23013e))) (q (q (w 0x12ec25b83a110aa 0xd4031899880a7 0x244411c833d0842 0x2c040e2814513fa) (w 0x14c1ae836706c2 0x215426b84b70976 0xe44e88869029a 0x17bc00081fd03ae)) (q (w 0x366441a8dd7001a 0x3c41a89d110d2 0xf42000c0ad0022 0x2c5c58a84bf0972) (w 0x17bc0a9802706ca 0x20d43e38855112a 0x14e00788768023 0x1ea2000c0430002)))) (q (q (q (w 0x24c05b404380b6 0x21a02dc06d010a 0x1b242ad86a7096e 0x1741f58a570da2) (w 0xf0c06e811f009a 0xe840c684f904ea 0x259c05685ef0976 0x12429b40638002)) (q (w 0x1b403e88d5009a 0x1f660e833c8093 0x1054040807b09d2 0x1b41fd858d04ce) (w 0x20d203fc01305c6 0x374031811f014e 0xd4014807f111a 0x1e5c056805b0092))) (q (q (w 0x21a43d4806d112a 0x21a46cc80010086 0x2ac58a405b8086 0x1f1c01381511656) (w 0xd9442a88950002 0xaa2013c0ad0bde 0x131437980638e9e 0x6342a588eb0786)) (q (w 0x54c27c8275004e 0x40948855112a 0x11c405685ef06ca 0x215444a8062804f) (w 0x2ada031c18d08e2 0x2344379831d0afa 0x2fe43e3407f9176 0x131403f86b100c6))))) (q (q (q (q (w 0x22341fd854b098e 0x41b28129004e 0x9e02d8075106a 0x1bcc18e8511156d) (w 0xb7a031c8bb11a2 0x1a1c1c1868f0686 0x1d3c3868af7074e 0x13e413a80630d62)) (q (w 0x17bc1b28129015a 0x42a584c5098e 0x170420e840e80c7 0x149423182ed04b2) (w 0x260c0e783bd0f12 0xad457082ad12f6 0x131c6cc8ab70ae2 0x12ec358854b098a))) (q (q (w 0x18c44683fb00fe 0x4a41b2889510aa 0x9c4348075106a 0x4c000805b0bde) (w 0x88c6b78cd48127 0x1d84353831d010e 0x12ec1fb80930ed2 0x1fc3a786e315ee)) (q (w 0x1314031888d07f6 0x21a425e854b098e 0x4a442a8895004e 0x405685ef06ca) (w 0x9e02d8075106a 0xb7c57086a115cd 0x4a42f783830686 0x1a1c34783650002)))) (q (q (q (w 0x1ac43a784bb15ee 0x18c44683fb00fe 0xd942a584c7098a 0x215444a80ad0252) (w 0x400488690bde 0x1bc6d0405b80b6 0x2a4018802d064e 0x18c001803480c7)) (q (w 0x368409a803080c7 0x1dc014802b005a 0x16c41a80630436 0x9c00488691b32) (w 0x2e0400f833c804f 0x68c0c181470136 0x1640ed8c1d033e 0x131415a82a3006a))) (q (q (w 0xd943028be50986 0x17bc25d89670f8e 0x24434801d111a 0x9c3d48895106a) (w 0x2bea00ec8550002 0x17dc043803b042e 0x364c55f8cd5096e 0x19e447888bd12ca)) (q (w 0x1d843b186bb0d4e 0x259c25d801d0ed2 0x2b42f78855112a 0x20d4004886906ca) (w 0x21a425e8001004e 0x8b41f5401d8012 0xab435a84c512d6 0x1ab41c4852d0c0a))))))) (q (q (q (q (q (q (w 0xc9c1ae838911fe 0x34189878905ae 0x2746cc401f80ba 0xe8425d801f00d2) (w 0x76c09c809102e2 0x7402a800910d2 0x405687a90bde 0x14200ec895004e)) (q (w 0x20d4013847d0012 0x2cd200fc001003a 0x234425d88a7199a 0x49c358862f116a) (w 0x277c1c480f501ce 0xa623382d7164a 0x2ba201dcc5502c1 0x1fbc31683a913d2))) (q (q (w 0x14623381270246 0xec62b805f0fdd 0xec2638c468077 0xd9c1b089d700a2) (w 0x2b400085ef03fa 0x12ac23184ee8077 0xa400a87890986 0x21a46cc81d70076)) (q (w 0x54c00f800d0012 0x9c44a8855003a 0x2274007800108fa 0x560508001801e) (w 0x44418d3b007d 0x20d43d480450026 0x1ea418980b8803b 0x21ea00ec01d008a)))) (q (q (q (w 0x56009882b002a 0x1ef200ec00f0039 0x7200fc0130bce 0x40c19e40118022) (w 0xe40d884f30062 0x28c44684d7046e 0x18846a8878903c6 0x154444a85fd0b42)) (q (w 0x21a41b280011106 0x312013c0130012 0x22f455b89a51112 0x17bc35886b311a2) (w 0x9a014c0010aa2 0x2443480290046 0x225441a83650022 0x4c00e81a51106))) (q (q (w 0x1d44898b2a8023 0x220c2a885ef001a 0x3042011c0130002 0x21a401086cb03ae) (w 0x154401189d109ae 0x17f400886211106 0x4c00e80010b42 0x222008c053001e)) (q (w 0x6c00a401d83e6 0x1ea200ac0131106 0x2011c02f00da 0x20b2013c01101e2) (w 0x743c4402f8e42 0xd43db89470462 0x8f4024888d0e66 0x17bc01181a50146))))) (q (q (q (q (w 0xd9443487a9112a 0x44418551106a 0x21a46cc80130012 0x2046d2401d8012) (w 0x78404280b71706 0x8c3cf84a900b2 0x2bc05b40398026 0xee01184a9010a)) (q (w 0xe401d80270f41 0x11ca01cc01d0036 0x76c041806b16fe 0x23c3c087a10952) (w 0x11fc43087bf0052 0x8c0008365004e 0xb54023403b8036 0x1c84480836706c2))) (q (q (w 0x20bc416855500ae 0x6c01c801f0076 0x240d28001003a 0x11f40458834803b) (w 0x7400480010022 0x4180887a803f 0xe600980110036 0x18d400c82fb0d11)) (q (w 0x152c25d84c7098a 0xe4013847f10c2 0x6c00080110252 0x20ac078882c8033) (w 0x69400880010032 0x2400f801b003a 0x18d441a40198026 0x6400a800105b2)))) (q (q (q (w 0x416c802e803b 0x7400d8019002a 0x6416c80150c6a 0x2646d040158002) (w 0x223411a8329064a 0x12f438d87c70fd6 0x1d40048869047a 0x444180150022)) (q (w 0xa41c440198026 0x21a44418855112a 0xb6400a800d0012 0x3600980010032) (w 0xd74025808d0f51 0x215444a8015001a 0x21a400c88830002 0x3c00980110012))) (q (q (w 0x1ea401f88768003 0x1942d7889c801b 0x342878877106a 0x22840d2800910d2) (w 0x4600480210002 0x20403d84dd00f9 0x21a406e811f009a 0x228400880a50012)) (q (w 0x5600087a90046 0x543e38043009d 0x29406e8078802b 0x4441a80150252) (w 0x1d41bb80028023 0xc401a802c8007 0x228403a80b2802b 0x366200cc0010022)))))) (q (q (q (q (q (w 0x64002806f002a 0x2284001800910d2 0xe000801100ea 0x21da002c2c900cd) (w 0xc44688a10656 0xf43c440118002 0x220c00485b7036e 0x3443b80031142)) (q (w 0x40098011113a 0x2425e85b6801b 0x36001800d0f8e 0x22840018a5d1119) (w 0x143c440118002 0x1ccc3e387b700b2 0x2284446823d097a 0x220c008889d0f52))) (q (q (w 0x400180090b6e 0x18c432740158026 0xd45c04019917e 0x40eb88a10082) (w 0x1e2407080048037 0x223445081b70032 0x20d400a84bd0f8e 0x220c00180090b6e)) (q (w 0x4c008889d001a 0x25415040058002 0xd40f58077052a 0x1e2416484ab0082) (w 0x4426e8005039e 0x54c23e888d1142 0x16dc00a84bd0f8e 0x4c00680030012)))) (q (q (q (w 0x1a3444640058002 0xc00280751142 0x21a2001c00f0002 0x2282002c009001e) (w 0x7dc62340018002 0x29842bb857512a6 0xc2a884f9043e 0x329c3a7400d800a)) (q (w 0x119c27c800d1112 0x14001855105b2 0x462508b9e801b 0x2d1456f82c50a81) (w 0xb0c153800b0056 0x135400883470236 0x4c00180010c3a 0x82005c0051b32))) (q (q (w 0x24000800b002e 0x13fc019819a8017 0x940f58007076a 0x78c26a8aa10942) (w 0x1cd2003c0090026 0x1c43db845307d2 0x1c2dd8789077a 0x227444183a10942)) (q (w 0x1e00280130006 0x26e410e821f053d 0xdb433886c9146a 0x1c3d483ab047a) (w 0xe8442a8895106a 0x22742a882d908fa 0x1400088830016 0x6a003c0130006))))) (q (q (q (w 0x5341ea8bad0b46 0x1e2407081e306f2 0x30643d481b70756 0x220c42a8895000e) (w 0x4005889d08fa 0x366400980050006 0x7840654007800a 0x441a800710ee)) (q (w 0x400380610006 0x31b4033400b8012 0x34446805909ba 0x26543c4889510aa) (w 0x21dc44183a10aa2 0x360098003000a 0x1ea4039816711c9 0x154425d84b7001a))) (q (q (w 0x225441a800b113a 0x444183a110aa 0x14003887708ce 0xf8a005c0130006) (w 0x1ea425586cb0892 0x26543c481e3006e 0x2c00b889d0aa2 0x1c00088830742)) (q (w 0x4c00480050006 0x780051b32 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h46 h52 h58 h59 h62 h64 h79 h100 h112 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,Z903,(R u101 Z1896 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z181,Z4144,Z181,Z181⟩,(R u85 Z1073 85),Z2188,Z3522⟩,⟨Z486,Z1296,Z2551,Z3753⟩,⟨(R u79 Z645 79),(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2824,Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1958,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R Z298 u69 69),(R Z4166 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u112 Z2256 112),Z3575⟩,⟨Z515,Z1375,(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨(R Z721 u110 110),(R u36 Z1726 36),Z2859,Z3933⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4087,(R u1 Z99 1),(R u1 Z99 1)⟩,Z988,(R u101 Z1997 101),Z3385⟩,⟨Z383,(R u85 Z1168 85),(R (R u46 Z2351 46) u48 48),Z3641⟩,⟨Z548,(R Z1441 u96 96),(R Z2697 u100 100),Z3835⟩,⟨(R u79 Z773 79),(R u36 Z1771 36),Z2908,Z3955⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4117,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1037,Z2053,Z3488⟩,⟨Z459,Z1214,Z2425,Z3689⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1557 32),Z2791,Z3882⟩,⟨(R u112 Z816 112),(R u36 Z1825 36),(R u122 (R u121 Z2982 121) 122),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,(R u37 Z1906 37),(R Z3237 u59 59)⟩,⟨⟨(R Z193 u100 100),Z4149,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3545⟩,⟨Z492,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2567 u52 52) u58 58),Z3769⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2837,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,(R u37 Z1969 37),Z3321⟩,⟨Z333,(R u21 Z1133 21),(R u112 Z2268 112),Z3589⟩,⟨Z522,(R (R Z1391 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3816⟩,⟨(R u79 Z757 79),Z1732,(R (R Z2880 u52 52) u64 64),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1011 u28 28) u52 52),Z2011,Z3412⟩,⟨Z401,Z1180,(R (R Z2404 u15 15) u48 48),Z3653⟩,⟨(R u79 Z555 79),(R Z1446 u96 96),(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨Z777,Z1782,(R u57 Z2923 57),Z3960⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4121 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1041,(R u57 Z2070 57),Z3501⟩,⟨Z465,Z1221,(R u112 Z2467 112),Z3712⟩,⟨Z601,Z1566,(R Z2800 u126 126),Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1841 36) u52 52),(R u122 Z3093 122),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u46 (R u37 Z1913 37) 46),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z285,Z4154,Z285,Z285⟩,(R u85 Z1104 85),Z2214,Z3563⟩,⟨Z499,(R Z1335 u89 89),Z2613,Z3778⟩,⟨(R u46 Z684 46),(R u37 (R u1 Z1672 1) 37),Z2841,Z3922⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u37 Z1974 37),Z3328⟩,⟨(R u79 Z344 79),(R u21 Z1144 21),(R u46 (R u37 Z2281 37) 46),Z3614⟩,⟨(R u79 Z539 79),Z1424,Z2680,Z3826⟩,⟨(R u79 Z763 79),Z1757,(R (R Z2885 u52 52) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R u36 Z2024 36),Z3434⟩,⟨Z405,(R u32 Z1193 32),(R u112 (R u79 Z2412 79) 112),Z3660⟩,⟨Z562,(R u85 Z1481 85),(R u62 Z2764 62),Z3874⟩,⟨(R (R Z799 u15 15) u48 48),Z1808,(R u57 Z2927 57),Z3986⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4127,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 (R Z1059 u5 5) 21),Z2117,Z3509⟩,⟨Z472,(R Z1230 u96 96),(R u112 (R Z2484 u110 110) 112),Z3718⟩,⟨Z612,Z1592,Z2806,Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u62 (R u57 Z3111 57) 62),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,Z942,(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z289,Z4160,Z289,Z289⟩,(R u85 Z1108 85),(R (R Z2220 u105 105) u123 123),Z3569⟩,⟨Z503,(R (R Z1364 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3784⟩,⟨Z708,(R u101 (R u65 Z1698 65) 101),Z2852,Z3927⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,Z980,(R u101 Z1987 101),Z3341⟩,⟨Z370,(R u85 Z1158 85),(R u62 (R u46 Z2339 46) 62),Z3618⟩,⟨(R u79 Z544 79),Z1434,Z2688,Z3830⟩,⟨(R u79 Z768 79),(R Z1761 u100 100),Z2903,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u112 Z2046 112),Z3443⟩,⟨Z429,(R u32 Z1200 32),(R u112 Z2416 112),Z3668⟩,⟨Z576,Z1543,(R u62 Z2768 62),Z3878⟩,⟨(R u79 Z808 79),(R Z1813 u100 100),(R u122 (R u121 Z2975 121) 122),Z3995⟩⟩,⟨⟨⟨Z173,Z4132,Z173,Z173⟩,(R u85 Z1064 85),Z2158,Z3515⟩,⟨Z478,(R u57 Z1245 57),(R u57 Z2490 57),Z3724⟩,⟨Z616,(R u79 Z1598 79),Z2814,Z3905⟩,⟨Z897,(R u101 Z1889 101),(R u62 (R u46 Z3166 46) 62),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u101 Z1898 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z184,(R Z4145 u60 60),Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),Z3524⟩,⟨Z488,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2562 u52 52) u58 58),Z3755⟩,⟨(R u79 Z647 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2829,Z3912⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,Z953,(R u37 Z1959 37),Z3317⟩,⟨Z300,Z1129,Z2259,Z3577⟩,⟨Z516,(R Z1388 u89 89),(R (R Z2642 u113 113) u123 123),Z3792⟩,⟨(R Z723 u110 110),(R u36 Z1727 36),Z2862,Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u101 Z1998 101),Z3395⟩,⟨Z389,(R u85 Z1169 85),Z2382,Z3644⟩,⟨(R u79 Z550 79),(R Z1442 u96 96),(R u37 (R u21 Z2710 21) 37),Z3840⟩,⟨(R u79 Z774 79),(R u36 Z1773 36),Z2909,Z3956⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4118,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1038,(R u112 Z2057 112),Z3491⟩,⟨Z460,Z1215,(R u79 Z2426 79),Z3707⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1558 32),Z2792,Z3883⟩,⟨(R u112 Z818 112),(R u36 Z1831 36),(R u122 Z3089 122),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,(R u46 (R u37 Z1907 37) 46),Z3245⟩,⟨⟨Z247,Z4150,Z247,Z247⟩,(R u21 Z1083 21),(R Z2196 u59 59),Z3546⟩,⟨Z496,Z1325,(R u122 Z2581 122),Z3774⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2838,Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u37 Z1970 37),Z3322⟩,⟨(R u79 Z334 79),(R u21 Z1140 21),(R Z2273 u100 100),Z3591⟩,⟨Z528,(R (R Z1393 u89 89) u123 123),Z2674,Z3820⟩,⟨(R u79 Z760 79),Z1737,(R (R Z2881 u52 52) u64 64),Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u52 52),(R u36 Z2017 36),Z3424⟩,⟨Z402,Z1182,(R (R Z2406 u15 15) u48 48),Z3654⟩,⟨(R u79 Z556 79),Z1447,(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R u32 Z789 32),Z1783,(R u57 Z2924 57),Z3982⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4123,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1044 21),(R u57 Z2074 57),Z3505⟩,⟨Z469,Z1224,(R u112 Z2478 112),Z3713⟩,⟨Z606,Z1571,(R Z2801 u126 126),Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u122 Z3094 122),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z286,Z4155,Z286,Z286⟩,(R u85 Z1105 85),(R (R Z2217 u105 105) u123 123),Z3564⟩,⟨Z500,Z1341,(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨Z698,(R u37 (R u1 Z1677 1) 37),Z2849,Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z1983,Z3333⟩,⟨(R u79 Z346 79),(R u21 Z1145 21),(R u37 Z2291 37),Z3615⟩,⟨Z541,Z1428,Z2682,Z3827⟩,⟨(R u79 Z764 79),Z1758,Z2889,Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,(R u36 Z2030 36),Z3436⟩,⟨Z406,(R u32 Z1196 32),(R u112 Z2413 112),Z3661⟩,⟨Z565,(R u85 Z1487 85),Z2765,Z3875⟩,⟨(R u79 Z804 79),Z1810,(R u57 Z2928 57),Z3989⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4128,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1060 85),(R u46 Z2124 46),Z3510⟩,⟨Z473,(R Z1232 u96 96),(R u112 (R Z2485 u110 110) 112),Z3719⟩,⟨Z613,(R u79 Z1595 79),Z2811,Z3901⟩,⟨Z883,(R u37 Z1875 37),(R u62 (R u57 Z3112 57) 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,(R u101 Z1938 101),(R u112 Z3296 112)⟩,⟨⟨Z290,Z4161,Z290,Z290⟩,(R u85 Z1110 85),(R (R Z2222 u105 105) u123 123),Z3570⟩,⟨Z509,(R (R Z1365 u28 28) u59 59),Z2626,Z3786⟩,⟨Z718,Z1712,Z2855,Z3929⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u101 Z1988 101),Z3352⟩,⟨Z374,(R u85 Z1159 85),(R u62 (R u46 Z2346 46) 62),Z3619⟩,⟨(R u79 Z545 79),Z1435,Z2691,Z3831⟩,⟨(R u79 Z770 79),(R Z1762 u100 100),Z2904,Z3951⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,Z1029,Z2047,Z3449⟩,⟨(R u65 Z434 65),Z1201,(R u112 (R u79 Z2417 79) 112),Z3670⟩,⟨(R Z586 u28 28),(R (R Z1548 u96 96) u126 126),(R u62 Z2771 62),Z3879⟩,⟨(R u112 (R u79 Z810 79) 112),(R Z1814 u100 100),(R u122 (R u121 Z2976 121) 122),Z3996⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,(R u85 Z1065 85),(R (R Z2165 u105 105) u110 110),Z3517⟩,⟨Z479,(R u57 Z1248 57),Z2511,Z3742⟩,⟨Z617,(R u79 Z1599 79),Z2815,Z3907⟩,⟨Z898,(R u101 Z1890 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u101 (R Z1904 u69 69) 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z191 u100 100),Z4147,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1076,(R (R Z2193 u44 44) u59 59),Z3525⟩,⟨Z489,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2563 u52 52) u58 58),Z3756⟩,⟨(R u79 Z648 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2830,Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u37 Z1960 37),Z3318⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1130 21),(R u112 Z2261 112),Z3578⟩,⟨Z520,(R (R Z1389 u89 89) u123 123),(R Z2643 u113 113),Z3810⟩,⟨(R u79 Z753 79),(R u36 Z1728 36),Z2863,Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4089,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,(R u101 Z2000 101),Z3399⟩,⟨Z392,(R u85 Z1170 85),Z2394,Z3651⟩,⟨(R u79 Z551 79),(R Z1443 u96 96),(R u37 (R u21 Z2716 21) 37),Z3841⟩,⟨(R u79 Z775 79),(R u36 Z1774 36),Z2910,Z3957⟩⟩,⟨⟨⟨Z152,Z4119,Z152,Z152⟩,Z1039,(R Z2060 u100 100),Z3495⟩,⟨Z462,Z1218,(R u79 Z2427 79),Z3708⟩,⟨Z595,(R u32 Z1560 32),Z2795,Z3884⟩,⟨(R u112 Z821 112),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u122 Z3090 122),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u46 (R u37 Z1910 37) 46),Z3246⟩,⟨⟨(R Z269 u5 5),(R Z4151 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),Z2201,Z3547⟩,⟨Z497,(R u122 Z1329 122),(R Z2590 u113 113),Z3775⟩,⟨Z671,Z1659,Z2839,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,(R u37 Z1971 37),Z3325⟩,⟨(R u79 Z335 79),(R u21 Z1142 21),Z2276,Z3610⟩,⟨Z532,Z1422,Z2677,Z3823⟩,⟨(R u79 Z761 79),Z1755,(R Z2883 u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u52 52),(R u36 Z2018 36),Z3432⟩,⟨Z403,(R u32 Z1187 32),(R u112 Z2409 112),Z3656⟩,⟨(R u79 Z557 79),(R Z1470 u30 30),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R u32 Z791 32),Z1785,(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u21 Z1046 21),(R u57 Z2076 57),Z3506⟩,⟨Z470,Z1227,(R u112 (R Z2482 u110 110) 112),Z3715⟩,⟨Z607,(R Z1579 u15 15),(R Z2803 u126 126),Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3103 u123 123),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,(R u101 Z1934 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z287,(R Z4156 u60 60),Z287,Z287⟩,(R u85 Z1106 85),(R Z2218 u105 105),Z3566⟩,⟨Z501,Z1358,(R (R Z2616 u52 52) u59 59),Z3782⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z2850,Z3924⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R u101 Z1985 101),Z3337⟩,⟨(R Z349 u69 69),(R u85 Z1156 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3616⟩,⟨Z542,Z1429,Z2684,Z3828⟩,⟨(R u79 Z765 79),(R Z1759 u100 100),Z2893,Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R Z2035 u48 48),Z3437⟩,⟨(R u1 Z408 1),(R u32 Z1197 32),(R u112 Z2414 112),Z3663⟩,⟨Z566,(R (R Z1496 u89 89) u125 125),Z2766,Z3876⟩,⟨(R u79 Z805 79),Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨Z162,Z4129,Z162,Z162⟩,(R u85 Z1061 85),(R u46 Z2135 46),Z3512⟩,⟨Z474,(R u57 Z1239 57),(R u112 Z2486 112),Z3721⟩,⟨Z614,(R u79 Z1596 79),Z2812,Z3902⟩,⟨Z894,(R u37 Z1879 37),(R u57 Z3117 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,(R u101 Z1941 101),(R u112 Z3298 112)⟩,⟨⟨Z291,(R Z4162 u60 60),Z291,Z291⟩,(R u85 Z1111 85),(R u112 Z2250 112),Z3572⟩,⟨Z510,(R (R Z1366 u28 28) u59 59),Z2630,Z3787⟩,⟨(R Z719 u110 110),(R u36 Z1723 36),Z2856,Z3930⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,Z983,(R u101 Z1995 101),Z3372⟩,⟨Z378,(R u85 Z1166 85),(R u62 (R u46 Z2348 46) 62),Z3620⟩,⟨Z546,Z1436,(R Z2694 u100 100),Z3832⟩,⟨(R u79 Z771 79),Z1765,Z2906,Z3953⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1033,(R u112 Z2051 112),Z3471⟩,⟨(R u65 Z443 65),(R u32 Z1202 32),(R u112 (R u79 Z2418 79) 112),Z3680⟩,⟨(R (R Z588 u28 28) u44 44),Z1553,(R u62 Z2773 62),Z3880⟩,⟨(R u112 (R u79 Z812 79) 112),(R u36 Z1819 36),(R u122 (R u121 Z2980 121) 122),Z3998⟩⟩,⟨⟨⟨Z178,Z4142,Z178,Z178⟩,(R u85 Z1066 85),Z2170,Z3519⟩,⟨Z480,(R u57 Z1251 57),Z2541,Z3749⟩,⟨Z618,(R Z1601 u96 96),Z2816,Z3908⟩,⟨Z899,(R u101 Z1894 101),Z3211,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z1905,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z192 u100 100),Z4148,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3534⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z651,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2832,Z3914⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u37 Z1961 37),Z3319⟩,⟨(R u79 Z331 79),(R u21 Z1131 21),(R u112 Z2262 112),Z3579⟩,⟨Z521,(R (R Z1390 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3813⟩,⟨(R u79 Z756 79),Z1729,Z2875,Z3936⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z2009,Z3408⟩,⟨Z400,(R u85 Z1171 85),Z2399,Z3652⟩,⟨Z554,(R Z1445 u96 96),(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u79 Z776 79),(R u36 Z1775 36),Z2911,(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z155,Z4120,Z155,Z155⟩,Z1040,(R u57 Z2067 57),Z3500⟩,⟨Z463,Z1220,(R u79 Z2428 79),Z3710⟩,⟨Z597,(R u32 Z1562 32),Z2798,Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1840 36) u44 44),(R u122 Z3091 122),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R u37 Z1911 37),Z3247⟩,⟨⟨Z284,Z4153,Z284,Z284⟩,(R u85 Z1103 85),Z2205,Z3550⟩,⟨Z498,(R u122 Z1332 122),Z2594,Z3776⟩,⟨(R u46 Z678 46),(R u37 (R u1 Z1666 1) 37),Z2840,Z3921⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,(R u37 Z1972 37),Z3327⟩,⟨(R u79 Z343 79),(R u21 Z1143 21),(R u46 (R u37 Z2278 37) 46),Z3613⟩,⟨(R Z533 u15 15),Z1423,Z2678,Z3825⟩,⟨(R u79 Z762 79),Z1756,(R (R Z2884 u52 52) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2023 36),Z3433⟩,⟨Z404,(R u32 Z1191 32),(R u112 Z2411 112),Z3658⟩,⟨Z558,(R u85 Z1475 85),Z2753,Z3873⟩,⟨(R u32 Z794 32),Z1791,(R u57 Z2926 57),Z3984⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4126,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1052 21),(R u57 Z2080 57),Z3508⟩,⟨Z471,(R Z1229 u96 96),(R u112 (R Z2483 u110 110) 112),Z3716⟩,⟨Z611,(R u79 Z1591 79),(R Z2804 u126 126),Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u62 (R u57 Z3106 57) 62),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,(R u101 Z1935 101),(R Z3261 u125 125)⟩,⟨⟨Z288,(R Z4157 u60 60),Z288,Z288⟩,(R u85 Z1107 85),(R (R Z2219 u105 105) u123 123),Z3568⟩,⟨Z502,(R (R Z1363 u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3783⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2851,Z3926⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,Z972,(R u101 Z1986 101),Z3339⟩,⟨Z353,(R u85 Z1157 85),(R u62 (R u46 Z2335 46) 62),Z3617⟩,⟨(R u79 Z543 79),Z1430,Z2686,Z3829⟩,⟨(R u79 Z766 79),(R Z1760 u100 100),Z2902,Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1022,(R u112 Z2045 112),Z3439⟩,⟨(R u1 Z417 1),(R u32 Z1199 32),(R u112 (R u79 Z2415 79) 112),Z3665⟩,⟨Z570,Z1532,(R u62 Z2767 62),Z3877⟩,⟨(R u112 (R u79 Z807 79) 112),(R Z1812 u100 100),(R u122 (R u121 Z2974 121) 122),Z3992⟩⟩,⟨⟨⟨Z172,(R Z4130 u60 60),Z172,Z172⟩,(R u85 Z1062 85),(R (R Z2141 u44 44) u58 58),Z3514⟩,⟨Z475,(R u57 Z1242 57),(R u112 (R Z2487 u110 110) 112),Z3722⟩,⟨Z615,Z1597,Z2813,Z3904⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4047 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R Z1957 u110 110),(R u112 Z3307 112)⟩,⟨⟨Z293,Z4164,Z293,Z293⟩,(R u85 Z1112 85),(R u112 Z2255 112),Z3574⟩,⟨Z512,Z1373,Z2639,Z3789⟩,⟨(R Z720 u110 110),(R u36 Z1724 36),Z2858,Z3932⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,Z985,(R u101 Z1996 101),Z3384⟩,⟨Z379,(R u85 Z1167 85),(R u62 (R u46 Z2349 46) 62),Z3632⟩,⟨Z547,Z1440,(R Z2696 u100 100),Z3833⟩,⟨(R u79 Z772 79),(R u36 Z1770 36),Z2907,Z3954⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,Z1036,(R u112 Z2052 112),Z3475⟩,⟨(R (R Z455 u89 89) u105 105),Z1205,(R u79 Z2424 79),Z3684⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1554 32),Z2776,Z3881⟩,⟨Z814,(R u36 Z1822 36),(R u122 (R u121 Z2981 121) 122),Z4001⟩⟩,⟨⟨⟨Z179,Z4143,Z179,Z179⟩,(R u85 Z1068 85),Z2181,Z3521⟩,⟨Z481,Z1288,Z2548,Z3752⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1614 32),Z2823,Z3910⟩,⟨Z901,(R u101 Z1895 101),Z3231,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

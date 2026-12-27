import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2715630 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (lf 1297054836503805968) (lf 140200686117047) (lf 59930162520101)) (node (node (lf 110511187370119) (lf 139648178307096) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 127007083520135) (lf 1958125)) (node (node (lf 15944596496403) (lf 16644751446) (lf 15944596496403) (lf 15944596496403)) (lf 12819226767) (lf 16040714439) (lf 139654621561024)) (node (lf 1261025489527685140) (lf 101717107974297) (lf 119311441764553) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (lf 811043) (lf 12953559217) (lf 61029808136231)) (node (node (lf 7379454317793767399556) (lf 1835171) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 101716168335497) (lf 12101532530700077006856) (lf 2023635)) (node (lf 86321931657363) (lf 12953460905) (lf 114912724066449) (lf 3227913)) (node (lf 7969822190145161576596) (lf 9150449853405433594008) (lf 123709622395033) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 88255274414894044026257412) (lf 55531042086981) (lf 57731139051561)) (node (node (lf 1216014783430647814) (lf 139650057355316) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1053944579064430754) (lf 1794253) (lf 16577781975)) (node (lf 6641530511650192507012) (lf 29140480991253) (lf 14698586323) (lf 3522841)) (node (lf 1286173) (lf 1548349) (lf 745501) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (lf 56628003282983) (lf 8412634141899923931268) (lf 7315497005)) (node (node (lf 7674638256168252850316) (lf 13423370312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 15906480269) (lf 1007677)) (node (lf 12282175639) (lf 1396149973036711958) (lf 118761551593620) (lf 3309863)) (node (lf 10403111055) (lf 864795044787683500) (lf 15101321423) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 10805780625) (lf 12819292335) (lf 13134568226422340206628)) (node (node (lf 110510650499205) (lf 13087506460) (lf 110510650499205) (lf 110510650499205)) (lf 8486285992611741450374) (lf 127008023044231) (lf 1941681)) (node (node (lf 46732801122323) (lf 1925344) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 1712209) (lf 3227907)) (node (lf 88520954929301) (lf 136901614297257) (lf 136904298930391) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 1859747) (lf 811075) (lf 13208364209916567142438)) (node (node (lf 9887797121271134814221) (lf 2031651) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 792726454291169416) (lf 119310502125705) (lf 2056371)) (node (lf 117108525670547) (lf 3959857203) (lf 15101206729) (lf 3293455)) (node (lf 1270064574820999186) (lf 4228358203) (lf 9150593986187843240088) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 97926681115943859833552900) (lf 1621353597059530792)) (node (node (lf 11745222791) (lf 126456051843126) (lf 11745222791) (lf 11745222791)) (lf 7315267629) (lf 1053962173398220994) (lf 136905708208312)) (node (lf 30238247673875) (lf 1387141674136010772) (lf 14698569875) (lf 3293467)) (node (lf 85835946946058649289785356) (lf 35738221977645) (lf 630813) (lf 3408201))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 30239724199943) (lf 47834058006599) (lf 15906480301)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 6376005711) (lf 1720444884832075870)) (node (lf 118209782161559) (lf 105015777091751) (lf 1540282755446358038) (lf 3424553)) (node (lf 14966513807) (lf 1564735) (lf 9371954918371161194702) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 88521223381137) (lf 9371810785588751548590) (lf 129757741859012)) (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 8486466157489704943750) (lf 1007699)) (node (node (lf 29138736029701) (lf 15301697636) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 123709085573321) (lf 3326211)) (node (lf 119307280507017) (lf 136902151184565) (lf 136903762043033) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 1859779) (lf 1108016365720846502)) (node (node (lf 95118293082253) (lf 15033761832) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 936859236700815496) (lf 1126035161941164210)) (node (lf 117108525703317) (lf 92484965266054652776169490) (lf 1728595) (lf 3178773)) (node (lf 12550643867) (lf 12685107379) (lf 14967070931) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 125908377215173) (lf 1007723)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 90673421238059478307602444) (lf 630853) (lf 1007675)) (node (lf 47832447000599) (lf 846777897163571348) (lf 5704818709) (lf 3211553)) (node (lf 846764701413228692) (lf 4362575901) (lf 69825364418639) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952352403462) (lf 56630687948871) (lf 69826438291535)) (node (node (lf 10403094675) (lf 15034024008) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 7449731143) (lf 9408965512754617893054)) (node (lf 12282159239) (lf 7010591510958326464662) (lf 119311441649815) (lf 3162411)) (node (lf 999903581619568790) (lf 69823350956087) (lf 1859683) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 8265006124671490523280) (lf 1441187619047702576) (lf 129757741613220)) (node (node (lf 7379382255801213173892) (lf 12886237248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 679987)) (node (node (lf 46732801122309) (lf 139653412798566) (lf 46732801122309) (lf 46732801122309)) (lf 11879702673) (lf 123709085573265) (lf 3490053)) (node (lf 119307817394313) (lf 136902151184553) (lf 136903762026697) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 42336097181701) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 116560312827956) (lf 112710479093893) (lf 112710479093893)) (lf 10994736881380318609442) (lf 745551) (lf 16712130743)) (node (lf 99516339626117) (lf 12550856883) (lf 6107619411) (lf 3408153)) (node (lf 12550627475) (lf 16845889723) (lf 16846119067) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 8412490009117514285188) (lf 117111747289221) (lf 2056427)) (node (node (lf 82209907429036952849055752) (lf 126456722931776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12684992677) (lf 14027432133) (lf 17114816699)) (node (lf 10268893331) (lf 1499191) (lf 118761551708356) (lf 3309861)) (node (lf 12819112091) (lf 103916399665309) (lf 15101321435) (lf 3260747))) (node (node (node (lf 84122371432583) (lf 15033630744) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 127007486189767) (lf 16040911055)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 14966989007) (lf 2089153)) (node (lf 7896026202252887867526) (lf 9076653869361651826838) (lf 9076770979996205891734) (lf 3309867)) (node (lf 1318945) (lf 11732696719070832541742) (lf 8634112179769926238370) (lf 3178845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805813401) (lf 12819325111) (lf 59930430971973)) (node (node (lf 110512261111943) (lf 10940022812) (lf 110512261111943) (lf 110512261111943)) (lf 127005338427527) (lf 127008023109831) (lf 1958097)) (node (node (lf 29138736029715) (lf 15302656100) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 13893165199) (lf 3162371)) (node (lf 1261021641035644936) (lf 136901614297269) (lf 136903762043093) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (lf 1351843) (lf 565315) (lf 13208364209916567371846)) (node (node (lf 1155085) (lf 15302156388) (lf 1155085) (lf 1155085)) (lf 101716168319113) (lf 114912455614661) (lf 2023603)) (node (lf 99516071190675) (lf 11879653521) (lf 15101206733) (lf 3178765)) (node (lf 7969822186296669536392) (lf 9150449853405433495704) (lf 136904298930329) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 99517413531813) (lf 55531042021381) (lf 1621353597059760200)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (lf 1417261) (lf 1695939) (lf 16577781943)) (node (lf 7822122132367603810436) (lf 1387141674136125476) (lf 14295916691) (lf 3162395)) (node (lf 2214830107) (lf 35738222026805) (lf 696397) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 15033565200) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 8412670170696942895236) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850312) (lf 1835075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 1062963875027648652) (lf 892989)) (node (lf 14429659287) (lf 1396146124410372118) (lf 1761367) (lf 3326247)) (node (lf 12819062927) (lf 864795044787683484) (lf 14967070935) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 15100813465) (lf 140200551833775) (lf 13134550210374361710628)) (node (node (lf 92919001325701) (lf 116558702215196) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 8486466157489772093634) (lf 1712305)) (node (node (lf 15944596496389) (lf 2031840) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622097) (lf 44535523123217) (lf 3252619)) (node (lf 84122774184073) (lf 136901614297241) (lf 123709622509721) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 1614019) (lf 13208364209366475784230)) (node (node (lf 86321394720901) (lf 2031779) (lf 86321394720901) (lf 86321394720901)) (lf 828755251310133384) (lf 119310502109321) (lf 1859795)) (node (lf 117110136283283) (lf 3557187603) (lf 123709085524113) (lf 3440913)) (node (lf 1270064576834273307) (lf 4094124083) (lf 9150562459341049888920) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 117111747322053) (lf 893035)) (node (node (lf 13892706439) (lf 12214689846) (lf 13892706439) (lf 13892706439)) (lf 7315234853) (lf 1679437) (lf 2056315)) (node (lf 47830433718291) (lf 103916265447589) (lf 8043744303020015894674) (lf 3326235)) (node (lf 103914386186381) (lf 35738221977629) (lf 1567302153985949724) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 56628540203047) (lf 56630151028807) (lf 130307497500845)) (node (node (lf 1812127763) (lf 2031683) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 7449747535) (lf 1720444884832075838)) (node (lf 12282159251) (lf 135802505339063) (lf 1540278906820018198) (lf 3457321)) (node (lf 14966841487) (lf 35738356244535) (lf 15101321433) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 1581121) (lf 129757741858980)) (node (node (lf 110511187435657) (lf 16644276252) (lf 110511187435657) (lf 110511187435657)) (lf 26940786647049) (lf 1646665) (lf 1007667)) (node (node (lf 46730922074117) (lf 16644866148) (lf 46730922074117) (lf 46730922074117)) (lf 11215841098488869093392) (lf 14027448521) (lf 3350935)) (node (lf 119309428007063) (lf 101716973658265) (lf 123709622493385) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 483373) (lf 972888033719779464) (lf 17114800375)) (node (lf 99516071190661) (lf 12282405043) (lf 5839167571) (lf 3277077)) (node (lf 14698127515) (lf 12685107355) (lf 16846151899) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 125905692565637) (lf 117111478853765) (lf 1941739)) (node (node (lf 26940249612297) (lf 116561118134336) (lf 26940249612297) (lf 26940249612297)) (lf 11879686309) (lf 7315497029) (lf 8523833435)) (node (lf 47832446984211) (lf 828761849185206420) (lf 1531270608053633044) (lf 3244321)) (node (lf 846764701413228684) (lf 4094074925) (lf 1576312102422495310) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 56630687883271) (lf 69826438291503)) (node (node (lf 12013707411) (lf 125357748158536) (lf 12013707411) (lf 12013707411)) (lf 4228243471) (lf 7449862223) (lf 2089209)) (node (lf 14429642887) (lf 9076653869361651925158) (lf 9076798002144061571270) (lf 3195179)) (node (lf 999903581619568782) (lf 69823350956079) (lf 6913040483) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 1441187619047702560) (lf 1892455)) (node (node (lf 7379454313395251101828) (lf 1597603) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929608) (lf 12101424440460528091144) (lf 1666398938913718322)) (node (node (lf 83417800140907063963435012) (lf 2031723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318390276241) (lf 14027448465) (lf 3514795)) (node (lf 119309428007049) (lf 136901614182553) (lf 119311307448473) (lf 3506487))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88253503491431971867082756) (lf 55531042054213) (lf 57731273498697)) (node (node (lf 112711552966797) (lf 15033860148) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 12175328519692063703106) (lf 17114783975)) (node (lf 117108525670533) (lf 12282388627) (lf 5839151123) (lf 3424537)) (node (lf 14698111123) (lf 12550824091) (lf 1126021967331868826) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 8412526040113556504708) (lf 125907840311429) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 15772155968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 15906513101) (lf 16846119099)) (node (lf 100615582834835) (lf 34638307680295) (lf 118761551708308) (lf 3326245)) (node (lf 14966595739) (lf 106115557138605) (lf 123710025162959) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 125354526933016) (lf 92918464454791) (lf 92918464454791)) (lf 127005875314855) (lf 113812943986823) (lf 16040911023)) (node (node (lf 14161240211) (lf 15034122324) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 16040730831) (lf 2040033)) (node (lf 1253401) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 3326251)) (node (lf 35736342732825) (lf 106115691405495) (lf 1876069) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 10805813393) (lf 140200551866551) (lf 59930162274341)) (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298439) (lf 118211393151111) (lf 1958065)) (node (node (lf 46730922074131) (lf 15436873830) (lf 46730922074131) (lf 46730922074131)) (lf 16040452239) (lf 14966972559) (lf 3187075)) (node (lf 1261025489527685128) (lf 106115288719513) (lf 119311441764505) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (lf 1368227) (lf 581699) (lf 13208364209916567371814)) (node (node (lf 9887797112474236461060) (lf 15436374118) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 119310502125765) (lf 2056419)) (node (lf 117108257235091) (lf 1466419) (lf 123709085556881) (lf 3293453)) (node (lf 7969822190145161576584) (lf 9150449853405299277976) (lf 136903761928345) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 95119098552453) (lf 97926090784102505085681668) (lf 1621353597059760168)) (node (node (lf 11745239183) (lf 15033876534) (lf 11745239183) (lf 11745239183)) (lf 3288703013) (lf 1794255) (lf 16577650871)) (node (lf 7822230218758660702340) (lf 1387141674136125460) (lf 14698602707) (lf 3195163)) (node (lf 33537319477269) (lf 4362575931) (lf 5704884253) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 16644177936) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 8412670172895966150788) (lf 15906676941)) (node (node (lf 7674638256168252833928) (lf 1835203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 1695823) (lf 208915397443644)) (node (lf 100615582834823) (lf 1396149973036613654) (lf 52232641372183) (lf 3375401)) (node (lf 14966546575) (lf 864795044787617948) (lf 14967038159) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 15100813457) (lf 17114325175) (lf 13134568226422339960868)) (node (node (lf 110511187370117) (lf 15033663516) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 7896134315035445444742) (lf 130857723101360)) (node (node (lf 29139004497941) (lf 17047486590) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 44535388905489) (lf 3260675)) (node (lf 88520954929289) (lf 106115288703145) (lf 136903762043081) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 1630403) (lf 131407143297191)) (node (node (lf 95117487743109) (lf 98967321215016) (lf 95117487743109) (lf 95117487743109)) (lf 828759099802173576) (lf 972891882211819716) (lf 1859763)) (node (lf 86321931657349) (lf 3959873587) (lf 14027399313) (lf 3457297)) (node (lf 1270064576834265106) (lf 94905178124558541550665754) (lf 778331) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 125907840344261) (lf 909419)) (node (node (lf 13892968591) (lf 16644489270) (lf 13892968591) (lf 13892968591)) (lf 7315365933) (lf 5436448837) (lf 1040507)) (node (lf 30238247673863) (lf 101716973625493) (lf 1744981) (lf 3391773)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 1826911) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 100065759117336) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137479) (lf 56630687899719) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 2031811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 5436465167) (lf 1720444884831944766)) (node (lf 14429642899) (lf 101717107859607) (lf 1540282755446259734) (lf 3506473)) (node (lf 855771900466610318) (lf 69823350956091) (lf 15101272225) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 35738356260913) (lf 125909249589412)) (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 57729259987013) (lf 811091)) (node (node (lf 46732801155093) (lf 139653278580836) (lf 46732801155093) (lf 46732801155093)) (lf 11215908654132681342992) (lf 114912858284177) (lf 3416479)) (node (lf 119307280490633) (lf 136901614280873) (lf 136904298930389) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 46734412161093) (lf 1108012517094375590)) (node (node (lf 112711552868493) (lf 100067638165556) (lf 112711552868493) (lf 112711552868493)) (lf 483375) (lf 972891882211819656) (lf 16712130791)) (node (lf 117108257235077) (lf 12550840499) (lf 6107603027) (lf 3211543)) (node (lf 120407060603027) (lf 16845873339) (lf 14967070875) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 125907571875973) (lf 1958123)) (node (node (lf 82208726765350394861289480) (lf 15033958464) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12685025453) (lf 893005) (lf 8523833403)) (node (lf 47832446984199) (lf 846776247694688404) (lf 119311307530437) (lf 3178789)) (node (lf 846763051944411276) (lf 4094074909) (lf 1576329145188302926) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 13503516619794991923246)) (node (node (lf 14161191059) (lf 13422649416) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 7449731087) (lf 17114800321)) (node (lf 14429905047) (lf 9076653869361651925142) (lf 8191327264458147414166) (lf 3244331)) (node (lf 999903581619536014) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 319523) (lf 1441187619047604256) (lf 61029942616135)) (node (node (lf 7379454317793297612932) (lf 13423108168) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 2056439)) (node (node (lf 83418980732527781374738436) (lf 2031851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686313) (lf 123709085556937) (lf 3547567)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 136903762026649) (lf 3522871))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (lf 88255274414894044227608610) (lf 46734143692805) (lf 57731273498665)) (node (node (lf 918828891648401540) (lf 12080472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 1695949) (lf 17114783959)) (node (lf 117110136348821) (lf 12550824083) (lf 6107586579) (lf 3473689)) (node (lf 14698373275) (lf 16845856923) (lf 745557) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 125908377182341) (lf 7315693645)) (node (node (lf 7674566190327676371080) (lf 16644571200) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 15906480325) (lf 1144052309766652090)) (node (lf 118207768879251) (lf 30239992635415) (lf 972894631594852500) (lf 3211559)) (node (lf 10805764239) (lf 106115557138589) (lf 140202833862871) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 126454038577176) (lf 110510650499207) (lf 110510650499207)) (lf 127004935774343) (lf 127008023060679) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 16644735060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 14027448463) (lf 2040001)) (node (lf 18143619768341) (lf 106115288719541) (lf 9076798001593970114710) (lf 3457325)) (node (lf 35736342732817) (lf 106115691372719) (lf 59930430972003) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 15100813469) (lf 17114325179) (lf 13134568226422340206660)) (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 127007486173319) (lf 1941713)) (node (node (lf 29139004465171) (lf 1835115) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 8781650092566125265038) (lf 3195139)) (node (lf 1261025489527668744) (lf 101717107875993) (lf 123709622509769) (lf 3375413))) (node (node (node (lf 78582687194285503361908741) (lf 3244397) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1466531) (lf 680003) (lf 13208337187768711561254)) (node (node (lf 9887797121270329483268) (lf 1925283) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 828759099802173604) (lf 110514274869385) (lf 2056403)) (node (lf 99516339626131) (lf 3691421747) (lf 14027432081) (lf 3211535)) (node (lf 7969822190145161560200) (lf 1531963) (lf 8265118743802991411352) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 97926681079912863791333380) (lf 13282128667113555558440)) (node (node (lf 13892722831) (lf 125356540198966) (lf 13892722831) (lf 13892722831)) (lf 4094042157) (lf 1794243) (lf 16711884985)) (node (lf 1237015) (lf 1387137825643986964) (lf 14430134419) (lf 3277083)) (node (lf 2214830101) (lf 4094124085) (lf 696349) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 1630279) (lf 15906676909)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 5436465223) (lf 2089087)) (node (lf 118207768879239) (lf 11437260579116744491030) (lf 1540282755446358086) (lf 3408169)) (node (lf 14966841499) (lf 864795044384964764) (lf 17114587351) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 15101075617) (lf 17114325167) (lf 130307497435301)) (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 8486430125394151096454) (lf 1007715)) (node (node (lf 46731190542357) (lf 126459138850916) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 1513254010252525584) (lf 3293443)) (node (lf 101715094462601) (lf 106115288703129) (lf 119311441666201) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 1728707) (lf 1108016365720846534)) (node (node (lf 112709673787525) (lf 116559507521576) (lf 112709673787525) (lf 112709673787525)) (lf 828759099802157192) (lf 7969930299079227113608) (lf 1728691)) (node (lf 99516339658901) (lf 3691405331) (lf 15101206673) (lf 3358995)) (node (lf 10537361555) (lf 12819341499) (lf 6376087579) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 112713432342661) (lf 876643)) (node (node (lf 927837190414786694) (lf 13087801408) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234829) (lf 663629) (lf 1007707)) (node (lf 47830433718279) (lf 846777897163571364) (lf 5704933397) (lf 3178785)) (node (lf 720662262378037388) (lf 4362575917) (lf 69825364451415) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 47833655336967) (lf 1957999)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 6375989319) (lf 1720444884026638398)) (node (lf 118209782145171) (lf 135802102669463) (lf 122610110881991) (lf 3522857)) (node (lf 999887088542466190) (lf 35738356211759) (lf 1013431976446263456) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 35738356162593) (lf 1062975421309026468)) (node (node (lf 110512261243017) (lf 12080930868) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929636) (lf 40136939708425) (lf 811059)) (node (node (lf 46732801187861) (lf 16644882534) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 15101206735) (lf 3449251)) (node (lf 119309428007061) (lf 136901614280857) (lf 123709622493337) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 55530505183301) (lf 1108016365720617126)) (node (node (lf 95118293049477) (lf 105565196386356) (lf 95118293049477) (lf 95118293049477)) (lf 876603) (lf 972891882211803272) (lf 16712130775)) (node (lf 117110136316053) (lf 12148170899) (lf 5704933395) (lf 3375385)) (node (lf 120409073885339) (lf 12819325083) (lf 14698569883) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 6641602578041397330052) (lf 125908377247941) (lf 1925347)) (node (node (lf 82209907429036952849072136) (lf 125357211287616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 7315496973) (lf 8255135803)) (node (lf 10256632912558071889926) (lf 846777897163456660) (lf 119311307415701) (lf 3227941)) (node (lf 846764701413179532) (lf 106115557187765) (lf 123710025195735) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 117657945423896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 118211393167559) (lf 17114718439)) (node (node (lf 10403111059) (lf 16644636744) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 14027448519) (lf 2089185)) (node (lf 118209782145159) (lf 9076626847213796245654) (lf 9076798002144061571222) (lf 3260715)) (node (lf 999903581216882830) (lf 69823216672815) (lf 15504023779) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 417827) (lf 1441187618913386528) (lf 61029942616103)) (node (node (lf 7379454317793767399558) (lf 1835043) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 92919941079177) (lf 12101532530700077023240) (lf 2023651)) (node (node (lf 83418980840616371454885892) (lf 17047683198) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686289) (lf 14027432137) (lf 3383707)) (node (lf 7969714099905612644488) (lf 9150449853405433594024) (lf 136904298930377) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 88255274378863047984037892) (lf 55530236715013) (lf 57731273269289)) (node (node (lf 918828892453707908) (lf 16644472884) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532079) (lf 1679555) (lf 17114783927)) (node (lf 117110136283269) (lf 1482805) (lf 14430150867) (lf 3490073)) (node (lf 981886983818403986) (lf 9224227824150620029082) (lf 6107602973) (lf 3211591))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 7822338331541218279556) (lf 7315693613)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992653) (lf 13758931085) (lf 1007725)) (node (lf 10268893319) (lf 1396149973036711974) (lf 117112082825364) (lf 3227943)) (node (lf 14966595727) (lf 103915996946589) (lf 15101321431) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 16644243480) (lf 92919001325703) (lf 92919001325703)) (lf 100617059360903) (lf 118210990497927) (lf 9372022478413690945710)) (node (node (lf 1220629) (lf 15034138710) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 14966972615) (lf 1843393)) (node (lf 18143619751945) (lf 101717107974313) (lf 123709622509781) (lf 3178801)) (node (lf 35736342700049) (lf 12953575607) (lf 57731139264549) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xde2490c46d0acd 0xd5a1b8c3710d46 0x93e09c824f07be 0xd5a1bcc33306e9) (w 0x1bb2491c1390492 0x14cc2b449258d9a 0xb6416d81cc924f 0x1a4634886ec9253)) (q (w 0x15b2405c84b1015 0x24ae39b871f0fda 0x4541a2492d830a 0x215c3f6492f864e) (w 0x15b4499c7c71263 0x24d6236863f093a 0x1cdc49bc8570f25 0x24ee42588489273))) (q (q (w 0x18c249ec4df03a9 0x60249fc6a30d5a 0x24c439b494182a2 0xd824a2c5691287) (w 0x216c3cd86ed0d26 0x1fc43fa87170e36 0x219418888b28e2f 0x132238dc07900fe)) (q (w 0x15a24a3c5e10bb2 0x1a9c2ad49498d32 0x253619383609297 0xd424a7c85710a9) (w 0x7324a8c3550546 0x15ea4a9c1af024e 0x11dc2bac5750d42 0x114c2ae457b8bb6)))) (q (q (q (w 0x4341a24955827e 0x256634c83cb12af 0x256e19d8339037d 0x188a4aec20b0349) (w 0x168c478495f8be6 0x168447b49618b4a 0x21e24b1c9611216 0x258c43f88730b3e)) (q (w 0x1d36425874c92cb 0x1f824b3c1370ab5 0x23724b4c7ed10ae 0x1eaa107c90b041e) (w 0x21143ea496b9096 0x25a64b4855292db 0x20e638f88390d35 0x25be1c983971165))) (q (q (w 0x1e2a4b8c20b033d 0x20dc3f9478b9082 0x24dc3c349739036 0x25de42587e292eb) (w 0x1e224bcc71f0f0d 0x11f42bc497b92d6 0x1f9642087e492fb 0x22fa4bfc44b0ab1)) (q (w 0x22b64b788ad0736 0x1bb24b7c47f0ae9 0x9f402e498187e2 0x261642b87a89307) (w 0x55a3a2c8450e89 0x24dc3d441578e6a 0x261e10181ec8e6b 0x26263d6878b0691))))) (q (q (q (q (w 0x262e44281371115 0x15824c6c6a306a1 0x80c0f7498f8896 0x1e4e3c9835e9323) (w 0x1b224c9c327068d 0x4dc47e49958d72 0x1ffc3ed4997917e 0x266615c84bb0ef2)) (q (w 0x4ac4cdc33706a1 0x267e23f8016933b 0x1dea4d0c24306ad 0x156a3bdc2b90e26) (w 0x9e41b849a38a7e 0x269e34b860a934b 0x262c09781311171 0x12cc26c84b49173))) (q (q (w 0x26a616982c09317 0x5a4d5c84b0f11 0x2332476c8ab11da 0x1e3a4d6c3870736) (w 0xd1c4d7c7e91002 0x26ce19389b18aa6 0x26d640788370fcd 0x15e24dbc60b0aa6)) (q (w 0xcec00b49b988fe 0x26f613983709377 0x2152202c4050581 0x26fe20e8985930a) (w 0x267a3f4c8010fd1 0x894155499f885a 0x175c4b749c18446 0x2716109819e9387)))) (q (q (q (w 0x20524e3c5df0ae9 0x272e40489c990ae 0x273635086af06ed 0x7b24e7c9cb0c4d) (w 0x1a642a949d181e2 0x1de63bc82b893a7 0xdda4eac27d0559 0x9ec36184811376)) (q (w 0x15240da85ba9377 0x275e18e82ae836b 0x106a4ecc6c506ed 0x1e2c42649db8e6a) (w 0x21324eec3450f17 0x24c0cf49df9082 0x278e32d868c93c3 0x2796435838310d9))) (q (q (w 0x27941c583971169 0x27961f8835e916b 0xd7a4f3c7a90835 0x21224edc3f113b6) (w 0x4b40d3496b92d6 0x1da442087ac93d3 0x16d62da85e893d7 0x1ac22f4c4510c29)) (q (w 0x147c25b49ed8db6 0x20ba4f8c44b13df 0x27ce33a84bb12da 0x1b244fac6fd0739) (w 0x21043f849f78d6a 0x159c4fcc85b0fe3 0x1f2e42087ca93f7 0x1e5e42d88410f2d)))))) (q (q (q (q (q (w 0x1dd44fec83f0e11 0x21043b449ff8006 0xc4fe87d68ed3 0xc9c1a149fd8976) (w 0x212642486e49403 0xd4a501c83f0fad 0x212c3e44a058666 0x21c15747e38fc6)) (q (w 0x28261f8841c940f 0x182a505c32706bd 0xedc2084a0d8466 0x1c42507c1f503de) (w 0xcdc07e47118e26 0x284634482ae8e27 0x284e1ca824b0c26 0xd4420182d90581))) (q (q (w 0x2856199837906a6 0x1fd250bc3390d61 0x286e3cd8a199002 0x266a50ec089096d) (w 0x8cc14b499b824e 0x288619c82c0943f 0x154a511c3f11415 0x10ec4684a258d2a)) (q (w 0x199430848d791ae 0x28a62998566944f 0xd14515c97b0835 0x28be4b586e4945b) (w 0xd8a518c3cd083e 0x1c544244a339436 0x1f3e40087ce8e2b 0x1c743a0476d8eda)))) (q (q (q (w 0x21262f185768e83 0xa442c10f1109 0x1e4a384c70b0e12 0xffc1ba470b8e3e) (w 0x1e4e320849c8e3f 0x27b251ac1b103e1 0x1d43c94a378a8a 0x28e63bd88348f27)) (q (w 0x8941408a2106e9 0x28f6199834e9477 0x1e723b7c71d0edd 0x9dc160479d8e3a) (w 0x290637e88b6947f 0x264a461c6fd1185 0x1c743c84993822a 0x1e464ff82b88e3b))) (q (q (w 0x28f24ffc7c90931 0xe0c5024a4384a2 0x1dd63ba82b8948b 0x181a523c69706bd) (w 0x1d424e4a498d1e 0x29360fc81869497 0xb023ebc7d70975 0xf641604a4f87ae)) (q (w 0x236c4438a5187be 0x294e0d985ba91b7 0x1e263c4884b0e71 0xd4252ac80b0f91) (w 0xb404e4a57806a 0x296e16c835094b3 0x1f3252ec115068d 0x297e39e87cd906e))))) (q (q (q (q (w 0xb92442c1151109 0x1f8c2a942e58162 0x29861c18a3c8fc7 0xde2531c7ad0839) (w 0x1a4c3764a658706 0x24e649c818494cf 0x154c534c9770e71 0x1c14381800294d7)) (q (w 0x1c160d781f08e07 0x1daa536c9310f0d 0x29be39e876b906e 0x2504538c9430ad5) (w 0x15aa539c53302a2 0x1c7452e4a759466 0x29de0a6818494bb 0x1cea53cc1b30991))) (q (q (w 0x29ee3d6873b9082 0xfb451c4a7d8302 0x1ba437682f50cea 0x29fe07f855a9473) (w 0x1852540c5990d91 0x1a642b54a8388ba 0x2a1e2c189a2950b 0xa62544c111030d)) (q (w 0x742545c2330c82 0x2c40704a8d835e 0x1d0e4218742951f 0x6124f1c30713c5) (w 0xc7c0704a9194be 0x2a5622e85609527 0x4a454bc1af01f9 0x2a6e42b87c69533)))) (q (q (q (w 0x1b2254ec08501b9 0x16943644a9f8b3a 0x2a8e42b87649543 0xd0a552c1b303a1) (w 0xe6c54f4a2b9456 0x2aa629f8576954f 0xeee1de83bb0d61 0x1ff21dec39b1541)) (q (w 0xf824b6c4bb12da 0xbf406743b38766 0x2ab604b81a69557 0x107a557c1470ad5) (w 0x286c2b54ab18622 0x1b22559c3671437 0xf6c5274ab5872e 0x2ade16c83e4949f))) (q (q (w 0xf8e1f182bd07cd 0xd921f3c9750689 0x29e239ac41d0e6a 0x251c0fa81f10a06) (w 0x177c2f74947885a 0x185426e861292eb 0x2ae62d18ab494f3 0x15823b6c76d0939)) (q (w 0x13dc2f74abb8866 0x2afe37d890c957b 0x157253eca7d083d 0x7ec20f4ac18a7e) (w 0x215c4044ac387a2 0x2b1e3798abe958b 0x100c0b581b903ed 0xe2c0b083749593))))))) (q (q (q (q (q (q (w 0x2b362c186c89597 0x2b3e24184790b4d 0x188a568c0750535 0x38a569c56b0d2a) (w 0x210442d4ad5818a 0x1ad42fb863495af 0x1b944ef880c95b3 0x2b6e2ed857293bf)) (q (w 0x295e1998a5714c1 0x2b762a285d70ae5 0x1b140b785470af1 0x2b860b788ec95bf) (w 0xdda571caa30fd9 0x1272572c05900b6 0x19cc4cc4a5594aa 0x1a543134ae78ce2))) (q (q (w 0x2bae29484b695d3 0x18c2499c9330939 0x13c0d24aed8bee 0x69c016835295df) (w 0x20743134af18266 0x2acc3fa86971002 0x210440647f58ad6 0x20764da8606901b)) (q (w 0x206242ac97910a9 0x20dc40d497995ae 0x26d655188149037 0x682407c837101d) (w 0x1b22551c1a50056 0xebc55b4ab38d6a 0x18d255bc35306a2 0xdca56bc25d08ce)))) (q (q (q (w 0x2ba42b54af38502 0x2bd60d883be95d3 0x2bde35f840106e5 0xd5a57cc57f1551) (w 0x1fb257dc02b005a 0x10ec2b5860b158a 0x26a23f6c5f308da 0x171c44949a985f2)) (q (w 0x18d257ec12f158b 0x1ab41a74aff80a2 0x2c0e35683529603 0xa582c4e1017d) (w 0x175c2ba47118e22 0x17dc3608634960f 0x2c2e14283769613 0x7d2586c46d0fe9))) (q (q (w 0x30c0714b0f818a 0x101620584049623 0xd4a589c2bf07c9 0xbec1bb4b1584aa) (w 0x189258bc33306f2 0x1b0c1bc4b198be6 0x2c7624084b49637 0x247a52dca5b06a5)) (q (w 0xed43584b1f8dee 0x1ece3da87b29643 0x10241b882fd03e9 0x2c8e20283788f6b) (w 0x75a592c52f01c9 0x17cc3134b278062 0x2c5c50a4b2988da 0x2c8e35f8b22942b))))) (q (q (q (q (w 0x100620086bf06f1 0x12d2595c0c70a0d 0x14c06d4b2d8a52 0x2a6c24e4b2f809e) (w 0x2ca421d8815902a 0x3400281429537 0x2cc602b83728287 0x184240cc8411031)) (q (w 0x18ba420c665089a 0xbc2ae4b338bee 0x2cde36686ea966b 0x1ee259cc4811659) (w 0x111e22384bb1406 0x962352c6a50c2d 0x2aaa501c03105b6 0x88c5014aab80a6))) (q (q (w 0x196632c86dc9407 0x124232ac6550cfd 0x10b42454491885a 0x123e216848e8917) (w 0x12322fcc4310bf1 0x10bc2a5448d885a 0x119621584648a97 0x118222fc42b08bd)) (q (w 0x10ac23144618856 0x15ee2c3857a88c7 0xa2a143c225050d 0x894144428b844a) (w 0x194e329866c8513 0x95a12cc22304b1 0x88c12d42578446 0x19b635c8a6484b7)))) (q (q (q (w 0x100233fc6b71599 0x88c4d4440186fa 0x198e32586628dbb 0x9ba138c21d04e1) (w 0x87c198421d843a 0x9be2118448843f 0x8ea198c42508e9 0x108c222423b8436)) (q (w 0x11263268674888b 0x8fa23ac64f0be9 0x86c120423f8436 0x86e10d823c8483) (w 0x236a11ec08313a9 0xe0c52b45f59132 0x236e35c8aca8ceb 0x26524d4c63b1651))) (q (q (w 0x1b0c51d49958712 0x251e10389469477 0x2b9a4ddc42d1375 0x1c3c0014a578c9a) (w 0x1c1e38380028e1f 0x9a001c70d0005 0x1cbc07640278e32 0x1c363b882b881db)) (q (w 0xae238cc7730571 0x1df416842b98eee 0x87e3c2821e85a3 0xeb2397c79f0759) (w 0x1e8c1d647718f42 0x1dce3e984ba875b 0x12ea3bbc7d50975 0x1f6c25d477d8fb2)))))) (q (q (q (q (q (w 0x12ee3ee84ba8f0b 0x11d23cfc80508e9 0x201c23a47a19006 0x1e8e41d869a88eb) (w 0x3b234dc83d0d35 0x215c39740ed90ae 0x1dc642587708e5f 0x1cb23d1c84b0f45)) (q (w 0x20dc168472d906e 0x1cfe400873e85a3 0x20b2013c801004d 0x210c38647d39086) (w 0x1dce42187728e1b 0x1c62383c8450e0d 0x21143bb4719908a 0x1e8642287a08eef))) (q (q (w 0x1d5a390c83f0e41 0x20fc3af4757907e 0x1ee641f87b88ebf 0x208a3e0c83f0f81) (w 0x20fc3cf47d5907e 0xe41880028f3f 0x1df215cc8310571 0x1ffc392477d9062)) (q (w 0x1ca63ff87288e4b 0x1eea3a4c7ff0e91 0x1ffc3e147bb8ffe 0x1c3e3ff870e8f87) (w 0x1d6a3c2c7ff0f09 0x1e9c3a5475b8f4e 0x1d8e3d387628e97 0x5a261c4c3002d)))) (q (q (q (w 0x10ac00b442f885e 0x10b621680168857 0x5a218c431002d 0x131c00b44bf897e) (w 0x1e9e4738016898f 0x5a3ecc8e1002d 0x23a400b47db919e 0x1ffe43880168fbb)) (q (w 0x5a400c8e5002d 0x5426440179112 0x200e44d84c8802b 0x1322005c00b0991) (w 0x229c40140118022 0x17e611485f88993 0x11d2218c2290861 0x8843d044758442))) (q (q (w 0x886110879e8f43 0x1f623cfc8a30f4d 0x22643ed47a7913a 0x1f6e45287dc8fb3) (w 0x20023eec8690ffd 0x220c00b47ff9142 0x200651d8370802f 0x1f623f6c63b0fd9)) (q (w 0xd0a401c16502b6 0x2ce2402c233134e 0xca43c848078102 0xd1411888238656) (w 0x114425b482d8692 0x296c01682589063 0x202c402483786a6 0x5447648059356))))) (q (q (q (q (w 0x20ee48e800b0022 0x20f62948455096d 0x20fe0b2815b11d9 0x9ec421c6c30c69) (w 0x212e3ce8360908b 0x2adc1b9485790c2 0xaac169825a90d3 0xd42438c27d047a)) (q (w 0x1aa436c8a5b07ca 0xb2426989988db3 0x220e304860b0c96 0x2226199824906a5) (w 0x249a44dc5430855 0xd41a7489d8e2e 0x229e3db84449147 0x233e1ab8a0303ad))) (q (q (w 0x238629b853513f9 0x26ac4bb89d30689 0x984133879091cb 0x239e0a4870884c3) (w 0x61a075c0eb0351 0x99458c48e98216 0x274e1968790934f 0xcdc2a3816d01f9)) (q (w 0xd82501c127035e 0x29960a48a3b865e 0xccc1be81750e3d 0xd8238fc8cd0d8a) (w 0xc3994acb8d32 0x2b3626f80be8e67 0x156a573c2650c4d 0x4fc2ad4b29827a)))) (q (q (q (w 0x1d421d84a09673 0x2cf613183629677 0x2cfe055808901c9 0x239a588c07d1621) (w 0x5cc4b748e7829a 0x192c32886e492df 0x137c01984609683 0x2d0e09e81d70abe)) (q (w 0x15d24dcc1731371 0x2c444764b458bca 0x5cc4764b11967e 0x5dc5704b4782da) (w 0xbac17686ea95c3 0xc54386877e9693 0x1dfe3b987de862b 0x189a3efc64f0c11))) (q (q (w 0xba41b24b4b8d2e 0x180441c4b4d85d6 0x47e399811e969f 0x2c62399c0470c4d) (w 0x61a5a8c2ed05d2 0x188a5a9c0690226 0x1143994b5589e6 0x2d5e2f986068e67)) (q (w 0x2d66362817506f5 0x2d6e328864d0dd1 0x157a5aec4d50c0d 0x1d424f4b5f8a7e) (w 0x1f7e32587de96c3 0x2d3a5b1c3ed0835 0x29243724b4f8dbe 0x2d96074811e9493)))))))) (q (q (q (q (q (q (q (w 0x61a5b3c0390855 0x18453b4b6980ea 0x2dae010829894ef 0x2db611a80690539) (w 0x2dbe29f858112f9 0xa6a5b8c73f0301 0x1bb25b9c73d0ed6 0x88c5b34b7587d2)) (q (w 0x192c327860696cf 0x2de636a86ea96ef 0x2dee063851b01c1 0x146c33c84830a0d) (w 0x198a5bec5e5018e 0x11225bfc7851052 0xf145b14b81906a 0xc24186877896c7))) (q (q (w 0x19ec14086309707 0x1ea44a786ec970b 0x2c461028b10970f 0xa6a1fcc7a507f1) (w 0x224a3d2c41d13d6 0x1ecc20d49eb87a2 0x2e2e29f857c9713 0xa625c3cb870835)) (q (w 0x106a5c6c37b04ba 0x61a5c7c73b0f5a 0x26d414d4b9194f6 0x2e5621f849c9727) (w 0x189a49cc93906c9 0x17cc31e89a709e2 0x77406f4b9784ca 0x147c41d41dd81ca)))) (q (q (q (w 0x4ac2ad4b998a26 0x2e7633d86369737 0x10725cfcb8f0309 0x29bc14c4ba19722) (w 0x2e8e005846094df 0xd7c5d2c79d103d 0x2ea6517841a974f 0x612385c70b0ec9)) (q (w 0x160c2ac4a6f94de 0x2e4c3134bab8a7e 0x2e4e31e85f304ca 0xd3a378c5010de1) (w 0xd4a5d6c2270446 0x1aac31a4baf8d52 0xc640704bb18afa 0x1ea449b83609767))) (q (q (w 0x2ede095842c976b 0x12da5dcc53f12a9 0x107a5ddc521089e 0x17942b9496b92d6) (w 0x1f425a4bbd88ee 0x262c23284b2977f 0x18bc17f82869783 0x1cec5314bc38c6a)) (q (w 0x2eee0448bba94c7 0x2f1603e852d0969 0x12b22fcc6570bf1 0x12b232bc4b5005e) (w 0x24dc1b24bc788ca 0x2f2e095855c9793 0xd425e6c2650f49 0x5dc2ba48a39146))))) (q (q (q (q (w 0x151c2174bcf88fe 0x2f4e36686e897a3 0x3825eac0b303ad 0x2bca5ebc319018a) (w 0x29441a84af38812 0x30c06d4bd9827a 0x2f7621b8b5c97b7 0x1c3c473826d06c5)) (q (w 0x188a5efc7790eea 0x3825f0c4eb09ce 0x107a5f1c0e30052 0x9cc1b94be5861e) (w 0x2fa63738ac697cf 0x2fa5f5c3cd0dc9 0xa607080e30052 0x33a05fc12f06a1))) (q (q (w 0x2fb60f881ef0602 0x21625f7c4c50bb2 0x4cc0d34bf18f46 0x1b0c5854bf3811a) (w 0x2fd632d86189617 0x186257fc04f15fd 0x18b41444bf78cca 0x15e217fc05b05fe)) (q (w 0x10ba5fcc169139a 0x13fc2474bfb8102 0x151c2bc8bfd8aee 0x57c0d24bff8d6e) (w 0x300e03c82091803 0x30160d0804d034d 0x1852603c1630341 0x15042af4c099606)))) (q (q (q (w 0x199c12886129817 0x303e20488da981b 0x1842608c5f70c25 0xbdc06d4c138bee) (w 0x14fc2bc4c15818a 0x30661428ad8982f 0xccc35c8b310cd9 0x306e12e83709663)) (q (w 0x30762b689730c45 0x12b260fc9730c4d 0x1562610c58d08fa 0x16343644c238a7e) (w 0x309e21d89b6984b 0x268a614c5f30c76 0x27245694c2b8afe 0x1f2c42d4ad39262))) (q (q (w 0x25e43754c2d8942 0x207640e855292f3 0x2c52521c3df1485 0x5dc60b4c2f8272) (w 0x299413589d29863 0x15aa4e9c36506c2 0x17dc3584c3382a2 0x30de1938344986b)) (q (w 0x1e8a5b8cb710f1d 0xdc2ad4c398d9a 0x22c4f44c3b8ab2 0x30f637d88e293d3) (w 0x259a61fc9af0689 0x114c2b049678b2e 0x23441e4c418276 0x311623c862e9887)))))) (q (q (q (q (q (w 0xd5a623c0cd03e9 0x2af2624c3930496 0x145c2f74abd8bb6 0x13f627e81f49897) (w 0x95a626c6c10af1 0x1b044be4c4f85ba 0x314622e855e92fb 0x311a629c4510ab9)) (q (w 0x11f42594c478bc2 0x2f1e32b8bc698ab 0x15e262bc71d1025 0x15da62cc57709fe) (w 0x278262dc6b70b06 0xe5c1a849e18412 0x20e43c3834498bb 0x31863d1879498bf))) (q (q (w 0x1a32631c3230559 0x2ed420d4c658cf6 0x31a6188841c98cf 0x2602635c47d1315) (w 0x1bec4754c6d8d9a 0x31c619387a298df 0x15da639c5090bdd 0x15d263ac57300b2)) (q (w 0x31d2242c173090a 0x31de35b853f0b06 0x4263cc3230551 0x15e42ba84f90a8a) (w 0x1adc2c684b51316 0x18522bcc04f00ae 0x1c40c24c7b88be 0x31fe28984b698fb)))) (q (q (q (w 0x7ec20d4c8188ca 0x177c4b74c8387a2 0x122413e8b08990b 0x322629185ee990f) (w 0x17ba645c15f0339 0x11342574c8d8a3a 0x270c008451d8a3a 0x150c2ad49c38af6)) (q (w 0x11fc28e89c2991f 0x314a28ec08102ce 0x17dc30a49c38a86 0x324e2f085ee9923) (w 0xd8261fcc3f0aa5 0x26ac1a14c9587e2 0x15e431a4c978456 0x15e623e86b71786))) (q (q (w 0xd4a41bc097106d 0x2cc0724c998aae 0x29a40c14c9b8a4e 0x31be63788e2993b) (w 0x268a64fc081033d 0x308a650c1370b0a 0x15144244c2388a2 0x328e1c586c89093)) (q (w 0x1842652c5450aed 0x1aac627c615189e 0x32a613d82aa994f 0x6924e1c1251385) (w 0x682655c1650102 0x199c30c4cad8426 0x32c6362837a995f 0x1e8a659c6810c21))))) (q (q (q (q (w 0x9ec1bb4cb58682 0x32e609b8352996f 0x68a65dc20b0341 0x2fe265ec02f006e) (w 0x2fe6362804f00a2 0x32fe35c838b153d 0x17ba554c6c51551 0x1ae46514cc18b9a)) (q (w 0x184a662c5a51987 0x48c1a94cc78d02 0x25c0d24cc98496 0x20de41b81a29997) (w 0x9c2666c2130339 0xb6c12b4ccf8ebe 0x334e333861299a3 0x335635f840d06f5))) (q (q (w 0x281266bc37f06a1 0x185266cc37f0496 0x25241b14cdb8aae 0x15dc2448bd099bb) (w 0x260a5e8c6c10aea 0x73a4c1c4890186 0x16446514cdf8166 0xcd41a74ca38d8a)) (q (w 0xc5c1564ce18496 0x1ad45504ce384ee 0x339e35d862e99cb 0x26a423682910939) (w 0x13542d684ba99d3 0x2dbe3608b6e99d7 0x266250bc6c3142d 0x95a676c3f507ee)))) (q (q (q (w 0x184416c8cef8072 0xabc17b82aa99e3 0x33d62fb884499e7 0x1c4228ac5151655) (w 0x1c4a67bc1090232 0xb0267cc5430256 0x5841b84cfb875e 0x33fe555838519fb)) (q (w 0xaa2411c8230689 0x340604382450636 0x6023f6c5330fd9 0xff45f34b8f971e) (w 0x1bc1888ba09a07 0x2ee62c08bb89743 0xaaa682c43b0c15 0xdc2683c2490056))) (q (q (w 0x342e1398d098812 0x2bb261cc5331871 0x1b0c5794aed8502 0x14bc10b80e295e7) (w 0x343e03781869a1b 0x117a688c6af06a5 0x28cc2b44d1384aa 0x260e03d89829467)) (q (w 0x34561f887970dd5 0x32e268bc4dd08bd 0x227a65cca9f0d46 0x198c372489f8df6) (w 0x1854332845e9a33 0x9dc5ce4d1b8c26 0x34760a3857c973b 0x123244fc89f1151))))))) (q (q (q (q (q (q (w 0x672454c6310a02 0x2a7a68fc16500fe 0x16845564d218d6a 0x2aee07f8aba955b) (w 0x2bb2691c097033d 0x14ac59f4aed8d86 0x10a423a4d25842a 0x886214822088eb)) (q (w 0x2cc2214c4290f41 0x14fc62d47a18706 0x316e2c38c849663 0x270a2c0c5811845) (w 0xdfc44449c38b36 0x201e2d088069847 0x31aa642c6b51849 0x1ad461a4c6b8b1a))) (q (q (w 0x30c63628c30986b 0x260a621c5a11885 0x85466f498382e6 0x33ae3258cea99bf) (w 0x32e2664c3931991 0xe1c68f4cb9872e 0x2ffe0068bfe9a3f 0x21c228ec58f0a39)) (q (w 0x190459d458f800a 0x2cee0ff8ba090e3 0x27e04f80050141 0x286319869f0c6d) (w 0x269a319c3371991 0x150c5cd46378c7a 0x163e041858e934f 0x2e6e25980371781)))) (q (q (q (w 0x2e86459809510c9 0x3326459808311d9 0x2832693c4df03a5 0x32d42a94a0d8be6) (w 0x3a439987909a53 0xd1c1a182eb0752 0x1c745058363052e 0x994193879d0ede)) (q (w 0xb1c1a14791913e 0x1dbc38e8791052e 0xa5a163c265064e 0x18f45a882f50e16) (w 0x1c3a385c63704ca 0xd8c011873301d2 0x202c49b83470c16 0xc9c3b387651356))) (q (q (w 0x18f411985f318de 0xd1a3c8c89f04ca 0xc9c38e82c70036 0x14dc34d42c798de) (w 0x134c38784450d9e 0x1824441801f092e 0x10c16388130c16 0x1eec3c88299052e)) (q (w 0x189c5cb8c6f0ef2 0x1c2c2f982650c7a 0x18dc3268233064e 0x14f434d4537913e) (w 0x238434d453d8dae 0x1f5c3dc86d1088a 0x229a222c89f09a6 0x14f434d87030a6a))))) (q (q (q (q (w 0xb2429b84450dae 0x182c304849709a6 0x2e5c63782c71026 0x10c14b86370c9a) (w 0x99431e86270532 0xa62163c89f0be6 0xd22222c26700c2 0x24c466e4535935e)) (q (w 0x250c619453d926e 0x14ec0a5856a8c6f 0x315c30546d788da 0x250c493470b868e) (w 0xd7a3ddc1810f23 0x18921d5c3a90756 0x11b43114883948e 0x60a4d7c5f3114f))) (q (q (w 0xe4c05f4a4782a2 0xe4e0a58568817f 0x2d4603f82790555 0x159c0a5847113f9) (w 0x17524fec89f124e 0x15aa2eac7770ffa 0x4fc5db47fd88da 0x7dc10181be972f)) (q (w 0x16f425d41bf83ea 0x1c0c398811a976f 0xb14120411b913e 0x57409181a08483) (w 0x57c0ac87fe82bb 0x34ae357855a99bb 0x5440a981550235 0x335e1998cd69a5b)))) (q (q (q (w 0x10625f2c1ff17c9 0x2ed61f88327176a 0x74418082df19f5 0x33ee0f88991039e) (w 0x34be02680510ae9 0x34c636985cf0dd1 0x26623e2c7c50661 0x34ce44f85cf0ba2)) (q (w 0x2a69ac7b30831 0x157a69bc5250a32 0x227c51c4d398d56 0x295e44f8a569473) (w 0x982416c89f1059 0x227c3814261913e 0xe44f80028e07 0x2382383c89f0e0d))) (q (q (w 0x227c38848e1913e 0x1c2644f87088e23 0x1de2387c89f0e1d 0x227c3bd4779913e) (w 0x1dd644f87748ef7 0x1c62386c89f0e19 0x227c15c4719913e 0x266644f89988573)) (q (w 0xc525c1c89f1705 0x227c08f4315913e 0x2d9644f8b64823f 0x2f7a473c89f11cd) (w 0x227c4e94bdf913e 0x33b644f8cec93a7 0x33da411c89f1045 0x1614480489f913e)))))) (q (q (q (q (q (w 0x167443b4cf790fe 0xab243bccf70b06 0x21d267bc07f04f2 0x23b247cc8f90b22) (w 0x12ca69dc121025a 0x1d8410e4d3d88a6 0x1c3c3bc4d3f8e1e 0x21de43b88f89a83)) (q (w 0x23e62fb827b0c61 0x2dbc23e836d0141 0x25c1574d43990a 0x351e32a868c9a8b) (w 0x1a325c4cb8910c1 0x1d6216ec2dd05a6 0x6923acc23f0e1e 0x27a441f88ed00fe))) (q (q (w 0x309e2f98c269a93 0x246635986b51231 0x5400580110ffd 0x1c4425d4d4b9212) (w 0x1b140b785769a9b 0x76c0eb4d4f8a8e 0x8cc1a341db83aa 0xab401682a69aa3)) (q (w 0xb8c17081d69aa7 0x28fe1128a3e9aab 0x29543034d578142 0x35661c08b168c0f) (w 0x34be0b38d2f033d 0x172a554c1691551 0x1d626adc7730ff2 0x1d661a183450042)))) (q (q (q (w 0x55a6aec2530c31 0xae41fc41578e0e 0xfe61bf8a3c8573 0x1b0413e84890c69) (w 0x357e1768448947b 0xdc41ba82731441 0x2c52510c3890d72 0x35326b0c1330702)) (q (w 0x1b0c65b4d63886a 0x4d42cd8560996f 0x4fc2af4d6588a6 0xc9c0a883609acf) (w 0x18e612e86389ad3 0x123247cc6c311f1 0x8cc14e4d6b80a2 0x18c402d862e9adb))) (q (q (w 0x1f5c3e083309adf 0x35ce17884489ae3 0x35d60d280ef034d 0x60a6bbc2651415) (w 0x1d040c14d79822a 0x35f635b8c249af7 0xd0c1fa82cd0a6d 0x24dc4d583271aee)) (q (w 0x202c30487651392 0x18f42f982330ece 0x14f229bc297059b 0x1c443e2453d82a2) (w 0x2e063bd8b808f8b 0x30ca6bfc22b0c25 0x18426c0c3630d32 0x6726c1c61319de))))) (q (q (q (q (w 0x15c5774d85825a 0x242637d890895df 0x283e02c8055141d 0x361e01b80f10859) (w 0x46c2df85c50fad 0x2b2c61945bf8e12 0x36260b0895c8b8b 0x74267ec38719f9)) (q (w 0xf243bd41e783ce 0x1a444904d8b8786 0x10626c6c931129e 0x227c675497b92f6) (w 0xd14372826d0ce2 0x24ec50586eb1302 0x1eac49b894f1356 0xfc419384190f52))) (q (q (w 0x14da6c7c3cd0d9a 0x14de31e82650466 0x3646194832b04c1 0x2ba6239815515d1) (w 0x27245a5cb4b06bd 0x1a8c1a74d938f3a 0x365e03a829c9b2b 0x1ff26ccc10902ad)) (q (w 0x8ac1a44d9b9262 0x367e08a88e49b3b 0x215a6d0cb91083d 0x31b438bc7171292) (w 0x106242bc3f102a2 0x8cc1a14da38782 0x2f361f88bcc9b4b 0x123a6d3c9850831)))) (q (q (q (w 0x10ec2a94da980aa 0x5260a481809b57 0xd7a6d6c3290685 0x10ec4724daf865a) (w 0x15fc2f74db1822a 0x173c2b34db38bbe 0x20926dac46d0a72 0x188414c470d8e1a)) (q (w 0x36e63878b829b6f 0x8be117830d0539 0x139c287c77f0a1d 0xcec0b58a988eff) (w 0x110c3054a998a86 0x174425d4dbb846a 0x36fe1f68b789b7b 0x17ba4bac58712e9))) (q (q (w 0x98c3844dc18a56 0x53c3884dc38eea 0xf1c3724dc58296 0x1046c04dc78da2) (w 0x18326c0c1510086 0x1c643ae423b8476 0xfb43bc4dc9843a 0x4ec54a4dcb87e6)) (q (w 0x2cb604b8b2c9b9b 0x36126e7c68f0c49 0x5543844d858116 0x10641478a0a9ba3) (w 0x2ba61368ae8851f 0x189617782f50c49 0x117a6e9c1350345 0xcec54b4dd5805e))))))))) (q (q (q (q (q (q (q (q (w 0x376602a81ee9baf 0x24726edc1190e11 0x53c0c149099212 0x49c3cf491d80c2) (w 0x71420c4ddd8272 0x1c44239856a838b 0x11045ae4ddf9b8a 0xadc10f883896bb)) (q (w 0x11c45aa421f8ca2 0x13c45e942b793fa 0x1da278c5d10ace 0xadc3eb407783fe) (w 0x14cc0018709043e 0x16a2001c9c91262 0x87e25984b10a52 0x9c215bc65f0dc9))) (q (q (w 0x16a614c829d05d2 0x34625aac0490531 0x1b9268cc8250da2 0xfc43754de18da2) (w 0xa64120829a9bc7 0x7c24b84468483 0x16b42b5818309de 0x14cc2a984d1124e)) (q (w 0x8cc1e58348892f 0x17442e184ba9bcb 0x8dc1a44de78b9e 0x10c03b4de98792) (w 0xade1e782b680ef 0x37826f5c3811635 0x11a46a64de1878a 0x333c3ba4ded887a)))) (q (q (q (w 0x37be1428634999f 0x1a743658b7506e9 0xff411282c08d97 0x24241ba837707f6) (w 0xff600d8b6a87f7 0x2dae00d80210539 0xd225bac75d0b51 0x36626f8c22d0792)) (q (w 0x12ea6cccc6f0232 0xb2414e46d38da6 0x55e63781569be7 0x339a6fac0c300b9) (w 0x682673c6770bee 0x16f43eb4df7870a 0xf1c6d64df98b86 0x55e07481569b5b))) (q (q (w 0x11b425d876304e1 0xbcc060427188d2 0x10d42378dec9bf7 0x2d560218b549bdb) (w 0x15ac022803f0531 0xc46684b5596aa 0x134e26986628063 0x1aec2fb86770c61)) (q (w 0x11bc032849c8cef 0x37f6132862899a3 0xb0251dc1531475 0x242440042c19212) (w 0x28564848a149003 0x293a528c90914a1 0x24244a34a4f9212 0x1b7648486dc928f))))) (q (q (q (q (w 0x2c8a202c9090809 0x24240054b239212 0x4648480108017 0x2e8a00ac9090029) (w 0x24245ec4ba39212 0x1476484851c97b3 0x34da2bcc9090af1 0x242467d4d379212)) (q (w 0x28864848a2099f7 0x28fa6abc9091aad 0xe3c43649099212 0xe3e527835706fa) (w 0x1de251fc17106e1 0x443ed43ef87de 0xe3a6ffc00b002a 0x119c2b5438f8492))) (q (q (w 0x13bc27484989c03 0x381604b8aea9c07 0x293a604c24b1811 0x91c6694e0784e6) (w 0x32be1238cae9c13 0xaba01fc03f093d 0x1822705c45f0116 0x103c1604e0d8be6)) (q (w 0x383e055803a881f 0x1062691c5a11a45 0x1d661a18759058a 0x38461e183c90ef1) (w 0x22ea556c2131559 0x2cb2709c879022a 0x11bc2b54b2d8b42 0x89c11183529c2b)))) (q (q (q (w 0x38162d08e049c2f 0x21aa70cc5f30c15 0x219e4428867022e 0x2232435c1551c29) (w 0x2fb2442c2030416 0x92c6484bed835e 0x17d42028be69c2b 0x226435f833307be)) (q (w 0x101452889a08beb 0x16840d144058816 0x170c2ea440b812e 0x5944d248998b5a) (w 0x48409687fe82cb 0xc5c18e82c09343 0x386e12583f8934b 0x387620484030581))) (q (q (w 0x33ea1fcc24307f1 0x16844ae4e1f835e 0x3886221870892bb 0x388e1e482370685) (w 0x389665b86ad1089 0x872713c333196d 0x9e451f4e2985de 0x26f670e89bc9c57)) (q (w 0xfea716c9a50559 0xd5c4c6824302c2 0x1fc6454e2f8666 0x387e0ac8e1e9917) (w 0x872718c5bd13e5 0x168464f4e3385e2 0x358e21e8d62993f 0x38d60b581710ffd)))))) (q (q (q (q (q (w 0x38de08281130e21 0x4c70f4e398aa6 0x38f670e8cfc9c77 0x11224aec09712b9) (w 0x22140ce4e3f85ea 0x38b2720c0ff022e 0x389465b84a90672 0xb2c1a14e2d84f6)) (q (w 0x1bac6af84189c87 0x387451a82c09c8b 0x391e5a48418946b 0x32bc0d78e1d03e1) (w 0x392e10388869c93 0x464726c7091bf1 0x159a727c5530212 0x32dc4524e519266))) (q (q (w 0x11b472848a5844e 0x2ab60978aac9ca3 0x22fc66bca5119ad 0x5843da81a10b46) (w 0x168c5624e538426 0x32ee0b08cba9cab 0x32ea434c33310d1 0x29144554e559caa)) (q (w 0x395244bc223112e 0x2852729c8971ca6 0x22ec35c8e5582c2 0x394e44b8e531216) (w 0x296c5288e1d17cd 0x2f9e19986b906a2 0x395e0b8816b11d9 0x90c4c68e1d06f1)))) (q (q (q (w 0x395c3da8a5106ae 0x26a272cc88917ce 0x22fa72dc7fd12e6 0x81c72c8e5d8df6) (w 0x397e07f88970b9a 0x1b22454c8a90c69 0x43c43f4e618b3e 0x396c3ed4e639126)) (q (w 0x97413d87a70f3e 0x9240a3817102d6 0x291450a88691cc2 0x219c66c8e630d72) (w 0x394c20988971cbe 0x21a629980ff0b9a 0x21e45f3810f1119 0x394c434890b1176))) (q (q (w 0x21a62e680ff112e 0x10141b9827319ad 0x1016199891f0d7e 0x68235fc9730ff9) (w 0x39624b9c2130b46 0x29440f34cd7840e 0x29420f3cb1706f2 0x79c4c68a5b137a)) (q (w 0x81c4448cd71cae 0x79e4858333112e 0x17b40d1488981fe 0x10ec728805f033a) (w 0x389c48b840b11ee 0x3364489853302c2 0x21a44448e631216 0x225c5f3440b81fe))))) (q (q (q (q (w 0x5a434c0ff0bdb 0x2adc2e387a102d6 0x28541998a450492 0x21a420986b9112e) (w 0x43c43c401781fe 0x5c20547a1911a 0x5c45d8e5d002f 0x102e2d386c8802f)) (q (w 0x398c67e8e071c5d 0x83c46e8e5907fe 0x381c3ec420f81fe 0x5c470e816b06e6) (w 0x296c1248a150666 0x83c35c8a4506a2 0x83e19980ff0b9a 0x248c1218e5707f5))) (q (q (w 0xccc1ee8357131a 0x1f6607f88dd158a 0xfa450c885f0dd9 0x1b340a38373124e) (w 0xd445288a1504e6 0x381c1b948698666 0x24942e383e9110e 0x249c50c885f0666)) (q (w 0xd444348a15028e 0xccc10787d90d72 0x22fa107c0ff112e 0xe3a107c20f1482) (w 0x2bdc087883f04e6 0x23744498e630802 0x3fc1ac891f080a 0x17d446f438f8666)))) (q (q (q (w 0x21ba200c1c107ba 0x221c591810f1006 0x340c527440591be 0x296c1248401080a) (w 0xe3c35c8a4506a2 0x22da1c7c0ff0666 0xe3c45f88c10dea 0x3fc44b8017041e)) (q (w 0x387452883f8802f 0x395c1b8820f8812 0x49c09c88ed04f2 0x79e56288ab03ce) (w 0x2944139820f06e5 0x1ffa1c7c6b90666 0xe3c00783f98df6 0x38d21c7c139024e))) (q (q (w 0x1f6c61387a71cc2 0x38743cf837304f6 0x8ac35c853302e2 0x386c5d682430666) (w 0x49c09c838f14c2 0x5e0f380170bda 0x19b41bb8225041d 0x79c35c8333002e)) (q (w 0x83e34280a0802f 0x22321c7ca110c31 0x79c200c5c70df6 0x1bfc4854017802e) (w 0x101672e88ba83cf 0xc5c6a94017802e 0x17d637d85a68bdb 0xab237ac2031a3d))))))) (q (q (q (q (q (q (w 0xc74716879f9ad6 0x1b2418185010582 0x1ab41b8893f108a 0x1e9e35c83770672) (w 0x1f661c4837f117d 0x396c48b4017802e 0xc5c152825d04ee 0x924491808b14a2)) (q (w 0x22ac0ac815f11da 0x21ac71b47db828e 0x25dc6f38a190aa6 0x200e29987950f36) (w 0x21a64d28cc90559 0x22ac14681b101ee 0x225e04a8c629113 0x7ca45bc88903a1))) (q (q (w 0x23b245dc2fd05f6 0x237245fc15902be 0x14bc2f748c18dfe 0xab4026809911bf) (w 0x22ac52883171aa6 0x3fc4db4099840e 0x26f61a783510456 0xc9434b825d0132)) (q (w 0x1734401836106ca 0x1f6c43f85ab10ae 0x23dc21d85c71126 0x51c29985630a9a) (w 0x7fc5cf409987e2 0xc5c156805f1742 0x22ac14683c114a2 0x284669384648fb7)))) (q (q (q (w 0x5e466480590962 0x248c44488b701de 0x51c14685290fb6 0x1534556887f040e) (w 0x23341f885fb0ac6 0xd4445d8a509113 0x5e419b80ef01ee 0x215c2e6888900ae)) (q (w 0x22ac556820710fe 0x31bc46685630132 0x5c48588c1158a 0x3de33d86308133) (w 0x17cc2368a550c15 0x8ac14f80f7122e 0x1aac4a8835314a2 0xcdc0d780fd0d42))) (q (q (w 0x67402f808b11da 0x5e6455812f1916 0x19ec4988e010141 0x1fb430589171012) (w 0x10ec29982a70456 0x26f44558a51062e 0xd94192869704ba 0x54442b880306c2)) (q (w 0x23dc21d817910fe 0x5e610383f10a66 0x1f6c17e82fb03e9 0x21a23edc8ab14a2) (w 0x22ac14681b1035e 0x22260938cc890d3 0x23b45078a11043d 0xcd41a881271992))))) (q (q (q (q (w 0x7bc0f883010822 0x2ab4103828d10d2 0x17ec2b1854d1246 0x17343ed84130dce) (w 0x2ab443f815110ae 0xc0646683f1040e 0x38dc1978e210aa5 0x14cc2f984730f46)) (q (w 0x266c476441192ee 0x15ac208891704fa 0x170c6f38a190fae 0x9741b287950f36) (w 0x17443ed89230602 0x54442b85cd0b9e 0x81c0bc8aad10fe 0xfc43668c6f0a66))) (q (q (w 0x26400b890b119a 0x79c46e4099958a 0x26658f809902f3 0x14cc2a98a691281) (w 0x6bc06488ec8603 0x30ca208c1f103ea 0x26448547db983e 0x21a62f0883a8133)) (q (w 0x382a0ddc1bb17dd 0x294430984dd062e 0x4bc1ab8b031812 0x23da45bc24b155a) (w 0x1fd40ff846d1742 0x2c7a45dc05f1272 0x245c45d894187e2 0xabc153825d1212)))) (q (q (q (w 0x29441ec83df062e 0x23b245dc8ab051a 0xabc1538a0f809e 0xd5c49189a5024e) (w 0x22dc43f88bb19c2 0x125a45bc24b1156 0x1e6c4bb873f1432 0x22dc56248bb8f2a)) (q (w 0x244c46685330a9a 0x22c47648b79216 0x2bf4508cc8b033a 0x54443f820b0c66) (w 0x233448588b7028e 0x5e404c80171226 0x22de192834e8133 0x33ca520c6fb0131))) (q (q (w 0x80c64587ff0116 0xcdc70b835714a2 0x3942527c12f06a6 0x3dc4828e1f0b9a) (w 0x17c14f86a10d56 0x266c0ce871314a2 0x322c3ff8159035e 0x92409785330406)) (q (w 0x290452788f10876 0x2432527c12f1c2e 0x1bf446a4a558de6 0x2bde2e3888c955b) (w 0x2bda468c6fd11a1 0x34b2527ca41149e 0x154c30587fd0042 0x1f1c4bb880b1262)))))) (q (q (q (q (q (w 0x17cc23684990f92 0x22c5094afd8a66 0x18cc6458b030ffe 0x4bc48182030496) (w 0x18ce52780990df6 0xcd417086fd07c9 0x312458183530c26 0x1bec4814b238496)) (q (w 0x223a591cb23173f 0x345c3094be78b8e 0x2ae434f8d1a97df 0x4cc57b854d17ce) (w 0x26452786331646 0x2ae41258be69573 0xd5a319ca4f0c66 0x3202527c12f14a2))) (q (q (w 0x16c2488ab9897a 0x92418b8bc1055a 0x4bc05f835314a2 0xa2a05fc0971382) (w 0xd4c17b8b9b00b6 0x169404b8d450556 0x27061de86b50d46 0x10cc4db85f31209)) (q (w 0x14cc105868b096e 0x3fc5f386b50b4a 0x1641568837034a 0x2f0455c849100b6) (w 0x2fc4e0822b0492 0x1a7c35186b51426 0x18cc1de80970b4a 0x26400b85630a9a)))) (q (q (q (w 0x380c00d85be817f 0x24c43e78a29093a 0x54c0aa88091022 0x11b461387ed0c16) (w 0x16fe21d85330be6 0x102a319c6fb11e1 0x2642b1854d1482 0x11b461949c1817e)) (q (w 0x106416489d29647 0x10f446b803d07e2 0x154c37283dd1bba 0x1e744bb893b111e) (w 0x1fdc3f785c70f66 0x243c36681510ffa 0x23cc463891510f6 0x3fc1e08c6f0a66))) (q (q (w 0x21e4591890490f7 0x154c3f08931118a 0x23c435a85330876 0xd4c07f887b1482) (w 0x1a8c35986b51b2a 0x2fc04c80171382 0x16fe2df887c90f7 0x12ea447ce390975)) (q (w 0x1a5c42548c79c6e 0x30cc02487c49097 0x20243ce893106ca 0x30ca46bc1511026) (w 0x28640c0818300ee 0x393203bc1510e7e 0x24ca479c1050226 0x34fc435846f00c6))))) (q (q (q (q (w 0xc941a88a5105ce 0x14cc401836506c2 0x35ec3fb490f82a2 0x170c2de8002922b) (w 0x53c07481131012 0x17cc3f68c270c16 0x31bc299886d1192 0x243c42b40038876)) (q (w 0x22441ee88d907e2 0x43c0828113131a 0x38cc1b340e981fe 0x12ec67687630dd6) (w 0x11a42e7865f0cba 0x21ac61989270c1a 0x1e74498894f101e 0x1fac3f087e70d2e))) (q (q (w 0x1b340748553136e 0x16fc0a887ed1232 0x88c63785330006 0x1b2421d86b50456) (w 0x21ec04c8017051a 0x15342b18a410b4e 0x240c52088f1017e 0x7ec18040039482)) (q (w 0xdc68b40e9821e 0xd4c1b3c6150c26 0x1b221eec69f0d46 0xc12583dd0bea) (w 0x2fc04c85630a9a 0x11cc13687f48007 0xcb45f88b7887bb 0x2fc43c45bf8daa)))) (q (q (q (w 0x12a45ce460d9482 0x90c160476399c6 0x1f9e1a88357066a 0x1d8c55947f594a2) (w 0xf7447947638d6a 0x54444e85d10a66 0x21b43b1890490db 0x228407f87a10fea)) (q (w 0x8f4240820e8f43 0x248c09387ff04fa 0x22843b18a510fea 0x2542968ad4841f) (w 0xc5c0fc81ff10c6 0x1d8e2e18d32847b 0x2e3c436c3c5079e 0x299211ec2e7047a))) (q (q (w 0x21ee38880770f36 0x26f43f08325169d 0x110c2a989b7103a 0x37e425d872110f6) (w 0x8f452885330b86 0x83c48285f307ba 0x17444508493051a 0x22341f8889d0b9e)) (q (w 0x1e840a885330b8e 0x231455683f11206 0xc05f801718de 0x29543068a410132) (w 0x284a107c0991482 0x92c6048b030956 0x1bec43c423d8d92 0xd4c351823c8c1b)))))))) (q (q (q (q (q (q (q (w 0x294445b423d8496 0xaac12e827506c6 0x49c09c87ff0106 0x54445d85c7111a) (w 0x3fc63788c51142 0x17ec12586fb047a 0xc05f80170c1a 0xe202820f0132)) (q (w 0xfc442b880306c9 0x197c699409982a2 0x10ec6398afc817f 0x158c2a688f70b56) (w 0x154c00e8c9c841f 0x38dc43d8443136e 0x170c6fc84bb0e42 0x14cc0a883dd0be6))) (q (q (w 0x704103820f0926 0x173c2e885cd158a 0x21fc1f88151113a 0x22b41c688dd18de) (w 0xe5400b88cd051a 0x1646ec420f8006 0x20ec05081b3091a 0x81c28b86830a46)) (q (w 0x9743d0c5ef047b 0x3a444982070132 0x153447b85ab0876 0xfc444e85cd0ac6) (w 0x8ea401c87f02a2 0x2f2211dc3cf0dc6 0x391422487a904d2 0x30ca43dc3f10dd6)))) (q (q (q (w 0x1e743f883650092 0x8ec43d886110b6 0x4140898e3711ae 0xfc444e85d10a66) (w 0xcc211dc6cd02a2 0x24c40c18c331b02 0x1fac3f0879d0e82 0x1744299823b0aa6)) (q (w 0x8ee0a883f1113a 0x217c1b28d730dd5 0x110c2a880770f36 0x1d5c3e088330476) (w 0x37e425d87850e42 0x174429986cd0b86 0x5441f8889d0b9e 0x245c401849310fe))) (q (q (w 0xe3446e88cd041e 0xc14688ad072a 0x242c489801718de 0x242a03bc003072a) (w 0x8ee48f820f8dee 0x1de0018077072a 0x17bc1ee823d122d 0x37e412e82070e12)) (q (w 0x54429985d10132 0x44c08285cd158a 0x124c2d5855110fe 0x26658f854d0ac6) (w 0x355c19b83d906a9 0x1294340866711da 0x17dc70a861308aa 0x17bc01e83dd122e))))) (q (q (q (q (w 0x17446fc82070e12 0x2b1412581510a66 0x44c08280ff0b9a 0x23dc58f852910fe) (w 0xe541c688dd0132 0xaa204cc3951216 0x1a2c29186191baa 0x8f62d585ef0d0e)) (q (w 0x7e41808ded14e5 0x158c2a68493047a 0x21945d08c78847b 0x23c44444a5851a) (w 0x119c1e0821f06aa 0xc045398b8f0866 0x8f447b84a503fe 0x54414685630a9a))) (q (q (w 0x16f443f8ac50496 0x29941b0825d064a 0x31bc04c88bb06ca 0xe3446e85fb02a2) (w 0xe5448588cd10fe 0xe3446e89410b9a 0x2661ca890b119a 0x237404c8857163d)) (q (w 0x242c466887f071a 0x298c0c24099872a 0x5c04c8076847b 0xe1468003115a) (w 0x101200bc9331865 0x17c49c40038006 0x2663e6849e80ef 0x1862180c12311d9)))) (q (q (q (w 0x3da252c665089a 0x34a2390c2c11212 0x1ff43f687ef12ee 0x1fb62f9843b0a66) (w 0x1e8c2a983410c15 0x309a1a0c9771016 0xaac25d822b113e 0x1ccc02f8be104ba)) (q (w 0x205c24e84991352 0x1fb423683410f92 0x10ec00185330be6 0x33dc6a988ec9007) (w 0x38f465b831d0676 0x20ce13d88ab02c2 0x1fbc49385cd0f41 0x21fc2d58d9f0f43))) (q (q (w 0x158c2a6827b1066 0x21ac7274833840e 0x1e6c2e889771432 0xfc41b0889d0f2a) (w 0x20cc466887b864e 0x224c1e688eb0a66 0x1bdc48f88f70b8e 0x14044d2879e9067)) (q (w 0x32dc7128339127e 0x8e44d9479f84f6 0x37e425d8709113e 0x28a2444c5bd0b86) (w 0x17442348c6d13f2 0x54c0aa88891123 0x51c3cf88cd1113 0x16f440189171066)))))) (q (q (q (q (q (w 0x158c47b843b0b86 0x1b3445588eb0a66 0x20ce00186f7123e 0xcac2e88ddf19d5) (w 0x1f8411c8b4f124e 0x154c4db881d0fde 0x17cc36685330682 0x23c664481d822a)) (q (w 0x377c23380e7043e 0x23ac14685630ad6 0x18145f5421f90fe 0x1c7449d86058692) (w 0x22de1e687f70fde 0x22dc493821f1b79 0x16f440e84330886 0x153443f81150b86))) (q (q (w 0x1b3400188eb0a66 0x69c01b88be843f 0x25c1058e0512ba 0x235e249821f12c6) (w 0x371446ccdbd13f9 0x170c4db85bd0472 0x1ccc4ae887f022a 0x14cc1a087ef102e)) (q (w 0x247c366800311d6 0x23621a0c1470be6 0x53c6e288b70b7a 0x1104702887f022a) (w 0x235c1a084330886 0x1b3447580030a66 0xdc2164341923e 0x2cb470281a71aea)))) (q (q (q (w 0x124c4b180970416 0x17440218d708e67 0x1fbc0c189270ad6 0x239246bc5330e72) (w 0x235c4d5893b0c0a 0x181608a85c30b7a 0x22ac475873310fe 0x1cce24986cd079a)) (q (w 0x26ec19c89a51aa5 0x233413d8e25196e 0x51c4ae887f02a2 0xd0448b858f0e66) (w 0x244c4558003067e 0x1bdc4898833123e 0x163e299887a8683 0x21fc2d58db10f41))) (q (q (w 0x163c46689ad04f6 0x15343f68917040e 0x224c21d88eb0ac6 0x247c36683cd0b8e) (w 0x2222399c8f70dee 0x391a3d0c43b0a66 0x8e441187ed87e6 0x1fac38e83491bd2)) (q (w 0x154c419c7ab10b2 0x21fc08a814f1b62 0x10ec39987a1135a 0xf34475853311ee) (w 0x1cce37b891f0d9a 0xfc42338a1b06c1 0x21ee4d68b2d064e 0x21ec43f821f0c09))))) (q (q (q (q (w 0xc1e688eb0a66 0x30fa10fc4930d9a 0x348c193843301fe 0x18164d68e050426) (w 0x20ce2a988e51065 0x23c04a8bed0861 0x12b425885eb0106 0x27f42338917108a)) (q (w 0x12ec27285d10ace 0x10cc22188b71b8a 0x170c2de82071066 0x21fc1d08115029e) (w 0x224c10f81470c0a 0x104c19f85330b8e 0x247c36683cd11d6 0xc39985290dee))) (q (q (w 0x69210fc9130682 0x25c10989e9117e 0x60a1a0c8f712c6 0x20cc39c814f00c6) (w 0xe86299843b1b62 0x170c472881d11ad 0x13dc24847338b7a 0x28240ec4b3096e)) (q (w 0x9ec3d348338cde 0x17442388c1c90f7 0x87e37d821e9113 0x235e4558e1f1421) (w 0x5945a882471c39 0x235c090812d11da 0x84c2f588ab02c2 0x35240908cba82cb)))) (q (q (q (w 0x171c449821302ca 0x2fac2198bf482cb 0x235e1e6893b1b3e 0x1ff402f8ca9122d) (w 0x235c39c87ef0306 0x14cc0a38e57049a 0x367446b48d9822a 0xf343fb87ef0e3a)) (q (w 0x367c4ff48d7822a 0x17442f78d630a12 0x1b5c2b3814f0b9a 0x11b446b85098ffa) (w 0x16ac46c879f122e 0x23ac2b1854d11ee 0x16f436683cd1156 0xc2e38893040e))) (q (q (w 0xe3a3cfc53310fe 0xe3e047824d08aa 0xc8c53e81ff10c9 0x12ac4eb48d9860e) (w 0x28d4484ccaf048e 0x1ed610385eb0f6a 0x12b404189bb0921 0x178441d844d15d6)) (q (w 0x395c3da85ef0bb2 0x81c3cf8529071e 0x158c0b285c71126 0x59658f88ab043e) (w 0x1426299846d0a11 0x119c3418cc10acd 0x142448b8cf511f2 0x247c36688d7040e))))))) (q (q (q (q (q (q (w 0xf34475821f0a66 0x21fc2e388930b7a 0x158c2d588f70006 0x1bdc2a68165070e) (w 0x23c12682a88a13 0x51c1b68e5711b2 0x23b23cfc38710fe 0x1c1613c83690e0a)) (q (w 0x1ed618b831d1469 0xaa42558e491991 0x22ac3da828d0e0a 0x32bc1398a348e0b) (w 0x1c1404784550552 0x23b2382c8ab0f6a 0x104451a48d7835e 0x1c1412682471c3a))) (q (q (w 0x104610388ab0bd6 0x113425282a315d5 0x17bc2ec85e11076 0x14a4103879f0822) (w 0x4542e388930a12 0x87c0b2838710fe 0x8820b2c003079a 0x1e8c50c87d70ffa)) (q (w 0x1e6c21a85d10b9e 0xd842c7889d0f2a 0xfc436683270a66 0x14262378d4c8823) (w 0x163e3d9871d0eb1 0x1fac72785bd1ac5 0x5540a988910b1e 0xf3429983f10822)))) (q (q (q (w 0x23dc58f8411864e 0x233447585fb051a 0x2ba444f458f8006 0x28643c2834508ea) (w 0x379c3d185c31036 0x1e6c2e885cf1356 0xd8444e87950f32 0xf3429986cd07e2)) (q (w 0x51c58f8475864e 0xc46688eb0bf6 0xd02382c21f02ca 0x11d40a8887f0c0a) (w 0xf3447585fb0a66 0xc46685c71126 0x87c0b2858f0926 0x1fa424b41658e0a))) (q (q (w 0x1e1c3c789310e7e 0x5960b28b1e843f 0x28821a0c27b1151 0x1bec0b244979c3a) (w 0x163e34f861482cb 0xaba302c1651215 0xd841838795192e 0xc9c1f8808b176a)) (q (w 0x564462890d0ffe 0xf34379816102be 0x5940a3839b0006 0xef447847058c0a) (w 0xe6c2e185bd1006 0x1b3448286b918de 0x2284481890d10f6 0x1b923acc39b0ac6))))) (q (q (q (q (w 0x24ec3d183430c02 0x1e84478479f9356 0xc1c12e82ad012e 0x1e5420c89e506c2) (w 0x1b341f8879f0f56 0x2314481890d064e 0x1d6463783cd0a66 0x18141cd81650006)) (q (w 0x259466547058e0a 0x1bcc382475991e2 0x2dc41a447058c0a 0xabc431822b03fe) (w 0x119c258868b0a5a 0x23c21988b70ad6 0x38d41d088f10e66 0xf34299890d0d9a))) (q (q (w 0xe24001816511c6 0x181437981470c0a 0x1cce4bc8b188743 0xfa470e82c314ae) (w 0xca41bb837504ba 0x24142f98c5f064a 0x158c486887b0d9a 0x1ae445088e3079a)) (q (w 0x14cc1d086f30712 0x59430285bd0b86 0x13bc44c43a18006 0x35a44938c3307e2) (w 0x24bc3c389371262 0x21e41d088c502a2 0x14cc70988e31206 0xc1e68165067e)))) (q (q (q (w 0x2b9421643a18e0a 0x1e7e2b286268e0b 0x58471a838f0b4d 0x26541c485630a9a) (w 0xe3e0b286050742 0x1bd470f8d850ffd 0x1bd645085cd0406 0x1bd4728805f1c81)) (q (w 0x1e8607f85330aa2 0x80c4d087b519ed 0x1bd645085cd0dea 0x10cc1f48caf1441) (w 0x25dc42f85530dda 0x1bd42b387ef1432 0x171c236888d0f42 0x26541c4853312c6))) (q (q (w 0x125a37ac6cd1142 0x241437a85a71212 0x158c2a6890d10f6 0x1bcc45089950712) (w 0x18141d08003071e 0x11d452a438f82ca 0xe842fd8605028e 0xe3c0b288c518de)) (q (w 0x22143ac44758006 0x5ec2e3828d0822 0xc2fd839b14aa 0xd140a8821e8823) (w 0x11d42088e1310f2 0x59419f88c5064e 0xf341d085fb0c0a 0x5961c78c6f0006)))))) (q (q (q (q (q (w 0xd8a10fc2f70515 0x1bec556438f84ba 0x5960b281790743 0x10462e185bd1331) (w 0x20ea23ac70d0cc5 0x10241bd44978a2e 0xfcc1878d328c0b 0x2e3c53e87bb07da)) (q (w 0xd0635c83408deb 0x382386cb910835 0x5c41a0475983d6 0x1e8640b89a88683) (w 0xa9a3dac1b3039d 0xab2401c223044a 0x12a613d88450952 0x226623984711a99))) (q (q (w 0x29d2419c4671065 0x325244ec26d08e6 0xfac1f748b7864e 0x236607b82c087df) (w 0x38741bd86ad0672 0xe2443d49098d86 0x243e4e482c690f7 0x29d244ec1551139)) (q (w 0x29d248cc26308de 0x18c4317825d08ce 0x15602a848c9267 0x204c404876f121d) (w 0xc9c2f982330c12 0x24fe34b89b6921f 0x2576233825d15b1 0x12ea4bcc4231ac5)))) (q (q (q (w 0x19e405049a58b9e 0x26ce3c48182935b 0x244a4ddc0c90581 0x20447649bd8c82) (w 0x115412a86149383 0x15e02b863493a7 0x275e22a824d1921 0x1dac40d8dbb058d)) (q (w 0x17cc3ca87991016 0x244a4f4c3270466 0x17644ad49f98c32 0x22f24adc1f503da) (w 0x1e241a448bd98e2 0x26b623c89ac93fb 0x20ea4ffc31915a9 0x7440eb81b30176))) (q (q (w 0x270604689c09423 0x35da510c6791889 0x27a61f8863d13d2 0x299a520c63d1c19) (w 0x276c20d8a63930a 0x387460d4a7387e2 0x7ec4464297852e 0x20ce12e883295ab)) (q (w 0x1bb437483ed14ad 0x101e203840e95d3 0x7d2207cb850581 0xb8c0e64afd9c3a) (w 0x200670e88009633 0xe2c591c1610349 0x1d9c3f78b54965b 0x2d460308184969f))))) (q (q (q (q (w 0x18125aac3291331 0x7ec6d046058502 0xce446d4b7980ea 0xd225cdce1d0582) (w 0x298c5164bc992f6 0x1816361860494c7 0x16de07d85b70a95 0x253c4d58a670689)) (q (w 0x299e20c87a90f56 0xce450b85b7077d 0xfc44bd834497cf 0x1e44764bed864e) (w 0x24660aa891897e3 0x2aa2566c0331599 0xccc6b045858b0a 0x2fd61bf8e269553))) (q (q (w 0x36ca506c63d1419 0x1b0c5c24c09840e 0x109e21388e0970b 0x2ec208dcc6f0235) (w 0x10943e248e18d82 0x6ee00681ba8f8b 0x1fd25d8c1151b31 0x2eb43f347f59c2e)) (q (w 0x285670b8a148fcf 0x35c2223c423088d 0x109444c4bad884a 0xf760aa83dc9133) (w 0x1b2a60dc20319f5 0x18f448746a98d52 0x16fe1fa85be8d97 0xb1a487c63b19d1)))) (q (q (q (w 0x11bc13842c78466 0x28e65ad8a3884e3 0x38ea4d7c63b135d 0x10941384b5b8242) (w 0x109603a8a4684e3 0x61a523c6fb1189 0xb1a60ec1ff00e2 0x189a60fc9c90ed6)) (q (w 0x2ac72b48999132 0x21a62ec8868984f 0x2c3e70e8b0f1469 0x32ec5518cab0601) (w 0x16841c081610416 0x1fac6c987e08603 0x31165d28626987f 0x7c2624c1fb0301))) (q (q (w 0x298c20d4c638366 0x1f6c34b8a7494c7 0x7fc11e47db82a2 0x20143b3423d80de) (w 0x7160e2841c98e7 0xd9263cc085033d 0x18fc5864c818f2e 0x206c5a54b0d84ca)) (q (w 0x2d2e3fb87f30f3a 0x24c439d8d810309 0x325e3d487ad126e 0x327625184d908bd) (w 0xdd2654c5111925 0x3042655c69f0d5a 0x159a657c5f719e2 0x4bc3fa4cb78c3a)))))))))) (q (q (q (q (q (q (w 0x338c6b58d568feb 0x10c2665c2bf0cf6 0x335e00880150016 0x60266cce1d06f5) (w 0x2dc41a34945928a 0x25125b8c32b0296 0x6024a2c53b0296 0x8e4411492b9256)) (q (w 0x106a670cde90692 0x14642f74ce39b96 0x2a0c01a85608a33 0x8941bb4ce988ba) (w 0x89e3618801044e 0x6cc0f08d3701b9 0x178406381f483c3 0x7d427c80e29003))) (q (q (w 0x22943d34ced818e 0x1e9e13d861b0712 0x2e4217cc2f90581 0x26439e48a580be) (w 0x10c421688448133 0x2ac10381e09723 0x33c626c846083c3 0x2a32679c3290689)) (q (w 0xb1420f4a8d8252 0x282162c3c90692 0xc4414e43c99ad6 0x4400a842a99eb) (w 0x33de22e84570992 0x2e8c00a842f0abd 0x2e8e26480110016 0x128424f84370a11)))) (q (q (q (w 0x33ee02c83708a13 0x33f6031846f1259 0x12825bac70716e9 0x53c5a844a182fe) (w 0x33f60a78cfc96a3 0x150c2a084c90859 0x11e424084530896 0x166425a84b70ab6)) (q (w 0x2bfc112842e9a07 0x129c35585430c6a 0x340c2ad8561005e 0x31f2681c6b50b32) (w 0xfb45c14c7d83fe 0x5268bc41f0836 0x1cc408e41b5836a 0x282a08ecc6f0e06))) (q (q (w 0x256a398c3f704be 0x14142f7495b8186 0x117469b8ba3153a 0x15042b084590066) (w 0x1ffa54ec5970ab6 0x3725d1c125026a 0x13ec00840dd8186 0x55459e44fb89b2)) (q (w 0x201455d8348967b 0x346e1cd8ab29577 0x15624bdc97b1b49 0x1e2461b4d1f8a82) (w 0x25241a247898302 0x1ce439b89ab1262 0x1a542b349498302 0x7b42da81f49a47))))) (q (q (q (q (w 0x23da2dac0c519da 0x3542676c86500e2 0x204c3b7871d07fa 0x18f411986cb1482) (w 0x61a365c265064e 0x26d454540998132 0x27f40c349b59352 0x349e1e5810d13fb)) (q (w 0x3112548ca91093d 0x311653a83630d2a 0x31121c7c38f0c69 0xd223edc7db0d32) (w 0x9944d44d2998ae 0x8d421f860a9a5b 0x5443c4460b8c82 0x1f6e0a887da8f13))) (q (q (w 0x11b43ed4d3784ca 0x3bc0a047db84ca 0xf9e1f38d689a8b 0x10ba6a4c46d1209) (w 0x1a643fe44c98992 0x24c423385c49a9b 0x97439b80a1126e 0x17160a88939030a)) (q (w 0xa23edc63f0fb5 0x10726abc2bb0632 0x1cc67a4d618612 0x67c2a18bfa99eb) (w 0x358e2cd8d650ab6 0x15840af81590855 0x358e6b2859b1ac6 0xa26b0c3f31ac1)))) (q (q (q (w 0xb02014c0e105be 0x3fc1a44d6b8632 0x11442cd85589ae3 0x4dc1c08e549ae7) (w 0x361603c819c9af7 0x23a26c9c0691b89 0x1a454448e980d2 0x355e0628d569b33)) (q (w 0x1ba2632c31918c9 0x11c5d64d9d9c7e 0x1eda023c5670ad2 0xc642da47b78e06) (w 0x36861c08a148b6b 0x9ba6d9c1531ba1 0x36f624f8499003e 0xe3e2338565071d))) (q (q (w 0x374608881030e21 0x292a3e1c7c30ec1 0x2dac0ab4a4b88da 0x37560a888b696d7) (w 0x376625b80510959 0x2a6eec17106f5 0x15b26f3c5130a3e 0xe4a6f6c14f08e6)) (q (w 0x8546e043938a76 0x1afe35f86269b83 0x18bc318805b0919 0x37761428ddc9c03) (w 0xd0a702c06b0e1d 0x1d7411c87190786 0x554711821d1a7e 0x1c745058a3b06c2)))))) (q (q (q (q (w 0x18d210ec3270f3a 0x1a644db423988fa 0x8cc320843b0e16 0x203c4278bea8787) (w 0x194432582330fbe 0x213e09f8b148fbf 0x2cca505c43b16ed 0x1bec48d4b778cf2)) (q (w 0x381e0ba8af89a7f 0xb7269fcd3f120d 0xaec25e851f0caa 0x370e12f8dc285bb) (w 0x472705c65b17d5 0x1c243eb8df90b82 0x17642f74e0d98de 0x14662f085189c2f))) (q (q (w 0x13f62f084fd0bdd 0x348a053c4d7014d 0xb0226bcbe109d2 0x7bc68683b7063e) (w 0x145c4ff8801018e 0x2b9424643b7842e 0x18d41bb86790ae2 0x9ac3994ae58c62)) (q (w 0x12c06743f787ee 0x6440f889870a0a 0x18bc02d82868097 0x1a8c57a40cf8c62) (w 0x16c1bd45058d3a 0x261e23b85728e67 0x1d454582e90539 0x10ec5ab42e98466)))) (q (q (q (w 0x184c16d8d829517 0x176c2c3898695eb 0x353c32b842e930f 0x144423b8987179e) (w 0x11de2ed86c50b0e 0x10aa288c6ab0ae5 0x6024c3c17702de 0x34ca5abc1850036)) (q (w 0x1c425e7c3cf078a 0x24dc39d8a6516ae 0x3925abc7a90f5a 0x2cca691c52d063e) (w 0x16c33b4b338d6a 0x33dc2ac4e1f99ce 0x9545818a829c43 0x38960dc83e49c47))) (q (q (w 0x15ca615c13d1855 0x37aa713c42d085e 0x22e41a84deb82c2 0x22e619f83c107a2) (w 0x1b22716c6fb11f5 0x7fc5584e2f8706 0x51c07f8a149563 0x3872719c185030e)) (w 0x33aa6a9cd53063a 0x13646a34e398ba2 0xc9c1f34d47897a 0x7cf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6235476935654773530676),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,2109586025132282222282367259844616),(19,129659803073003585993244677),(20,515044718533180521813973803150),(24,98967322140813),(31,99135754491495030974504967),(35,56826647007791321735487001621160362056),(37,4401753353801517744990785513848969),(42,963883583378350223),(43,9076838540037124710535),(59,41407996965785061592080406),(76,257515709381291294091886362632),(79,900812294652559497),(80,130857387475110),(83,9887945740058032709636),(95,21103705478206154725143263955883868206),(103,74357719596934550942761128),(110,7674566190327542120583),(116,26297272829391227653955609),(117,1270064574820999191),(118,124824616366432827151122451),(123,1108012517094187174),(141,15717068780756244143063044),(142,25388475337673277540712452),(143,207993875794555023565875363844),(161,954848893111279751),(164,10330424396850718212115),(171,1992356458997481521156),(174,65289927187903518518485139),(178,761166618121920597),(188,2031680),(218,9224371949235441213587),(221,8302021209458690121872),(223,549711270910478341008260219022),(226,11806208975237974040597),(237,1004406081533935756),(238,7674638251220450508936),(240,68007870329103000978653317),(243,2031809),(263,2089208),(269,10773348927599370633253),(270,4828255632155160073100154185134072239816556584),(271,1035927981732978822),(272,218259904036963),(275,1040432681274671254),(279,89464348029149190027550728),(284,9076838540038265970854),(285,2031742),(286,19647332181198187853430801),(287,10773348923201055662084),(288,6004316231099598000573751083728900),(295,828761848849604741),(299,810742502202318980),(300,1026915284316102788),(301,1026919682631049348),(304,2150190453584585897409895756611588),(311,11953940565911115702276),(312,2150158273491089243907087965470759),(323,819750800968704134),(324,1035923583082487942),(325,1035927981531652230),(327,6491138615640223706682639711019045),(331,49185168260547003370912154196027711524),(347,1711434935388610605),(348,38085074311363111413989420),(352,102266259734690),(354,96725429056282854917668884),(355,7261835529744121302002566739337220),(358,89767428043307229095829545),(360,128452353101016640017170444),(366,9371981930072179581093),(370,71333560125763489279221905),(372,732891939054826197901163962393),(380,860289795288826018),(383,131404995559591),(384,9150598480989296959641),(394,32038895664264827462058000),(408,12027736546106405347334),(416,616563963369094323335022846103),(435,8449626715836416032917),(440,855785096552431766),(444,9076653869361651949718),(455,6288156113455150677474847945580594),(457,1540282755445891091),(464,2039872),(469,1396149423549374502),(470,126941712344346214680379418),(473,864795044384964763),(475,557140120699091449401897525384),(477,1108009767241474203),(478,1121531560635736217),(481,30528992889953937791459348),(484,71939609626716073085943945),(494,31435871731117794429165575),(497,105565801316508),(499,26296424243129542303227924),(503,14905446628856175190060),(507,314473646274736963223181254703),(508,136898996650116),(509,74356059178275094828253334),(510,10920940888539839766533),(512,16711385173),(514,1474612),(515,140200551743650),(517,616568496767130908497800528024),(519,74357461319977530706722978),(520,32039670517597262464794668),(530,84628017435285879810891796),(531,32039670540121858879045636),(532,216060880781411),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,124804368744580),(546,89464348038143194538647559),(547,262473514794756239832910438404),(548,1648378493358686254),(559,954875284611965060),(560,1026932878649892996),(561,1026937276696404100),(562,1026937276964839556),(570,32947139744644019507281964),(571,8302003220902126739618),(578,999917878962151559),(581,1035945575865450695),(582,963883583378350214),(583,1035941177416278150),(584,1035945575865442438),(587,1117016417277452492),(592,812120100794327292644304298005),(594,125907840344228),(596,571996610465446166234165280937),(605,15053020595190753755202),(607,923326993851793540),(609,932334193106534532),(611,986377388634980484),(612,65894242622850078675615876),(617,1639370194458026028),(619,886468435123296013549608493126),(632,14094852773211485651023),(637,1076480171736342663),(638,8302007724501015724182),(642,1112493574183149725),(644,29961965646353279914391515904291907012083186728964),(647,32039854998555396720312336),(648,9076820523440800456902),(650,8781650092015966797969),(652,1013428677307007121),(654,8449622213886123122823),(666,1535760461839237140),(667,38387195256937462955900969),(670,15237433991081509568537),(677,981902380739747986),(698,999917878962077846),(700,75264155684704446714396840),(701,1013428127551529110),(704,125908511531209),(706,999917329071923353),(711,135805055565988),(724,6004321182859828938078344638955526),(730,5152286701149666038394332898271368),(731,117661972979867),(735,4685968444562810036279),(738,589329277375936477927898816520),(746,38085074455495893286748226),(756,1031448573777617060),(758,828758550046359685),(762,9187455947488468992152),(764,15436906723),(770,1040432131183337622),(771,267426484283635815526437519368),(773,13134536697924534214661),(774,16711352344),(786,13208337187768711503919),(793,16711745608),(795,10367462027677024051225),(796,9076870067985174806567),(809,130307430383788),(810,1144045712428351662),(811,972891882211819653),(812,139654822838458),(817,1639370194458083372),(822,1121500773102297238),(826,1121499673590669445),(827,140203236565158),(831,136903627808952),(840,1720444882952806462),(845,1945622115810689074),(850,1130533264211607716),(852,115461676867485035196833886),(863,2109625644049759195789689912344598),(869,3984960646211910934569),(873,123315119627687931564097602),(875,12618036865012607426579),(876,77078282130749907755303060),(878,105015844151461),(888,77078245480477032680317118),(890,11601851304241952313836607379128857739730062835729),(897,1751936540138848260),(898,609126650177158998776142250116),(899,1769950938648330244),(900,1787965337157812228),(901,257522057164172478927826354196),(902,19647332235236435579535368),(903,1823994134176776196),(904,1842008532686258180),(905,7748447747163028619411),(906,229256362557500),(907,115759333124481663594061846),(908,1769972931565568044),(909,9150274186628532019249),(910,3547445),(911,1117010918041362486),(912,74357461319977529968500898),(914,3318029),(916,3318031),(918,3481873),(919,124826092160020613624643610),(920,11437553313092724973609),(921,74356280566225577106915463),(922,19647332212727234408218646),(925,3449113),(927,3514649),(928,3547417),(929,3186971),(930,3219739),(932,3318043),(933,3350811),(934,3416349),(939,3252517),(940,67405289149334536252956812),(941,3350821),(943,3252519),(945,2576128491667288976618103991812140),(948,3449129),(949,3481897),(950,10957834394281592782856),(951,3547433),(952,126035017979635242799349786),(953,14352044320389790793794),(954,1783483730447679532),(955,14499618272979467206722),(956,1819512527466643500),(957,1842030525603495980),(958,14794766178158820032578),(959,32039854998554296873140240),(962,14942340130748496445506),(964,26296350433634148407255060),(965,3121461),(968,1265563178176782358),(969,99135643779503741924089881),(971,3137847),(974,3547447),(975,886396504000112941366606348311),(976,15348154995619142377510),(977,1878068121400131634),(978,257511175503540295367743766536),(979,9187518997881305768086),(985,3547457),(986,986376289861664908),(987,1463706163987136516),(988,3252549),(989,28412966877236173258014740),(992,3252551),(993,2679079),(994,30830486416546749686530052),(997,3449161),(998,3481929),(999,3514697),(1001,3187055),(1002,3252585),(1003,14610298737421724516418),(1004,101717107875892),(1005,3800421132487614603289),(1006,684627416702812184),(1007,3948071661664790290473),(1009,1481731012152557588),(1010,3449173),(1011,6936804533563708219540),(1012,3514709),(1014,115464222261428487545389103),(1016,3449175),(1018,6789217066326523355289),(1022,12618036865013211799574),(1023,123155101302916),(1024,8301967182756507205777),(1025,101166882300067),(1026,126034354072493372836585513),(1027,1040455222470844551),(1029,3416421),(1030,3449189),(1031,3481957),(1034,13245230659421577183240),(1036,3449191),(1037,3481959),(1038,69521204585161854402232454),(1041,51177427936563469212387987540404125700),(1046,51177427936563469212387987541813526534),(1048,8449581680390435315848),(1049,127001042673703),(1051,4624924240484863793642370216673428),(1052,1860053722890649650),(1053,136354073264332),(1054,8449622214435878797445),(1055,1116993323170717828),(1056,125909249663177),(1057,1040455772025577638),(1058,1040455772025577641),(1060,1108005919353659542),(1061,1950113068638199830),(1063,8449568153646822473861),(1066,3137845),(1067,4685896380920317272089),(1075,810733705034899477),(1076,136354543165644),(1077,12617964804669790674951),(1078,2576128491667288976618104461697070),(1080,99135643833552435346219033),(1083,1121515609998917656),(1085,75264155630643656852258966),(1089,886458763938104537795170590758),(1090,10805780508),(1092,314470019275912684101796749334),(1095,462801633109047799366691630839095225425926),(1096,38386604889082705694171191),(1099,905324691513983121),(1100,487301963811353673864738312059618219671556),(1101,7859263343234412232836),(1102,3800421137435417001991),(1103,15089819494550180372486),(1105,846777897163571333),(1106,1445730799080120340),(1107,108202919607636519910301769),(1108,74357461319992925010313350),(1110,101715093651496),(1114,1121498015665127448),(1115,11437553318590417379350),(1116,55617266225352476843319357),(1117,6308091860250353609142682482032660),(1118,126037158072189611890327607),(1119,136349710737540),(1120,16644841536),(1121,136901411995702),(1123,2150158272886700134584116373004294),(1127,564557484216872355952596328596),(1128,136902620020800),(1131,1116979029653635204),(1132,74357461319977529968476322),(1133,1121500773102272665),(1135,1013431976445870225),(1136,8523395679381877997718),(1138,15384967400829514850324),(1139,14647012062339038109700),(1140,10330361346456203501573),(1142,136349240836228),(1145,32039670517597260249997318),(1148,1071983720276615337),(1156,8523220015354763034774),(1159,7261914757906635710466344683380773),(1162,1544748417559986184),(1164,26297162171439285639913479),(1166,10330568516986596392967),(1168,12618036868861838114889),(1169,6936804533563372576901),(1170,210015244501054),(1171,1540282755446382614),(1172,6383316631413488566420),(1173,28412966809682178847457300),(1174,28412966809682178847457288),(1175,11363577188362450542617),(1176,3383639),(1177,4990062091780815168226278605471766),(1178,255044061059611549399232200712),(1179,3383607),(1180,18740379517029239962648584),(1181,3416445),(1182,7564052382712138514580),(1183,257522056684620191652565516308),(1184,1117016407008600119),(1185,2810137),(1186,3468379716618840866835),(1187,8301953676907440742550),(1188,232759023736076107084845989908),(1189,138003206545556),(1190,1396149973036736534),(1191,3383679),(1192,6936791021115222950025),(1193,6936791011218812985484),(1194,7969952822025367494789),(1195,11363464594523139842073),(1196,11363568183911840456729),(1197,4564012633351515192301978322608263),(1198,1121523316176773159),(1199,13208364209916567396422),(1200,136903761535048),(1201,14563876936),(1202,14563213336),(1203,1013427028241064089),(1204,1544781406935744532),(1205,1715907196182986784),(1206,12950091770787864870978),(1207,999917878962102407),(1208,8302007694811517321352),(1209,75263934134592488791523476),(1210,1013428127618637984),(1211,3416405),(1212,262470492295739760873408970758),(1213,250083535267882063511752671273),(1214,8523368657784919367830),(1215,972894631594926281),(1216,14093884496543291547703),(1217,1040449722765156487),(1218,3137857),(1219,7932987261437885997188),(1220,1445688469291827220),(1221,972890232944377992),(1222,1112492474403037332),(1223,972894631259349140),(1224,8191061518541202309262),(1225,11363577185613537116185),(1226,136903694672041),(1227,1116976830227316788),(1228,262470492037476332793191841836),(1229,846777897163399315),(1230,959370087072440467),(1231,7933005284632488460420),(1232,1008892638462648454),(1233,118761685950612),(1234,1010197459362780702218998349890),(1235,118761551470739),(1236,13208332683068834390054),(1237,3416373),(1238,127007486189734),(1239,13208364209366677250121),(1240,25692699239112873404039188),(1241,1391626030229389320),(1242,255046176679795866753950859272),(1243,257522057164249056065618214932),(1244,9076770979996205916295),(1245,837764099563708551),(1246,1117018058960478249),(1247,1724914395571945504),(1248,1117003218775326857),(1249,1031441426146336915),(1250,68010047053911997807755400),(1251,1013428677844189334),(1252,3383655),(1253,2941285),(1254,950360688727212182),(1255,13171443699621292458022),(1256,7010483406423381401742),(1257,1031448572972146821),(1258,8523224521153614774407),(1259,1040457421494231173),(1260,7932928714643804045462),(1261,38385793119740276106379296),(1262,1715904446934171668),(1263,196271013724220),(1264,7969898747490334834833),(1265,130855843242033),(1266,11437553318590417354790),(1267,1855518784765788192),(1268,314467903544966811121101479977),(1269,136349911359549),(1270,9076816018191502762162),(1271,972890232944361608),(1272,972894631259349128),(1273,274854729019115366590001463342),(1274,9187311814706059346072),(1275,75264155639650307089432728),(1276,1117022463114641508),(1277,1724930340168548422),(1278,18135842811238431282331656),(1279,936844940499099784),(1280,1387141674270367780),(1281,118209647976595),(1282,828762948898160788),(1283,6789194545579271790725),(1284,11806488200064608370720),(1285,13134563722822712729673),(1286,13134545706772720951337),(1287,1116984526607818884),(1288,74961001721437225607209108),(1289,9187509997278986576008),(1290,9076626847213997441172),(1291,9224412492627606724791),(1292,3514711),(1293,1400667318371532822),(1294,7969930299079092478085),(1295,89464348029142593159110694),(1296,1108012517094449353),(1297,11437553318590417379366),(1298,1531278304836354068),(1299,125909249663172),(1300,1540282755446382662),(1301,19647332235247982129479712),(1302,19647332235247982129446932),(1303,176479804424252),(1304,4501491978482571673632),(1305,28412966863738020437475350),(1306,549700692219197857197966205078),(1307,9076816018191838306482),(1308,945824577910268267328631742508),(1309,1396163717401862163),(1310,1040455773166313607),(1311,855785096552431751),(1312,13134568225872583925796),(1313,8449437548707872874653),(1314,1121496924677243028),(1315,16711598134),(1316,114861087431616193937047612),(1317,812120101642940573180854870041),(1318,1261096408027660296),(1319,55617266207344130883035289),(1320,851279847053607069),(1321,1126021967331868829),(1322,16711942270),(1323,314470321470415540720478142508),(1324,7379454324941129851014),(1325,828761849185280148),(1326,15975263202941212065817),(1327,2695449),(1328,1121499673590669476),(1329,314465182133603519358027694100),(1330,1396149973036507155),(1331,314465182133603519358027825172),(1332,2793753),(1333,1265558230038773780),(1334,2810165),(1335,257503921063124843910433783816),(1336,1265559329550417942),(1337,38386863053417298511839264),(1338,26297162157928486757777430),(1339,10330424401798990340103),(1340,125909249663140),(1341,2629913),(1342,19647258394216945212899348),(1343,118761551708181),(1344,1121531561441304760),(1345,1031448573777313925),(1346,1540278906014556182),(1347,136903627808916),(1348,10330415389651463372805),(1349,107598382910852910686052425),(1350,959370085461631123),(1351,62870636653085369849487502),(1352,257515709381291294091886379016),(1353,7674624745369370738828),(1354,1031443076219043973),(1355,7748434238013413949587),(1356,117110270566547),(1357,2109625644956453574011460675485704),(1358,557137400357733892254931755141),(1359,1121531561441165465),(1360,1121531560635859097),(1361,7969822190145161576581),(1362,986391683225854100),(1363,1121531561441042585),(1364,1031424932129742981),(1365,113260906021007),(1366,16711942208),(1367,1540314091527749702),(1368,11806208974137992618001),(1369,136904701575352),(1370,1121531561642467481),(1371,58035486826500206619754644),(1372,68916741666350639430566020),(1373,69292256797301140698157940413340917796),(1374,8302007728900203405472),(1375,17047691390),(1376,972895731307806868),(1377,1441187618107924505),(1378,16644276309),(1379,2039934),(1380,999901933895573646),(1381,1396161518378606614),(1382,108313439338637),(1383,69823731201487537983512728),(1384,89464347903039054343880729),(1385,124825649627337670324174870),(1386,1008892082800304153),(1387,1108012517093335079),(1388,1121523316177813670),(1389,74357239914028594649227462),(1390,9076811514592278274246),(1391,972895730301067411),(1392,1117010917370028164),(1393,2810153),(1394,4990044759108776365953658354286758),(1395,108202698242201285109932073),(1396,63473212966837899587181743815665393708),(1397,1013428676904648840),(1398,1071983720276615343),(1399,7969822193993922060423),(1400,65288783476258500376731781),(1401,1040432681274720431),(1402,8707894651362471116941),(1403,15033663573),(1404,9076811516241478590614),(1405,846777897163235461),(1406,67102135271651103980306574),(1407,1108012517093875847),(1408,1022420481855627428),(1409,1022418282630906004),(1410,1067447680156934276),(1411,8302021240249378193558),(1412,1040457422433992870),(1413,8523224525002509566087),(1414,255041945254959779763485745174),(1415,549700692145365843807141281937),(1416,74961075566961964667256977),(1417,864795044049420444),(1418,8449437547608159715461),(1419,9076626847213997645974),(1420,71635791567149200395419796),(1421,8523251547150365401238),(1422,8523368653936024158343),(1423,16644841598),(1424,9076816013242291151026),(1425,7969822202790015082632),(1426,8301827554674377588872),(1427,6936718953624775065733),(1428,972894631594729629),(1429,8781650092566125265041),(1430,9187451426842921345160),(1431,6494006103054195196039),(1432,1121518367436087446),(1433,1121527164602982598),(1434,7969952822021810364549),(1435,210015244632126),(1436,972894631594729605),(1437,2398355975300804935697),(1438,11437373169107428777991),(1439,62871559003799854209179781),(1440,25502244924),(1441,564565040962561218607280554141),(1442,972895730905170070),(1443,136353871487108),(1444,1720444884831576111),(1445,103669226418631032005124134),(1446,1396146124343336982),(1447,125732122554547016065908743),(1448,10330568516987066195975),(1449,10330559509787811454981),(1450,2150158270771006118239079124811820),(1451,8296300305348318085153005750108166),(1452,968378385771675814),(1453,999887088743817363),(1454,13134550210374361849933),(1455,118211795779732),(1456,99135754491495030974652441),(1457,1441221704109482016),(1458,207993875794555024665588318212),(1459,108312969494662),(1460,10330505466592283009044),(1461,6003850750531335441474915779387398),(1462,89464348029139843910148101),(1463,1040449725718405270),(1464,26296092093637178211598355),(1465,10367538570177045381128),(1466,402911604467305548626650698080924291088388),(1467,1108012517295775942),(1468,180758892994059742028555821076),(1469,932341890627543180),(1470,127008023109777),(1471,269902968788186869195566759980),(1472,33551602663459632861003820),(1473,14905446628855839596585),(1474,127008761110703),(1475,38387896201692564689485856),(1476,1724914395572043808),(1477,9076798001594171441302),(1478,49186425787276915460773513362661474312),(1479,19647332235236435579551764),(1480,69822218352273219801628804),(1481,31133566412661804285370376),(1482,99135754586070623149162501),(1483,7859209291242790887558),(1484,136354073288905),(1485,9187302803108221173913),(1486,1108012515215138985),(1487,16711975012),(1488,1117003217700716560),(1489,1008923424788226182),(1490,2941239),(1491,1616826354777866278),(1492,4501491978483175751712),(1493,136903627808964),(1494,262474119257666047147497807878),(1495,1130504673687797908),(1496,3136189716049103593478),(1497,7674633752568625479820),(1498,38385793119740276307787798),(1499,15053020592441974685762),(1500,968391031363379333),(1501,972890232943943813),(1502,9076770979996205965513),(1503,7969930299079226695815),(1504,68916741666347340694356100),(1505,74357461319984127709347974),(1506,972888033719361671),(1507,68916741666351189388239046),(1508,19647332235247981995261972),(1509,7969952822025031950483),(1510,2576123542324171682469133957726216),(1511,2576128491667288936085707815362606),(1512,69823657410009289765077124),(1513,210015244632158),(1514,7564011834922329342097),(1515,936844940499099788),(1516,64382089111547529435299997),(1517,6493974569610130817159),(1518,13134550210374361784393),(1519,3456759802610970293228846808983953707041439748),(1520,13208337187768711651407),(1521,7674638256168252850309),(1522,11806208974138261053457),(1523,5071174397523272421231499501068471),(1524,2089209),(1525,1711434935858372661),(1526,38385793119740276307787796),(1527,69219342056131922356371588),(1528,9150274191577006022788),(1529,65289410679069454651039877),(1530,1040432131384615062),(1531,125907840303268),(1532,65289927187904617560219783),(1533,63778253305456582278062212),(1534,4990042280206309504225034221305990),(1535,75264118746180302954217619),(1536,7969822190145161461895),(1537,972878684850626695),(1538,7969822190145161560199),(1539,7969961814928219381908),(1540,1013428127954239645),(1541,120410819035284),(1542,125909249466541),(1543,1121496924476006553),(1544,129757876101284),(1545,129757876101316),(1546,6457112614906776092808),(1547,9076770979996407218326),(1548,9187519006128649724039),(1549,67101360440841615252308116),(1550,10330505479785952739345),(1551,8621046651157975999391358970568708),(1552,9187518998432739565764),(1553,824258248953725061),(1554,1121531561575522488),(1555,9150409305613543809165),(1556,31133566480230643780583444),(1557,1013428127954018461),(1558,14130674378808127684616),(1559,8449437547608159789189),(1560,7969961830873688367239),(1561,12617964804669589348377),(1562,9224493560170953719986),(1563,1387141674270367764),(1564,15385156568508351029298),(1565,118761551708293),(1566,2039875),(1567,103064763508823717417771046),(1568,972894630990553221),(1569,1031448023216103557),(1570,257522661221262924919569956886),(1571,8301967182757513920662),(1572,10330469431197724491796),(1573,1013431976446255264),(1574,8523368657784919343254),(1575,8449626707038980866180),(1576,1031441426750275717),(1577,8449581680390569533588),(1578,8523368657784315347080),(1579,2924853),(1580,9076770979996205965462),(1581,123709488177287),(1582,9187325324955051303060),(1583,36875853429412795251048468),(1584,1400686560898859058),(1585,8191340761509778399382),(1586,1062976519612522641),(1587,19647332235249081641074710),(1588,11806208975237504303121),(1589,9187518998432538239112),(1590,1720444882952658999),(1591,67),(1592,15385134050509878386741),(1593,89766579484054497595400233),(1594,9076798002144061571207),(1595,1121518367436087431),(1596,65287897906426778783719557),(1597,69219342056134121580953732),(1598,10330505479785952755729),(1599,972891332455989384),(1600,1724912745834659862),(1601,1441187619047448601),(1602,1121523315238314168),(1603,1040457422433755271),(1604,1013431976446238880),(1605,6789163015433339699335),(1606,8302034751047589240992),(1607,118761551200403),(1608,127008962543780),(1609,1013428677374501024),(1610,11437553318590417354774),(1611,97019507005258390101475335),(1612,65592084914379326806704292),(1613,7563957791726800871560),(1614,954878033323925636),(1615,68009493665100585403318407),(1616,118211795656857),(1617,136903627563161),(1618,9076798003793396162710),(1619,8449559153044570308740),(1620,1013428677307343008),(1621,1022421581367271574),(1622,68010047175511386971357332),(1623,8707903660211597377704),(1624,7932955736241568268438),(1625,131407009300676),(1626,126035018141776923609833493),(1627,103367253227169749989515346),(1628,1121513417351659673),(1629,8302007711856162185364),(1630,7969880750134456926341),(1631,136903493345433),(1632,1013428677374115935),(1633,136903694672025),(1634,136902688039065),(1635,131407009300644),(1636,9150490364358582894632),(1637,571992983282154449124866752681),(1638,68008866462291280396451976),(1639,262474118076966323544475885574),(1640,99135754523020228232028167),(1641,125909249400996),(1642,1148518522240155798),(1643,124809201172684),(1644,74355690216365974753656982),(1645,8449626718586067517589),(1646,123155571204228),(1647,8301958157414907936913),(1648,51177428023221085793878941840464576518),(1649,1000352270494106844473351045152),(1650,1121523314298650777),(1651,140203236565190),(1652,1031448573979041925),(1653,1837528577726857282),(1654,1117002668414541833),(1655,887308094182588581),(1656,1026935627428962436),(1657,1387141674538803220),(1658,89464347903048400192700433),(1659,1031444175731146949),(1660,959366236768223379),(1661,7342659926432953974919),(1662,3468379739159299039239),(1663,62266801009150399167463567),(1664,779215655408902277),(1665,9187518997333227937940),(1666,107598235323386772274618404),(1667,6789217063577542893701),(1668,828762948495523990),(1669,828762948495548566),(1670,8301827550826086908040),(1671,10330361346455935025169),(1672,950360688592978068),(1673,69218825511269061470101669),(1674,11474446838077608960055),(1675,1000352270494106844473351020576),(1676,117279824478516797411647532),(1677,1121523315305160857),(1678,9076798001593970114583),(1679,120411020501188),(1680,1121523315103957145),(1681,7416370328337436999816),(1682,8301940153461960220805),(1683,19647000085756718019190792),(1684,1607818055877165076),(1685,118761551454356),(1686,108202661339699891323461673),(1687,67103352950413652806238343),(1688,1720444884026613847),(1689,2576128491667288936085707345477676),(1690,1950094376940568624),(1691,31435871731111196889522201),(1692,124808865546388),(1693,1116979029519540358),(1694,7969952817077363474565),(1695,107),(1696,262463237744553761983627837444),(1697,75264413961639477590433975),(1698,6641530511650326749316),(1699,76775497444672370961154222),(1700,1035951065436594247),(1701,123159933731020),(1702,12618036865012607639574),(1703,999917878961954963),(1704,11363649242107862130708),(1705,57732997112669319889961093),(1706,1067448230181314708),(1707,7674764365205163180177),(1708,9076622342514455814294),(1709,32039855012066195602423836),(1710,1062975419295572101),(1711,1648378493358686257),(1712,11806488200064071442464),(1713,7859218287996550979732),(1714,117111478493317),(1715,959382182505652357),(1716,11437373172956055117849),(1717,837766849014022289),(1718,89464348029142593159110664),(1719,1108016365720846471),(1720,1387190602873348132),(1721,1031441426750709913),(1722,7969822190145161552008),(1723,11437445230550093045801),(1724,10330559516384411435016),(1725,9076757451603191283865),(1726,136903627710648),(1727,129757741858853),(1728,103374594950219900188172295),(1729,8707894651362471149736),(1730,55616491349509745386070151),(1731,7342691439533838475398),(1732,8302007711856162185352),(1733,15089914069593136472110),(1734,124826276812127629019258942),(1735,314467902954585432369475788848),(1736,2150190453584401461496005454520324),(1737,123615875086324775648419849),(1738,1112492474403037348),(1739,89464347903039054343864345),(1740,10330415394599735599109),(1741,15237474523479968129046),(1742,945896811412547758550583722047),(1743,15384967400829514850329),(1744,9076622342512979394708),(1745,1441255788969967664),(1746,11363649245956354228265),(1747,1724914395572043824),(1748,1035941177416278159),(1749,12544240880419607224340),(1750,169328750534692),(1751,1396149973305188390),(1752,126034243319974085320417305),(1753,14647106643980540108804),(1754,12618144960200965808201),(1755,732894054785826105828500078600),(1756,2150098845719447346883892655210500),(1757,107598235323386772274356229),(1758,6653432566578965862614287772098630),(1759,1720444884026400827),(1760,8302034751047320445073),(1761,2150098843603716459575852614696964),(1762,15089828501747556081668),(1763,208914457518133),(1764,262474118076930293647676858374),(1765,14905541226988472623148),(1766,1031443076219117701),(1767,13208422760010325221414),(1768,15089733919008555704326),(1769,65289853400911829846261893),(1770,93696436884977388666396697),(1771,7748456756011550802067),(1772,972891882211803271),(1773,119989023840511190087385094),(1774,9076838520244908998791),(1775,8296352310013454361379438493581316),(1776,208914457567291),(1777,14093884496544365289527),(1778,93091014645392451370721300),(1779,119860794826885),(1780,11363649248705133256724),(1781,1040435979809628313),(1782,12618036868861837647879),(1783,9076838540037124972679),(1784,11363487112520941248532),(1785,89464532510089730620424200),(1786,7305658333200229924999),(1787,65289115526649130328965268),(1788,1783483732259881026),(1789,1216014784571498502),(1790,108202919607636518030991401),(1791,1035947774888738918),(1792,74357719596934553090506952),(1793,12101532538946816909380),(1794,122406432757867286043369478),(1795,9076811516241478590647),(1796,125909249401001),(1797,1711498158716493877),(1798,262466865185996300688509943812),(1799,59243416400319521383055493),(1800,14905446628856040955950),(1801,1008905282778734613),(1802,1040457421158785193),(1803,1013430327178821792),(1804,13134550211474074664996),(1805,1031427681043259561),(1806,105015642783906),(1807,140203236565127),(1808,8449590689239293116622),(1809,8449568153646822228101),(1810,7084400999202511085715),(1811,609133602681357510002217107588),(1812,10847144917140509089798),(1813,855785096552456327),(1814,16711843924),(1815,1121531561642483893),(1816,274854729019092848591864610862),(1817,693320777726945331002627792904),(1818,123157584470148),(1819,15089819494548301324294),(1820,15053115181229429940290),(1824,55616233081574213760229397),(1825,11363685274753373192237),(1829,1013415480079679516),(1835,136351724003460),(1841,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715630,get4 s2715630 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715630 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ac49889590ff9 0x43462487390e6e 0xf0c34a8daa9c77 0x89411486349c7b) (w 0x315e62b8d049c7f 0x34b2722c6fb1141 0x22aa5d2cd77174a 0x1a043184e459c8a)) (q (w 0x89400788a89c8f 0x13546ad400f8452 0x174e4b685d29153 0x88c309496d8b7a) (w 0x11ac24c4e498452 0x19c42e94be197c2 0x393e27789989c9b 0x17a26edc1091bb5))) (q (q (w 0x15f22f4c2290446 0x13dc2474e51891e 0x8a41118a789ca7 0x38f608a8e3c94f3) (w 0xc9c3c38c1f0f19 0x29b65368c32983f 0x3922eec5dd15f1 0x136622f84df09b2)) (q (w 0x343a66ac17519a9 0x1b0411c4d0f83fe 0x39560ba8b0e8473 0x271e2c58163138d) (w 0x396619383cd18cd 0x396e08281130e1d 0x35e22aec5830ab9 0x15fc2ac4d7980ea)))) (q (q (q (w 0x397e35a8bc29cbb 0x36aa730c5990ab1 0x29a6299842514d2 0x31d2732c5970ac1) (w 0x4bc6664c758bae 0x1c1e0818706999b 0x24ba733c07d01b9 0x2662536c53314da)) (q (w 0x1ec4ea4e698b92 0x39ae35a8a8093ab 0x2dda736c6811825 0x2afc48f4e6f8906) (w 0x349e0fd8d269ce3 0x3112515c3cd1455 0x1572622c26508da 0xd42ae4e738a7e))) (q (q (w 0xd222aec53f0072 0x15c5e14e7594fe 0x1b042418ada80af 0x37c0ef80e495b7) (w 0x39de2fb884283bf 0x2eb25e5c5431795 0xbbc15c4e7989de 0x39ee2c985ee8573)) (q (w 0x75a5adc20316b5 0x9ba1d9c1cf0766 0x7f420f4e7d899a 0x175c6524e7f87a2) (w 0x3a0e2c88ab49d03 0x12da742c5e319ed 0x9944e74e878d0e 0x273e31e85f3141a))))) (q (q (q (q (w 0x36944e7843f183d 0x1aac30a49cf864e 0x314e2cc845118a6 0x3992744c45d1c1d) (w 0x4345164e658262 0x1baa745c32703f6 0x253c7068c6d09e6 0x1ea40108107008a)) (q (w 0x28ac5168c670b92 0x1b3419389db0836 0x861e883f11d16 0x69c2ad802f1135) (w 0x1161098e65180a 0x15b2083c0ff1bc9 0x544498853d15ae 0x226e22b85608a7b))) (q (q (w 0x389a4edc5911a35 0x2b5e5e8817302da 0x220a68dc0050281 0x381a441c79d1032) (w 0x16dc1dd4e078d8a 0x3a2e1968dc29c4f 0x1bac430888310b5 0x1c5e38b89249107)) (q (w 0xeec35885b90cb1 0x15dc2d986b08b73 0x39ba079c0ef01e6 0x19946094e6f8d82) (w 0x15f2747ccf71d1b 0x1c222bec1750d8a 0x15ca748c06b00c6 0x3a4e35b85830a7e)))) (q (q (q (w 0x3b25fdc08d17f5 0x2e427140ed8356 0x36766ce86ec8357 0x395274ac07901b9) (w 0x12246264e55840a 0xcec0b78376989b 0x4d459a4e978d8a 0x271609889c4966b)) (q (w 0x31dc59880ef0859 0x5cc6264e939d26 0x8342f74e998a7e 0x346e0068d1a9d37) (w 0x16ee2ac8d870b75 0x340613d8d011211 0x160c61d8e93150d 0x8542f74d878a7e))) (q (q (w 0x202c49d8a489d3b 0x114c4c38b6e9493 0xcc26f845e96df 0x18d42538c909d3f) (w 0x1ad42fb82a10546 0x372c26a8784894f 0x2f4c37586e50ba2 0x1c744a788531a62)) (q (w 0x1c1a698c6cd0f0e 0x139c26b47078222 0xebc16a82f889af 0xdfc6838a4485ab) (w 0x399a17cc24904f6 0x2aac0f6437f8a42 0x7b619c81b106f6 0x1bc624684ff0de1)))))) (q (q (q (q (q (w 0x2be22c80af09c5 0x341e36184811bdd 0x1c4a4f6c54913d9 0x399e199835106da) (w 0xa04576830306f5 0x21042464ea18d86 0x210c2808ea3802a 0x15242a3800d0bee)) (q (w 0xebc1b483509d4b 0x288400a43698666 0x184c26e845f075f 0x2f9c58d834b0c2a) (w 0x1a9c00385f70d86 0x152407c85470a86 0xda4752863081f3 0x17dc36180f501f2))) (q (q (w 0x14040b78ea281f3 0x34421863106f6 0x3e435883b90db6 0xda636185f70666) (w 0x185430984dd075d 0x3bc58d834d06ce 0xee41b48e670256 0x1ac41dd83b50db6)) (q (w 0xccc2fb86c301f2 0xa0460682c081f3 0xda607c80130bee 0xddc160834d19a5) (w 0x4c19980ef1d42 0x1b0c2fb836901f2 0x184c1708354875f 0xebc46c83b584a2)))) (q (q (q (w 0x1b0c00980f906d2 0x2c8207cc3330bee 0x13141aa82c10a96 0x184c24683670cce) (w 0x10b4002825513a6 0x18bc5768225050a 0xccc2fb86c30c62 0x341c215436981f2)) (q (w 0xed430a803706ce 0x3e419985f704a2 0x130422f8cb2875f 0xdec1dc86b10a96) (w 0x341c142884300b2 0x3e419985f70d86 0x10ac65943b586d2 0xda407c85f7076a))) (q (q (w 0x331a1dac3af0582 0xda42fb83b504aa 0x10b44e9848c876b 0x19f4750884300b2) (w 0xccc2fb83b50502 0x331a1dac36901f2 0x17dc1b483b50446 0xed62f4800e86d3)) (q (w 0x150467b8a270021 0x1641bd83b90d62 0xb04199862d091a 0xed42fb8b85181a) (w 0xee633c86c306d2 0x140630a8a830855 0xa142808b671965 0x3e42fb83b90c6a))))) (q (q (q (q (w 0xee63618369076a 0xa1421682550a01 0x3e42fb86310c5e 0xed63618369076a) (w 0xed41dc84511965 0x18ba1b4c5f706d2 0x2d9c21686110d02 0x17dc07c850104aa)) (q (w 0x391c72443b58d86 0x1b0c2fb83b5044a 0x1b0c2448dee844b 0x116c33c800a876b) (w 0xb0451b8cb30856 0x18bc71f8281075e 0x3e419986c30c6a 0x17dc1b483b5044a))) (q (q (w 0x2c51b840e8773 0x10b412a861508b6 0x3e419986c3075e 0x120c2fb83b5044a) (w 0x31ea07cc3690772 0x3e4004822314f2 0xed411283b908fa 0x185a07cc5f706d2)) (q (w 0x3772112c25508b6 0x33dc30843698d86 0x138426f8c12875f 0x103e19c86dc8773) (w 0x12ca280c3111cfd 0x38a2216c42d0856 0x1c222a5c3310f86 0x3612316c8e916a2)))) (q (q (q (w 0x1a64435467d82be 0x177635e85dc8d4f 0x1f0e1b08e2906c5 0xf3c20c82c90dc9) (w 0x198c21f849891b3 0x23a6326878509d6 0x23a4275803f0e11 0x159c29c853b1332)) (q (w 0x34cc4158bd30ada 0x24c43bc877b0eea 0xbd45e9403f929e 0x168c59642f5924a) (w 0x14d42a9482b8416 0x23a650d83648a6b 0x29a50dc53302a2 0x1adc74140a7859e))) (q (q (w 0x29e62ef8e06859f 0x388a400c20d1001 0x164c4bf4aed827e 0x2c8635a862e92ff) (w 0x2712596c54518e9 0x150452949c58b2e 0x31d609d8e8897cf 0x292a56bc6c115ad)) (q (w 0x1242a54a4b8c7e 0x2e063268b808a97 0x2222163c327058d 0x81458748898ce2) (w 0x137626e8d46961f 0x8f263dc0091a01 0xaec665423d8622 0x2dc60818b709967))))))) (q (q (q (q (q (q (w 0x256a54ecd651539 0x17841db495b82e2 0x311631f8c44876f 0x232a572c6c315c9) (w 0x193e328864f117a 0xc41d982d903ad 0x22f62268e8c8ca3 0x232e2d088850bdd)) (q (w 0x1a3431882f7019d 0x295c5e78d189997 0x334e339864d0ee6 0x2f9265bccb717a5) (w 0x145c2834be5879e 0x38541258bee8a0f 0x173c6ce4bef8bee 0x1b4e36988350976))) (q (q (w 0x241241ac2bb1625 0x38da589c903141a 0x34060c38185029a 0x18c3888e370291) (w 0x138a0a4cd0100d6 0x3942334c0bb0cd2 0x3406362800d02de 0x18524abc3d512ad)) (q (w 0x1f6c4784d0788aa 0x324462988ff120a 0x95422e813f1ce6 0x442438b7698a7) (w 0x289e35a85f7144e 0x1c2a1bfc0b306fd 0xa6460f801f0036 0xc9c13282cd1402)))) (q (q (q (w 0x378a60fc2330be6 0x2e260fd83f11712 0x332a68cc129191d 0x18bc12a824b193a) (w 0x304c60885f70d82 0x31a60fe8c68993b 0x5446198e790ad1 0x351e1ca8ab29997)) (q (w 0x2eb26c2c6fb11ed 0x23644cc4d9d8b86 0x1fbc3d9893b0b86 0x98c6ce8c330fee) (w 0x17442e7825f04ca 0x14cc1f8885706ca 0x44c0c1426382a2 0x23646e14d9d80d2))) (q (q (w 0xcbc196869306b6 0x2ece2978bb286b7 0xfc41b0835b06c9 0x3824160435b98de) (w 0x12726e1c6ad0672 0x318a6eec49f1cfa 0xa8425a4c638406 0x14cc4b487fc9bdf)) (q (w 0x381e2998daa92d3 0xb1a6b6c6411ad9 0x1e544d58d510222 0x388e3cc881b0ed6) (w 0x14cc3fe89431af1 0x14cc3f18a4a9287 0x173c2e889788fc7 0x1fac34b8a5c9af3))))) (q (q (q (q (w 0x4541198e3d0786 0x1ede3db8ddc8787 0xa3a49fc93f1361 0x2b92147c79d0f66) (w 0x2942254c27b0952 0xa444c94a5d95e6 0x1fdc3a0871d0306 0x54408a89271466)) (q (w 0x2f0a572c3270a66 0xc443d24af3891a 0x2cd43578af09c53 0x259e2a0896695e3) (w 0x143a4ecc33313b1 0x17346364b358b86 0x2cd62de8b349c7b 0x61a723c6fb1201))) (q (q (w 0x194a6c9c1811b26 0x2b72270c2e309c2 0x12045df448f891e 0x17c431c8298977f) (w 0x18e6320860b046a 0x39261e2832d18cd 0xd8264bc151192d 0x2a1649b8931150a)) (q (w 0x35aa22cc4590ac1 0x396c3bc4d6b863e 0x14fc749855a9ca3 0xc344b582b69ccf) (w 0x26146b0496b879e 0x2a4e0588a929ce7 0x2e526aec02f1ab9 0x119c31c4b9580da)))) (q (q (q (w 0x31e231ccb9500da 0x173c669412d825a 0x19c4366892511b2 0xb8e1718b04972b) (w 0x2c165c082e7019d 0x38c263cc04f0515 0x36a215ac2b50b86 0x17dc6064cd38a06)) (q (w 0xcb41fa87709b53 0x1a9c59e43f58daa 0x2c0466d83568d4f 0x7cc0e58bd68dab) (w 0x36820e5c0c5040a 0x2441cf41f38d42 0x244a580c19f0342 0x54445d4cdb8df6))) (q (q (w 0x13cc5bf4da19ad2 0x39e649286eb1c63 0x24943758e3117d5 0x1e1c38e894f10a6) (w 0x1c741478a009c63 0x1b6636c8404851f 0x6360c8818d15e1 0x11a578c32f1d15)) (q (w 0x204600404789e2 0xeac03783149803 0xa6432582c90e62 0x14dc1668e23183e) (w 0xc9c119863d0d96 0x388c6bb42cd84ca 0x17645294315864e 0x1b2e3ce8aca8757)))))) (q (q (q (q (q (w 0x101223dc47b0959 0x11f432b437d86fa 0x16840468aea8e63 0x1341b8444f889e) (w 0x164c4c74a53809e 0x2bae6bd84049597 0xd226bdc2cb0691 0x2c62711cbeb0f16)) (q (w 0x24a6494861305c2 0x345a58cc9fb17a5 0x12a268bcd611c22 0xe2434288031b86) (w 0x3062254c5f7170a 0xfa4342c28519f6 0xc9419d8a2b16ce 0x200e11580f9080a))) (q (q (w 0x19624f6c9ed0029 0xd043d345b38b66 0x1e9e2c68c548683 0x2d9c19d85471869) (w 0x265261ac5f7076a 0x116c00544a98952 0x33ee3498bea98ab 0x214430983450cb6)) (q (w 0x1fac3f4822b0e3a 0x45429985530a6a 0x3f42154dc3879a 0x242419c83bb050a) (w 0x1a121ddcb850582 0x19440ea87ff03b2 0x1b1c693888d1532 0x184c6578af50456)))) (q (q (q (w 0x117471a83bb0cce 0x228435a85570aaa 0x22c42cc88f100ea 0x32fc46a88790bee) (w 0x165407c84050dfa 0x218c10283b283ab 0x214c44687b31562 0xc401a8beb1a4e)) (q (w 0x313c32d86670456 0x1d40ea8c131922 0x243447883cd0d9a 0x166445888d510f2) (w 0x3e42028cbf0b2a 0x7562fb8be90dfa 0x1c741a48b9b1c25 0xf343668beb10a6))) (q (q (w 0x101446a890d11f6 0xeee3c58bea83b3 0xeca2aac6cd1c45 0x234c2e388871c96) (w 0x225443385548d0b 0xeca2aac405079a 0x171c2aa478b840e 0x23bc03a8d268aab)) (q (w 0x15544458875115e 0x167c2d186850f16 0x8ac018803503b2 0x313c32d86670446) (w 0x3e42028c131922 0x17dc5c28be90dfa 0x199c657403183aa 0x221407f8b9b03ae))))) (q (q (q (q (w 0x2e1442687e50aa6 0x14cc2e3888d1142 0x25942498e9f10f2 0x235421988fb1b86) (w 0x3e420286fd0df6 0xd601881d50bee 0x16dc0fc88030d61 0x130449e86510cb2)) (q (w 0xaf429a845f01fe 0x360c657822b0072 0xd45f5865b0c26 0x259443c84930716) (w 0x1ad447f85331b86 0x171c44686cd079a 0x17dc5f4890d11f6 0x1bf40ea86fb11aa))) (q (q (w 0x3e420280310866 0xd9c33383b2806b 0x296426c41d98c26 0x764677803905a6) (w 0x2ac40c3886303f2 0x239403a87ab0e72 0x21e470988f11d3e 0xd465183b50b1a)) (q (w 0x23ec1e685c7111a 0x10cc37d88b111aa 0x3e420281d50062 0x2f42018c5f70dfa) (w 0xe461a89870b66 0xaf433386110c26 0x352a01ac5f717d2 0xb043328339146e)))) (q (q (q (w 0x1ad473780351b06 0x22842fb8b8501f2 0xf8a01ac0310df6 0x285c1df85b1161e) (w 0xce470e81bd0db6 0x1ffc6748e2683ab 0x13fc2818ac903ee 0x2ac443181d51a96)) (q (w 0xda4429836d0f66 0xce45f586310c5e 0x387432d86650d02 0x17dc5c28d830582) (w 0x23541e688b11142 0x35c20eac0f9080a 0x1504337855b1a62 0x306424380110c62))) (q (q (w 0x223468c87ff050a 0x115c47880751a4e 0xe46e188fb08a2 0x184430984330456) (w 0x1ad40ea82c30cce 0x22c448388e31566 0x21e401a88ff0d9a 0xf342fb8be9121a)) (q (w 0x101437e8cc311aa 0x291c01886fb01f2 0xc425488f88063 0x15c41a04031948e) (w 0xdcc1b886ad108a 0x265413d83890d6a 0x7561e7877a806b 0x21440ecccfb0689)))))))) (q (q (q (q (q (q (q (w 0xf343f587e90e3a 0x8cc4d58aba8447 0xed6355897c8683 0x2f1429686570ffd) (w 0x26ac3d58ab110c6 0x163456f83cd0692 0xf0c08a88f108fa 0x328c43c43bf8466)) (q (w 0xac04e43bf877e 0x156c05a852703be 0x24245988c4d1a96 0x9740ba884916fa) (w 0x365c14c8863060e 0xd043d587671562 0x1ad4249864100ea 0x14fc14682331142))) (q (q (w 0x160c1e68cbf10f2 0xc448183bf11f6 0x1a0c61041df918a 0x77c4788b6f1a86) (w 0x231445083bf11f6 0x39d20efc0311206 0xf3420f87ab1356 0x16642a0887903fe)) (q (w 0x262455843bf997e 0xe2c67243e3822a 0xf341f184a990f2 0x352c18883bf11f6) (w 0x144c296851f10c6 0x12a447843bf91e2 0xbfc48444a9918a 0x38d427080b10d1a)))) (q (q (q (w 0x8144508b3f01ca 0x2b1c2e6804685ff 0xc7c557861b161e 0xc4258846705fe) (w 0x14cc48388c51142 0x11e47885c30b7a 0x2f2414a82d10571 0x371c5f58b830d9a)) (q (w 0x1c8c2d480a50c06 0x52c38787030ec2 0x2474023805f0306 0x253c3b5873f10a6) (w 0x170c21984431262 0x1e343c7871d111a 0x171c29a88630f0e 0x12a408a83e30692))) (q (q (w 0x186c47d8533079a 0xefc146890711c6 0x240c11981df11fe 0x278a023c8c50062) (w 0x2965618beb0cde 0x25ac3d588531a62 0x37940fd89ab0e3a 0xa5636683cd021a)) (q (w 0x2efc3ff84531439 0xd2407f8d028573 0x218c55887ab1356 0xa544468a990572) (w 0x1bcc43c890d079a 0xefc0238cbf0b32 0x241c47188c511e2 0x23fc01889030466))))) (q (q (q (q (w 0xf34558404783be 0x201214accbf10f2 0xa54716843b079a 0xa743b3876b0f5e) (w 0x1904119831100e6 0x170c36942959206 0x3344486889f09e2 0x1f243f788590de6)) (q (w 0x10ec1e68535100a 0x241c471861b0a66 0x1c2a15cc6410466 0x1d7419485f10e0e) (w 0x119c2d48ccf1086 0xba430d879319a2 0x8cc03a829904ba 0x52c5ba42d18c82))) (q (q (w 0x210a174c183123a 0x2ac5bd848d1a72 0x40c5ba803d0ffe 0x10cc21f82e901fe) (w 0x9741028a9905a2 0x365c14c822f060e 0x186c39c87670f92 0x8cc48388e3118a)) (q (w 0x1d447f86410926 0xc7c0638a8e85a3 0x2ac05783b31a96 0xb5c07142e9840a) (w 0x30c57f80dd1212 0xba43ff8e35050a 0x150c2a0865b040a 0x3fc69c855f17d6)))) (q (q (q (w 0x36941a484330d26 0xb444d5893b100a 0x8cc19f88a10d6a 0xa5443186410826) (w 0x23ec1e68cbf10f2 0x23fc46289030572 0xa16023803103be 0x10cc6a580ff1815)) (q (w 0x201428d85270692 0x223416882851356 0x21e403a83cd1a4e 0x218c15c88fb197e) (w 0x23fc0238641052a 0x240c11988c503be 0x2e42023caad0062 0x218c4c1817518f6))) (q (q (w 0x384c6d88739183a 0x77e19f88a110f2 0x276c0ef8c8511e1 0x9ec33f8e9711f6) (w 0x1bd20efc389079a 0x21e470981ff0b86 0xf3419f890711c6 0xa144b08994850b)) (q (w 0x39ac44b88fb10c6 0x1bcc486827b11e2 0x21ec0a388ff0712 0x2314018890303be) (w 0xa1602388b11142 0x124c01a8d531c69 0x22840ef887b050a 0xe2413d80311206)))))) (q (q (q (q (q (w 0x2ab446280471162 0xbe471a8bf4806b 0x77e71a88c4808f 0x2234142c5c711f5) (w 0xae609c813f052b 0x72469983930359 0x29c2e485c111fe 0x1c943a486e502ea)) (q (w 0xc443a6893b1262 0x1ce439b83f31b96 0x238c6248b8f14fa 0x7ec0a386cd120e) (w 0x190403a8a6e814f 0x43c47d8a8111e2 0x1b340fd896b014e 0x37ac43c40a7828e))) (q (q (w 0xdcc1d3825d014e 0x1ad44468ab707ca 0x1bf446a86f3121a 0x296c1e080471162) (w 0x291411583330706 0x6433a82b914ba 0x240c19988a103be 0xd420283830062)) (q (w 0x4ac14a4031918a 0x2c2c15c87ff024e 0xccc1c186b5142a 0x231401a84050062) (w 0xd614689f48063 0x2d3c278889f0da5 0x20142e187ef10b2 0x8cc21d8641127e)))) (q (q (q (w 0x1bec01840478a66 0x12d434180a08063 0x12041ce808304fa 0x332c6c08182814f) (w 0x16f449b89310e7e 0x24bc3c3878f0b86 0xf342998151022a 0x389c49e8d12821f)) (q (w 0xb0452886110c26 0x1ad4606867b0d02 0xcbc3e241ad8bee 0x367461984ef071e) (w 0x1d04498853d123a 0x22ec2a987eb0fc2 0x5442998c6f0c36 0x13c34184b48393))) (q (q (w 0xc41ac8ad91cbe 0x9dc07b41df8bee 0x38540178a128573 0x194a168c5f717de) (w 0x4ac1aa42e985c2 0x4fc1ce42f9866e 0x2aca17fcd650ac2 0x10c66543998732)) (q (w 0xefe1e68c368087 0x1b521f1c3eb1c91 0x165443c43eb8496 0x1832246c8751566) (w 0x2a9c71644a98736 0x123635a84a9091a 0x1eac42c87ed0439 0xc9c6378c710d36))))) (q (q (q (q (w 0xfc436683cd0a66 0x17f41dd8a00843b 0xf34366821d0bfe 0x174442c8c6c843b) (w 0x1f542148df918e2 0x59410e86451042 0x241c1468c6f0c36 0x2afc36685330062)) (q (w 0x2d6c261421d8de6 0x32cc5ce85ed09fe 0x4bc3fa8c8b04ee 0xe6c2e3888d110a) (w 0x87420286b5077a 0x1bec43c88ff11aa 0x87637e8e45091a 0x378a1ddc6fb11fd))) (q (q (w 0x276c30643bd929e 0xac45bf421d843a 0x378c37285bd13e6 0x253c49d85c309e2) (w 0x186c3d487ab1262 0x14cc01885fb18de 0x2bc41b2448d8d9a 0x2352254cc6f06c2)) (q (w 0x2afc1f884d98df6 0x13fe37e86f30062 0x1d4c7188ddb0689 0x246410085c30b7a) (w 0x1b3463783270b8e 0x13946af45558a66 0x1c643e98af30b7e 0x1d443a7867d0852)))) (q (q (q (w 0x186c4468201025e 0x240c2fb890706b2 0xe5c2e3886303f2 0xc341848555080a) (w 0x123420c841b0622 0x241c27f86b51206 0x25942d2821d1162 0x1bcc55f86fd11aa)) (q (w 0x164447f85330062 0x10a6306859d11f6 0x36ac43586390235 0x202c3f887cb1476) (w 0x216c3ce876f12ee 0x27cc6f1886110b2 0x2944173867b1122 0x22141cb812f119e))) (q (q (w 0x171c2de8405111a 0x17ec32080470b86 0x23fc47d85330852 0x186c2c889650b3a) (w 0x18347228c6f0d6a 0x874458890709fe 0x1bf446a86cd0062 0x198a023c6f3157e)) (q (w 0x20a4158830912f6 0x1354279878513e6 0x1b9463686eb0b5a 0xa3c42988610563) (w 0x11c55a8405064e 0x183463786b50c36 0x874458890709fe 0x1bf446a86cd0062))))))) (q (q (q (q (q (q (w 0x2c12023c6f3157e 0x1dea214c61b0cde 0x170c5db89e504be 0x10a46f188610f3a) (w 0x23ec44883250d5a 0x348447f896518ba 0xe5c1678ab5025e 0xf3c1e28405111a)) (q (w 0x11c1e083cd07a2 0xd6463786b50d9a 0x1bf446a89070c1a 0x2afc018821d1162) (w 0x2d0415840478de6 0x1b34147885310c2 0x8761e6832718de 0x2e044f985af0e5d))) (q (q (w 0x1bec023428f89e6 0xac60b18b44808f 0x3a521e7c5410ab5 0xfc410e44298412) (w 0x123657f8b1c843b 0x15e227fc3f1158d 0xc41ac858d076a 0x148629084b6876b)) (q (w 0x77e5e381df1665 0x1e742aacd9d06b5 0x1fdc3d488470e6e 0xfc40a88c33150a) (w 0x49c0e745af8a66 0x3a44468205035e 0x77c3ff843309be 0x16bc2338657095a)))) (q (q (q (w 0x8f4431852d177e 0x23ec48388b107e2 0x351c55f86fb11aa 0x54435a86c90722) (w 0xc402384050776 0x77e6ce84a881d3 0x1cc2074c6f301d1 0x5b42f187ff1bce)) (q (w 0x15e4355857302e6 0xed435a847d06b2 0x351c07486fb0062 0x2c26440e9880a) (w 0x12b62898010876b 0x2cea264c9ad0021 0x218c3798abf07e2 0x22c45e280470062))) (q (q (w 0x156c21580ff0902 0x269c2a08d1f12aa 0x1b241c888d51142 0x13222bccd470d6a) (w 0x18d435585590896 0x12b2264c5790d6a 0x132402784b51316 0x1aac4aa44ad8af2)) (q (w 0xd642568e5f0ffe 0x12b64d38d470062 0x12b217fc45305fd 0xbfc4d387ff0902) (w 0x351c35a86c90722 0x18ba17fc03106b2 0x1584355854109f6 0x1bec17f44ad8ab6))))) (q (q (q (q (w 0x5a074c40501d2 0x23fc48180750c82 0x117400bc8b111e2 0x14c429f85610866) (w 0x119c3ff8b39027e 0x269c6a380470062 0x2ce43558bc285ff 0x351c01883590d6a)) (q (w 0x10c45e144c985fe 0xd6435a82ff0992 0xbfe4d38d470062 0x118426f8aff01b9) (w 0x156c2b084ad0d56 0x12b6002813d040a 0x1714264c66f1711 0x12b444681fb07a2))) (q (q (w 0x1b341f8823d10c6 0x1d40a886f3157e 0x22c447888ff11aa 0xbfc6a380470062) (w 0x3a6435a86c90722 0xd34663439185fe 0x17dc35a86c90ab6 0x19e467b8a26895b)) (q (w 0x15841a68c9089f7 0x12b42a084fa8af3 0xe4617f83911666 0x13ee5598cf70af1) (w 0x150427d8433002d 0x119c17f8489090e 0xc46a385310722 0x18dc2124017808e)))) (q (q (q (w 0x3fc45888f111fe 0xc429880170ac2 0x12242338d47008e 0x1e4a00bc2ff0722) (w 0x23fc481842514be 0x11c01888b111e2 0xe4424484671a8e 0x3fc2ac843305fe)) (q (w 0x18c227dc0170ab6 0x5c27d85f7095a 0x1ad417f839100b6 0x5e07484050df6) (w 0x15d217fc5251d39 0x3154648405780ae 0x173c463439184aa 0x215c44885c308de))) (q (q (w 0x22c446a8a690b5e 0x23c448188fb120e 0x15a256cc6f11fe 0x13cc2e940578a22) (w 0x253c2de8de309f7 0x119c3c987c70b86 0xd6463785cd00ae 0x15e21d86cd0ac6)) (q (w 0x143c25d81ff0291 0x16f43c9887109ce 0x216c3a085c30f96 0x10ec02b8c6d10c2) (w 0x23ec48388b111aa 0x11c63786b511e2 0x3a425689030062 0x11c37e86fb002e)))))) (q (q (q (q (q (w 0x10143798abf1a8e 0x8f443140578062 0x3a7c017814703ba 0x324465286870d12) (w 0x2b5c12a83910c26 0x22842e68e6f0bee 0x1bec46a83f11162 0x351c35a86fd008e)) (q (w 0x7763798abf0062 0xd2c2e381db1119 0x19941dc8c11069a 0x21241c88d4b15ae) (w 0x1d0449d8555028e 0x218442c87b30f3a 0x241c45888d518da 0x1b2437d88a111f6))) (q (q (w 0x351c02386b50dfa 0x39bc3798abf0062 0xd341b341db83ba 0x119c4468b33035a) (w 0x22c446a85af0b8e 0x3c47f88fb120e 0x2afc02b85f703b6 0x1bf437d86f30d92)) (q (w 0x1ad46a380e9002e 0x3e20280470062 0x1fc41b2895d1865 0x378c430885b0f3a) (w 0xc4023815107e2 0x5c3658860802f 0x11c0a883f11bc6 0x5ec2fa40178062)))) (q (q (q (w 0x5a02bc00f008e 0x97450d40178d9a 0x19bc599863108ce 0x2fa455f83f1002e) (w 0x167c47d88d511fe 0x11c01886b500ae 0x223202bc5f7001e 0x2ea46a583d10366)) (q (w 0x7e464e865b0cca 0xbec17e81f503ee 0x15c42b786cd07e2 0x2b1c31880cf159e) (w 0xc41ac86b51666 0x101416885f702f6 0x11c00785890b1a 0x74c07f8a4c81d3))) (q (q (w 0x223452881b1127a 0xee474687410b8e 0x28dc6f18d4b10c2 0x2afc16086cd066a) (w 0x2fa46d48e6f0cf6 0xc435a80e90cde 0x1d447d88a10bee 0x101416888b111e2)) (q (w 0x11c00785890b1a 0x3c02b858911aa 0x1e4c3bf887080af 0x216c2e187cb0b7a) (w 0x170c4b640e98876 0x31b46f184f3035b 0x3a42b186cd03b7 0x241c48188b103fe))))) (q (q (q (q (w 0x3c2c6858911e2 0x2b1c0188c6f008e 0x1aac68e893881d3 0x776050862f04ba) (w 0x299453b8b531a81 0x1e743a08b631ac2 0xb461f88c6f0f66 0x119c2e6866f03b9)) (q (w 0x21843c98c6d1bc6 0xfc44b582d10fa2 0x3a43798abf0d9a 0x241c35a88b100ea) (w 0x240c2c688f10876 0x11c018800f0b12 0x31bc43081da81d3 0x3fc60e41db8d9a))) (q (q (w 0xab4356886312a2 0x1ffc13e8a3d13aa 0xf44446899b1246 0x107420d83070782) (w 0x158c0ed87b30e82 0x281a0edc3f1120e 0xc8c4ea87ff0492 0x7fc44688631406)) (q (w 0x1bcc55f81db03f6 0x11c01880e9072a 0x16242c688f1080a 0x162447d88d5001e) (w 0x98a02bc057001e 0x378c2df88610f3a 0x3a6366853318de 0x34cc01e82e7050d)))) (q (q (q (w 0x1ea415a88d9175a 0x1e5449b893b0b86 0x19bc050825d06ca 0x1b341ac8c6f0c36) (w 0x119c2e785d107e2 0x3a4425886083b7 0x215c2d781db1bc6 0x1bcc55f86cd07e2)) (q (w 0x54424989071162 0x3a602388ff0062 0x174432487d51bf1 0xc5638c6f10ae) (w 0x23fc24980e9051a 0x186c48388d50b4e 0x3c023817b0062 0x24ca02bc6fb00ae))) (q (q (w 0x15c71640e98be2 0x76e34b860a80af 0x202c49d836106b6 0x218442c87b30f3a) (w 0x241c00b8de31206 0xfc4366804702a2 0x97c5c040178062 0xd841b2822f065a)) (q (w 0x12a20eec79d0ede 0x47a0edc36103b6 0x31bc34c832f10d6 0x3a6074869a823f) (w 0x14ec5ee850f0a11 0x109408f80e90d2a 0x1e6c3b5873f0c72 0x214c15b81db0f32))))))))) (q (q (q (q (q (q (q (q (w 0x7743e887f71026 0x8f4637861b0c82 0x19bc2e281fb02a2 0x13dc4ff40e980ea) (w 0x35bc0678af3013a 0x240c2fb8c531666 0x19bc2e281f901d2 0x173c11e8863002e)) (q (w 0x1b3442b83f10ba2 0x22c403a86f3157e 0x10140bd83590d6a 0x166447889070a9a) (w 0x160c47f815111aa 0x15c2ca8031008e 0xec464c4017801e 0xfac70a824b0e42))) (q (q (w 0x2d5a067c5f71b52 0x7ec25d841b192e 0xf04528888d0b92 0x241c450840518de) (w 0x173c2e883f102a2 0xc402388d510ae 0x15c2ca858311fe 0xf4426440e9801e)) (q (w 0x4f43ff888d1ade 0x3a44ce87e7027e 0x11c01888d50572 0xe543798abf0d9a) (w 0x101400780570b2a 0xf445c7411f8d6a 0x3fc09e888d03f6 0x13dc174868c83b7)))) (q (q (q (w 0xc5c33d8cb3097a 0x76c1a880e9173a 0xfc4067811f0d5a 0x5c1ca86f3157e) (w 0x22842cc84050d6a 0x160c47f815111aa 0x15c2ca8031008e 0xed2007c6fd001e)) (q (w 0xc2c3ba40178022 0x129c7438c1280af 0xc41ac86fd073a 0x11c0bd800f067e) (w 0x1a0c59940cf9566 0xcf44f640e98946 0x12343ff80130e42 0x275c70480cf01d2))) (q (q (w 0x1bf445e8a21073a 0xd6435a85f71566 0xc4007833f02f6 0x7ec01040cf808e) (w 0x241c46a888d01d3 0x3c2ad8129023f 0x1bf42a480470062 0xf3a0edc6f3157e)) (q (w 0x76c23241298252 0x1e00a8007019e 0x23520edc5491cc1 0x23ec47f8907021e) (w 0x8e415087a6821f 0xd6430d839d021e 0xcfc023817b0062 0x76c37e8493001e))))) (q (q (q (q (w 0x1ad43648015000e 0x2c843418bc6800f 0x76c23e810e83b7 0x1bf406784930c36) (w 0x76e023800f0062 0x2c22985411cc1 0x76c00384810ffe 0xa8469e842c83bb)) (q (w 0x77471f863504fa 0x1c37e839d03b6 0x11c0bd803106b2 0x1ad4364800f067e) (w 0x3722003c6b51442 0x60c6a882ef0082 0x1e743a0871d129a 0x29d41e983c70fee))) (q (q (w 0x4542998a6d0ad6 0x241c48188fb02a2 0xd2020c32711fe 0x3c19f817b06b2) (w 0x22c201ac0470062 0x186c01a810f0732 0x1b240238031001e 0x352a01ac4930d6a)) (q (w 0x15cc5e384f90bc6 0x33c35a803508fa 0x29a067c0070d56 0x1b2401883590dfa) (w 0xcfc023817b0d6a 0x4a408f40a7801e 0x3c2ac8c3b0856 0x1bf456380470062)))) (q (q (q (w 0x1aac1148cd7014e 0x37ba003c007019e 0xe7423c89ad0a26 0x5ec01883590dfa) (w 0x1b24007833f008e 0x31aa003c0070d6a 0x3982053c2390542 0x10c2067c0070896)) (q (w 0x25f4047808302da 0x1aac067803518d6 0x1b3468a88b6806b 0x33e04a8520811f) (w 0x218c0ff84ff18cd 0x235422583cd019e 0x3c193861b021e 0x23fc0a880070926))) (q (q (w 0x33e1cc8031008e 0x1c06780a71565 0xd644fb8007006a 0xc4007833f02f6) (w 0x14f2003c6fb008e 0x24bc3c38937071e 0x332a01ac32714da 0x16b448389b109a2)) (q (w 0xc9c5728533167a 0x1e1c4988937022a 0x186c47f80a79326 0x16342cf80470062) (w 0x3c1198493000e 0x1c2cc859f11f6 0x1e8c37083e6819f 0xd843df87950e0e)))))) (q (q (q (q (q (w 0x18d42a583310be2 0x15ac2b4846709de 0xc9c63786b50c36 0x54412e800f0926) (w 0x3722087c031008e 0xd1c61b8237078e 0x1f0c177875d0e0e 0x1fdc3ce871d1ad2)) (q (w 0xc9c637861b021e 0x11c0a880cf001e 0x186c020411f8062 0x16342cc859f008e) (w 0xc42fd800f000e 0x47c32787ee8083 0xd640208049021e 0x33c007833f0062))) (q (q (w 0x16342cf88fe8093 0x170c02140cf800e 0x4542d6864f0306 0x23ec0a8833f06b2) (w 0x1e543cd873f1432 0x10402483631466 0xc9c30d80cf02a2 0x167c0238031001e)) (q (w 0x10624980070b32 0x104067853311f5 0x10600385990b3e 0x1c2cc859f11f5) (w 0x1f5432381648087 0xd41e983c70eea 0x36842fb836305de 0x241c45889031176)))) (q (q (q (w 0x186c0a88043022a 0xc41938c6f0d6a 0x124c003859f008e 0xd60678041001e) (w 0x32442fb84330391 0x29c11589071206 0x3c35a861b022a 0x1c2cf80470062)) (q (w 0x33c01a80410926 0x1c2cc859f11f6 0x1bf407488d4800f 0x1bec48386f3157e) (w 0xd600780470062 0x10629f85831875 0x1fb415b828f1bc5 0x30da021cc6d0b86))) (q (q (w 0x173407f898110aa 0x14fc0208e670ab6 0x3c1e680310b06 0x214c02140498d9a) (w 0x1e1c38e87ab10b2 0x12447d892f1b62 0x186c55f86cd07e2 0x11c018832718de)) (q (w 0x241c450800711e2 0x3c46a83cd1206 0x1e37e86fb0de6 0x38c43d5885311b1) (w 0x170c2de89ab0e3a 0x1b341e68c6f125e 0x321c215404387e2 0x19fc5d58d19073a))))) (q (q (q (q (w 0x10c47d85830082 0x223446a8be9157e 0x5ec1ac88a1120e 0x3c0238031067e) (w 0x1bec00385fb0dfa 0x196c6bf4007806a 0xd61e68ba91456 0x1b92003c0070775)) (q (w 0x241a020c3d31c86 0x13545f540498df6 0x1744176893b13e6 0x215c04787950b9e) (w 0x23541e68bb51baa 0x1bf4366815118de 0xc4007861b0df6 0x1c55f8049008e))) (q (q (w 0xe5420240078de6 0x840e38344801f 0x28c2018c3d1064e 0x5b42bb40478d9a) (w 0xfc472c40a78a8e 0xc9c1f88a2c819f 0x24c44a78cb681d3 0x47e6b58be2821f)) (q (w 0x4a612883db069d 0x10120b2c131131d 0x9ac1b2416d9146 0x9ac1368e508393) (w 0x36c0288e5283b7 0x14666980b1151e 0x101206dcc2b0809 0x4bc202413d827a)))) (q (q (q (w 0x7763368404825f 0x1012114cab50809 0x2d541a2422f866e 0x106c20f82eb058a) (w 0x98e6c689e68473 0x1162136c6750809 0xb12147c597026a 0x101215ac1fb021a)) (q (w 0x90c20242b987be 0xba61cb84048487 0x1012175c34f0809 0x93c20242ef86a6) (w 0xc2e1bc8404849f 0x1012197c3510809 0xf5c20243378706 0x4de09b8404867b))) (q (q (w 0x10121a3c3550809 0x254c202434d86ae 0x50619f8140869f 0x10120a2c33f0289) (w 0x49c20241398272 0x48e0918404824f 0x1012095c12b0809 0x4fc20241338266)) (q (w 0xd461c68404827f 0x1012124c2490809 0xccc20243538702 0xcd619a84048667) (w 0x10121aac3d90809 0x944202424b8496 0x95612a840484a3 0xe7a1abc33f0749))))))) (q (q (q (q (q (q (w 0xcfc12b435b867e 0x96e19f825a84af 0x10121b1c33f07c1 0x2984202434b8696) (w 0xe0650a840486f3 0x10121c1ca510809 0x2bec202438d948a 0xe4652d8404871f)) (q (w 0x10121cacab70809 0x2c542024397962e 0xe7658184048733 0x10121cfc71f0809) (w 0x2d0c20243a59406 0xed64d384048763 0x10121dcc9550809 0x2fcc20243d797b2))) (q (q (w 0xf6e521840487b3 0x10121efcc2f0809 0x1c4c20243e1906e 0x109667c840487d7) (w 0x1012216c33f194d 0x281420244319772 0x1166650840488a7 0x1012232ccb90809)) (q (w 0x2e5c202415d82ba 0x11f66b3840488f3 0x1012240cd950809 0x2aa4202448d9ab2) (w 0x129e19f8e128947 0x1012254cb1b0809 0x386c20244ad9336 0x13e64c684048993)))) (q (q (q (w 0x101227fca4f0809 0x274c20243018602 0x144671984048a13 0x1012290c8b90809) (w 0xcfc6a2453b95da 0x152666684048a7b 0xeca167c2cf0809 0x2f2c20243b3867e)) (q (w 0x15564ce84048a97 0x101207cc0f90809 0x30342024225844a 0x15c619f8d1a8adf) (w 0x10122b9c84f0809 0x2764202457792ce 0x16265d784048af3 0x10122cfcd110809))) (q (q (w 0x38bc20245b19846 0x7ce0f984048b67 0x101219fc33f1601 0xbe420245b78daa) (w 0x6360c6840485f3 0x10122f6cda90809 0x4a420245f59652 0x10162fb8d068253)) (q (w 0x1b3437584fb1249 0x2cc22684e28bfb 0x180e11683488bff 0x182e19a8355068d) (w 0x18362bf853f1c41 0x1121cec39d0c29 0x1af45c540458b2e 0x18de5b488f68c5f))))) (q (q (q (q (w 0x2a520eac3c503a9 0x4044a24639826a 0x26ac49d81d88c8b 0x191e29f897e83b3) (w 0x161c57c8c3b0a79 0x16ec00a464f8a7e 0x5042bd85750026 0x161c34e8c3b0a7a)) (q (w 0x23b2009c6470a7e 0x2c1c00845758df6 0x11fe23f85870af6 0x542eb80131949) (w 0x341da80ef0af6 0x23b2009c6470b0e 0x14fc2c386b71876 0x15d2077c01318b6))) (q (q (w 0x3bc3278c5b0862 0x11fa009c0130bbe 0x39142ac842b02ce 0x14fc2c38d65024a) (w 0x14a460440ef8c8e 0x161c2ad80ef0026 0x3a0400540138a7e 0x115401684a50b1e)) (q (w 0x174a077c587107a 0x2f320b3c5c90b5a 0x1704726442b8622 0xd7c34b8ae68863) (w 0x1a8c177447f9392 0x16ee1168df28aeb 0x191e5f584d50cc5 0x193e13283f11105)))) (q (q (q (w 0xb1a328ce4711fd 0xc9c6a88a0d0046 0xb1e22e847c8047 0x69a329c22f065d) (w 0x38741b84657825e 0x2fec2cd88308cb3 0x5a336c9c30bd2 0x184425984db09ee)) (q (w 0x1504355859b08a2 0x19b44e185e917f6 0x33a40a044b39ae6 0x15642b086ab0a86) (w 0x4226dc4b308a2 0x10bc420808318fe 0x34643558541085a 0x11442f485591b9a))) (q (q (w 0x144c23d408389b6 0x10bc2ac442d8022 0x1144041854b0bd2 0x10b428f8dd888f7) (w 0x142435583b8885b 0x1144216847a8773 0x114468f80830772 0x150c2a080168107)) (q (w 0x13c026837a802f 0x164399404d8962 0x199c12886188773 0x1361dc804c885b) (w 0x20c2cc85931215 0x18b40808d928107 0x2d446e8447b8e76 0x33dc67844b19b26)))))) (q (q (q (q (q (w 0x13de128834689b7 0x22ca289c0b317ad 0x16ca28fc8b10df6 0x45460e45418d72) (w 0x2ac09c81d68a97 0x11d42798dbe8ab3 0xd4c1c0459b96fe 0x20ec0038dfe8b67)) (q (w 0x23d450589108bd3 0x36643878d168c23 0x12b40b688ec8cdb 0xccc4558d0b0706) (w 0x16c233ac7d91c56 0x16c633a8e570272 0x147c043807b11d9 0x26bc3388d5a8ceb))) (q (q (w 0x1a162cd8ae88cfb 0x1f5c28787b91b79 0x1326264851e8d37 0x2fda358c63b1515) (w 0xd0235ac00b18aa 0x227411046bd8c82 0x16f43eb86011c1a 0x170c6388a0117d6)) (q (w 0xf3436689ab1276 0x42408c83270a66 0x1434069849a8c03 0x1d4c3eb89790402) (w 0x26046d985cf0aca 0x106c20c88b710d6 0x1e543e487ef10b2 0x46408486010f56)))) (q (q (q (w 0x1b342e38533079a 0x236426940d39122 0x20946d5855317d6 0x1dcc3f487ab10a6) (w 0x170c3c789ab0e3a 0x22440698c370b7a 0x34e29983cd0d9a 0x806088806913f9)) (q (w 0x1d043b784450cd9 0xabc28f44d38f66 0xc86190851e855f 0xbba125c24b0a3d) (w 0x194a286c123045e 0x97c39a45658246 0x1eac34987148c03 0x242a329c41b18ce))) (q (q (w 0x1b4e37f86cb8dfa 0x147a36ace2d11f9 0x29fc61b407f80fe 0x4c402246e19356) (w 0xaae155851e808b 0x240a37ac0071215 0xc343bd47038106 0x362c20d841f07da)) (q (w 0x30c46b470b9ac2 0x17f2389c1f503e2 0x164c6204715929e 0x1c8656a88788e3f) (w 0x2192391c00710fd 0xddc35c889303fa 0x5841998079009e 0x171c4cb473186a6))))) (q (q (q (q (w 0x1cc40ce882b1126 0x1cc60b0835303f2 0x20ac099812311d9 0x1cce0b08353033a) (w 0x130c26386fb1075 0x39140998123097e 0x15941c883e4897f 0x104c47683eb0372)) (q (w 0x7f443280850b46 0x32ec0f985a31126 0x5843988733097e 0xf961a981f90666) (w 0xccc52983911c39 0x38742ba830a87d7 0xfac476824f005a 0x25cc2a481f31bae))) (q (q (w 0x4bc722835302c2 0x7f444643e587ca 0x15d424684ff10c6 0x4cc0ce8085005a) (w 0xf94722835303f2 0x375c3ff448d82c2 0x4bc0ce81f307d6 0xe021f5ce4506a6)) (q (w 0xd4c48584bf8d72 0xa12261c3e502c2 0xfac44684c3026e 0x12340b083e503f2) (w 0xe3c0f081cc87cb 0x13c06e41cd8156 0xe3e0ff887883c3 0x1ffc1bc86dd165d)))) (q (q (q (w 0x4e409383830162 0xddc1cb8e1d0806 0x242c35c81dd097e 0x218c0fc83331142) (w 0xdca1f5c3e5071e 0x38741c1802d182a 0xe4419782ef0156 0x242c71a86b90272)) (q (w 0xe3c43183eb1142 0xfae1f281f90666 0x123606280ab1765 0x123425fc6fb1cad) (w 0x12fc09c81cc891b 0x1bec45541cd8706 0x7e41f5848d039a 0x123637d887e839b))) (q (q (w 0x219225fc3eb07ca 0x12fe25f81ff0df6 0xfaa0e6c3eb039a 0x1bec1f544bf897e) (w 0x21a405980dc8987 0x2a4c70e8b0f14a6 0x37629788ab0186 0xeac5eb80b31075)) (q (w 0x16c434e86a10512 0xc2c25483711002 0x23b2254c0dd0a5e 0x38741c1824f095a) (w 0x22ac06e84a90812 0xfac0e684bf0986 0x7ec43f41cd83f2 0x1c8437d83eb9126)))))))) (q (q (q (q (q (q (q (w 0x1c220e6c3e5039a 0xf941f544a98726 0x21fa25fc1cd066e 0xf960e6833707ca) (w 0x1c4c58782b90ab1 0x15640f088ec8987 0x21a40598bd70706 0x14bc199837b0986)) (q (w 0x2a4c0f181d283c3 0x102470e83830162 0x2f5c16041e38a5e 0x21a454985050166) (w 0x395c38980c303c2 0x78c297855911da 0x2ecc059886883c3 0xe0c261c1cb018a))) (q (q (w 0x49c0e844c78a5e 0x131c0f08505835e 0xcdc0fc886503c6 0xf940ff84bf039a) (w 0x242c0e683371156 0x356a0e6c1cd066e 0x179424241e1899e 0xe3e1c7886283c7)) (q (w 0x4b21f2c00717fd 0x8141bf412d8422 0xdfe0b58dd68423 0x3a3a0c6c18f0319) (w 0x83428c418f897a 0x12fe2a38d00890b 0x11d2004c009023d 0x85c54e411f8c96)))) (q (q (q (w 0x131e106895a88eb 0xfda28cc3cd0a41 0x3d407943f78ce6 0x3d632689f281e7) (w 0x762290c64b16fd 0x66402541d9879a 0x66620181ec8097 0x1fb20f6c63d183d)) (q (w 0xb245bf44038d9a 0xe6e1cd851e8a8f 0x17cc35886df1969 0x1f34487851f0006) (w 0x17ec30887f31036 0x202c70c89690926 0x18ec29987fd0fde 0xc6c28f40038876))) (q (q (w 0xc7618e851e8637 0x147a122c2450a3d 0xe2428f42438486 0xd461a8851e8713) (w 0x147a191c3230a3d 0x24428f4317862e 0x25604a851e8123 0x147a04bc0970a3d)) (q (w 0x21c28f408b8116 0x1ee03d851e810f 0x147a124c2490a3d 0x1f6428f4387870e) (w 0x9ce139851e8acb 0x147a13ac2750a3d 0x9f428f427784ee 0x9ee13d851e84fb))))) (q (q (q (q (w 0x147a123c2470a3d 0xa8428f424d849a 0xa7e14f851e8543 0x147a151c2a30a3d) (w 0x3c28f427984f2 0xa9e153851e801f 0x147a152c2a50a3d 0xaa428f42ad855a)) (q (w 0xa1e14682868553 0x962144c28d0511 0xa3412b4259851a 0x27e146809e84af) (w 0x26a1d1c28d0745 0xa3404e409b851a 0xd5e1468356813b 0x39e2146c28d06b5))) (q (q (w 0x179c317435b8c96 0x16c612586148a3f 0x16442f3c39b0d91 0x272c68246118d6e) (w 0x23b2317c5f31352 0xbec14343f987f2 0x24fc5a78bb08c97 0x10ec2998003100a)) (q (w 0x7b61e681ed0466 0x202c35886e31b61 0x7fc5f28ce28c9b 0x1c4e2a1855e8dbb) (w 0xc8c398c2151649 0xfe239ac0ab0e67 0xa8e01682a31d2e 0x2b418d808701c9)))) (q (q (q (w 0x1d2613c83f8815b 0xb023a6c31d055d 0x25a3a7c31d062e 0x1d460d0819f051a) (w 0x54008800b07f1 0x199422b86188017 0x5629f8e5c8023 0x7da3a9c4c1031d)) (q (w 0x3c42f583050606 0x50429e868d0caa 0x219405983230dee 0xd243c7873f183a) (w 0x21fc25e88dd079a 0x1bfc078c0ff0a46 0x93412583af1a72 0x4433284e30456))) (q (q (w 0x1d4c48b863f0a46 0x115c26084bd11ee 0x462ca85930b2e 0x1a6a0fbc0c30511) (w 0x1f3424f85c109ae 0x1cdc39e89311392 0x246c26580ff030e 0xc0e03a846d11d6)) (q (w 0x127c2e084e90d35 0x1cf449887cd1242 0xc1623681870e6e 0xa640a3825d19b1) (w 0x1f443a0876f030a 0x40438887bd1bba 0x10bc01e83050216 0x157c35085310a86)))))) (q (q (q (q (q (w 0x8ac12b83330606 0x442fd854d0996 0x11b447588ab1236 0x21fc3ed88cd00ea) (w 0x245c2c988f70b2e 0x165422b80151202 0x127c275869a8203 0x27243e68539114e)) (q (w 0x61c39b873d060a 0x185c2f88d3901fe 0x2d41f588930202 0x132c05784e30166) (w 0x246c00885fb0a9a 0x240448b846d11d6 0x1bfc46e8457002a 0x21fc2c988f700ea))) (q (q (w 0x149406885950b2e 0x99c01287b68203 0x1da436b8ad1053a 0x292c03a846d0fe2) (w 0x1994080410b8f96 0xfe401e80c08203 0x4f405c87290e26 0x2f941e688930ef2)) (q (w 0x10741d482f30a02 0xc440ff891b1562 0x28c06a80d909da 0x1cac291866509c6) (w 0x7fc188810b0f5a 0x153403a810110ca 0x21fc47580110bf6 0x5448089170b2e)))) (q (q (q (w 0x23742c988f708ae 0x92a008c5950dfe 0x34e4115824d01e2 0x199427183af0c32) (w 0x165c26084bd0a46 0x16542c988f708ae 0x463a980110dfe 0x27200ac59f0abd)) (q (w 0x294c1fc402b8056 0x1fc1fc40b99646 0x2fe409083f88183 0x2a8c0b481a50342) (w 0xb341f8831481e3 0x263c1e78d4a8203 0x5641fc4121827a 0x1acc2f3429d82be))) (q (q (w 0xbce0458dd2859b 0x2a0a181cbfd182d 0x2b02182c5f7049a 0xb7412b431588ba) (w 0xea622689ee85bb 0xab21ccc1330731 0x92c23243af860e 0x2bbc12683f8879f)) (q (w 0x7e415682af1aea 0xc9c6c78035060e 0xd3201ac3f10d9a 0xfe2099c1330492) (w 0xe32217c7051862 0x1b22232c13f0aba 0x26fc37544c18712 0xc0e29f830289db))))) (q (q (q (q (w 0x14961ba82fb0511 0x14e619d816f1d2e 0x7ae70e81eb1525 0x56c19d852506ed) (w 0x1c040808d0ffe 0x23ea292c38b0d72 0xddc65f825d1536 0x22c3ff815b0676)) (q (w 0x11b41cd805f00fe 0x1c482863b0d72 0x2fb457783ae8abb 0x2e8c09b81890316) (w 0x243428c855b01fe 0x2a7c16686a10d46 0x23141cd86fd11aa 0xfe20c4c54d1986))) (q (q (w 0x68c2ad807f0a86 0xf34074418b85e6 0x2a7a179c6fd11aa 0xe6c179890d0d66) (w 0x62a1d7ccc3118a 0x3fc0c5c39b0312 0x1fc5d143af875e 0xe6c0c481a1034a)) (q (w 0x6240fc83ae8313 0x62409b818a8313 0x62e09782948313 0x6840d2807f1341) (w 0x268404581a6852b 0x221414a815f19ba 0x62447d85c7111a 0x87c15541898736)))) (q (q (q (w 0x3374126821f855e 0xc481816102be 0x1c48281470322 0x167447d88f10736) (w 0x103c15641918312 0xb021d7c37106ee 0x1fc3a6440f84e6 0xaec1cd80070516)) (q (w 0x167e18e82a68a33 0xdfa28cc39b0a32 0x199c44686130d56 0x6542ae89030b8e) (w 0x167c13c87ff0e9a 0x23ec478839b0a32 0xfe20cac1890b3a 0xcd411782c104ea))) (q (q (w 0xe6c450818b05de 0x15761398b9a8a33 0x14642cfc3f101a5 0x23540bd890711c6) (w 0x167447d88f10dfa 0x6542ae88c50312 0xaaa28cca551142 0xe6c28683f900fe)) (q (w 0xe6c15545e78a32 0x12c203890c8c2f 0xa9c18383171b1e 0x1fc04887ff035e) (w 0x238c2e3888d0c2e 0x235400389051142 0x167447d839b0dfa 0x179c28c81950312))))))) (w 0x97 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3800484190580992712726),(3,2040039),(4,7674683292164526555269),(5,14631420108),(7,136901613223976),(8,1031448024290336973),(9,123709488275657),(10,7859195782093310427188),(11,117112150016204),(16,38387305775272318627741725),(17,7261984144513478249273217291558953),(19,129659803073003585993244677),(20,515044718533180521813973803150),(21,7379382258549992243241),(24,93091974060738466999083037),(26,171378790093131959044870517870063137191763466407813160),(31,309073252423254391814554184356967377116581897896837164),(32,14020912671778255814701),(33,314468810202438033945563406361),(34,8301994201055870820505),(35,4685959419219667189792),(36,2039915),(37,5050874648899207987836972440150056),(38,609129370887500983591545225351),(40,569512871704852527901645709457),(42,963883583378350223),(43,119687567144357779625836561),(59,41407996965785061592080406),(61,79723788034088),(63,84121834545192),(65,15369674953),(67,79723788017704),(69,84121834528808),(71,4685968426419056189462),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,257515709381291294091886362632),(77,7379346223155702169641),(78,7379382251952721133609),(79,900803498022608937),(80,130857387475110),(82,7708107993881421529925889466540057),(83,1108007568621101203),(86,7674624745369370665000),(87,8707822583874506072197),(92,534847527736942039470343078020),(95,21103705478206154725143263955883868206),(96,689131016531509288),(103,4685765758938131988502),(105,172881056431560996964415588501807109152792),(109,1013428127953821748),(110,5030594710340632617528804766785671),(116,38385793119740276307656724),(117,1270064574820999191),(118,68627115144758503900436649918075142163),(119,69219305176157872622583941),(120,534855083523314630902953484438),(121,74357276821028091041325203),(122,33551455035463848864268334),(123,1108012517094187174),(124,127008962437172),(128,38387195256937462955843609),(131,93092785694959711948185629),(133,573052787948141379859885676550055677730841),(135,124826276821139776546201682),(141,15717068780756244143063044),(142,25388475337673277540712452),(143,4021840609816753848364),(144,67707815851239060127588404),(145,84122639949876),(147,86321663205428),(148,8449478081654073696308),(149,117107988783156),(150,7969700589106730508421),(151,86321931657268),(153,6936804518167793008680),(155,117108257234996),(156,86321663090740),(158,117108525670452),(159,117107988668468),(160,5756068780064155664437),(161,954848893111279751),(162,7822104116319625445429),(164,1012719580079089380500709834777),(171,1992356458997481521156),(174,65289927187891973176582196),(178,7969952819276588228761),(179,3911137632875260166173),(182,846777896961876020),(188,2031680),(196,1121519467014332456),(197,1008922875032412212),(198,7859002109165579575348),(199,1040457422635442381),(200,75263897313159736252358696),(202,5050874648899540078781443005407272),(204,609128765908023778923515134096),(213,8707800064226497896581),(214,3911137632875730026562),(218,9224371949235441213587),(221,8302021209458690121872),(223,549711270910478341008260219022),(226,11806208975237974040597),(228,11437445230550092996630),(229,67103057689934427164221585),(230,100609676443681),(234,1842030526073380910),(236,1878060422603907092),(237,17614360242809067532637432951517421589),(238,1121500773102043188),(239,51513264173823492832552645276297535510),(240,32039855012067845004083228),(241,118761685901447),(243,2031809),(245,552184128711380047282132197521),(246,21103604058730495935921948542290534441),(249,7785350241959946649652),(251,8486285992060509085737),(256,18135842833758628912242693),(263,2089208),(264,923348435066822791),(269,10773348927599370633253),(270,4685932397622037225513),(271,69520023849405603923410984),(272,218259904036963),(273,1535786850923749396),(274,8707894651364148551732),(275,1040432681274671254),(276,1121531561642238004),(279,12013690932),(284,3568538477255042852988783921808678113652244500),(285,2031742),(286,2398355975300804952081),(287,10773348923201055662084),(288,6004316231099598000573751083728900),(289,95118829191208),(290,95118829854760),(291,125905692565544),(292,90718635196456),(293,125905154768936),(294,125905155432488),(295,828757449729155124),(296,125905692565556),(298,125905155432500),(299,774709854475821097),(300,1026915284114505769),(301,1026915284114505781),(304,2150190453584585897409895756611588),(305,2576121063724821755389052287680544),(310,1121499673590276148),(311,11953940565911115702276),(312,2150158273491089243907087965470759),(313,100617059360808),(314,96218475716648),(315,127005338427432),(316,100616522227752),(317,127005875298344),(318,127004801294376),(322,15034122269),(323,819750800901324841),(324,1035923583015108649),(325,1035927981531652230),(326,9150449853405432553513),(327,1013427027905290373),(330,554662426383232034517667725352),(331,49185168260547003370912154196027711524),(334,10268893316),(335,91820295004200),(336,101716033871912),(337,64986515060305552884154408),(338,6789194543930004275240),(339,828759099600830504),(340,792724804889280552),(341,828753601908244520),(342,828759099600601128),(343,828759099466383400),(344,972895730905170073),(346,96725429056282854917644313),(347,1711434935388610605),(348,103915459944500),(352,102266259734690),(354,96725429056282854917668884),(355,1031441426750152756),(358,1148554808673902632),(359,136903627317300),(360,71947041400347215783554279340918439961),(362,105016045478050),(366,628943060755671405290886438953),(369,130302598029444),(370,71333560125763489279221905),(372,136901614051380),(373,846777896962129972),(375,828760198978109492),(377,75263896984343080807432212),(378,210015244501039),(380,959370085729984564),(383,8302034751047588880529),(384,9150598480989296730164),(385,609136020532996767301737037958),(386,1040457422299242536),(389,9076653869361651695668),(394,8449581681490282053765),(395,11879702568),(397,97318390079528),(398,11879686184),(400,12953460776),(401,11879456808),(407,846777896961998900),(408,12027736546106405347334),(409,12282388532),(410,12550823988),(411,136901614297140),(414,106115557187636),(415,41210449345230767934855319467030880309),(416,1032507282617047744532183425065),(419,846774597487591476),(421,103916265316404),(422,846777896022474804),(423,6936696433976699617332),(424,106115287646248),(425,101717107744820),(426,103916399468596),(427,9150449853403419287593),(429,63473212966839713197272094643942047788),(433,864795044787617845),(435,8449626715836416032917),(436,1040435979809603719),(440,855785096552431766),(444,1121499673590530100),(446,106115288719412),(447,945856537599049875),(448,9076626847211917049908),(449,851275997957562420),(451,101717107744808),(452,136901614297128),(454,1121496923536261172),(455,1008889889078911009),(456,828760199582089268),(457,1540282755445891091),(458,58035486826498555875852340),(459,9076626847213594787892),(460,8449437545957214429236),(461,136901614051368),(462,8449491592452016078900),(463,1117010918040322100),(464,2039872),(465,9150449853405433364521),(466,118208037281844),(468,1031443075682607240),(469,1126023616599310493),(470,126941712344346214680379418),(471,609122116668365387428021731368),(472,564565040962561218605871243316),(473,58034785742125818446970933),(474,118761551192116),(475,68009715035036669172654216),(476,9076694405056833142919),(477,16711860310),(478,15237582629114357489719),(479,1387144423049437204),(481,3726625148993387438105),(484,71939609626716073085943945),(487,9187509990130280988712),(491,64382089098034530724585524),(492,65289410679057909309022260),(493,8449437548707335872564),(494,31435871731117794429165575),(495,8449437545957482864692),(496,4624924240484863780117827237871668),(497,292766415063351318),(498,9187451444437791719571),(499,26296424243129542303227924),(501,1116978479695929377),(503,14905446628856175190060),(506,15385156547615750807578),(507,38387896246749454301323311),(508,9798992004),(509,74356059178275094828253334),(510,10920940888539839766533),(512,16711385173),(513,14094753694018206924847),(514,1040457421494190213),(515,140200551743650),(517,616568496767130908497800528024),(519,6863013048720970498088),(520,32039670517597262464794668),(530,959351393092788276),(531,32039670540121858879045636),(532,936832844864520327),(533,2576123542324171682465285062926344),(534,125907236134964),(535,40878142403239150834437712644406395012),(536,2576140874392818175218434517254173),(546,89464348038143194538647559),(547,262473514794756239832910438404),(548,1648378493358686254),(551,1013422629590343813),(553,828762947757178932),(556,118211795427380),(559,954875284611965060),(560,1026932878649892996),(561,1026937276696404100),(562,9187446939737511731252),(570,8301994184012500967557),(571,8302003220902126739618),(572,7859209280796557885492),(573,8539907198078586317027548869140505),(574,959382182505259060),(575,8377402720568368475406257415856166),(576,1112492474402897972),(578,123709555335313),(581,1035945575865450695),(582,15100739608),(583,4990042282926540199340384112410758),(584,1035945575865442438),(587,1117016417277452492),(592,812120100794327292644304298005),(593,1031424930250530868),(594,125907840344228),(595,1008889885119389717),(596,983027757818548724374880436228),(598,846777895552704564),(600,1012719580152844824450391343129),(601,125908377215129),(605,15053020595190753755202),(607,69521425950597087592112275),(608,1121531561642483752),(609,5030594717594445920247897218326673),(611,68009087940328049276493959),(612,1031427681042202664),(617,39553304301884672546131437626621137573016617820178),(619,108211478896886720404004943),(620,16711680064),(621,65894316423338275531956356),(622,9371981930071911170222),(624,15906668685),(630,38387896273750158727315488),(632,14094852773211485651023),(635,8449455560357066211380),(636,1112492474402766900),(637,33551602631941034418470978),(638,8302007724501015724182),(639,55617007907890002828402740),(640,1441187617638162449),(642,846764701413171252),(643,8781663611061588770958),(644,1031448572971753524),(646,828752501658509364),(647,32039854998555396720312336),(648,693320777726945260084127801352),(649,7674768868804790558865),(650,8781650092015966797969),(652,5050874648899318717852558490787880),(654,8449622213886123122823),(655,1148536116775272598),(656,32946918338680239438708780),(658,75263897317679828688773161),(666,25692699239116721896062996),(667,38387195256937462955900969),(668,609136020495963651069638131753),(669,1031441425005322292),(670,5756068781163868618805),(672,136903694671924),(675,269902968788186869195566759985),(676,68008866462291280396353588),(677,84627943648315083336130577),(682,959370087072161844),(684,6936696433976565342260),(686,75262384554052599822884904),(690,101717106917416),(695,125909249400884),(696,702645114753835061),(697,8449568153646620778548),(698,1112490274037334068),(699,1013430326977044532),(700,7932928714642998607924),(701,1013428127551529110),(702,999917328870719671),(704,125908511531209),(706,999917329071923353),(708,1130504672546816052),(711,135805055565988),(717,4259615214474626482376950595803867541219426348),(719,21103644583930785762257762267817222168),(724,6004321182859828938078344638955526),(727,2576128489249363482858006436454425),(728,1031448572635545640),(729,9076622327119615262772),(730,5152286701149666038394332898271368),(731,69219010019235597269631028),(732,9372053999211693621403),(733,89464532510094128935411720),(735,4685968444562810036279),(738,589329277375936477927898816520),(745,32040039506532928642973762),(746,38085074455495893286748226),(750,1148541614467752086),(756,119860593524838),(758,127008962355252),(762,972894631594532916),(764,15436906723),(766,945824577319918409376216924222),(767,71335072902910316207382673),(768,160950945486661509220533534742),(769,11363464594522804396052),(770,1040432131183337622),(771,267426484283635815526437519368),(773,842263300809064500),(774,8449622215536330580174),(776,136903627317288),(786,13208337187768711503919),(790,8052809885368284702762095335383058),(791,257522661737848336671320621092),(793,16711745608),(795,84633957858827069777190932),(796,1031443076219084933),(802,3468379716619109343251),(803,114861382642569566633762860),(805,860287595594170409),(806,126034317179014572138733593),(807,314473646274736963220765335593),(808,1753174),(809,32643395485580735895830550),(811,65288783381671362859958324),(812,6789226072426065182870),(817,1639370194458083372),(820,936861435589664925),(822,3568500369119495685656052648375407914512433158),(826,1116972981668618280),(827,140203236565158),(830,3992006271593737661504736379833699829975367708),(831,136903627808952),(834,34894767854671321805733466409742792947035095285804),(840,1720444882952806462),(845,3657466509564589082139235173954514767229501456),(850,1130533264211607716),(851,103374594950229797806350343),(852,115461676867485035196833886),(856,13134568225872584286281),(858,1031444175261040773),(862,1032507282617034218340138524713),(863,2109625644049759195789689912344598),(869,1835201),(873,193),(874,1736788),(875,12618036865012607426579),(876,77078282130749906077515828),(878,1000352270494106844473350889489),(880,126038486647647107367231541),(888,631424986976031819071848169606),(890,1892576),(897,123159598145636),(899,14499438108649850052614),(900,1787965337157812228),(901,1012731670886960647221872500768),(902,19647332235236435579535368),(903,1823994134176776196),(904,1842008532686258180),(906,1022576859755611986419962626110),(907,4685896380920115945494),(908,1769972931565568044),(909,9150274186628532019249),(910,3547445),(911,1013427027636887685),(912,1008892088639037473),(913,15503392792),(914,3318029),(918,3481873),(919,124826092160020613624643610),(920,8301827553025110147208),(921,8301741978034784763944),(922,8301741978034516303912),(925,3449113),(927,3514649),(928,3547417),(929,3186971),(930,3219739),(932,824250550828695592),(933,3350811),(934,828757450198941736),(935,102266460979240),(936,41210449367516711768229467078165430325),(939,3252517),(940,67405289149334536252956812),(941,3350821),(943,3252519),(945,2576128491667288976618103991812140),(948,3449129),(949,3481897),(950,10957834394281592782856),(951,3547433),(952,126035017979635242799349786),(953,14352044320389790793794),(954,1783483730447679532),(955,14499618272979467206722),(956,1819512527466643500),(957,1842030525603495980),(958,14794766178158820032578),(962,14942340130748496445506),(964,26296350433634148407255060),(968,1265563178176782358),(971,3137847),(974,3547447),(975,886396504000112941366606348311),(976,15348154995619142377510),(978,257511175503540295367743766536),(985,3547457),(986,986376289861664908),(989,28412966877236173258014740),(992,3252551),(997,3449161),(998,3481929),(999,3514697),(1002,3252585),(1003,14610298737421724516418),(1005,3800421132487614603289),(1006,684627416702812184),(1007,3948071661664790290473),(1009,255041945365640247503338283028),(1012,3514709),(1016,3449175),(1022,12618036865013211799574),(1024,1013423728363749521),(1027,1040455222470844551),(1029,3416421),(1030,3449189),(1031,3481957),(1034,13245230659421577183240),(1036,3449191),(1037,3481959),(1038,69521204585161854402232454),(1041,51177427936563469212387987540404125700),(1046,51177427936563469212387987541813526534),(1049,127001042673703),(1050,105565801275548),(1052,1860053722890649650),(1053,136354073264332),(1055,1116993323170717828),(1056,125909249663177),(1060,1108005919353659542),(1066,3137845),(1067,4685896380920317272089),(1076,136354543165644),(1078,2576128491667288976618104461697070),(1080,99135643833552435346219033),(1083,1121515609998917656),(1089,314473646274736963220564008998),(1090,10805780508),(1092,38387232159456451411697686),(1095,462801633109047799366691630839095225425926),(1096,38386604889082705694171191),(1100,487301963811353673864738312059618219671556),(1101,1031443076219510932),(1102,3800421137435417001991),(1103,15089819494550180372486),(1106,1445730799080120340),(1108,32947139699612422622429212),(1110,101715093651496),(1114,1121498015665127448),(1117,6308091860250353609142682482032660),(1118,127008962617545),(1119,136349710737540),(1120,16644841536),(1121,136901411995702),(1125,8302034746649273901084),(1128,136902620020800),(1132,14020966714974589665325),(1133,1121500773102272665),(1135,1013431976445870225),(1136,8523395679381877997718),(1138,15384967400829514850324),(1139,14647012062339038109700),(1140,26297162157932335384018966),(1142,136349240836228),(1145,32039670517597260249997318),(1156,8523220015354763034774),(1162,1544748417559986184),(1166,10330568516986596392967),(1168,12618036868861838114889),(1170,210015244501054),(1171,1540282755446382614),(1172,69219341880469543971930260),(1173,28412966809682178847457300),(1174,28412966809682178847457288),(1176,3383639),(1178,255044061059611549399232200712),(1179,3383607),(1180,18740379517029239962648584),(1181,3416445),(1184,1117016407008600119),(1185,255041945365640239257001074710),(1186,3468379716618840866835),(1187,8301953676907440742550),(1188,232759023736076107084845989908),(1189,138003206545556),(1191,3383679),(1195,1387137825643929625),(1196,11363568183911840456729),(1199,13208364209916567396422),(1201,14563876936),(1202,14563213336),(1205,4501460453284643151904),(1207,999917878962102407),(1208,8302007694811517321352),(1210,1013428127618637984),(1211,3416405),(1212,262470492295739760873408970758),(1215,1013427028241260745),(1216,14093884496543291547703),(1218,3137857),(1224,8191061518541202309262),(1227,1116976830227316788),(1228,262470492037476332793191841836),(1231,7933005284632488460420),(1233,118761685950612),(1234,1010197459362780702218998349890),(1236,13208332683068834390054),(1237,3416373),(1238,127007486189734),(1241,1391626030229389320),(1242,255046176679795866753950859272),(1243,257522057164249056065618214932),(1244,9076770979996205916295),(1245,837764099563708551),(1246,1117018058960478249),(1248,1117003218775326857),(1250,8301994186211859808392),(1251,123709488152729),(1252,3383655),(1254,950360688727212182),(1255,255046176163273525740431646761),(1256,7010483406423381401742),(1262,1715904446934171668),(1263,196271013724220),(1264,7969898747490334834833),(1266,11437553318590417354790),(1267,1855518784765788192),(1268,314467903544966811121101479977),(1269,136349911359549),(1272,972894631259349128),(1276,1117022463114641508),(1277,1724930340168548422),(1278,18135842811238431282331656),(1279,936844940499099784),(1280,1387141674270367780),(1284,11806488200064608370720),(1286,13134545706772720951337),(1287,1116984526607818884),(1288,74961001721437225607209108),(1292,3514711),(1293,26297272838396777641328665),(1295,89464348029142593159110694),(1297,11437553318590417379366),(1298,1531278304836354068),(1300,1540282755446382662),(1303,176479804424252),(1306,549700692219197857197966205078),(1307,9076816018191838306482),(1308,945824577910268267328631742508),(1309,1396163717401862163),(1311,855785096552431751),(1312,13134568225872583925796),(1315,16711598134),(1316,15385071003414905258044),(1317,99135717629532080812924953),(1321,855785096552194183),(1322,16711942270),(1323,314470321470415540720478142508),(1329,314465182133603519358027694100),(1330,1396149973036507155),(1331,314465182133603519358027825172),(1333,1265558230038773780),(1336,1265559329550417942),(1337,38386863053417298511839264),(1340,123709488275639),(1341,2629913),(1344,1121531561441304760),(1345,1031448573777313925),(1346,15237402456538739040278),(1347,136903627808916),(1348,10330415389651463372805),(1350,959370085461631123),(1351,62870636653085369849487502),(1352,257515709381291294091886379016),(1353,7674624745370176069774),(1355,7748434238013413949587),(1356,117110270566547),(1359,1121531561441165465),(1360,1121531560635859097),(1361,7969822190145161576581),(1362,986391683225854100),(1365,113260906021007),(1366,16711942208),(1368,11806208974137992618001),(1372,68916741666350639430566020),(1374,8302007728900203405472),(1378,16644276309),(1379,2039934),(1381,1013427027905683604),(1382,108313439338637),(1385,124825649627337670324174870),(1387,8523395679932774629508),(1389,8523409190731657134287),(1390,9076811514592278274246),(1392,1117010917370028164),(1393,2810153),(1395,108202698242201285109932073),(1396,63473212966837899587181743815665393708),(1397,9076757451601916141620),(1403,15033663573),(1404,9076811516241478590614),(1406,67102135271651103980306574),(1412,1040457422433992870),(1413,8523224525002509566087),(1414,255041945254959779763485745174),(1415,67102135271651103778979985),(1416,74961075566961964667256977),(1417,107602884474919767849213993),(1420,4685968442364122513478),(1423,16644841598),(1425,7969822202790015082632),(1427,6936718953624775065733),(1429,8781650092566125265041),(1430,9076811514592278274183),(1434,3911092594130207391760),(1435,210015244632126),(1437,2398355975300804935697),(1439,62871559003799854209179781),(1443,136353871487108),(1444,1720444884831576111),(1445,103669226418631032005124134),(1446,1396146124343336982),(1448,10330568516987066195975),(1449,10330559509787811454981),(1452,968378385771675814),(1453,122056328028307),(1454,13134550210374361849933),(1455,118211795779732),(1456,99135754491495030974652441),(1457,1441221704109482016),(1458,207993875794555024665588318212),(1459,108312969494662),(1461,6003850750531335441474915779387398),(1462,89464348029139843910148101),(1464,3209972179399069605907),(1465,10367538570177045381128),(1467,1108012517295775942),(1468,180758892994059742028555821076),(1469,932341890627543180),(1473,14905446628855839596585),(1474,127008761110703),(1475,38387896201692564689485856),(1476,314473646274561299195126587417),(1478,49186425787276915460773513362661474312),(1481,31133566412661804285370376),(1482,4259959615288764818767907448725424471668170814),(1484,136354073288905),(1487,16711975012),(1488,1117003217700716560),(1490,255046176679795871702692831273),(1491,1616826354777866278),(1492,4501491978483175751712),(1493,136903627808964),(1494,262474119257666047147497807878),(1496,3136189716049103593478),(1498,38385793119740276307787798),(1499,15053020592441974685762),(1501,972890232943943813),(1502,9076770979996205965513),(1504,68916741666347340694356100),(1511,2576128491667288936085707815362606),(1513,210015244632158),(1514,7564011834922329342097),(1515,936844940499099788),(1517,6493974569610130817159),(1518,13134550210374361784393),(1519,3456759802610970293228846808983953707041439748),(1520,886464203882927368394676707396),(1522,1441187617906565137),(1523,1126021967331893405),(1525,1711434935858372661),(1526,38385793119740276307787796),(1528,9150274191577006022788),(1536,7969898764533436194951),(1537,972878684850626695),(1538,7969822190145161560199),(1539,7969961814928219381908),(1540,1013428127954239645),(1543,1121496924476006553),(1544,129757876101284),(1547,9076770979996407218326),(1549,67101360440841615252308116),(1550,10330505479785952739345),(1554,1121531561575522488),(1555,9150409305613543809165),(1556,31133566480230643780583444),(1558,14130674378808127684616),(1561,12617964804669589348377),(1564,15385156568508351029298),(1565,118761551708293),(1566,2039875),(1567,103064763508823717417771046),(1569,1031448023216103557),(1570,31133049917338539434254358),(1571,8301967182757513920662),(1572,10330469431197724491796),(1573,1013431976446255264),(1576,1031441426750275717),(1578,1031444175261311109),(1579,93393356942914879471820836),(1580,9076770979996205965462),(1581,123709488177287),(1583,36875853429412795251048468),(1584,1400686560898859058),(1585,8191340761509577040022),(1586,1062976519612522641),(1588,11806208975237504278545),(1591,67),(1592,15385134050509878386741),(1593,89766579484054497595400233),(1594,69218862224589580804358277),(1595,1121518367436087431),(1596,1035927981531652233),(1598,10330505479785952755729),(1600,1724912745834659862),(1601,1441187619047448601),(1604,1013431976446238880),(1606,8302034751047589240992),(1607,118761551200403),(1609,1013428677374501024),(1610,11437553318590417354774),(1613,7563957791726800871560),(1615,68009493665100585403318407),(1617,136903627563161),(1620,1013428677307343008),(1621,1022421581367271574),(1622,68010047175511386971357332),(1624,7932955736241568268438),(1629,8302007711856162185364),(1630,7969880750134456926341),(1631,136903493345433),(1632,1013428677374115935),(1634,136902688039065),(1636,9150490364358582894632),(1640,99135754523020228232028167),(1641,126457260597391),(1642,1148536114761842854),(1645,15302664292),(1646,123155571204228),(1647,8301958157414907936913),(1648,51177428023221085793878941840464576518),(1651,140203236565190),(1653,1837528577726857282),(1654,1117002668414541833),(1656,1026935627428962436),(1657,1387141674538803220),(1658,89464347903048400192700433),(1659,1031444175731146949),(1662,3468379739159299039239),(1663,62266801009150399167463567),(1666,107598235323386772274618404),(1668,828762948495523990),(1670,8301827550826086908040),(1671,10330469437794794242065),(1675,1000352270494106844472881258528),(1676,118761551274131),(1681,7416370328337436999816),(1682,8301940153461960220805),(1683,2398315440155648008200),(1684,1607818055877165076),(1685,118761551454356),(1686,108202661339699891323461673),(1687,67103352950413652806238343),(1688,6267579037547715788584909581811756),(1689,2576128491667288936085707345477676),(1690,1950094376940568624),(1691,31435871731111196889522201),(1693,1116979029519540358),(1695,107),(1700,1035951065436594247),(1702,12618036865012607639574),(1703,999917878961954963),(1706,1067448230181314708),(1707,7674764365205163180177),(1710,1062975417751773317),(1712,11806488200064071442464),(1713,7859218287996550979732),(1717,102266460979345),(1718,89464237222577361335427080),(1719,1108016365720846471),(1723,11437445230550093045801),(1724,2576128491667288976621953020477446),(1725,11363685274753373151252),(1726,136903627710648),(1730,15101132872),(1731,1121518367436087458),(1732,8302007711856162185352),(1734,124826276812127629019258942),(1735,314467902954585432369475788848),(1736,2150190453584401461496005454520324),(1741,15237474523479968129046),(1743,15384967400829514850329),(1745,1441255788969967664),(1746,11363649245956354228265),(1747,1724914395572043824),(1749,12544240880419607224340),(1750,169328750534692),(1751,1396149973305188390),(1752,126034243319974085320417305),(1753,14647106643980540108804),(1754,12618144960200965808201),(1755,732894054785826105828500078600),(1756,2150098845719447346883892655210500),(1757,107598235323386772274356229),(1760,8302034751047320445073),(1762,15089828501747556081668),(1763,208914457518133),(1765,14905541226988472623148),(1767,13208422760010325221414),(1768,15089733919008555704326),(1770,93696436884977388666396697),(1774,6653432566578965862610439078215684),(1775,8296352310013454361379438493581316),(1776,208914457567291),(1777,14093884496544365289527),(1780,11363649248705133256724),(1782,12618036868861837647879),(1784,11363487112520941248532),(1786,7305658333200229924999),(1787,65289115526649130328965268),(1788,1783483732259881026),(1789,1216014784571498502),(1790,108202919607636518030991401),(1792,74357719596934553090506952),(1793,12101532538946816909380),(1794,122406432757867286043369478),(1795,12544240881519320178708),(1797,1711498158716493877),(1798,262466865185996300688509943812),(1799,59243416400319521383055493),(1800,14905446628856040955950),(1803,1013430327178821792),(1804,13134550211474074664996),(1806,105015642783906),(1807,140203236565127),(1808,8449590689239293116622),(1810,7084400999202511085715),(1811,9076816015442857910427),(1812,257511175503508768520681955336),(1814,16711843924),(1818,123157584470148),(1819,15089819494548301324294),(1820,15053115181229429940290),(1821,255041944922882352690147565590),(1822,1720497661725384759),(1824,55616233081574213760229397),(1826,163),(1831,2150170653798176453410861072367660),(1833,1035942826683719814),(1834,67103315912816914985099409),(1835,136351724003460),(1837,14942245541958624911366),(1841,1116978479696093205),(1842,1013427027301343385),(1844,262470492037431292398066303005),(1846,131407143542980),(1847,127008962699471),(1848,2080894),(1849,14130777953351474946080),(1851,1040457421293019302),(1853,8302034749398523125920),(1856,9076811514592278274198),(1858,8449613206687674122437),(1862,127008962617540),(1864,14647043593583743614985),(1869,1013431976446263441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715630 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146402586591189 0x6441cd88a1032a 0xc5d88c288097 0x91c1fc8903007a) (w 0xddc70e83330676 0x228446286b906e2 0x8ac2998007120a 0x17cc31d8c56832b)) (q (w 0xf3419389030686 0x14661158243048e 0x6bc0d889bb07f1 0x24322f3c1f103ea) (w 0x179c1f4840701a6 0x1e1c4988a290b9a 0x171c1a1888d110a 0x228447183cd064e))) (q (q (w 0x1bf446a817b120e 0x101e003890508da 0x12645f084cf0ba9 0x1f3c51486cd0d9e) (w 0xd7449889c91072 0x341431788091022 0x17cc31d80030876 0x1464203824b1206)) (q (w 0x1bf446a890711c6 0x1c48288f108da 0x6242ce88fb0a66 0x101e025822b0322) (w 0x133e7208c291205 0xa7c2ae8243048e 0x8ac20388c5032a 0x1c48288a10096)))) (q (q (q (w 0x23ec29988f10736 0x12e0c881890b3a 0x8ac124824d099d 0x1c48288f10736) (w 0x6242ce88fb0a66 0x626025808b0322 0xe6c3a6855d0555 0x624025808b1142)) (q (w 0x140458189043e 0x12e1cd80070096 0x32f401c8161043d 0x1c2b18005103a) (w 0x12c2d280970736 0x16c34584b4800b 0xaac1578cc5043e 0x169404b839b000e))) (q (q (w 0x23ec34f80348073 0x92c25986c9121a 0x1c48288e3059a 0x25c1cd86fd11aa) (w 0xd602580390b4a 0x68c169825b0315 0x124402d8059055a 0xe6c0038bc11572)) (q (w 0x16601c85a5012e 0x16e09b8cdd0345 0x68c0fc80ff05e5 0xab4145815f1802) (w 0x16c12d82bb05a6 0x16454086b3121a 0xe6c00388c5006a 0x1401c85a5012e))))) (q (q (q (q (w 0x12c66285630096 0x35dc09b818a800b 0x218c63487a9126e 0x68c0d288850412) (w 0x2c4c2ba403587e2 0x10cc22a80371016 0xd9440e8b670f2a 0x51c66e815f02b2)) (q (w 0x231413283f1006a 0x2a8435986b9121a 0x235400389050ac6 0xd62d280050dfa) (w 0x14dc091822f07c1 0x68201bc5a50bf6 0x363c2e38123110a 0xdc48184b311f6))) (q (q (w 0xc44379890d19ba 0x234462886307f2 0xd404085250126 0x2354003890511c6) (w 0xd62d280050dfa 0x170c08c81091c19 0x14cc1df84f1113a 0x8c48184b311f6)) (q (w 0x1dac40d8a1910c2 0x1e6c3ce89ab1016 0x241c4f287950f32 0xc9c37e88d502f6) (w 0xe2c462826505d2 0x1c4828005006a 0x1dbc50f402394aa 0x34b44e78415103e)))) (q (q (q (w 0x11b431f8265174a 0x1ae44508aea806b 0x62c0b08380806f 0xde17486b9006e) (w 0x6e00d876d07f9 0x25e42a985c70236 0x224458683dd02a6 0x2d2c6da8c3f0a66)) (q (w 0x99431f846d07e2 0x17c21588628073 0x6840d181f90412 0x51c6a68c448097) (w 0x23ec2ce81370096 0x9941f88b4b0072 0x241c1748037118a 0x18fc37e88d502f6))) (q (q (w 0x8c478846d000a 0x1bcc4868007120a 0x28041498ddc806f 0x47470887bd038a) (w 0xefc1fe870f0e22 0x206c3d48dfd0ce6 0x54c4d5876b0f9a 0x1e543cc893702aa)) (q (w 0xc9c51180d3188a 0x238c132803507e2 0x2414236863f120e 0x382c3094035800e) (w 0x235401b85f10d1e 0x30e447d40398dfa 0x231449d8039197e 0x1bcc4868037006a)))))) (q (q (q (q (q (w 0x2354002802311e2 0x25e201cc17b0dfa 0x32fc24e88fb0212 0x188c13382910ce2) (w 0x11b431f89070c4e 0xd44628007120a 0x8c47886f3121a 0x140bd86fd11aa)) (q (w 0x1334287404b806e 0xa6c24f831100b3 0x55c133806519a2 0x1a542b589210ba2) (w 0x1fbc40b8db50096 0x8c401c87670f92 0x36941a189030456 0x11b431f890711c6))) (q (q (w 0xdc01a8007120a 0x8c47886f3121a 0x5ec37e88d5000a 0x1bf41e688d48073) (w 0xe601b80390097 0x6741bb804f0511 0x45c4428161181e 0x1ae40038cbf11f6)) (q (w 0x231407f83250716 0x23c4379890d006a 0xdc0bd86fd11aa 0x2daa02dc0050046) (w 0x18a4569830d04ce 0x1dac3c389c91a62 0x334444f40658f1a 0x1fe40e385cb0aa2)))) (q (q (q (w 0x19c425d87730e16 0x1b345f584d500ca 0x1f343d588531b6a 0x1e344d5871d1262) (w 0x12c02d80390f0e 0x11b431f890711c6 0xdc01a8007120a 0x8c47886f3121a)) (q (w 0x5ec37e88d5000a 0x1bac26a8b948073 0x1ecc49d81d910ba 0x207c40b881b07d2) (w 0x8c4130862711b6 0x1a5c19583290466 0x37c41a28349064a 0x11b431f890711c6))) (q (q (w 0xd44628007120a 0x5ec002802311e2 0x1bcc48686cd0072 0xdc37e88d5079a) (w 0x381c0e1867c8097 0x14846e583290e5e 0x1e144e4846d007e 0x1b345f583cd09aa)) (q (w 0xa5a02dc9311b6a 0x196161822d061a 0xfc338805b16c5 0x58426a80651a62) (w 0x1eac429840317d6 0x253c3b587cd0fd2 0x1e343c789ab0e3a 0x1b341e6804b0f0e))))) (q (q (q (q (w 0x18fc48388a111c6 0xe2c003890508da 0x243401b8035118a 0x1401188f10de6) (w 0xe40bd86fd11aa 0x8e1258452800b 0x33ca002c0051215 0x13bc2b44035878e)) (q (w 0xfbc6d740378ad6 0x47a01cc30d1706 0x3874185403f89aa 0x228412482431c6a) (w 0x2c403d8bda8097 0x2a6458783f90636 0xebc155405b840a 0xdcc16a82a680cb))) (q (q (w 0xfcc3398b368103 0x4081882281a7 0x1ae42cc84c08003 0x45e4d983488213) (w 0x317c1958d911131 0x290432f85bd0dbe 0x1e1c3c689c9101e 0x26dc1a484410886)) (q (w 0x14cc2f9863d0466 0x11cc538891c8233 0x1894727411d829e 0x295c375895f17a6) (w 0x18220abc6cd0be6 0x197c4ef865f046e 0x90c157415987a6 0x57e13a804f0582)))) (q (q (q (w 0x1ac20c4c27701ed 0x14741fc418b9016 0x11541fc41919886 0x68e0af82a6832b) (w 0x123a0e1c5170015 0x334c0f741c5965a 0x7de06281f6838f 0x1fc104c08b07f1)) (q (w 0xebc1228748843f 0x91619d821e846f 0x159413c81770af1 0xa2e00288fe84b7) (w 0x8fe11f8757104d 0xc5c0d18209055d 0x143409784ff0c16 0x191a104c24b115a))) (q (q (w 0x31c005423f847e 0x1b4419687708523 0x1e043a287190352 0x14a44ba41a98626) (w 0xd408f81d88527 0xa6e22a8e0e852f 0x195a14fc5871b81 0x25c45682cd8426)) (q (w 0xa2c43c42d38b42 0xca6126840485e7 0xbaa1a1c5230015 0xc6c07242eb866a) (w 0xab218dc2050162 0x37d21b9c31704ee 0x122413e807b02e6 0xf1e17e8288875f))))))) (q (q (q (q (q (q (w 0xf8609c8b27068d 0x28da1f7c2b909ed 0x22414d4405866a 0x2a8c05c429b84aa) (w 0xf1e02983c68173 0x47a029c0530511 0x192a203c6e50b86 0xfe220ac6771c3e)) (q (w 0x1ec04381cf035e 0x10ae1918c9b0166 0x31d2220c24b0551 0x14846e34453849a) (w 0x1442be42b38566 0x4d609a83f880a3 0x81464d829101c5 0x2a148c32301c7))) (q (q (w 0xc8c64d80e30a36 0x12462198668891f 0x31c54985e515f9 0x391410281750a36) (w 0xb0c19c840e893f 0x3092207c37506e2 0x111a259c6c50712 0x1c7416244cf804a)) (q (w 0x81424744ef8f66 0x26ac3d8823889ef 0x133a11cc7390e7e 0x26ac47283491bd2) (w 0x253c3488daa899f 0xa4443244ff92ee 0x3ca148cb991742 0xfe2079c00b0bf2)))) (q (q (q (w 0x1b8442c450d9532 0x103c6e545199302 0xdd2207ce4507d2 0x391470e82c10672) (w 0x8cc6948a0c8673 0x14962f1800a8a3b 0x3c229bc5e51d09 0x3c60b485910716)) (q (w 0x1bec1c5c5371205 0x157637d89048aa3 0x10cc07f85510a3a 0x1c6c38bab150e) (w 0x15467168e45079a 0x243446286cd0a31 0x1bcc2e686fb0712 0x14fc6c385830cfe))) (q (q (w 0x15447168e45079a 0x93612682a88a33 0x116c18f81450765 0x2cc5eb84e309ba) (w 0x81400586650a4e 0x29ec5584145893e 0x51222dc54b0553 0x1c0ba83e51092)) (q (w 0x231422d88630d6e 0x23c41e189030086 0x241c1e6854d0826 0x2d621f2c6e710f2) (w 0xfe46a7833b03d6 0x2eec1088bd70512 0x127c102800b0166 0x343a0f5ce450a5a))))) (q (q (q (q (w 0x21240f542a98552 0x7ae35b800702ea 0x23122a8c9e90085 0xaa4431855103d6) (w 0x241448383cd07ca 0x295443c84a7000e 0x1c006853883d7 0x71c2be400d8d6e)) (q (w 0x5142a285e30366 0x8140ba86c7001a 0x2314431858d000e 0x104c37385510552) (w 0x241448383cd0a9a 0xf0c48184a7000e 0x21e40f5858d11e2 0x1d641ba41c794aa))) (q (q (w 0x12fc19d85270166 0x1adc00381450016 0x51624f820502ea 0x15142f180511ca9) (w 0xce2028ce45040a 0x21c5eb84630cd2 0x123c0a285270166 0x81424f80510016)) (q (w 0xe2435b80070646 0x8fa028c1750966 0x1ec41628145887a 0x24ec32688e503d7) (w 0x27f439c873f1356 0x218c1c780710a96 0x104c25988f100a2 0x1c48283cd0a9a)))) (q (q (q (w 0x1b343738879094e 0xfc438a878680a3 0x158c02888c5077e 0x16f425388e3120e) (w 0x14652a81c70b86 0x14620e3c8a50835 0x1e5c2fe405180a2 0x238c48383f11446)) (q (w 0x3c4462826514aa 0x1c48285630406 0x80c0b1829481e3 0x14407885910736) (w 0x1bec28c85c30b7a 0x31c42a783be80a3 0x3c643088590e3a 0x31642c0844b01e5))) (q (q (w 0x15c429e81410606 0x2eac2c18a871876 0x38b435b80070a7e 0xe2a079c0510802) (w 0xf3400389050a3a 0xe6c54f41418866 0x2a1c07f81410d6e 0x391447d8d871756)) (q (w 0x14407984010df6 0x3ce53c88cc80a3 0x20ec0e2869d17cd 0x177c60485230a2e) (w 0x23f42bf80130c36 0x2b5a0a0c0511216 0x50448b85df1876 0x242c47e857f0a7e)))))) (q (q (q (q (q (w 0x2720a0ce4500a2 0x199c06187311aba 0x3954549831f0162 0x10c43288cd0a5e) (w 0x23dc1e1845b1226 0x242c2ef82070526 0xf340a0887f1236 0xfe20e2ce4500a2)) (q (w 0xc6c056823f80f6 0x391424f8e55097e 0x17cc07885fc852b 0x170c2de804307e2) (w 0x14bc14a40f18d9a 0x7aa14ac2070bbe 0x26ac49d8d9f1b62 0x152c4fe87390e7e))) (q (q (w 0x4544328ced03fe 0x23320f5c8f7079a 0x158c48b829501e2 0xa4c0f588eb1236) (w 0x1b340e2890b040e 0x3c6028887f0282 0x126c37784e91669 0xf346cf87c910b2)) (q (w 0x10cc21d89f8852b 0xb84346866f052a 0x6bc5ac81d307d2 0x17c1fc84670676) (w 0x2b405888e10546 0x5d472a827b0636 0x23dc2ef88eb1236 0xebc191852f01a2)))) (q (q (q (w 0x81c14981eb01e2 0x21fc0a086cd1216 0x34672281c500a2 0xfc46d888590bf9) (w 0x23dc06888cd0086 0x242c2b182070526 0xf3443f88eb1236 0x1440a085c30b7a)) (q (w 0x10e028890b163e 0x1514740869d0755 0x17bc55e834301a3 0x162c2ef89c702c6) (w 0x14448580430426 0x8407988fc8087 0x224c48d890b0b8e 0x10c1f580510086))) (q (q (w 0x1444858b1f00a2 0x1442ef890a81e3 0x17bc297886481e7 0x233401081f903fa) (w 0x162c48d80f30b0a 0x171c47e890b01e2 0x2c7c02880431126 0x2ab4021c0511216)) (q (w 0x3c61e9860280a3 0x3ce74888e70309 0x1832028c0511215 0x1420a0c5d70bb6) (w 0x1bec02188dd0dfe 0x9e41bb404380a2 0x1abc1e38cb080a3 0x2a0e2ccd30afa))))) (q (q (q (q (w 0x7ae2c3857b1d02 0xe0a14ace450581 0x39141eb42a39c8a 0xc0e7228c1a8583) (w 0x38721a1ce4508f1 0x391451a43839c8a 0xe6e72289088717 0x358a1d7ce45161d)) (q (w 0x391423b43c39c8a 0xede72283b6878f 0x2b5a1e9ce451ca9 0x391416a43d79c8a) (w 0xf967228d6a85ab 0x267a022ce450089 0x39142f344019c8a 0x826722820888b7))) (q (q (w 0x10ba02dce4500b5 0x39143a7442f9c8a 0x68e72281a288c7 0x57a040ce450101) (w 0x177c1e9415f9c8a 0x11e60e281f488ef 0xac2247c125043d 0x23416e42b18906)) (q (w 0x11e2046c3a9094a 0xf2c5bc42dd82ea 0x29e05387dc88f3 0x120e1538c79055d) (w 0x232224fc31f075d 0x7dc0fa44a7843a 0x4441d41f786da 0x21a474d436d9c42)))) (q (q (q (w 0x226a108c2110967 0x19ac27140118022 0xdc22344bf8176 0x1ce43f78183003e) (w 0x45411181d90aa6 0x124c2de85c30a66 0x88e6d68260806f 0x98602f84f719d9)) (q (w 0x159a274c67509ed 0x1cdc4d5893112b2 0xfac08681870e72 0x5e402189011126) (w 0xad4734451990fe 0xf342e785d10806 0x1cfc3d88737129e 0x1ce44d5810d006a))) (q (q (w 0x246c4758b1f056b 0x10c48088931216 0x1f5a28ec17910fe 0x149e2e785d10b92) (w 0x61c0a58e91163e 0x246c475851d0302 0x224c086890b11ee 0x21fc02183eb1202)) (q (w 0x33c58f451d82f2 0x10c48088cd02a2 0x14e60bc890b10fe 0x107c67582c90ef5) (w 0x1b940698b630593 0x1cfc49d894f0f62 0x14f636687390e6e 0x2a9436d82df06c5)))))))) (q (q (q (q (q (q (q (w 0x311a2a2cbe70f6a 0x33ac5d4454b8812 0x152c1c582c31b96 0x12ec26585451076) (w 0x53c6e288fd0e1e 0x3fc08a8103028e 0x23ac0c381851512 0xf3443f84131236)) (q (w 0x173429c890b040e 0x17442e781790d9a 0xb222a7c0431202 0x1ec43728b630806) (w 0x1cdc39f893b129e 0x1b342e8854f0e72 0x10c480891b11d6 0xe2a164c179079a))) (q (q (w 0x153e18d89ff1cae 0x17c67687350a5e 0x14e437b891f0592 0x147410385cd10fe) (w 0x1040d445399216 0xbb44d5893b0206 0x2ed4047879507ce 0xc9c0a88dd507e2)) (q (w 0x13a2020c6cd079a 0x45447e8a990a8a 0x5e4209887f01fe 0xb2c201877a8353) (w 0x253c3d8803519d6 0x1cdc39f89ab03b2 0xf340c181170e72 0x16c2d585ee806b)))) (q (q (q (w 0x51c02dc3af015a 0x10446681a9006a 0x246c47585cf0ba2 0x7042e680431202) (w 0x242c297851d040e 0x21fc29c81ff10ca 0x1cd42a740ad82f2 0x2b4020805f119a)) (q (w 0x14bc37b891f0b9e 0x81c29c81ff10ca 0x21fc02189011236 0x7042e6890b02f2) (w 0xad40c340ad8a3a 0x23ac44983eb021a 0x10c0bc89011236 0x21fc47b80ad00ea))) (q (q (w 0xbb63ed821c822f 0xf9e36688a90dc9 0x104c1d98c27075d 0x20ec057809c8a3b) (w 0x355407180c70186 0x151428e831f151e 0x104c07f811511fa 0x219429782070b9a)) (q (w 0x1d408b82c903fe 0x2b417688cd1216 0x240443f817911ee 0x6ac41d40af8086) (w 0x35540e7802f0366 0x31c398802b013a 0xae18f8a8f0162 0xd40a383af01ba))))) (q (q (q (q (w 0x14bc17688cd015e 0x81c16481ff10ca 0x246c47585d1022e 0x173448580431202) (w 0xd5c43f88f700ea 0x2c7c0bc8413015a 0xb0c51c40ad9216 0x1bdc234839b123e)) (q (w 0x1a4c48b851904f6 0x253c4ac89571242 0x1ce439b89ab1262 0x25240c388cd028e) (w 0x224c1f5810d0f12 0x21fc02188f71202 0x2b40bc83cd1216 0xb14670803e815f))) (q (q (w 0x1cfc4d581d90f62 0xfe1e681870e72 0x35406c84eb1bf5 0x1ebc4a7872d17a6) (w 0x1de436e830f0f52 0x1b345c383ed07e6 0x6a4215886881ab 0xecc05180d510ca)) (q (w 0x1c3c39387790586 0x3fc08881030e0e 0x2e1c1f983ed007e 0x104c48d88eb19fa) (w 0x2bc10383cd11ee 0x215c46686cd1216 0x24040bc887f015a 0x19d439a40a38086)))) (q (q (q (w 0x16a06ac16b1cae 0xb2c0a2405b840e 0x7644728db10692 0x3661e689ab1276) (w 0x248427880f517a5 0x1eac3f788590806 0x38c07f80d881c7 0x73c47e85330b7a)) (q (w 0x38433a81e51532 0x21a426580b31936 0x14bc19180d500b6 0x233405181ff10ca) (w 0x240447586cd10ae 0xf3443f804311ee 0x2bc10380ad02f2 0x16e4858b1f1216))) (q (q (w 0x8c4051c3ed1b71 0x191467e8b8708f2 0x224c1f5810d1a4e 0x21fc47b891b11d6) (w 0x240402d80ad079a 0x2be0bc86cd0086 0x2f4c52584b90891 0x253c3e5826f0b96)) (q (w 0x1ea43d6896b0cc2 0x2e0c68b8dcb008e 0x1c3c41787bd0ff6 0x44408187071ba2) (w 0xfcc1f6803f022a 0x1b341e68cfd170e 0xbd4119829681b3 0x253c078834909aa)))))) (q (q (q (q (q (w 0x1ce439b89ab03b2 0x81c01540e1879a 0x144c144402b8a5e 0xebc113837110d2) (w 0x81c06e802b0706 0x3840c140e38a5e 0x45c07f81ce822f 0x2ac5eb82950362)) (q (w 0x51c0b88e570056 0x7fc432852f01c6 0x2bc0e0820701b2 0x246c4758857119a) (w 0x21fc02188f71202 0x16c1ab80ad1216 0x242c58f81790826 0x196c337868c8057))) (q (q (w 0x214c43086e517a6 0x2e1c3878dcb09de 0x224c1f5810d0c8a 0x2b41e6891b11d6) (w 0x242c297806b00c6 0xac03a8ced0646 0x10c480887f11ee 0xeba02dc1790d9a)) (q (w 0xc6c06a80638bb2 0x215c466805b09ee 0x2b40bc80431202 0x14bc47b807500be) (w 0x242c43f802b19da 0x149a015c90b163e 0xad40c380670e12 0x16e0a5814f021a)))) (q (q (q (w 0x27c402d84b310c9 0x171c62488fd0b26 0xad40c3805f0a52 0x23ac48d802b1216) (w 0x5e41f58893021a 0x8ec021890110fe 0x1ce42678dca80b7 0x2b608a81870e1a)) (q (w 0x14d2057c3cd0471 0x6046e2801d003e 0x4541e680ad015e 0x170c25d87850a66) (w 0x110c3528912803b 0x14d40da82e105b2 0x6bc118866903a6 0x2dec58880950956))) (q (q (w 0xebc058831f1a46 0x51c0a88dc5119a 0x12ec2998115079a 0x7fc43285ef0b86) (w 0x81c73d88fd003a 0x174448585290b9a 0xac249805b0b9e 0x23ac48d80431202)) (q (w 0x7c200fc17910fe 0x6cc46683831cae 0xa44020831b0e6a 0x740ff88650382) (w 0xd402f84930b9e 0x23f408a85d1003e 0x14a42e682071cf6 0xac02d89011216))))) (q (q (q (q (w 0x246c43f81790086 0xe9c07640ad91d6 0x2c441a283e50f0e 0x1a438480e70656) (w 0x7c01a80ad00c2 0x1d1c00e81ff10ca 0x14cc2e18df90efa 0x81c73d88fd022a)) (q (w 0x173c2e8890b0a52 0x21fc480891b11d6 0xf340e085cd0926 0x5e4021802b00b6) (w 0x2f4a00fc90b163e 0x253c3d58853014a 0x33843c389ab0e3a 0x171c47e80831226))) (q (q (w 0x247c3668a6307e6 0x242c294891b11d6 0x4344a4814f0056 0x224c1e5801f07d6) (w 0x21fc021890102f2 0x35ea01ac90b0dee 0xc3c3d580471356 0x1c2438787750dba)) (q (w 0x18a02dc3cd00ce 0x219429482910636 0x1dd4161822680c7 0xdc406e87090512) (w 0x27fc031835700d2 0xfc02f805b10ca 0x25244a28147029e 0x14a4209891b11d6)))) (q (q (q (w 0x81c02189010056 0x3a4466890b006a 0x298c1f683f307d2 0x5e400f83cd10fe) (w 0x354031405b923e 0x1432031c8651742 0x1c7467040678e3e 0x299c48988610612)) (q (w 0xb8416c86a50d52 0x7c40e981b507d2 0x2dec25581af0cd2 0x2c418f8d231622) (w 0x246c47583af0bde 0x38448e8529079a 0x104c0318357040e 0x233402d81ff10ca))) (q (q (w 0x7c021890110ae 0x21fc01580351216 0x17fa052c179123e 0x124411340ad8cca) (w 0x46411989170a6a 0x29443480ad1226 0x37403388fd0a66 0x14a41e6891b11d6)) (q (w 0x18c1ab8865040e 0x240448f8857119a 0x21fc02d81ff0086 0xac01a890b003e) (w 0x20b2052c1790826 0xfcc3fb871d01e2 0xc1c47e8a67124e 0x5ac0b88b1100ce))))))) (q (q (q (q (q (q (w 0x38448e80a5028e 0x23ac42b88cd00c6 0x14a41e680351236 0x10c480802b1216) (w 0x7fc432891f003e 0x83c0bc887f00b6 0x81c4348e7a803f 0xac48585291596)) (q (w 0x45447e80ff006a 0x1ba200fc87f003e 0x914032402b93f6 0xe1c361827b06ee) (w 0x16e0928134806b 0x2145f840638186 0x19e20485b480cb 0x116a042c08b117d))) (q (q (w 0xcfa052c1ab097e 0xc8c0488d0d00c6 0x17ba031c20b0b2e 0x244686806303d2) (w 0x7f4432852f0646 0x82c37b891f0042 0x5e420988cd1236 0x18e00f890b0b2e)) (q (w 0x21a43da84970bdd 0x84c2cb828f0066 0x87a019c1311cca 0xcc45f89c51a32) (w 0x224c00f890b0b2e 0x6cc181406380c6 0x23f42cf8b1e8123 0x246c47588f700c6)))) (q (q (q (w 0x242c00f817b1202 0x2b646681790086 0x253c057ce3d1195 0x7c07f83bf0f0e) (w 0x382c34640d59216 0x1e54183866f1276 0x51c64a8bb5011e 0x23f42e380d50ea2)) (q (w 0x247c1e686cd00c6 0x104c193820b0dee 0x168429488cd02f2 0x18e485801f015a) (w 0x82c65d848f1645 0x18c4858597070e 0x30a4489408f803e 0xc74152822b048e))) (q (q (w 0x34ec13c83710706 0x22147208893033a 0x23f429983870b8e 0x18c01a8917011e) (w 0x23dc0218901003e 0x2b600f806302c2 0x10ec31d88151351 0x9741c189291226)) (q (w 0x1a8435589cd06ea 0x224c0d78d3b01fa 0x23f41c385c7110a 0xcec03f805f011e) (w 0x56c01a891708da 0x7c03180ad043e 0xd647b80431202 0xd42d080971b11))))) (q (q (q (q (w 0x242c00f8063070e 0x18e6d98df8806b 0x23e485820b003d 0x3fc02d871b17d9) (w 0xf2c04781a50342 0x224c0f388dd051a 0x242c2cb88cd006a 0x1bfc1464097803e)) (q (w 0x25c10981310342 0x7c4858597006a 0x1e544d58030812f 0x224c0f388dd192a) (w 0x112018c3271236 0x51c01886ff051a 0x242c4668035012e 0x20ea018c23b003e))) (q (q (w 0x2302022c8690122 0x246c475891f0b3e 0x242c47b801f02f6 0x240401888fd119a) (w 0xc648586f70086 0x37e4192822118bd 0x3fc69d81971616 0x14cc00f891b11d6)) (q (w 0x245c0218901079a 0x25e2e388fc8123 0x2b6485801f0b2e 0x16ec2e085c90d09) (w 0x253c1a0876901a6 0x11c3d487ab0f5a 0x237418881fd0a02 0x23f41ea86cd03ce)))) (q (q (q (w 0x2b448d88eb0b8e 0x224c48f89170c7e 0x219447b803500e6 0x244c1a087a081ab) (w 0x137c12e82570c32 0x10a46fa82e3016a 0x2404092805b00ca 0x23dc01a863f0086)) (q (w 0x7c29784b3051e 0x6e41f240b59216 0x2f5c26e854301fa 0x67c69584df00ca) (w 0x12cc24580b50ac2 0x14bc0568043090a 0x245c04783d501aa 0x23e449801f1216))) (q (q (w 0x23a05ac66f166d 0x224c2e388fd02c2 0xd6a047c01f0062 0x36b4161811f07e6) (w 0x18e4608822b04ae 0x1af448985c10b92 0x196c47e894f1356 0x11c2e387a90f56)) (q (w 0x237418881fd0a02 0x7c475886503ce 0x1b341ea80ad006a 0xda2023c91f11ee) (w 0x17c5c640d5898e 0x35402d819f1a56 0x1d9c42c86ed07d2 0x244c11986410d7a)))))) (q (q (q (q (q (w 0x12cc2f7818f0b9a 0x385c0b086cd0d86 0x171c47e852f07aa 0x23dc01a891f0062) (w 0x23c0238217015a 0x83c00f890b1126 0x35b41a08766808f 0x21a4625804480b7)) (q (w 0x16c489816108ae 0x165c7328131079a 0xc4447b80730426 0x11c37f88dd006a) (w 0x11600f80311216 0x253c1598403080d 0x16f43d9893b0b86 0x12743e887c90f8e))) (q (q (w 0x94c0cd803b0866 0xa241fc8371016e 0x11b40df80cb1a76 0x13141e686cd00e6) (w 0xb0c15e8b5b09ca 0x5842a585e10716 0x23740f689130426 0xc448580470dfe)) (q (w 0x18fc02288fd003e 0x247c47b8035122e 0xee47580431202 0x170c6da852117d5) (w 0x1ea43d589311276 0xb0c01d83e90832 0x13942f0854b0716 0x23ac0f683110426)))) (q (q (q (w 0x10c48083cd0d9a 0x242c02386ff11ba 0x18fc02288fd02c2 0x247c47b8035122e) (w 0x1ff201dc031003e 0xf447289311762 0x127447687c90f8e 0x1994052843318aa)) (q (w 0xd64631883b0a46 0xd431f846d0426 0x24041e688f70a66 0x242c37f88dd0086) (w 0x7c5ad803102c2 0x166c5f5403d808e 0x24ec2e18db501a6 0x1eac498894f1b1a))) (q (q (w 0xe0c20c82c30f52 0x16e1e686cd07d2 0x33d42de822d15d1 0x1fdc50c876f10be) (w 0x173443489210996 0x23f4366853311d6 0x23dc01a863f008a 0x1bfc46e80431202)) (q (w 0xec27e408f9216 0x244c0398213007a 0xc440f6805b02c2 0x7c02386ff11ba) (w 0x10c480890b0062 0x23f404788eb1236 0x23dc01a863f008a 0x271201dc91f122e))))) (q (q (q (q (w 0xc40b08a9900ca 0xf6485801f008e 0x194058831f0e61 0x16e0b08b5b075e) (w 0x126437484eb1669 0x138c3e6885f0866 0x2cc33287f31432 0x16c2e688691242)) (q (w 0x23f429981ed1226 0x1b3448d88eb007a 0x11c37f88dd123e 0x2404236801f0062) (w 0xd448b863f0086 0xec432852f11ee 0x145c26d403b9216 0x4c401985ef0a8a))) (q (q (w 0x84c37f85971cca 0xf600f890b008e 0x251c16b82d503ad 0x2ddc33380910d1a) (w 0x247c10986cd0bf6 0x186c02386ff11ba 0xc400f81610d86 0x242c28b84e5097a)) (q (w 0x31ca047c03b0cf2 0x2463208d6d0876 0x23f428b808f0bdd 0x17dc5c2838b007a) (w 0x242c02382130076 0x23e018801f02c2 0x29620c8985166d 0x7d402a8aab1ced)))) (q (q (q (w 0x380433780a507d2 0x24448985f7011e 0x1b0c1e6803d11fa 0xc4447b80730076) (w 0x10c109886502c2 0xd402386ff11ba 0xc400f891f1216 0x1140c789bc807b)) (q (w 0x21a42ec803b11ee 0x101a022c90b006a 0xfcc1f688591276 0x19bc16180a517a6) (w 0x17dc5c28e01052a 0x11447e80911226 0xf342e685e10332 0x1cc01d86c30d9a))) (q (q (w 0x21940b0831111ee 0x1bfc46e80430426 0x247c4858035008e 0xee01e8031003e) (w 0x337c1d981e51525 0x21a405984291a76 0x84c01886ff00b6 0xec297801f008e)) (q (w 0xc648586f71216 0x37dc67f89d10171 0xee0b0838507fe 0x8201ec1071225) (w 0x219448d88c103fa 0x8648f890b1126 0x11629485a10bdd 0x23f4041803d1595))))))))) (q (q (q (q (q (q (q (q (w 0x107c3d589ab0b8e 0xec46e831103fa 0x233402288690bc2 0xd410583d50042) (w 0x242c00f80310b42 0x232a010c89310ca 0xc448581c10a52 0x363c10e403b803e)) (q (w 0x23408c8912807b 0x3fc69d8807122e 0x10c480891b11d6 0xf340b288fd006a) (w 0xec43486ff11ba 0xc448580210b42 0x6641b14045803e 0x73c0e886a10176))) (q (q (w 0x67c4e081af06fe 0xc4401e88cd008a 0x22fc47e86ff11ba 0x21a42f0844f02ca) (w 0x168401a88eb0076 0x841098865123e 0x8600f80311216 0x12cc2e389f111f9)) (q (w 0x24c29585a11126 0x7c48580210062 0x300c69d81a68077 0x67c1088d3a807b) (w 0x1bfc01e828d02c2 0x24c29585a1006a 0x242c01082170062 0x242c37b803b003e)))) (q (q (q (w 0x861188200803f 0xc62d386b90981 0xf9a01ac17107f1 0x7fc020403b9276) (w 0x54442b80cf0b9e 0x10608587ac807b 0x21c05587b509ed 0x10c1dd801e808b)) (q (w 0x15628d8b2a808f 0xabc03382370671 0x21c11f405b8646 0x2ab400f405b80b6) (w 0x2412033c01f0df6 0x7c37d8073800e 0x23140a880ce811b 0x19c00f80470df6))) (q (q (w 0x241c01e88c4811f 0x1bec033808f03f6 0x1bcc486801f008e 0x14f201ec01f0df6) (w 0x23e49581810ba2 0x17c102854509ed 0x14f463e818510c6 0x223420985cd0ba2)) (q (w 0x241c04780ff1c76 0x2461e6846d11c6 0xadc71a84531205 0x1dd4207893b10c6) (w 0x1c3c3f7805f00e2 0x24b41f983ed0e12 0x2441318cfd0ada 0x223404781110206))))) (q (q (q (q (w 0x238c23686cd1c76 0x2ea2038c3cd120e 0x1c3c3eb840f09aa 0x14f40c3806b1d22) (w 0x1ae36685cf0ba2 0xfb42078e05007d 0xf34035826307e6 0x98c71c8ba8807f)) (q (w 0x4446e8870f081e 0x51c0a5814f007e 0x1cc471890700e2 0xe2435c80470df6) (w 0x19c1e6801f007a 0x10c249840b0d9a 0xe2435c86fb02f6 0x2c6201fc01f007a))) (q (q (w 0x742e8867108e2 0x42447d85330b7a 0x1cc471890711e2 0x7c37d8067007e) (w 0x11200ec047007a 0x2a6402d8e350276 0xfc2498030807f 0x7e40bd8721071e)) (q (w 0x10c01e86b90712 0x7c37d86f3003a 0x38d419c403180ce 0x25459f831b13fe) (w 0xc8c01888f10a5a 0x740fc8721071e 0x1ae437d806702f6 0x243400f803d0712)))) (q (q (q (w 0x7600f86f30df6 0x1c00e84a700cd 0x1f6c5234031803e 0x74023801f0062) (w 0x7c00384a68063 0x23c40808702807b 0xc401e86fb118a 0xc600f801d00ce)) (q (w 0x241c462855111f5 0x19c01e80310df6 0x7c52a801d003e 0x88a018c01f0df6) (w 0x17cc4da81590e3a 0xf608187f70466 0x292c68b84cd0f09 0x1cf439f87cd0f62))) (q (q (w 0x18fc03a8a91030a 0xfe2e885cf08da 0x2de401080a30e19 0x11603a810d0796) (w 0x19b4022803b0f55 0xfc29e814b029e 0xee1e685cf0ba2 0x24b406c814b0089)) (q (w 0x11b403a803b19fa 0x292c02c8b608077 0x17441f3884d0f96 0xfe236863f0b9e) (w 0x24942dd83ed023d 0x217c5f584d10806 0x28643d9876f1276 0x24d42b687f70fde)))))) (q (q (q (q (q (w 0x1b341e6846d0c7e 0xf9c34c89dc808b 0x1661e68db51242 0x217c2dd84031059) (w 0x1ecc3b7871d03b2 0xf343fb87ef1432 0xd1442a8bd280b7 0x248402c86990ce2)) (q (w 0x1d40a7817d00b6 0x1660fd83cd0c7e 0x15b402281110079 0x7fc01f8059022e) (w 0xf34366803b03f6 0x11b431f80750a9a 0x11c00e808d00ce 0xf661e801e8077))) (q (q (w 0x7c01e80490075 0x19b418680008077 0x1ecc38e8d61083e 0x12ec2e483e710a6) (w 0x174429e8b510962 0x61e680210b9e 0x2e7c01ec0830c65 0x1fdc6f6870e807f)) (q (w 0x2dc45c384d31b96 0x1b341e680210002 0x55c32e8a408003 0x27244a7880d1b5a) (w 0x214c423884d0e3a 0xf342e785d107ce 0x17cc31e81590466 0x2db438740218d9a)))) (q (q (q (w 0xe4c49284171b96 0x1d9c3f78859088a 0x8431985990682 0xf342a6800103f6) (w 0x19c0ac8233008e 0xfc2f9801d0c7a 0x7c366808d0076 0xfc31e8c3d0fbe)) (q (w 0x74046803b00ce 0x38b400f4001803e 0x16c49040018002 0x108c31f85331af2) (w 0x1f8c08e814b0092 0x14cc08a808d1286 0x11c00f80750002 0xaa010c067003a))) (q (q (w 0xae2e8867108e2 0x1c7416188530c8d 0x8c471a8349075e 0x198a00cc3cd0032) (w 0x371429a8037045a 0x209425d8533088e 0xf342de85c30ee6 0x36dc5e94037822a)) (q (w 0x253c087876b0ace 0x17343c3878d1262 0x1a411880190692 0x171c4468863006e) (w 0x1dcc41281190552 0x14cc366802b0b86 0x1bec08a83cd0b7a 0x84018801f0c66))))) (q (q (q (q (w 0x4033808d003a 0x7c0248c3d008e 0xfe2000c01f158e 0x1bec1794019991e) (w 0x7c0218001003b 0x7e2eb800a8003 0xb72010c5230385 0xe0c5ac40318bbe)) (q (w 0x5c1d5800a806f 0x164c5658ca91296 0x32340f5403b840e 0x7a01fc1750d8a) (w 0x25414f83a90bb6 0x5bc1fc401f8b0e 0x1163108de28087 0x11e2e185bd0bf9))) (q (q (w 0x1265528bd50015 0x16ca02cc07907f1 0x41e7405b82d2 0x1a6000840480cf) (w 0x6242d88cf7052a 0x1b042fb85ed1cde 0x1ec220406b8002 0x1c6000831704ea)) (q (w 0xbdc56680df0431 0xfe404e8289074a 0xb740e283b91ca6 0x14fc22e85370afa) (w 0xdc1c181750d8a 0x1b2201bc0010666 0x1adc039c001001e 0x4fc18a40798b06)))) (q (q (q (w 0x23e2ab842c811b 0x92c228858f1501 0x1162048c001001e 0x28e32880938002) (w 0x165c10588690bdd 0x42bb800b0a2e 0x142cb81371136 0x28e43f80a30002)) (q (w 0x2a0a052c93708fd 0xbba055c00104aa 0x59a056c22f0256 0x404640b98ce2) (w 0x1b9c2098700811b 0x33b419184408177 0x59a067c00100be 0x2e245c3867118de))) (q (q (w 0xfac48d86cd07e2 0x23741e880a302f6 0x242c06d88930dfe 0x4480806b122e) (w 0x2b2035c90b163e 0x283c15340ad8002 0x2b4190853b055e 0x2374000824b06a2)) (q (w 0xf04552826081ab 0x1ea439b841b030a 0x5441f88a85040e 0x36658f8001027a) (w 0x27ac06eca8513cd 0x13a206cc15101b2 0x409e82f9154a 0x37c1e083e681bf))))))) (q (q (q (q (q (q (w 0x247c38b85d10b9e 0x7e41f581fb0dee 0x5ec637854d01b2 0x31f443288471236) (w 0x23dc2368a850e6e 0x28c041806b02a2 0x4485824b1282 0xd1c351863481c3)) (q (w 0x224c476813d04fa 0x119c1e083d105f2 0x40a880d90ca6 0x1f1c0f0849a81b3) (w 0x33c0508467150a 0x37c34082a304ee 0x7fc1f581fb10ca 0x17442e780d903f2))) (q (q (w 0x196c48f84330e2e 0x304418286f70c2a 0x250407089170bee 0x92c0bd8c6f0a9a) (w 0x1ac0a888f71236 0x448580a30106 0x50457c406b81aa 0x224c06d890a81ab)) (q (w 0x151c5d440d98002 0x1e9427985c90b5a 0x7ec1f8864f14e6 0x1b341328c6f07a2) (w 0x1d448d88c101bf 0x1772070c8f70c7e 0x17ec070891f168e 0x364041806b0146)))) (q (q (q (w 0x2404485857f011a 0x2cb41a18adc81b3 0x1b0456d836d0ab6 0x242c2bf80d9122e) (w 0x36600089010a7e 0x27402784870141 0x1cdc33783bc81c3 0xfc40a881850b8a)) (q (w 0xb043078c6481c7 0x1a8435185750abe 0xa1a073c001027a 0x35bc070863113fe) (w 0xa8c02440e19c02 0x39c070867b0cf2 0x8f410388650a5e 0xd6420983f10746))) (q (q (w 0x2ac09e815102f6 0x158c37b891f0bee 0x3643ed89171216 0x20c47b806b0146) (w 0x2ae48588c10002 0x5e436681fb01c5 0x1f6c48b80ab1126 0x20c47b807501b2)) (q (w 0x1bc2070c0a300d6 0x10541d183430db2 0x1be435d8e1f19ce 0x5ec1ac80e1123e) (w 0x3643ed89170ac6 0x20c47b806b0146 0x16a035c0010156 0x16e00086c5026e))))) (q (q (q (q (w 0xa9c29d804f07f1 0xb54529404f855e 0x9e42b282a70556 0x5dc1fc40ab8002) (w 0x15fc06a808d02de 0x27c02e40d58d8a 0x9fc064848b0092 0x7440d882950a96)) (q (w 0x40b88207027a 0x2b4190804e8093 0x23b2027c0010496 0x132405685730156) (w 0x2334199824b0aca 0x2ea02ec00100d6 0x1ac466890101aa 0xaec01b8b5e813f))) (q (q (w 0x147c1dc83430512 0x20c0ba840d19aa 0x28c0bd833301f2 0x1ac46680d50d8a) (w 0x17404f891f0002 0x2b8201bc4131202 0xdf409483fb0ae6 0x2404362803711ba)) (q (w 0x403588cd0666 0x1241f088ec806f 0x41038a990666 0x116c00b82c68093) (w 0x4f40088207188e 0x14c46cd409f8002 0x61422e847d0e6e 0xa8c04f81471cae)))) (q (q (q (w 0x441c188690092 0x245c199813d07de 0x17403a817b01f2 0x20c01b856311ee) (w 0x1ac46681cd0146 0x20ea024c0011216 0x104280409f837a 0x27a020c63f0622)) (q (w 0x21a410681f11002 0x173c2e4850e813f 0x2ee4968a910ba2 0x27e1c1809f0529) (w 0x39400b8c510139 0xa416f80c3018e 0x27c128831f068e 0xccc04180111aae))) (q (q (w 0x28c0bd806b119a 0x46000820d0a5e 0x135c34d84391495 0x27243e6870f1b6a) (w 0x1cf41f68b831262 0x1c345bc80990e6e 0x53c00880ff030e 0x219405d81470296)) (q (w 0x12444983d10082 0x23ac48d854d0bf6 0x28c02e863f00ea 0x20c47b803708da) (w 0x23340e680f9122e 0x2c7c000890b00d6 0x21ca008c1791216 0x5e00080110452)))))) (q (q (q (q (q (w 0x24942e68c77014d 0x119c57340298d6e 0xd7c0a38697182e 0x216c3ce881906ca) (w 0x99431f802910c2 0xb3c45a887d07e2 0x435b80070cfe 0x20c35b80168053)) (q (w 0xb3c43740178022 0xde00880010dfa 0x4403c808d0051 0x220200bc037002e) (w 0x5c00086f3059e 0x442a688770ca2 0x429f85f4802f 0x18fc06f888d0053))) (q (q (w 0x23c403a8905120e 0x20c00385fb118a 0x1bec008858300f2 0x2b1c00840378022) (w 0x1a242414037806e 0x15d4309813d106a 0x3c03984810d3e 0x400880070496)) (q (w 0xdc1dd80108083 0xe840084017802e 0xcf40d14017802e 0x3c36484810842) (w 0x1c415140378002 0x16542b182f28093 0x104c02080170022 0x1c84024838e80bb)))) (q (q (q (w 0x92c05683f900ce 0x4008800f0a76 0x23c46a480dc8093 0x2952033c15107e2) (w 0x4420980410b2a 0x24400b800700ce 0x1654024805d0782 0x104c020824b0b6e)) (q (w 0x23140008011001e 0x104c00880410b2a 0x17600085f48093 0x42033c5630039) (w 0x1f6c2ae403d807a 0x19c003803d00d7 0xf600b80110092 0x311434b86990d7d))) (q (q (w 0x291a024c46d04ca 0x127201ec011007a 0x1d940368299004a 0xdc02040258f8e) (w 0x14ec12580ad07f2 0xde0008011001e 0x13c01b859511a9 0xde0008011001e)) (q (w 0xdc035801d0021 0x44003808311a2 0x5e01e80170ac6 0xf400b88c30021) (w 0xe040478382802f 0x1bec2a08e3503ba 0xcdc19985730d72 0x4600080170022))))) (q (q (q (q (w 0xfba00bc4010969 0x76000856f0d5a 0xde194827d07f1 0xfe44b781e30a49) (w 0xf600088410a12 0x12da020c66705c9 0x2124343814700ee 0x95422a86b50c32)) (q (w 0x1aac4dc8bbd07f2 0xbaa027c001007a 0xe72033c00106aa 0xabc1fc8139005e) (w 0xe9403384630346 0x301a035c0010496 0x414d406d8b22 0x1f404483f880e3))) (q (q (w 0x1de37d88fc80e7 0xae203cc0110da9 0x4177407d8002 0x226000824e8107) (w 0xcba046c0010615 0x41a3408f8002 0x266000834c8123 0x4f204ec001069d)) (q (w 0x4091409f8002 0x29e000812a8147 0x8ba056c001027d 0x419940bb8002) (w 0x3260008334818f 0x94206ac0010435 0x412a40d98002 0x37e000834a81bb)))) (q (q (q (w 0xde2070c001132d 0x40ee40e38002 0x39e000838081cb 0xe32074c0010545) (w 0x413640ed8002 0x406000839081e3 0xe5a081c0010729 0x41cf41078002)) (q (w 0x42e00083a48213 0xed2086c0010761 0x45b2410f8002 0x45600082c08223) (w 0x5b208bc00107b1 0x41ed41198002 0x48e00083de823f 0x46a092c0010849))) (q (q (w 0x40ae411b8002 0x4ae00084808253 0x902098c0010945 0x425641358002) (w 0x4f600084f88277 0x142209fc0010601 0x428841418002 0x36e00080da828b)) (q (w 0xb3a0abc0010a91 0x42aa41598002 0x576000822482b7 0x3e20b2c0010add) (w 0x42bc40f98002 0x5ae000858882cf 0x6320b6c00103e5 0x42f6416f8002)))))))) (q (q (q (q (q (w 0x5de000857682e3 0xd4a093c001024d 0x419b41798002 0x63e00082e8831b) (w 0x4da097c001025d 0x409c41378002 0x65e00085588273 0x15d20ccc0010c15)) (q (w 0x400741a38002 0x6a6000824a801f 0xd420d5c0011159 0x412441b98002) (w 0x6fe0008504837b 0x15920e1c0010399 0x412141c58002 0x73e0008208839b))) (q (q (w 0x1322090c0010241 0x401141d38002 0x4ce00081328047 0xb320ecc00105a5) (w 0x402541dd8002 0x5600080148097 0x96a0f0c0010b61 0x423241e38002)) (q (w 0x57e000815e83cb 0xfba0f4c0010731 0x41f041eb8002 0x6000844083db) (w 0x242a0f8c48d10f1 0x2b120f9c2f30c22 0x7ce0e781f30df6 0x161c35680bb0079)))) (q (q (q (w 0x1e40f981f08403 0xbcc0ac890a83e7 0x6440858ac482b3 0x4b402c41918df6) (w 0x17ba02cc12f033e 0x271c2ef8d2f1ca6 0x2b142c58213025e 0x4b637d81910c36)) (q (w 0x2744c880cd01d1 0x210405e88690016 0x6ec0d780fd0d56 0x327c4f083f90176) (w 0x1bec109812f003a 0x76621829d0b42 0xff204ec6fb158a 0x170c70687d10ede))) (q (q (w 0x35e402f849d0aa6 0xf740a38153033e 0x1245a58c3f0ace 0x23dc31f846d1122) (w 0x14cc13286fb1236 0x2ee097821307e2 0x154c2e1801b1c19 0x2d2c61f85671af2)) (q (w 0x18fc236815502a6 0x258c0158b0d1236 0x1b3429982650b46 0x1bec05d8ac48037) (w 0x19441f8809d0036 0x27637d8b1e8037 0x272052c2650149 0x7cc0ac812d0036))))) (q (w 0x1bec46e401b80f2 0x1b4c0ac801b0177 0x94031401b83e2 0x1b3401583f1014a) (w 0x124236853304ca 0x258c7e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1031421082832273448),(1,3800484190580992712726),(2,15033638999),(3,2040039),(4,7674683292164526555269),(5,14631420108),(6,9187446923794593243177),(7,16711622696),(8,1876181),(9,123709488275657),(10,959374485118812308),(11,65289927296000903751991428),(12,972894627433595012),(13,125900994043928),(14,1031448023216136345),(15,69219305176155120890683432),(16,15101280465),(17,1031425482019733544),(18,21103644623545471925053121896024301609),(19,129659803073003585993244677),(20,118761685950621),(21,4686022490507453284431),(24,569520428081629025431142531113),(25,9150598487584621666437),(26,100615448576132),(27,8523427196880607658024),(28,1000349247404609903721594560550),(29,1013427027636887700),(30,8449626718036446224530),(31,68010268680587348620533920),(32,69217939941437888223486097),(33,968374535333134468),(34,945824577910272758283002896423),(35,115457101723620653616611390),(37,9076806991748982415400),(38,609129370887500983591545225351),(39,334875902583115640624385174438828581322777),(40,74355727132375417770532904),(41,1035923583015182377),(42,1071978770998018193),(43,119687567144357779625836561),(44,65287897924442826694869137),(45,118211795673241),(46,118761551708317),(50,1116976830026489993),(51,102816686571677),(52,1108009767845683387),(53,1031442524517146664),(54,9187446923793049788564),(56,8449514095605672190085),(57,110510717673609),(59,15101231188),(60,1876052),(61,79723788034088),(62,12684992669),(63,84121834545192),(64,609123627862609962203474067496),(65,101167016476820),(66,1116976830361968680),(67,79723788017704),(68,101166680875141),(69,84121834528808),(70,1107989974287310998),(71,103366442500244),(72,103366039732372),(73,14430150809),(74,110510650499112),(75,16644735005),(76,103366442385556),(77,7379346223155702169641),(78,1843326),(79,14295474325),(80,130857387475110),(81,10268876947),(83,14295408787),(85,851280945893924904),(86,14295408773),(87,7748437604484175423270469260206108),(90,210022760964158),(92,314470321581154562404593975325),(93,15101067328),(95,21103705478206154725143263955883868206),(96,689131016531509288),(99,1499315),(100,1532083),(103,74961850325703955430187017),(104,8302021240249377857686),(105,1720444883556638767),(106,1315106069726691365),(108,15369347237),(109,123709488275613),(110,15369281669),(111,12685090981),(112,136349710721108),(113,136901815623844),(114,136901949841558),(115,1107986675685048468),(116,12685000861),(117,1270064574820999191),(118,136901479923860),(119,69219305176157872622583941),(120,136901815623813),(121,8052809881137044397161287738605572),(122,33551455035463848864268334),(123,1108012517094187174),(124,15504023735),(128,101167016550548),(129,7084410013000311996564),(131,1107986675685253270),(132,136353871831094),(133,14429692051),(134,68916630976875148755599517),(135,14497259667),(136,25389877308238377689071620),(138,959367887646474397),(139,7969898764533436194949),(140,103366442500229),(141,1033125766064871882756),(142,31133049957863237821300743),(143,1031425482019938461),(144,8265114239653205581981),(145,1031425481684263045),(146,117108324352147),(147,10537312403),(148,7969961814928219381907),(149,135802304004260),(151,10537345173),(152,125906363555973),(153,846777895284154408),(154,732948758679150140506897448964),(155,14295441557),(156,10537312389),(157,103366442328211),(158,135802304004244),(159,1117016416136388761),(160,125909249630341),(161,954848893111279751),(162,84633883999871246226628616),(164,1012719580079089380500709834777),(171,8301863581822666064008),(173,117110606332051),(174,1062975421309100165),(175,6863017554519620902952),(178,15369781421),(179,968375087236694166),(181,138001058660500),(182,950360136958001300),(183,959350843404001413),(184,15504023725),(187,123709756711065),(188,12416639129),(196,1108012517094187048),(197,15385071002865149583433),(198,16711622839),(199,16711622809),(202,1031434828808077446),(203,846764701413154949),(204,102815344337044),(209,135802035404948),(212,15369281576),(213,12416393256),(214,3911137632875730026562),(218,9224371949235441213587),(220,12953526312),(222,11074052136),(223,103364831715475),(225,12281454625),(226,12416639016),(227,41408107677786795868889108),(228,11437445230550092996630),(229,67103057689934427164221585),(230,11611185192),(231,125904618725416),(233,125906699345960),(234,1842030526073380910),(236,1013420427614298152),(237,17614360242809067532637432951517421589),(238,8302007711854417354888),(239,51513264173823492832552645276297535510),(240,125909249589288),(241,118209782013992),(242,1121514519010926725),(243,2031809),(244,1031425481684230277),(245,1031422182813835412),(246,846774597219229829),(251,4665503911648129457602633107906601),(256,1031448024156020915),(285,2031742),(286,2398355975300804952081),(294,8449401510561984847912),(300,1026915284114505769),(312,2150158273491089243907087965470759),(313,100617059360808),(315,127005338427432),(316,100616522227752),(322,15034122269),(323,819750800901324841),(324,1035923583015108649),(325,15034138777),(329,123709488177312),(330,12483674284),(334,10268893316),(336,101716033871912),(338,6789194543930004275240),(339,828759099600830504),(340,2398346968101550194705),(342,828759099600601128),(343,828759099466383400),(344,1040450275608486041),(347,1711434935388610605),(360,71947041400347215783554279340918439961),(366,569519521387264314459261501481),(377,15034138648),(378,210015244501039),(383,8302034751047588880529),(398,11879686184),(401,11879456808),(408,12027736546106405347334),(435,8449626715836416032917),(436,1040435979809603719),(440,855785096552431766),(441,1040432680737505320),(447,945856537599049875),(449,12819292332),(453,67102135280663800793243798),(455,1008889889078911009),(465,9150449853405433364521),(469,1126023616599310493),(470,126941712344346214680379418),(475,8301967162414870962312),(476,9076694405056833142919),(477,16711860310),(481,959377232287178900),(483,1013428127551529143),(484,71939609626716073085943945),(489,8191322743263783526545),(491,1040453574210543748),(497,292766415063351318),(498,12483698833),(499,7707630118197468259755974797525020),(501,1116978479695929377),(506,15385156547615750807578),(507,38387896246749454301323311),(508,9798992004),(510,10920940888539839766533),(520,32039670517597262464794668),(531,32039670540121858879045636),(535,4990007617582904154594447344156804),(536,2576140874392818175218434517254173),(551,1013422629590343813),(557,67102393526067036201074820),(559,954875284611965060),(560,1026932878649892996),(561,12483698728),(570,8301994184012500967557),(571,8302003207706040836241),(573,8539907198078586317027548869140505),(582,15100739608),(591,8191178624776166097041),(592,812120100794327292644304298005),(594,125907840344228),(596,983027757818548724374880436228),(601,9150598489237312077969),(605,15053020595190753755202),(609,5030594717594445920247897218326673),(620,16711680064),(624,15906668685),(630,38387896273750158727315488),(632,14094852773211485651023),(635,981871040161447976),(637,33551602631941034418470978),(639,8458787381582317729345535205687316),(640,1441187617638162449),(643,8781663611061588770958),(647,32039854998555396720312336),(650,8781650092015966797969),(670,46691709480439255471478450337119436832),(724,6004321182859828938078344638955526),(727,2576128489249363482858006436454425),(732,9372053999211693621403),(735,4685968444562810036279),(745,32040039506532928642973762),(756,119860593524838),(766,945824577319918409376216924222),(768,160950945486661509220533534742),(770,1040432131183337622),(771,267426484283635815526437519368),(790,8052809885368284702762095335383058),(795,84633957858827069777190932),(802,3468379716619109343251),(807,314473646274736963220765335593),(808,1753174),(817,1639370194458083372),(826,1116972981668618280),(831,136903627808952),(851,103374594950229797806350343),(858,1031444175261040773),(869,1835201),(873,193),(875,12618036865012607426579),(878,1000352270494106844473350889489),(890,1892576),(900,1787965337157812228),(903,1823994134176776196),(904,1842008532686258180),(906,1022576859755611986419962626110),(909,9150274186628532019249),(912,1008892088639037473),(913,15503392792),(914,3318029),(918,3481873),(921,8301741978034784763944),(922,8301741978034516303912),(925,3449113),(928,3547417),(929,3186971),(933,3350811),(939,3252517),(941,3350821),(943,3252519),(945,2576128491667288976618103991812140),(948,3449129),(949,3481897),(951,3547433),(953,14352044320389790793794),(954,1783483730447679532),(955,14499618272979467206722),(956,1819512527466643500),(957,1842030525603495980),(962,14942340130748496445506),(968,1265563178176782358),(971,3137847),(974,3547447),(975,886396504000112941366606348311),(978,257511175503540295367743766536),(985,3547457),(989,28412966877236173258014740),(992,3252551),(997,3449161),(1002,3252585),(1003,14610298737421724516418),(1005,3800421132487614603289),(1009,255041945365640247503338283028),(1016,3449175),(1022,12618036865013211799574),(1029,3416421),(1036,3449191),(1049,127001042673703),(1050,105565801275548),(1055,1116993323170717828),(1056,125909249663177),(1060,1108005919353659542),(1067,4685896380920317272089),(1076,136354543165644),(1078,2576128491667288976618104461697070),(1080,99135643833552435346219033),(1089,314473646274736963220564008998),(1092,38387232159456451411697686),(1095,462801633109047799366691630839095225425926),(1096,38386604889082705694171191),(1117,6308091860250353609142682482032660),(1118,127008962617545),(1119,136349710737540),(1120,16644841536),(1125,8302034746649273901084),(1132,14020966714974589665325),(1135,1013431976445870225),(1139,14647012062339038109700),(1140,26297162157932335384018966),(1145,32039670517597260249997318),(1162,1544748417559986184),(1170,210015244501054),(1171,1540282755446382614),(1176,3383639),(1179,3383607),(1180,18740379517029239962648584),(1181,3416445),(1191,3383679),(1202,14563213336),(1205,4501460453284643151904),(1208,8302007694811517321352),(1211,3416405),(1215,1013427028241260745),(1218,3137857),(1228,262470492037476332793191841836),(1233,118761685950612),(1234,1010197459362780702218998349890),(1236,13208332683068834390054),(1238,127007486189734),(1244,9076770979996205916295),(1248,1117003218775326857),(1250,8301994186211859808392),(1251,123709488152729),(1252,3383655),(1264,7969898747490334834833),(1266,11437553318590417354790),(1284,11806488200064608370720),(1288,74961001721437225607209108),(1293,26297272838396777641328665),(1298,1531278304836354068),(1303,176479804424252),(1309,1396163717401862163),(1311,855785096552431751),(1316,15385071003414905258044),(1321,855785096552194183),(1322,16711942270),(1330,1396149973036507155),(1333,1265558230038773780),(1337,38386863053417298511839264),(1340,123709488275639),(1344,1121531561441304760),(1346,15237402456538739040278),(1350,959370085461631123),(1355,7748434238013413949587),(1356,117110270566547),(1361,7969822190145161576581),(1365,113260906021007),(1366,16711942208),(1368,11806208974137992618001),(1378,16644276309),(1381,1013427027905683604),(1393,2810153),(1396,63473212966837899587181743815665393708),(1403,15033663573),(1412,1040457422433992870),(1416,74961075566961964667256977),(1423,16644841598),(1435,210015244632126),(1437,2398355975300804935697),(1444,1720444884831576111),(1446,1396146124343336982),(1448,10330568516987066195975),(1449,10330559509787811454981),(1452,968378385771675814),(1453,122056328028307),(1454,13134550210374361849933),(1457,1441221704109482016),(1462,89464348029139843910148101),(1465,10367538570177045381128),(1467,1108012517295775942),(1475,38387896201692564689485856),(1476,314473646274561299195126587417),(1481,31133566412661804285370376),(1488,1117003217700716560),(1491,1616826354777866278),(1492,4501491978483175751712),(1494,262474119257666047147497807878),(1499,15053020592441974685762),(1511,2576128491667288936085707815362606),(1515,936844940499099788),(1518,13134550210374361784393),(1519,3456759802610970293228846808983953707041439748),(1520,886464203882927368394676707396),(1522,1441187617906565137),(1536,7969898764533436194951),(1538,7969822190145161560199),(1544,129757876101284),(1550,10330505479785952739345),(1558,14130674378808127684616),(1561,12617964804669589348377),(1565,118761551708293),(1581,123709488177287),(1584,1400686560898859058),(1591,67),(1598,10330505479785952755729),(1600,1724912745834659862),(1601,1441187619047448601),(1604,1013431976446238880),(1609,1013428677374501024),(1610,11437553318590417354774),(1613,7563957791726800871560),(1617,136903627563161),(1621,1022421581367271574),(1622,68010047175511386971357332),(1632,1013428677374115935),(1636,9150490364358582894632),(1645,15302664292),(1647,8301958157414907936913),(1653,1837528577726857282),(1654,1117002668414541833),(1656,1026935627428962436),(1662,3468379739159299039239),(1668,828762948495523990),(1671,10330469437794794242065),(1682,8301940153461960220805),(1689,2576128491667288936085707345477676),(1690,1950094376940568624),(1691,31435871731111196889522201),(1695,107),(1703,999917878961954963),(1712,11806488200064071442464),(1719,1108016365720846471),(1726,136903627710648),(1730,15101132872),(1745,1441255788969967664),(1747,1724914395572043824),(1749,12544240880419607224340),(1757,107598235323386772274356229),(1762,15089828501747556081668),(1765,14905541226988472623148),(1767,13208422760010325221414),(1775,8296352310013454361379438493581316),(1776,208914457567291),(1777,14093884496544365289527),(1788,1783483732259881026),(1792,74357719596934553090506952),(1793,12101532538946816909380),(1795,12544240881519320178708),(1804,13134550211474074664996),(1810,7084400999202511085715),(1811,9076816015442857910427),(1812,257511175503508768520681955336),(1814,16711843924),(1818,123157584470148),(1819,15089819494548301324294),(1835,136351724003460),(1837,14942245541958624911366),(1841,1116978479696093205),(1842,1013427027301343385),(1846,131407143542980),(1847,127008962699471),(1848,2080894),(1849,14130777953351474946080),(1862,127008962617540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715630 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa741fc80a30341 0x2412024cc01022e 0x1ad2031c01b0dea 0x177c42483d701ba) (w 0x1b04737858b02c6 0xfe407d85b88147 0x3a406481ed03a2 0x2c2407b8489052a)) (q (w 0x29636081710bee 0x28e37d80a3122d 0x2f637d81cf1589 0x304445f80df0341) (w 0x3a3426f815d03ae 0x245c2fb85e90cca 0x33609782130df6 0x4bc45f8a9707f1))) (q (q (w 0x324a07bc6a30d42 0xeac06680fb8a2e 0x3f6109869d0d42 0x38042ec86830bdd) (w 0x1bec48b85f7019a 0x84c05180fb0426 0x32c2438506819b 0x332065c5e10cf2)) (q (w 0xf22066c01d01fa 0x37c0ce867b0506 0x75c45f80f701d2 0x3a3426f815d1822) (w 0x245c2fb85e90cca 0xeac09782130df6 0x34d207dc69d0d42 0x1b9443288530622)))) (q (q (q (w 0x66c32d83c1076e 0x7a460880910326 0x3ec06580f701ba 0x1bdc48f86cd0d46) (w 0x3ee09786fb122e 0xa540748e2703a1 0x17dc0088e010cf6 0x51c47440fd82e2)) (q (w 0x97414382fb03ea 0x32c31884670a06 0x3f433c85e116ee 0x4bc00e80cd01f6) (w 0xfc42fb85330426 0x245c05e86f7123e 0x194456280a30df6 0x1bec00d80790146))) (q (q (w 0x1b4c37d88dd00c6 0x1c8c43e401d80c6 0x2bda00dc01b003a 0x4447d800f00d6) (w 0x1e7401c8418803b 0x7542fe88610f66 0x19cc33887850976 0x170c2de83f104ca)) (q (w 0x26e40ca84b68073 0xe3c355852d00e6 0x1634085804f007a 0x241400e826502f6) (w 0x1bf446a83f1000e 0xe4327403d8d6e 0x23ec637804f8c7e 0x742b189070022))))) (q (q (q (q (w 0x23543668007120a 0x2bda00ec90b0dfa 0x23ec00e88f1007a 0x295400d890b0022) (w 0x254478401d9216 0x24e450d838f08da 0xabc153805f04ba 0x19c486846307e2)) (q (w 0x5ec0d4800f0de6 0x1c482801111f6 0x23cc45d403d82a2 0xd94015806388e6) (w 0x5441f886cd0b5e 0xf452a82650a66 0x31bc2fd85c7111a 0x23ec0038905120e))) (q (q (w 0x7447f8aad0022 0x5a00ec01b1216 0x5e09c81271992 0x196c4a780b50d19) (w 0xf0420d8ba90f52 0x5c0cc809108c6 0x7c100886503fe 0x1b340d485290b0e)) (q (w 0x24ec46c40178df6 0x17f41898859003f 0x1e040ea86dd0832 0x19c43bb87850976) (w 0xf636683f10ce6 0x198c07587431049 0xf146f083f500d7 0x35401340959276)))) (q (q (q (w 0x30743ab843d0152 0x76c3ba8bdf0e4a 0x29941ae80950ef2 0x76a013c26b07e2) (w 0x9c1b08183065a 0xfc42fd825d019e 0x23dc00888fd1236 0x11ac24a888e804f)) (q (w 0x53434b86990c56 0x9c1b289e51106 0x25dc49d881911b2 0x216c42f879d0e82) (w 0xf459b886110b2 0x1b3463785c30b7a 0x4447e81c11236 0x158c1f8801711ee))) (q (q (w 0x5e00e86fb0036 0x1ea4013c94f008d 0x23f41f88c6f002e 0x1bec2b1891b0022) (w 0x4447e8ac5003a 0xeb200bc01d0df6 0xf146f0836100d6 0x5c58f403d865a)) (q (w 0x17a200bc01d0df6 0x304414a866500d2 0x5c473786c10312 0x5c0d489170bee) (w 0xfe200bc01d0df6 0x29424480698272 0x804091406b9612 0xe8c62d810b07f2)))))) (q (q (q (q (q (w 0x2560bd84130df6 0x31bc04a804f11ed 0x2b1448d86cd0ac6 0x1bec00b801111fa) (w 0xb42027c01b003a 0x218442c87b3003e 0x170c36683f10bfa 0x39b46b7401f8b7a)) (q (w 0x48c2a983f90866 0x27940be83250d32 0x1e744bb825d06ca 0x42c430885900d6) (w 0x16f400f81f90bfa 0xe8c2b18c6f0b86 0x246c1f886e70826 0x23f456286c10bee))) (q (q (w 0x245c37d817b0022 0x7400b86fb009e 0x81c14940178036 0x1bec00b8b1e809f) (w 0x21b429e4017803a 0x118c000406b8ba2 0x61407f805f0332 0x974135806b0302)) (q (w 0x25642b81510352 0x54450d806306c9 0x2e84191800080c7 0x97404a81ff10ca) (w 0x246c1f885fb00c6 0x23f442b85d1158a 0x1a2400040958022 0x662000c1a91822)))) (q (q (q (w 0x9dc01b8295024e 0x12ac2f740378352 0x5c40f080370002 0x81c04a89170bee) (w 0x240456288570b9a 0x4429486fb11fa 0xf4699400198de 0x211c3ce85c311b2)) (q (w 0x1fdc3f8826b0f52 0x11b43fe8a1b150a 0x14cc0a886cd07e2 0xde42b85cf0b8e) (w 0xa5401782770499 0x19940cc845f08c6 0x5c460881e106ce 0x2b1401b89170bee))) (q (q (w 0x23f448d890111ee 0x17ec0d480010df6 0x7400b8c6f0022 0x99403140018036) (w 0x1a7435083aa805f 0xde4d686350bd2 0x1d5403086430269 0x1ddc3b98bad1042)) (q (w 0x22ec2e1876b0226 0xdc12e83650f32 0xbc48b85f7117a 0x215c23385cf0ba2) (w 0x240456281510b5e 0xfc463785fb1236 0x4400080770926 0x1bec00d801d002e))))) (q (q (q (q (w 0xbfc259402f803a 0x215c43285cd0a5e 0x16ac5628151047a 0xfc40bd88fd1202) (w 0x401786fb006f 0x6c00e80170022 0x1bec460801d013a 0x21c39a4001803a)) (q (w 0x1c441338134802f 0x6e08981050eb6 0x446286fb1199 0x371448a86d68003) (w 0x10f421a8bb70e22 0x1b34015811d0fc6 0x377a00ec0750a66 0x44c299801b15c6))) (q (q (w 0x170c5db401b820a 0x1d2c0758c94805f 0x12ec19683c507ea 0x2e9c6e7403d9332) (w 0xfe2031c8830d26 0x3a457b4077837e 0x242c35c808104e6 0x31c0e281a900f2)) (q (w 0xfe2040c00103a6 0x8c0638123024e 0x2ac5628001038a 0x1e400081d30352) (w 0x7da011c0810df6 0x4447e4081841a 0x1bc5b98d0e810f 0x3bc6a783f8812b)))) (q (q (q (w 0xf1c0ba85df18b6 0x13c1038030813b 0x28e0978ac48063 0x4c40bc883f01ce) (w 0x29600080790d8a 0x21941e980d90081 0x8c00083070622 0x224c2ef847700fa)) (q (w 0x242c03c80010b8e 0x106011831110ca 0x19c44a781ad1249 0x10420e84ed0f52) (w 0x1e42b18d3f0386 0x3e448b86cd11d6 0x3e404040418002 0x398a040c0230002))) (q (q (w 0x219418880950062 0x2d641ba825d0102 0x1041f481750bbe 0x1b1407c80c71216) (w 0x29443f80790002 0x161c04e40318046 0xc431f88f71216 0x407c89170046)) (q (w 0x3fc0f58e628063 0x8ea020c001018e 0x4e404840318062 0x47c1c1408181ba) (w 0x328c00080110286 0x39c0b381070512 0x8c07c817501ca 0x4018818d0d8a))))))) (q (q (q (q (q (q (w 0xa2408f81428063 0x240204ec1070706 0x27407340a58062 0x31c00880e506ee) (w 0x63435c802301f2 0xeec052409d8002 0x3dc07340a58062 0x294c1b88289106a)) (q (w 0x23c080819d0706 0xa2c41f820b0146 0x104c01180f9018e 0x40bc81310062) (w 0x116a03cc07910fe 0x21a422d40a9840e 0xdbc0a0884102ca 0x81c000869f06d6))) (q (q (w 0x2f60df8b10816b 0x81c183831110ca 0x11340268076819b 0x1361038001018e) (w 0x2a443280410129 0x3e4026886903ee 0xdec12e820702f6 0x8c0668001018e)) (q (w 0x4063808080ef 0x219418f8b108103 0x1040f58b3b024e 0x406383e90706) (w 0x1da020c17b0046 0x21a40fa40778102 0x37c07484a505fa 0x31c1bd8077012b)))) (q (q (q (w 0x2d429482070002 0x196c5178ab080ef 0x20430c88650782 0x37422a813900e2) (w 0x10403b8e5700e3 0x1de01180010a52 0x1d400e801b005d 0x14cc01580230bf6)) (q (w 0x2104434401b8d9a 0x395c00ec0a91956 0x1dc0208123023e 0x31c00d88f70a52) (w 0x3e448b88eb0d9a 0x242c562891b0002 0x6e03c8087014a 0x2a40fa82bb00a5))) (q (q (w 0x3e4040804d10d2 0x31c1bd82070046 0x31c1bd80950002 0x2d429482070002) (w 0x1360388022805f 0x395c017811f0039 0x23dc2948041009a 0x245c562801b0c7e)) (q (w 0x407c86cd1216 0x8ec04380790046 0x6c0088e2c8037 0x171c091888c8023) (w 0x1bec145809d1c6a 0x6c0c68031018e 0x2374000c0110002 0x426c801183ce))))) (q (q (q (q (w 0x13da000c0110dfa 0x30c03d81ef0366 0x962008c20502e6 0x2b41fc401b8232) (w 0x6f4041401d814e 0x19a017c0ad0047 0x6e00080c90036 0xdd41fc80890705)) (q (w 0x1b1406381750216 0x262018c1e3038a 0x56c1fc80ad037a 0x13609380688083) (w 0x14e2218a251b75 0x3b407381bd0085 0x1adc00781e3009a 0x19e350805c8087))) (q (q (w 0x39c1bb82790039 0x2164371818a80d3 0x2f8401e4071970e 0x24ec3e58819056e) (w 0x218442c885b0f3a 0x17cc2de85c30bfa 0x18ec1fb83f10876 0x70402188c50d9a)) (q (w 0x19fc47d890711c6 0x3c364858d11e2 0x241448188ff0d6e 0x2bdc000890b000e) (w 0x23fc007867f11f6 0x10e36588d51216 0xa648585830051 0x1adc06381e5085d)))) (q (q (q (w 0x80c03640778b06 0x1b6485818f025e 0x218c1c7806f1c51 0xe4031407990f2) (w 0x23ec31e890711c6 0xe61f889030052 0x634462826511aa 0x10c4858007120a)) (q (w 0x19bc02a407b8002 0x240c31e806300f2 0x156000826507e2 0x1c48282650071) (w 0xe600080431216 0x39439b83e9004d 0x238c35b8175028a 0x1d40e1890b120e))) (q (q (w 0x35f4040c8f10086 0x21e403d8039118a 0x242c01488fb00da 0x24c142402991aa) (w 0x10c201cc029111a 0x2ea40318a730cba 0xfc431e86cd07a2 0x238c481806384ca)) (q (w 0x242c0038905120e 0xe40148721111a 0xa6000804311aa 0x1dc6be808111f5) (w 0xa4462818d001a 0x10c46a803910f2 0x23fc48586fd1216 0x7141398d08801b)))))) (q (q (q (q (q (w 0x71413c8a3e8053 0x16640338a808073 0x39cc17a4043801e 0x2a14022836480cf) (w 0xbcc0a88937129e 0x1161f8800d0ac6 0x23c15680c902bd 0xf0407f805f0082)) (q (w 0x106c0c08185060e 0x158c17981511412 0x1b646a83f1001a 0x18ec5ee83f7179d) (w 0x7ec02183e711e2 0x14007806d0e42 0x17cc2a6890711c6 0x215c2e785d11206))) (q (q (w 0x1ea4006856305e6 0x1144048737108e 0x1b3446a8007120a 0x1c840c2400f8002) (w 0x15425a812100be 0x34dc2cc852d08ce 0x99431e88f100f2 0x11439b800f0fb6)) (q (w 0x215c0a883f10b9a 0x142b182f31206 0x241400688d50d9a 0xdda002c001000e) (w 0x27244d4825d1c6a 0x40638903001a 0x38d40638068801f 0x1ae40c680c7005e)))) (q (q (q (w 0x9743cf89248087 0x51c072837707d2 0x272435c818d018e 0xf0429e4055929e) (w 0x3c2b6818501e2 0xbcc49880551112 0x17cc48388e30ac6 0x1ae40e1818d1206)) (q (w 0x1c482800d08da 0x1cdc0a2400f8002 0x2a044788075001e 0x70c35c80430c7a) (w 0x241400288c5031a 0x240c46a890b000e 0x4006856305e6 0x3e2e480be800b))) (q (q (w 0x1042002c6cb0009 0x1447d890711c6 0x14cc6308c948087 0x54400288fb0d9a) (w 0x1a6006856305e6 0x10c069826b1901 0x211c46c8069065a 0x1141f8802b0f52)) (q (w 0x24142f986fd11aa 0xbcc0a8890b000e 0x1b3448185330ac6 0x4006800511f6) (w 0x171c026888c8087 0x12c07680e30156 0x231448586b9031a 0x11600288fb0086))))) (q (q (q (q (w 0x14b41c181cb01d1 0x3fc4318101011e 0x1ac0c2818100de 0x249c478888d0b9a) (w 0x34c02a80030b8e 0x241c4718931129e 0x70c2f9818d018e 0xbcc46a8043118a)) (q (w 0x3400288fb0ac6 0x1c48280450c7a 0x12e00089031216 0x1ea45b18d610821) (w 0xac022896b0096 0x241c47188d50386 0x23ec36689030a66 0x10c462800d000a))) (q (q (w 0x44858007120a 0x336c002c90b0dfa 0x22c14e40078002 0x6ac10581a1034e) (w 0x3609b80050b2e 0xa2015c09f0075 0xbc08a8a99006a 0x1bec0024035818e)) (q (w 0x69455180c08077 0x6ac10581630252 0x2a021c0050b16 0x2e4c48b82b11912) (w 0x16402f88650622 0x4bc068810b033e 0x82c2ef86fb0b16 0x1164e3846702c6)))) (q (q (q (w 0x162c47e80e11345 0x1bec02288930b8e 0x10e0218007000a 0x2b14022c12f1959) (w 0x16c0b4817911fa 0x1bec002858b119a 0x194424680050086 0x1b4c05d4043800a)) (q (w 0xfe2021c0050086 0xf5a008c0170022 0x15fc29f85df1876 0x23f40278ac4802f) (w 0x742009c0050026 0x3a414a800b036e 0x2c4346867b0cf2 0x14bc3998c9b09c2))) (q (q (w 0x2e00082150646 0x16f42e187150e6d 0xfc463781870097 0x17f42858c2c80ab) (w 0x31bc2de85c31bf2 0x15408988e707e2 0x246c637886519da 0x16647b88fd0876)) (q (w 0x4608585df0021 0x7fc02c804b18f9 0x36c47e801110ca 0x23dc48d8c6f000a) (w 0x245a025c3f10026 0x5c5c48b870172 0x224c1f588fd07a2 0x5ec002804b158a)))))))) (q (q (q (q (q (q (q (w 0x10c48d8c6f0d9a 0x7a025c3f1000e 0x139c213401f98de 0x14c6d5849d10e2) (w 0x216c4bb880b0f96 0x16f42e185fd10b2 0x5f421d807518de 0x7e00f83f1029a)) (q (w 0x1d0449d88d903bd 0x218442c87b30f3a 0x23f400f804700a7 0xfc448d8c6f0d9a) (w 0xfac0318916803f 0x7c06d80171126 0x31bc0bd80050096 0x10c00988f71236))) (q (q (w 0x21840234013800e 0x7e637879d002f 0x1bec00280131181 0x1c45744013800a) (w 0x1cda023c5bd0d9a 0x23dc31b873909fe 0x177c2c3803e8097 0x2dc1fc403f840e)) (q (w 0xe2c50881d70196 0x3fc48b860501d2 0x31c475804b008e 0x1b344b58005040e) (w 0x11e2e188f70386 0x174c70180270f8d 0x23dc21d88eb008e 0x2aaa013c5c30b7a)))) (q (q (q (w 0xfe427280e9032e 0xb741b489990502 0xfcc1f68b5903ea 0x16f42e1802707d2) (w 0x5d406388eb0bbe 0x81c0858a7911fa 0x70c366803112d6 0x237469f8005007e)) (q (w 0x23f456288cd0212 0x1bec00288cd14f2 0x1c02180050026 0x2f9407980568027) (w 0x1ecc3a08b631412 0x2994089801703fe 0xfc400f81ff00aa 0x44466886519da))) (q (q (w 0x13c47b86410062 0x36c47e86ff11ba 0x4c0038043000a 0x13ea008c8eb1236) (w 0x2e245c385c90b82 0x5ec1f583d107e2 0x224c475891b0d9a 0x29e404b4013919a)) (q (w 0x224c37f88dd0026 0x1bec02180050022 0xec4804011800a 0x3443f40118022) (w 0x7740428044801b 0x16f401e40138356 0x1f443e4865f0f3a 0x55c02f849d0c0e))))) (q (q (q (q (w 0xfdc2368003028e 0x10ec0e080050be6 0x224400386cd0b86 0x4ec06040178022) (w 0x6ac09988bf02ae 0x17ac5ad83f8803f 0x6ac1b9808b00fe 0x51c01488cc804f)) (q (w 0x9c48b8003002e 0x3614009801f01d2 0x31bc003800503b2 0x1b4c46e81ab1236) (w 0x4400688fd10fe 0x23dc4b280488007 0xc562401790fe 0x3a2001c00d11fa))) (q (q (w 0x2b14009801f004e 0x82c00b863b122e 0x6ac00688fd0006 0xe003800510fe) (w 0xf8c5d4800f170d 0x4444983eb07a2 0x1b341f888eb1236 0x2f745e7400d800e)) (q (w 0x2a14423880907ce 0x215c444846d0b9e 0x340e0802b11ee 0x5ec00285f307ee) (w 0x440a888eb1236 0x153400386cd07e2 0x2a3433a800a801f 0xf9c63e83c110ca)))) (q (q (q (w 0x23ac48d88470e6e 0x27c10381c10a9a 0x2e002802b11ee 0x2a141b28833166d) (w 0x224a009c937129e 0x4c3d4800b1906 0x245c42b85d10b9e 0xfc40a8800f0017)) (q (w 0x23340dc88dd0022 0x2cda00bc003038a 0x253c54283650c42 0x1b74189401f926e) (w 0x2f3c3c284190f06 0x211c40482b716ba 0x17cc1fb801f0f52 0x1b341f88151000e))) (q (q (w 0x4442b85cf0ba2 0x1a342708732804f 0x28429783230542 0x286c0ff846710ca) (w 0x3d45a482f11412 0x17445628b370cde 0x170c3d488570b9e 0x23ac01389170026)) (q (w 0x23340a883f11236 0x237400b88fd038a 0x4400186cd0372 0x381a018c001000a) (w 0x30cc13483311c6e 0x1e743f88365007a 0xc4430885910b6 0x170c3eb84bb0f82)))))) (q (q (q (q (q (w 0x4c42387e1056e 0x17442e78027122e 0x23f429985c710ae 0x544475891b002e) (w 0x4400386cd07e2 0x71446681b911ba 0x19cc5c440178006 0xac449800d07a2)) (q (w 0x1c002863b11ee 0x1b34008815102f6 0xfc40a8800b0063 0x23340dc88dd0022) (w 0xee00b8003038a 0xfe30f861d1435 0x2184699879d0391 0x170c01f8de30b7e))) (q (q (w 0x17cc00f8847056e 0x1c36683f102a2 0x7e00888570a66 0x38dc287846f0935) (w 0xfe7038c7d02fe 0x1f54324843b0292 0x1f842e187d70976 0x245c00987370f8e)) (q (w 0x215c2e885cf003e 0xfc400b803b11fa 0x6e446688dd02a2 0xc0088007038a) (w 0x3a00bc8eb1236 0x5441f8800b0062 0x224a005c0110006 0xf041e8808f013e)))) (q (q (q (w 0x4047128124801f 0xbc020801d07f2 0x3fc0e382a48063 0xe0c08181cd063a) (w 0xc413c803907d2 0xbc00780351cae 0x2c46680c70386 0x2e00180170826)) (q (w 0x2d32007c01f004d 0x2f200fcb490f2e 0x219419182070a52 0x10ec2508e06804f) (w 0x7fc013850f11ee 0xf045e7801f1412 0x173c2e88ac5000a 0x1f843e387a910ae))) (q (q (w 0x3c48b80130b86 0x5441f8891b11d6 0xc366800b11fa 0xc4a013c0070022) (w 0x1b3420c86dd003e 0x1e0c1f8801102a2 0x282421d803e805f 0x2f3c013801f0c92)) (q (w 0x1e1425d87d5005e 0x1f842e182b70fae 0x1ea442387370f8e 0x173c00789170026) (w 0x5441f888570ba2 0x1b34475891b000e 0xc008800b11fa 0x2340de8e568007))))) (q (q (q (q (w 0xe4026813d0132 0xa40118e56801f 0xe4007804d01d2 0x144026400f818e) (w 0x22409580991cae 0x3c1c181cd00fa 0x2b1400188cd018e 0x230400b800b11fa)) (q (w 0x5bc00c4003800a 0x82c0d38c050342 0x432005c597026e 0x4dc4b8400f8d5e) (w 0x5e400540138b2e 0x24416d82588017 0x404f81d703da 0x82c09b83c2802f))) (q (q (w 0xf046d34019800a 0x173400b871b124a 0xfe42f786af138a 0x399402e88bf19e2) (w 0x82c36988dd0066 0x40028597021e 0x4c23a88be803f 0x2e1c0fe886500ca)) (q (w 0xf4409b86cd000a 0x8466086d311ba 0x64087801f1126 0x142cb81770416) (w 0x1b4c46e83f10006 0x368c0df401390fe 0x67c43289c10622 0x21a422788bf13c2)))) (q (q (q (w 0x82c36988dd1196 0x662948893025e 0x21fc36980af11b9 0x1447b8529119a) (w 0x21843d98018803f 0x1447b8965003e 0x21fc36988dd07e2 0xfe200cc003119a)) (q (w 0xa5405b8a110196 0x2d6c0e881d70362 0xb9c074812f0416 0x378c2e685cf01ea) (w 0x224c1f880050dda 0x245c36685c31122 0x1b4c46e8019004a 0x246c466801311fa))) (q (q (w 0x23ac008800310fe 0x46c12f83fc803f 0x381c2de86a7007a 0x24ec3f888d91476) (w 0x1ecc3ce876f12ee 0x7c430885910b6 0x6432088910b86 0x1c36688eb1236)) (q (w 0x23f436988dd07e2 0x4400188cd0026 0x233400988fd0b8e 0x2e00580048027) (w 0x173c3e582710939 0x13b437682f10f5a 0x68a00cc7a5083a 0x294c1ba809b005a))))))) (q (q (q (q (q (w 0x261400c401f818e 0xc4400f83e9083a 0x17c0e1835910ca 0x1941bf8ac48033) (w 0x190421d85c30032 0x28c6c2816d033a 0x23f409f820b02c2 0x1b3400981790016)) (q (w 0x1443f86d311ba 0x246c0018011000e 0x3418486008017 0x452006c3f107d6) (w 0x3e00080e9001e 0x2cc23082590029 0xafc0628bd70012 0x2194297800f0576))) (q (q (w 0x81c015809f047a 0x5ac0da40098002 0x6bc03e8cdf04b2 0x34945888127037e) (w 0x6a000c001040e 0xc641f2831f01d2 0x173433785150002 0x215c2338de310ca)) (q (w 0x16bc2948053047a 0x3400488fd006e 0x104c1f883a30d9a 0x246c0018563000a) (w 0x2c466815102f6 0x600288c10022 0x1ba427584f501ad 0x17042e484bb1a66)))) (q (q (q (w 0x1ea43d7894f0e5a 0x1b3403783110a02 0x1a841dc40098ef6 0x112c4bf84af003a) (w 0x43c25980731596 0xfb40048865018e 0x1f5a004c3e907e6 0x19743d68ceb08f6)) (q (w 0x2ea420d85d10b9e 0x1c3668011170e 0x25ac004800d87a2 0x164c01588930d9a) (w 0xc00880070a52 0x70c00588eb1236 0x400286ff11ba 0x31f45a881108013))) (q (q (w 0x1eb43b4873b16da 0x19041888ab10552 0x219429784c2801f 0xf040748409001e) (w 0x23ac4498207002e 0x1bfc46e81c3018e 0x38642d4400f8a9a 0x8d421f880b0ed6)) (q (w 0x18b438487390e7a 0x1d4320864519fa 0x52c31640138ebe 0x10dc5248739030a) (w 0x1dd40098d330cba 0xf4400683f307da 0x1d4366896b001e 0x1c00488f70c82))))) (q (q (q (q (w 0x23ac48d80030022 0x23740e183590016 0x2600080050dfe 0x170c49284f11349) (w 0x1ea43888931129e 0x10740898105029e 0x14cc1888b3b047a 0x2d4c5a884a8801b)) (q (w 0xf143a087f10eea 0x24945c3886110b6 0x2c42007c6cd00ce 0x65c0df8e57093e) (w 0x3a420481ca8027 0x219400785cd0026 0x70c475891b001a 0x1bfc46e8ac5040e))) (q (q (w 0x612009c0050a52 0x29ac5a940158f22 0x52c72d870f0886 0x396a00bc533029e) (w 0x1d8c00a87bb00c2 0xfcc1f68dcb002e 0x1c00886cd12d6 0x17342d588de802b)) (q (w 0x34007801310ca 0x2b144b58207002a 0x70c00488fd0d9a 0x5ec00086ff11ba) (w 0xc48d88eb0016 0x442b18007000a 0x2c7c000c0050df6 0x473840039216)))) (w 0x30de6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h46 h48 h58 h59 h62 h64 h79 h116 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715630 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z799 u15 15) u48 48),Z1586,Z2548⟩,⟨⟨Z176,Z3939,Z176,Z176⟩,Z980,Z1801,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z460,(R Z4130 u60 60),Z460,Z460⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u128 (R Z3313 u126 126) 128)⟩,⟨(R (R Z588 u28 28) u44 44),Z1423,Z2251,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z849 1) 21),(R u128 Z1647 128),Z2613⟩,⟨⟨Z193,(R Z4000 u48 48),Z193,Z193⟩,Z1023,(R Z1844 u44 44),(R u121 Z2937 121)⟩,⟨Z486,(R u120 Z1226 120),Z2050,Z3353⟩,⟨Z614,Z1443,Z2267,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,Z908,Z1729,Z2663⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4049,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u121 Z3039 121)⟩,⟨Z506,Z1296,(R u121 Z2096 121),Z3439⟩,⟨Z671,Z1500,(R u62 (R u46 Z2339 46) 62),Z3645⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,Z943,Z1761,(R u62 Z2773 62)⟩,⟨⟨Z403,Z4080,Z403,Z403⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u62 (R u46 Z3168 46) 62)⟩,⟨(R u79 Z544 79),(R (R Z1364 u28 28) u59 59),(R (R Z2169 u110 110) u122 122),Z3505⟩,⟨(R u79 Z761 79),(R Z1548 u126 126),(R u79 Z2417 79),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z808 79),(R u79 Z1596 79),(R Z2563 u58 58)⟩,⟨⟨Z180,Z3948,Z180,Z180⟩,Z985,Z1811,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z469,(R Z4136 u48 48),Z469,Z469⟩,Z1187,Z2011,Z3321⟩,⟨Z592,Z1429,Z2255,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59)⟩,⟨⟨(R Z271 u5 5),(R Z4011 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1038 u116 116),Z1853,(R u121 Z2941 121)⟩,⟨Z492,(R u57 Z1242 57),(R u120 Z2054 120),Z3388⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1449 21),Z2272,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1737,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u79 Z343 79),Z4058,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u116 116) u122 122)⟩,⟨Z515,(R (R Z1314 u28 28) u58 58),(R u121 Z2109 121),Z3447⟩,⟨Z692,Z1511,(R u62 (R u46 Z2349 46) 62),Z3653⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z953,Z1770,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z408 1),Z4090,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z548,Z1372,(R (R Z2193 u44 44) u59 59),Z3510⟩,⟨(R u79 Z768 79),Z1553,Z2429,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,Z814,Z1601,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z184,Z3954,Z184,Z184⟩,Z992,Z1817,(R u57 Z2924 57)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,Z1199,Z2042,Z3327⟩,⟨Z600,Z1433,Z2259,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,(R u101 (R u65 Z1704 65) 101),(R Z2642 u116 116)⟩,⟨⟨Z287,(R Z4025 u48 48),Z287,Z287⟩,(R u21 Z1044 21),(R Z1867 u116 116),(R (R u121 Z2945 121) u122 122)⟩,⟨Z498,Z1256,Z2064,Z3412⟩,⟨(R u79 Z647 79),(R u85 Z1478 85),(R u101 Z2313 101),Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1752,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z4067,Z353,Z353⟩,Z1102,(R u46 (R u37 Z1910 37) 46),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z522,(R Z1337 u122 122),(R u46 Z2135 46),Z3470⟩,⟨(R Z720 u110 110),(R u62 Z1516 62),Z2399,Z3660⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z962,Z1782,Z2823⟩,⟨⟨(R u65 Z437 65),(R Z4105 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u37 Z1970 37),Z3263⟩,⟨(R u79 Z555 79),Z1388,Z2205,Z3517⟩,⟨(R u79 Z773 79),Z1560,Z2488,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z829,(R (R Z1628 u28 28) u64 64),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z189,Z3988,Z189,Z189⟩,(R Z1013 u28 28),(R Z1839 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z479,Z4153,Z479,Z479⟩,(R u120 Z1218 120),Z2046,Z3336⟩,⟨Z609,Z1438,Z2263,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,Z1725,Z2646⟩,⟨⟨Z291,Z4039,Z291,Z291⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R u121 Z3029 121)⟩,⟨Z502,(R u121 Z1274 121),(R u57 Z2076 57),Z3433⟩,⟨(R u79 Z656 79),(R u85 Z1488 85),(R u101 Z2322 101),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,Z932,Z1756,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z379,Z4072,Z379,Z379⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨(R u79 Z539 79),Z1341,(R (R Z2164 u110 110) u122 122),Z3495⟩,⟨(R u79 Z753 79),Z1532,(R u79 Z2412 79),Z3666⟩⟩,⟨⟨⟨Z172,(R Z3931 u48 48),Z172,Z172⟩,Z970,Z1797,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z562,Z1392,Z2220,Z3524⟩,⟨Z777,(R Z1579 u15 15),Z2537,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3767,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z804 79),(R u79 Z1591 79),Z2553⟩,⟨⟨Z177,Z3942,Z177,Z177⟩,Z981,Z1808,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z462,(R Z4133 u48 48),Z462,Z462⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3317⟩,⟨(R (R Z589 u28 28) u44 44),Z1424,Z2252,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59)⟩,⟨⟨Z247,Z4002,Z247,Z247⟩,Z1029,Z1845,(R u121 Z2938 121)⟩,⟨Z488,(R u120 Z1227 120),(R u120 Z2051 120),Z3372⟩,⟨Z615,Z1445,Z2268,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,Z920,Z1732,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u79 Z331 79),Z4050,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1076,(R u101 Z1894 101),(R u121 Z3040 121)⟩,⟨Z507,(R (R Z1310 u28 28) u58 58),(R u121 Z2100 121),Z3441⟩,⟨(R u46 Z675 46),Z1501,(R u62 (R u46 Z2346 46) 62),Z3649⟩⟩,⟨⟨⟨Z150,(R Z3909 u48 48),Z150,Z150⟩,Z944,Z1762,(R Z2776 u56 56)⟩,⟨⟨Z404,(R Z4085 u48 48),Z404,Z404⟩,(R u85 Z1112 85),(R Z1957 u110 110),(R u62 (R u46 Z3178 46) 62)⟩,⟨(R u79 Z545 79),(R (R Z1365 u28 28) u59 59),Z2170,Z3506⟩,⟨(R u79 Z764 79),(R Z1549 u126 126),(R u79 Z2421 79),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z810 79),Z1597,(R Z2565 u58 58)⟩,⟨⟨Z181,Z3950,Z181,Z181⟩,Z988,Z1812,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z470,(R (R Z4138 u48 48) u60 60),Z470,Z470⟩,Z1190,Z2018,Z3322⟩,⟨Z593,Z1430,Z2256,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59)⟩,⟨⟨Z284,(R Z4012 u60 60),Z284,Z284⟩,(R Z1039 u116 116),Z1859,(R u121 Z2942 121)⟩,⟨Z495,(R u57 Z1245 57),Z2055,Z3394⟩,⟨(R (R Z642 u5 5) u15 15),(R u21 Z1452 21),Z2273,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,Z1749,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z344 79),Z4059,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1083 21),Z1905,Z3105⟩,⟨Z516,Z1325,Z2112,Z3449⟩,⟨Z705,Z1512,(R (R u46 Z2351 46) u48 48),Z3654⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,Z954,Z1771,Z2798⟩,⟨⟨(R u1 Z417 1),(R Z4097 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z550 79),Z1374,(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨(R u79 Z770 79),Z1554,(R u128 Z2467 128),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z816,Z1606,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z185,(R Z3958 u60 60),Z185,Z185⟩,Z1001,Z1818,(R u57 Z2925 57)⟩,⟨⟨Z474,(R Z4145 u60 60),Z474,Z474⟩,(R Z1205 u56 56),(R u120 Z2043 120),Z3328⟩,⟨Z601,Z1434,Z2260,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z898,Z1712,(R Z2643 u116 116)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,(R u21 Z1046 21),(R Z1868 u116 116),(R u121 Z3026 121)⟩,⟨Z499,(R u121 Z1265 121),(R u57 Z2067 57),Z3417⟩,⟨(R u79 Z648 79),(R u85 Z1481 85),(R u101 Z2316 101),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,Z928,Z1753,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z370,Z4068,Z370,Z370⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u57 Z3117 57)⟩,⟨Z528,(R Z1338 u122 122),(R (R Z2141 u44 44) u58 58),Z3471⟩,⟨(R Z721 u110 110),(R u62 Z1518 62),(R (R Z2404 u15 15) u48 48),Z3661⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z967,Z1785,Z2824⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u79 Z556 79),Z1389,Z2217,Z3519⟩,⟨(R u79 Z774 79),Z1562,(R u57 Z2490 57),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1629 u28 28) u64 64),Z2594⟩,⟨⟨Z190,Z3992,Z190,Z190⟩,(R Z1014 u28 28),(R Z1840 u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z480,(R Z4156 u60 60),Z480,Z480⟩,Z1220,(R u120 Z2047 120),Z3337⟩,⟨Z611,Z1440,Z2264,Z3578⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,Z904,Z1726,Z2650⟩,⟨⟨Z293,(R Z4041 u48 48),Z293,Z293⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121)⟩,⟨Z503,(R u121 Z1277 121),(R u57 Z2080 57),Z3434⟩,⟨(R u79 Z657 79),(R u85 Z1490 85),(R Z2325 u110 110),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,Z934,Z1757,Z2753⟩,⟨⟨Z400,Z4074,Z400,Z400⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨Z541,Z1352,(R (R Z2166 u110 110) u122 122),Z3496⟩,⟨(R u79 Z754 79),Z1537,Z2413,Z3668⟩⟩,⟨⟨⟨Z173,Z3932,Z173,Z173⟩,Z971,Z1798,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z450 65),(R Z4115 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z565,Z1393,Z2221,Z3525⟩,⟨Z789,Z1580,Z2541,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z805 79),Z1592,Z2560⟩,⟨⟨Z178,Z3944,Z178,Z178⟩,Z982,Z1809,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z463,(R Z4134 u48 48),Z463,Z463⟩,(R u85 Z1171 85),(R u101 Z1999 101),Z3318⟩,⟨(R (R Z590 u28 28) u44 44),Z1426,Z2253,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59)⟩,⟨⟨(R Z269 u5 5),Z4004,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1036,Z1846,(R u121 Z2939 121)⟩,⟨Z489,Z1235,Z2052,Z3378⟩,⟨Z616,Z1446,Z2269,Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,Z921,Z1734,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨(R u79 Z334 79),(R Z4056 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨Z509,(R (R Z1311 u28 28) u58 58),(R u121 Z2102 121),Z3443⟩,⟨Z683,(R u62 Z1504 62),(R u46 Z2347 46),Z3651⟩⟩,⟨⟨⟨Z151,(R Z3915 u60 60),Z151,Z151⟩,Z945,Z1763,(R u120 Z2791 120)⟩,⟨⟨Z405,(R Z4086 u48 48),Z405,Z405⟩,Z1128,Z1958,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z546,(R (R Z1366 u28 28) u59 59),Z2188,Z3508⟩,⟨(R u79 Z765 79),(R Z1550 u126 126),(R u79 Z2426 79),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u79 Z812 79),(R u79 Z1598 79),(R Z2567 u58 58)⟩,⟨⟨Z182,(R Z3952 u48 48),Z182,Z182⟩,Z989,Z1813,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z471,(R Z4140 u48 48),Z471,Z471⟩,Z1193,Z2024,Z3323⟩,⟨Z596,Z1431,Z2257,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,(R u101 (R u65 Z1698 65) 101),Z2639⟩,⟨⟨Z285,Z4017,Z285,Z285⟩,(R Z1040 u116 116),(R Z1865 u116 116),(R u121 Z2943 121)⟩,⟨Z496,(R u57 Z1248 57),(R u120 Z2056 120),Z3395⟩,⟨(R (R Z644 u5 5) u15 15),Z1470,(R u46 (R u37 Z2278 37) 46),Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,Z1750,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z346 79),(R Z4062 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z520,Z1328,Z2117,Z3452⟩,⟨Z718,(R u62 Z1513 62),Z2382,Z3656⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,Z956,Z1773,(R Z2804 u126 126)⟩,⟨⟨Z429,(R Z4098 u60 60),Z429,Z429⟩,(R u21 Z1133 21),(R u37 Z1962 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z551 79),Z1375,(R (R Z2195 u44 44) u59 59),Z3514⟩,⟨(R u79 Z771 79),Z1557,(R u128 Z2480 128),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,Z1608,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z186,Z3960,Z186,Z186⟩,(R Z1010 u28 28),Z1821,(R u57 Z2926 57)⟩,⟨⟨Z475,Z4147,Z475,Z475⟩,(R Z1206 u56 56),Z2044,Z3331⟩,⟨Z606,Z1435,Z2261,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1723,(R Z2644 u116 116)⟩,⟨⟨Z289,Z4034,Z289,Z289⟩,(R u21 Z1050 21),(R Z1869 u116 116),(R u121 Z3027 121)⟩,⟨Z500,(R u121 Z1268 121),(R u57 Z2070 57),Z3424⟩,⟨Z651,(R u85 Z1482 85),(R u101 Z2317 101),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,Z1754,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z374,(R Z4070 u48 48),Z374,Z374⟩,(R u85 Z1104 85),(R u46 (R u37 Z1913 37) 46),(R u57 Z3118 57)⟩,⟨Z532,(R Z1339 u122 122),Z2145,Z3488⟩,⟨(R Z722 u110 110),(R u62 Z1519 62),(R (R Z2406 u15 15) u48 48),Z3663⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z968,Z1788,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R u128 Z3297 128)⟩,⟨(R u79 Z557 79),Z1390,Z2218,Z3521⟩,⟨(R u79 Z775 79),Z1566,Z2511,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1631 u28 28) u64 64),Z2600⟩,⟨⟨Z191,Z3994,Z191,Z191⟩,(R Z1015 u28 28),(R Z1842 u44 44),(R u121 Z2935 121)⟩,⟨⟨Z481,(R Z4157 u60 60),Z481,Z481⟩,(R u120 Z1221 120),Z2048,Z3339⟩,⟨Z612,Z1441,Z2265,Z3579⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,Z905,Z1727,Z2651⟩,⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R u121 Z3037 121)⟩,⟨Z504,(R u121 Z1280 121),(R u57 Z2083 57),Z3436⟩,⟨(R u79 Z660 79),(R u85 Z1493 85),(R u62 (R u46 Z2335 46) 62),Z3641⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,Z936,Z1758,(R u62 Z2770 62)⟩,⟨⟨Z401,(R Z4076 u60 60),Z401,Z401⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R Z3155 u126 126)⟩,⟨Z542,Z1355,(R Z2167 u122 122),Z3500⟩,⟨(R u79 Z755 79),Z1538,Z2414,Z3670⟩⟩,⟨⟨⟨Z174,Z3933,Z174,Z174⟩,Z972,Z1799,Z2851⟩,⟨⟨Z455,(R Z4121 u60 60),Z455,Z455⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z566,Z1421,Z2222,Z3531⟩,⟨Z791,Z1584,Z2542,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u79 Z807 79),(R u79 Z1595 79),(R Z2562 u58 58)⟩,⟨⟨Z179,Z3946,Z179,Z179⟩,Z983,Z1810,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z465,(R Z4135 u48 48),Z465,Z465⟩,Z1182,Z2009,Z3319⟩,⟨(R (R Z591 u28 28) u44 44),Z1428,Z2254,Z3563⟩⟩,⟨⟨⟨Z61,Z3813,Z61,Z61⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59)⟩,⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1037 u116 116),Z1848,(R u121 Z2940 121)⟩,⟨Z491,(R u57 Z1239 57),(R u120 Z2053 120),Z3384⟩,⟨Z617,Z1447,Z2271,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1735,(R Z2671 u60 60)⟩,⟨⟨(R u79 Z335 79),Z4057,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u128 Z3097 128)⟩,⟨Z512,(R (R Z1312 u28 28) u58 58),(R u121 Z2106 121),Z3446⟩,⟨(R u46 Z684 46),(R u62 Z1507 62),(R u62 (R u46 Z2348 46) 62),Z3652⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,Z946,Z1765,(R u120 Z2792 120)⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,Z1129,(R u37 Z1959 37),Z3211⟩,⟨Z547,(R Z1367 u59 59),(R (R Z2191 u44 44) u59 59),Z3509⟩,⟨(R u79 Z766 79),(R Z1552 u126 126),(R u79 Z2427 79),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u79 Z813 79),(R u79 Z1599 79),Z2586⟩,⟨⟨Z183,Z3953,Z183,Z183⟩,Z990,Z1814,(R u57 Z2923 57)⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,Z1196,(R (R Z2035 u48 48) u56 56),Z3325⟩,⟨Z599,Z1432,Z2258,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,(R u101 (R u65 Z1703 65) 101),(R Z2641 u116 116)⟩,⟨⟨Z286,Z4023,Z286,Z286⟩,(R Z1041 u116 116),Z1866,(R u121 Z2944 121)⟩,⟨Z497,(R u57 Z1251 57),(R u120 Z2057 120),Z3401⟩,⟨(R u79 Z645 79),(R u85 Z1475 85),(R u37 Z2291 37),Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1751,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4066,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1086 21),(R u46 (R u37 Z1907 37) 46),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z521,(R Z1336 u122 122),(R u46 Z2124 46),Z3469⟩,⟨(R Z719 u110 110),(R u62 Z1515 62),Z2394,Z3658⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,Z959,Z1774,Z2806⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z554,Z1377,Z2201,Z3515⟩,⟨(R u79 Z772 79),Z1558,(R Z2483 u110 110),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1614,(R Z2592 u122 122)⟩,⟨⟨Z187,Z3984,Z187,Z187⟩,(R Z1011 u28 28),Z1822,(R u57 Z2927 57)⟩,⟨⟨Z478,(R Z4151 u60 60),Z478,Z478⟩,(R u120 Z1215 120),(R u120 Z2045 120),Z3333⟩,⟨Z607,Z1436,Z2262,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,Z1724,(R Z2645 u116 116)⟩,⟨⟨Z290,Z4035,Z290,Z290⟩,(R u21 Z1057 21),(R Z1870 u116 116),(R u121 Z3028 121)⟩,⟨Z501,(R u121 Z1271 121),(R u57 Z2074 57),Z3432⟩,⟨Z654,(R u85 Z1487 85),(R u101 Z2320 101),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z930,Z1755,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,(R u85 Z1105 85),(R u37 Z1915 37),(R u57 Z3124 57)⟩,⟨(R Z533 u15 15),(R Z1340 u122 122),Z2158,Z3491⟩,⟨(R Z723 u110 110),Z1527,Z2409,Z3665⟩⟩,⟨⟨⟨Z164,Z3930,Z164,Z164⟩,Z969,Z1796,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z558,Z1391,Z2219,Z3522⟩,⟨(R u79 Z776 79),Z1571,(R u121 Z2516 121),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1632 u28 28) u64 64),Z2601⟩,⟨⟨Z192,(R Z3999 u48 48),Z192,Z192⟩,Z1018,(R Z1843 u44 44),(R u121 Z2936 121)⟩,⟨⟨Z484,(R Z4166 u60 60),Z484,Z484⟩,(R u120 Z1224 120),(R u120 Z2049 120),Z3341⟩,⟨Z613,Z1442,Z2266,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,Z906,Z1728,Z2657⟩,⟨⟨(R Z298 u69 69),(R Z4047 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R u121 Z3038 121)⟩,⟨Z505,Z1288,(R u121 Z2093 121),Z3437⟩,⟨(R Z669 u69 69),Z1496,(R u46 Z2336 46),Z3644⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z941,Z1760,(R u62 Z2771 62)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u62 (R u46 Z3166 46) 62)⟩,⟨(R u79 Z543 79),(R (R Z1363 u28 28) u59 59),(R (R Z2168 u110 110) u122 122),Z3501⟩,⟨(R u79 Z759 79),Z1543,(R u79 Z2415 79),Z3689⟩⟩,⟨⟨⟨Z175,(R Z3937 u60 60),Z175,Z175⟩,Z979,Z1800,Z2858⟩,⟨⟨Z459,(R Z4124 u48 48),Z459,Z459⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z576,Z1422,Z2250,Z3545⟩,⟨Z794,(R u79 Z1585 79),Z2545,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

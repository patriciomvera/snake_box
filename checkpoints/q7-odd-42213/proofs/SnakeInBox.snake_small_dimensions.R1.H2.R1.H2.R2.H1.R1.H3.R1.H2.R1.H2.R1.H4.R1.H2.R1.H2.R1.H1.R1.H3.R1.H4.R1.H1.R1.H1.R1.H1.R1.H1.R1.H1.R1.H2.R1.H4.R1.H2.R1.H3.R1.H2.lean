import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s2550255 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460905) (lf 14967038159) (lf 12215148598)) (node (lf 1543675923) (lf 106115691405495) (lf 16712016041) (lf 13087801408)) (node (lf 6510092321) (lf 15503777927) (lf 13946306040904549089338) (lf 16913465464)) (node (lf 1044931881915957412) (lf 51132995510293) (lf 3260715) (lf 1044931881915957412))) (node (node (lf 2483200005) (lf 32988905898004) (lf 1153045214430625952) (lf 1925283)) (node (lf 12147925125) (lf 9371810785588751548590) (lf 15906480301) (lf 15436636262)) (node (lf 1351717) (lf 1695949) (lf 140203706269886) (lf 1351717)) (node (lf 1053944579064430754) (lf 122060220711062) (lf 3162439) (lf 1053944579064430754))) (node (node (lf 10134560903) (lf 4228358203) (lf 61029808365639) (lf 11275165736)) (node (lf 14429642887) (lf 1153027620231151776) (lf 17248936145) (lf 123159664394326)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 9482770506747171569856) (lf 8412526040113556504708)) (node (lf 4228259887) (lf 6510321741) (lf 3178861) (lf 4228259887))) (node (node (lf 11342520455) (lf 106115557187765) (lf 66527500755045) (lf 136351522422836)) (node (lf 1812111373) (lf 14295867589) (lf 679987) (lf 15301697636)) (node (lf 127005875314855) (lf 1513262256791076940) (lf 3227927) (lf 127005875314855)) (node (lf 35737416622097) (lf 69825364451415) (lf 98965710602256) (lf 35737416622097)))) (node (node (node (lf 1106053) (lf 3691421747) (lf 1843297) (lf 1597603)) (node (lf 10134659219) (lf 12953575607) (lf 893035) (lf 125357211287616)) (node (lf 1843361) (lf 127557309087940) (lf 69827243663423) (lf 1843361)) (node (lf 1044931881915941000) (lf 50583239688212) (lf 3211569) (lf 1044931881915941000))) (node (node (lf 11074084997) (lf 34638307680279) (lf 55531981545509) (lf 2064547)) (node (lf 1237015) (lf 35738356162593) (lf 69826438291503) (lf 2064451)) (node (lf 55528894308389) (lf 1925327) (lf 17249067257) (lf 55528894308389)) (node (lf 4094009381) (lf 8255152219) (lf 3342663) (lf 4094009381))) (node (node (lf 11208417415) (lf 4228341787) (lf 495453140528414790) (lf 139649252048936)) (node (lf 12282159239) (lf 565315) (lf 15638077617) (lf 15772336214)) (node (lf 30239321546759) (lf 5436465223) (lf 3219847) (lf 30239321546759)) (node (lf 7449600047) (lf 139103053766869) (lf 3285391) (lf 7449600047))) (node (node (lf 1122437) (lf 139101174472877) (lf 15638257893) (lf 13087719478)) (node (lf 6241394709) (lf 14295801989) (lf 2040021) (lf 139653278580836)) (node (lf 8486322024707295297670) (lf 15101206735) (lf 3178789) (lf 8486322024707295297670)) (node (lf 35737416572945) (lf 123710025195735) (lf 117657408552976) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 3691405331) (lf 53332622934048) (lf 14362632278)) (node (lf 5704425491) (lf 17114341567) (lf 1941739) (lf 136352327729216)) (node (lf 15101075617) (lf 127557309087880) (lf 69827176546366) (lf 15101075617)) (node (lf 876591) (lf 51682885648406) (lf 3162431) (lf 876591))) (node (node (lf 13221666949) (lf 34088551858198) (lf 486445941139456036) (lf 105564391079976)) (node (lf 1252047976952643590) (lf 35738289143840) (lf 16040911055) (lf 123159530176596)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 17249050873) (lf 88255274378863047984037892)) (node (lf 12685025453) (lf 14967087323) (lf 3293515) (lf 12685025453))) (node (node (lf 1122313) (lf 1548349) (lf 128108608413863) (lf 13087703092)) (node (lf 87970997764232) (lf 1614019) (lf 1153052362329948336) (lf 125359358771296)) (node (lf 56628540137479) (lf 5302181903) (lf 3293443) (lf 56628540137479)) (node (lf 16040468655) (lf 139103053717709) (lf 3162491) (lf 16040468655))) (node (node (lf 1384585) (lf 69823350956091) (lf 15638257833) (lf 125356540198966)) (node (lf 414364153214615564) (lf 56630687948871) (lf 2072757) (lf 16913317990)) (node (lf 468396903785332744) (lf 1843409) (lf 3162407) (lf 468396903785332744)) (node (lf 11879702697) (lf 15101321431) (lf 136349106503696) (lf 11879702697)))) (node (node (node (lf 873787397950718084) (lf 32988906012708) (lf 1013431976714698912) (lf 15302156388)) (node (lf 5704687637) (lf 12819292335) (lf 16980484325) (lf 14228676692)) (node (lf 417827) (lf 745551) (lf 140754603065566) (lf 417827)) (node (lf 1925293) (lf 14899929286) (lf 3178821) (lf 1925293))) (node (node (lf 4764803079) (lf 12752183462) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 1237127) (lf 106115691421873) (lf 140203773452463) (lf 15772319828)) (node (lf 125905692598437) (lf 7315497029) (lf 17249018081) (lf 125905692598437)) (node (lf 15906218149) (lf 6510321755) (lf 3211615) (lf 15906218149))) (node (node (lf 9731907719) (lf 35738221977645) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 10738630792) (lf 46734412128261) (lf 1007699) (lf 136354475212896)) (node (lf 100617059377319) (lf 16040714439) (lf 3178761) (lf 100617059377319)) (node (lf 16040583343) (lf 69825498701915) (lf 3309947) (lf 16040583343))) (node (node (lf 1187857) (lf 69823216705591) (lf 16712016101) (lf 136351656640566)) (node (lf 999903581216882830) (lf 14430101703) (lf 2039929) (lf 2064491)) (node (lf 97318121824393) (lf 6107603027) (lf 3326247) (lf 97318121824393)) (node (lf 11879686313) (lf 140202699612375) (lf 11275624488) (lf 11879686313))))) (node (node (node (node (lf 155653) (lf 11879653521) (lf 17114587351) (lf 12885426211)) (node (lf 3422724115) (lf 12953575611) (lf 1908905) (lf 116561118134336)) (node (lf 53330676293649) (lf 127008023044231) (lf 1153060608667254972) (lf 139654620758136)) (node (lf 8560081976655523119240) (lf 50583239802948) (lf 3309867) (lf 8560081976655523119240))) (node (node (lf 4630683653) (lf 103915996881045) (lf 6913040483) (lf 16643981347)) (node (lf 14295408773) (lf 1581121) (lf 9298226494919463764140) (lf 1925187)) (node (lf 29140078370853) (lf 1679555) (lf 17249067261) (lf 29140078370853)) (node (lf 3288703013) (lf 122060220711062) (lf 3211591) (lf 3288703013))) (node (node (lf 11208302727) (lf 4094124083) (lf 61029808365607) (lf 15771959336)) (node (lf 14429905047) (lf 9445602264933595480224) (lf 17248936113) (lf 125358687682646)) (node (lf 1368103) (lf 14832738501) (lf 3162371) (lf 1368103)) (node (lf 7449485359) (lf 6241820749) (lf 3309933) (lf 7449485359))) (node (node (lf 9731907717) (lf 139101174472891) (lf 57731273498665) (lf 16912908340)) (node (lf 6241345557) (lf 15369609413) (lf 67076786634802) (lf 15772450916)) (node (lf 127004935774343) (lf 1513254010252525584) (lf 3277079) (lf 127004935774343)) (node (lf 35737416605737) (lf 69825364418639) (lf 100065222246416) (lf 35737416605737)))) (node (node (node (lf 1335429) (lf 3959857203) (lf 53332690051105) (lf 14227767331)) (node (lf 10403094675) (lf 140200686117047) (lf 909419) (lf 126456722931776)) (node (lf 15101075617) (lf 114362498449544) (lf 69827243532351) (lf 15101075617)) (node (lf 385069) (lf 1761367) (lf 3227955) (lf 385069))) (node (node (lf 13221568645) (lf 30239992635415) (lf 57731139018789) (lf 17046986878)) (node (lf 47832446984211) (lf 35738221944865) (lf 13503516619794991923246) (lf 2064579)) (node (lf 55528088969221) (lf 1794243) (lf 17249067233) (lf 55528088969221)) (node (lf 7315234853) (lf 6376087635) (lf 3162443) (lf 7315234853))) (node (node (lf 13355901063) (lf 8254906427) (lf 495453140528414758) (lf 100067638165556)) (node (lf 14429905047) (lf 581699) (lf 1153052362330144976) (lf 136353804124246)) (node (lf 56628540153895) (lf 7449747535) (lf 3227907) (lf 56628540153895)) (node (lf 7449468943) (lf 123709890928845) (lf 3309935) (lf 7449468943))) (node (node (lf 11342585993) (lf 1135011022429913260) (lf 15638257893) (lf 116560447045686)) (node (lf 6241624097) (lf 15369543813) (lf 2039989) (lf 15435915366)) (node (lf 1384489) (lf 15101206733) (lf 3227941) (lf 1384489)) (node (lf 11215841098488869093392) (lf 15101321435) (lf 123154966773776) (lf 11215841098488869093392)))) (node (node (node (lf 1597575) (lf 92484965266054652776169490) (lf 53332622835744) (lf 15033172003)) (node (lf 46732801122323) (lf 12819325111) (lf 1958123) (lf 16913006656)) (node (lf 1335331) (lf 127557309071496) (lf 69827176415294) (lf 1335331)) (node (lf 876603) (lf 47834259308566) (lf 3211583) (lf 876603))) (node (node (lf 13221798021) (lf 30239925518358) (lf 468429893160960036) (lf 11274838056)) (node (lf 1237139) (lf 292768064666468384) (lf 16040911023) (lf 125358553464916)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 17249050849) (lf 88255274414894044026257412)) (node (lf 15906250925) (lf 122060556427418) (lf 3342667) (lf 15906250925))) (node (node (lf 22541129293831) (lf 35738222026805) (lf 131407143297191) (lf 116560312827956)) (node (lf 10738647188) (lf 1630403) (lf 1153052362061512880) (lf 126458870415456)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 3318163) (lf 88858040197222780681601030)) (node (lf 12819226791) (lf 1135028616763703500) (lf 3187075) (lf 12819226791))) (node (node (lf 1216014783430647814) (lf 35738356211759) (lf 16712016103) (lf 126456051843126)) (node (lf 855771900466610318) (lf 56630687883271) (lf 1876181) (lf 139653412798566)) (node (lf 468400752277372936) (lf 1712273) (lf 3211559) (lf 468400752277372936)) (node (lf 12953460911) (lf 140202833862863) (lf 16912613392) (lf 12953460911)))) (node (node (node (lf 1409359877) (lf 32988906012692) (lf 1153045214564941984) (lf 15435874339)) (node (lf 46732801122309) (lf 140200551833775) (lf 15906676941) (lf 14362894422)) (node (lf 811043) (lf 876623) (lf 140754603065534) (lf 811043)) (node (lf 1532079) (lf 122060220711062) (lf 3227973) (lf 1532079))) (node (node (lf 2617434119) (lf 12752183446) (lf 1892455) (lf 123156577386536)) (node (lf 1499287) (lf 141300197728433) (lf 9372022478413690945710) (lf 136353669906516)) (node (lf 99517145063557) (lf 5167947789) (lf 17249018049) (lf 99517145063557)) (node (lf 15906349229) (lf 6241869909) (lf 3318163) (lf 15906349229))) (node (node (lf 9731907719) (lf 4362575925) (lf 127558852591782) (lf 126455917625396)) (node (lf 14698111123) (lf 55531042021381) (lf 1007667) (lf 16913268832)) (node (lf 96218610196615) (lf 1712209) (lf 3326217) (lf 96218610196615)) (node (lf 1450033) (lf 53332690001999) (lf 3342715) (lf 1450033))) (node (node (lf 26940249612297) (lf 69823216672815) (lf 1908965) (lf 16912924726)) (node (lf 1318945) (lf 15503843527) (lf 17181909224) (lf 2064619)) (node (lf 128104984289447) (lf 5704933395) (lf 3162411) (lf 128104984289447)) (node (lf 12953460909) (lf 14967070935) (lf 12080021539) (lf 12953460909))))) (node (node (node (node (lf 155655) (lf 12953460881) (lf 17114587343) (lf 12886237248)) (node (lf 3422740499) (lf 140200686117051) (lf 16712016041) (lf 117660629778496)) (node (lf 1319057) (lf 8486466157489704943750) (lf 2089087) (lf 17047715966)) (node (lf 1044928033423917192) (lf 50583239802900) (lf 3326251) (lf 1044928033423917192))) (node (node (lf 4630814725) (lf 103366241058964) (lf 106993846205060452603936802) (lf 16644333688)) (node (lf 14295670933) (lf 35738356260913) (lf 1957999) (lf 1925315)) (node (lf 55528357437477) (lf 1925325) (lf 141304359002337) (lf 55528357437477)) (node (lf 4094042157) (lf 1794139) (lf 3227975) (lf 4094042157))) (node (node (lf 11208351879) (lf 8254890043) (lf 56631493189671) (lf 136350717116456)) (node (lf 14429642899) (lf 1153027620231053472) (lf 16040730801) (lf 126458199326806)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 3187075) (lf 30239724216359)) (node (lf 4228243495) (lf 123709890978005) (lf 3342701) (lf 4228243495))) (node (node (lf 92918464454789) (lf 106115557138605) (lf 66527500754985) (lf 139650057355316)) (node (lf 6241624091) (lf 13758931077) (lf 2072825) (lf 136354743648356)) (node (lf 6715398561535624495238) (lf 15101206735) (lf 3293463) (lf 6715398561535624495238)) (node (lf 26941055115281) (lf 12913288357932669026382) (lf 13087408144) (lf 26941055115281)))) (node (node (node (lf 1597573) (lf 3557187603) (lf 53332622934096) (lf 14228414548)) (node (lf 1220629) (lf 12953575599) (lf 876643) (lf 12885778496)) (node (lf 12953329809) (lf 1044949476048404616) (lf 69826438225983) (lf 12953329809)) (node (lf 483373) (lf 52232641372183) (lf 3277107) (lf 483373))) (node (node (lf 11074117765) (lf 34638307581975) (lf 59930162274341) (lf 98967321215016)) (node (lf 47832446984199) (lf 292768064666468384) (lf 13503584176538449985582) (lf 17046683715)) (node (lf 55528894341157) (lf 1925339) (lf 17249067201) (lf 55528894341157)) (node (lf 7315365933) (lf 8255168603) (lf 3195211) (lf 7315365933))) (node (node (lf 13356032135) (lf 4501284810151336230938) (lf 468430992672604198) (lf 105565196386356)) (node (lf 118209782145159) (lf 680003) (lf 1153052362330144944) (lf 16913186902)) (node (lf 56627600613383) (lf 6375989319) (lf 3252619) (lf 56627600613383)) (node (lf 11879702695) (lf 139103322218709) (lf 3342703) (lf 11879702695))) (node (node (lf 1187977) (lf 1564735) (lf 16712016103) (lf 117659958689846)) (node (lf 6241296397) (lf 8412670172895966150788) (lf 2072805) (lf 15772467302)) (node (lf 26940786663461) (lf 1712333) (lf 3309861) (lf 26940786663461)) (node (lf 11215908654132681342992) (lf 123710025162959) (lf 126453501706256) (lf 11215908654132681342992)))) (node (node (node (lf 1335443) (lf 1482805) (lf 53332488618016) (lf 15033720928)) (node (lf 3556941829) (lf 140200551866551) (lf 1941613) (lf 139650862661696)) (node (lf 303139) (lf 647245) (lf 69826371108926) (lf 303139)) (node (lf 10994736881380318609442) (lf 51682885550102) (lf 3244351) (lf 10994736881380318609442))) (node (node (lf 1105927) (lf 34088551759894) (lf 486444291670442020) (lf 13087604776)) (node (lf 12282159251) (lf 35738289045536) (lf 17114718415) (lf 126458065109076)) (node (lf 99517413531813) (lf 6241787981) (lf 17249050817) (lf 99517413531813)) (node (lf 12684992677) (lf 1810525) (lf 3178833) (lf 12684992677))) (node (node (lf 22541129293829) (lf 4362575931) (lf 130857454854342) (lf 117659824472116)) (node (lf 10067542152) (lf 1613893) (lf 1153051262549885104) (lf 15033262176)) (node (lf 88859811084653856798556166) (lf 14966989007) (lf 3326211) (lf 88859811084653856798556166)) (node (lf 11745419407) (lf 1826911) (lf 3219847) (lf 11745419407))) (node (node (lf 9731956871) (lf 69823350956087) (lf 136904835915945) (lf 12214689846)) (node (lf 999903581619568790) (lf 12027664488512300269574) (lf 1876149) (lf 16643981419)) (node (lf 468400752277356552) (lf 15101206673) (lf 3227943) (lf 468400752277356552)) (node (lf 11879702673) (lf 15101321423) (lf 139647641436176) (lf 11879702673)))) (node (node (node (lf 2483101701) (lf 29140413874196) (lf 9445746397716005126304) (lf 15436374118)) (node (lf 12147925139) (lf 17114325175) (lf 16980484301) (lf 15033983072)) (node (lf 1351843) (lf 876635) (lf 140754602934462) (lf 1351843)) (node (lf 1925295) (lf 14899929238) (lf 3293509) (lf 1925295))) (node (node (lf 4764917767) (lf 12282282134) (lf 61029942616135) (lf 125355600674856)) (node (lf 1761431) (lf 869299194305052832) (lf 16040960177) (lf 16913170516)) (node (lf 125905424130181) (lf 7315628109) (lf 141303956119745) (lf 125905424130181)) (node (lf 1433647) (lf 53332555767885) (lf 3309923) (lf 1433647))) (node (node (lf 11342520455) (lf 4362575917) (lf 1071984270166769830) (lf 12080472116)) (node (lf 119859250946194) (lf 11953868503918561476612) (lf 811091) (lf 139653010145376)) (node (lf 127005338443943) (lf 53331750412305) (lf 3244303) (lf 127005338443943)) (node (lf 35737416622121) (lf 69825498701911) (lf 10939924496) (lf 35737416622121))) (node (node (lf 2951695242168969052172) (lf 11732696719620923932718) (lf 15638241449) (lf 139650191573046)) (node (lf 4362346513) (lf 15503909063) (lf 8523833435) (lf 17046683755)) (node (lf 97318121808009) (lf 5839151123) (lf 3195179) (lf 97318121808009)) (node (lf 11879686289) (lf 17114587355) (lf 12080930868) (lf 11879686289))))) (node (node (node (node (lf 9518817198302440767492) (lf 7084346957107568115856) (lf 9371954918371161194702) (lf 1597475)) (node (lf 3025491222364862709779) (lf 106115691372719) (lf 1925227) (lf 123158187999296)) (node (lf 1581217) (lf 15637995657) (lf 69827243663455) (lf 1581217)) (node (lf 1044931881915957384) (lf 46734747664404) (lf 3178801) (lf 1044931881915957384))) (node (node (lf 10000343173) (lf 1499191) (lf 1876069) (lf 2064419)) (node (lf 954862087049461892) (lf 35738356260897) (lf 69826438291535) (lf 16644595832)) (node (lf 29139809902597) (lf 1695939) (lf 141304359002305) (lf 29139809902597)) (node (lf 7315267629) (lf 6376104027) (lf 3293511) (lf 7315267629))) (node (node (lf 13355835527) (lf 4228341811) (lf 61029808136231) (lf 16912810024)) (node (lf 118209782145171) (lf 1153027620096835744) (lf 17248886961) (lf 14362173526)) (node (lf 56628003282983) (lf 1695823) (lf 3195139) (lf 56628003282983)) (node (lf 7449468967) (lf 139103322218715) (lf 3211631) (lf 7449468967))) (node (node (lf 11342520453) (lf 139101174472885) (lf 66527500738601) (lf 105565330604086)) (node (lf 4093911061) (lf 15369674949) (lf 2040037) (lf 16913301604)) (node (lf 8486285992611741450374) (lf 1712335) (lf 3326231) (lf 8486285992611741450374)) (node (lf 35737416605713) (lf 12913288357382577635406) (lf 116557896908816) (lf 35737416605713)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 436900847076114464) (lf 14362001443)) (node (lf 3556941843) (lf 140200686117039) (lf 1007723) (lf 15772155968)) (node (lf 15100813457) (lf 127556637982856) (lf 69827176546398) (lf 15100813457)) (node (lf 483375) (lf 51682885648454) (lf 3309875) (lf 483375))) (node (node (lf 11074183301) (lf 34088551858214) (lf 486445941139456068) (lf 100066832859176)) (node (lf 1252030384766599174) (lf 35738289143856) (lf 17114718439) (lf 117661971955796)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 141304358772929) (lf 55528894275589)) (node (lf 11879686309) (lf 4501428942933745877018) (lf 3244363) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 495453140528185382) (lf 12080144436)) (node (lf 87970997764232) (lf 811075) (lf 1071986469257216176) (lf 139652339056726)) (node (lf 56628540203047) (lf 7449731143) (lf 3260675) (lf 56628540203047)) (node (lf 12819243183) (lf 139103322218701) (lf 3252619) (lf 12819243183))) (node (node (lf 11342585993) (lf 35738356244535) (lf 1908967) (lf 123157516910646)) (node (lf 6241624085) (lf 1630279) (lf 2072789) (lf 136354877866086)) (node (lf 468400752277372964) (lf 15101206733) (lf 3326245) (lf 468400752277372964)) (node (lf 106114751783081) (lf 140202833862871) (lf 15771762704) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 33538661720085) (lf 1153045214564942032) (lf 15301640227)) (node (lf 5704425477) (lf 17114325179) (lf 1639370194860736556) (lf 14227767363)) (node (lf 319523) (lf 876621) (lf 140203773386943) (lf 319523)) (node (lf 1433773) (lf 122609976533143) (lf 3350935) (lf 1433773))) (node (node (lf 1543577607) (lf 104465886920854) (lf 486445941139210276) (lf 116559507521576)) (node (lf 14429642899) (lf 35738154827808) (lf 140203773452495) (lf 14227955796)) (node (lf 95119098552453) (lf 6241755205) (lf 141304224555201) (lf 95119098552453)) (node (lf 11611185293) (lf 53332555817045) (lf 3342673) (lf 11611185293))) (node (node (lf 1188959098322862084) (lf 4094124085) (lf 130857454854310) (lf 123157382692916)) (node (lf 10738647176) (lf 55531042086981) (lf 1007715) (lf 15772418144)) (node (lf 88859811120685952352403462) (lf 14966972615) (lf 3350935) (lf 88859811120685952352403462)) (node (lf 16040452263) (lf 53332690034775) (lf 3277179) (lf 16040452263))) (node (node (lf 927837190414786694) (lf 69823350956079) (lf 15638257833) (lf 15772074038)) (node (lf 999903581619536014) (lf 12027736546106338197510) (lf 1745077) (lf 16644923512)) (node (lf 97318121824421) (lf 5839167571) (lf 3309863) (lf 97318121824421)) (node (lf 106114751766697) (lf 17114603743) (lf 11274616867) (lf 106114751766697)))) (node (node (node (lf 4630585349) (lf 270245118056103956) (lf 1153045214564843680) (lf 1335403)) (node (lf 14295408787) (lf 17114325167) (lf 16980484269) (lf 15302418532)) (node (lf 1368227) (lf 12175328519692063703106) (lf 1153061708313116862) (lf 1368227)) (node (lf 1925307) (lf 14430027926) (lf 3342661) (lf 1925307))) (node (node (lf 4765048839) (lf 104465886920854) (lf 57731273252903) (lf 126455112319016)) (node (lf 12282159239) (lf 1153027620231151792) (lf 16040927409) (lf 139652204838996)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 17248821441) (lf 6641602578041397330052)) (node (lf 3288719399) (lf 6510321749) (lf 3342691) (lf 3288719399))) (node (node (lf 1122439) (lf 4094074925) (lf 1908841) (lf 15772057652)) (node (lf 2214813717) (lf 11953940561512599404548) (lf 811059) (lf 126459138850916)) (node (lf 100616656707719) (lf 53331750395921) (lf 3211543) (lf 100616656707719)) (node (lf 26941189333009) (lf 69825498701903) (lf 92368640737296) (lf 26941189333009))) (node (node (lf 1204243) (lf 11732696719070832541742) (lf 2040041) (lf 12885450816)) (node (lf 6509830161) (lf 14430036103) (lf 8523833403) (lf 17047576702)) (node (lf 792726454291169416) (lf 1744981) (lf 3244331) (lf 792726454291169416)) (node (lf 106114751733905) (lf 140202699579599) (lf 12214255651) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3a280c48f0a01 0xe42383c2f107b6 0xa3c0d0470986ee 0x13642894285850a) (w 0x1c3623b830c8e17 0x1c3e22684df0465 0x65413d8145045d 0x15342b4857f0262)) (q (w 0x1c2a1854b0a8a 0x1c4e26d82308e23 0x8c238ac4e10721 0xddc1c247178412) (w 0x1c6e05e839c8e33 0x1c7605980b90031 0x1c7e1f682f90735 0x1c8633184990cb1))) (q (q (w 0x13ac391c4f10e01 0x1b6c08586928e4b 0x1ca608480d68e4f 0xa0e141828d0341) (w 0x1122146c10701ad 0xddc1c7472b8846 0x1cbe2ea85ac8e5b 0x13ea398c371082d)) (q (w 0xa7411d4733890a 0x1cde17e839e8e6b 0xe8239cc3f10739 0x118436843a185fe) (w 0x1cf62af80ae8e77 0x2c239fc47f09f5 0x7dc0d047418abe 0x1d1610082c68e87)))) (q (q (q (w 0x8723a3c3710841 0x139433147498412 0x140a3a6c4eb0e97 0x154c2b2474f8932) (w 0x159627786528aa7 0xc7c2c185bb0b61 0x13943304751832a 0xbfc00c475389e2)) (q (w 0x41c14882c48eab 0x6542ab85848eaf 0x1d6617f839e8b0b 0x1c6a3adc4df0865) (w 0x173c2b0471b8806 0xc3c19f83108ac3 0x159e2ab8566867f 0x623aec1af0341))) (q (q (w 0x682353c6250d4e 0x444326475f852a 0xb4c3aa47618cae 0x1ac408886828eab) (w 0x47408f81848ec7 0x1d9e24a85028ecb 0xe823b4c377070d 0x13f428943a187d2)) (q (w 0x3ce04580f28ed7 0x6523b6c3cf082d 0xfdc20f45838b06 0x58c0c3476f8212) (w 0xd6425d477188ee 0x1dd60b0823c8ee7 0xd5c1d88343065d 0x6221a1c41f0842))))) (q (q (q (q (w 0x804162477783f2 0x127c0fc84d48ef3 0x1df638583908ef7 0x2f4308869b0e39) (w 0x47c11e86008e3b 0x120c10081868eff 0x1e0e12d821a8f03 0x82410d47858412)) (q (w 0x1e2603680d08f0f 0x8ba3c5c06d01ad 0xdb4189478d84ea 0x86a170c2e10f1f) (w 0x9b4117479189c2 0x1e561ee838e8f27 0x1e5e18f872f0b8d 0x152a3ccc25b056d))) (q (q (w 0x1c2bf879b8b9e 0x1c3cd85ae8f3b 0x940b8479b863e 0x151c2a4873c8f3f) (w 0x82410c4549800e 0x1e8e2e785ae8f43 0x10523d2c3770f29 0x1940c447a78206)) (q (w 0x1ea6104822e80cb 0x15523d5c1290865 0x4a40b745558aae 0x1eb613a87a88aaf) (w 0xefc3d7c0990709 0x1ece26d822e8f63 0x14623dac1430f19 0x128419747b78806)))) (q (q (q (w 0xb4c26984cd06a6 0x134c0d984ca8f73 0x1eee14e851a8367 0x128e26581b30945) (w 0x10523dec3fb0739 0x152c00347bf86b6 0x13841c2454b8a9a 0x74c0e682be8a9b)) (q (w 0x15362a6821c857f 0x133a3e0c2890475 0x5740d047bf8f7e 0x1f1613685108f87) (w 0x86a3cec79d0329 0x15fc0ca47c789b6 0x1f2626f822e8aff 0x6822d7c5af063d))) (q (q (w 0x14c438247cb84c2 0x136c28947cd8a52 0x15142a180068f9f 0x15161df83848a87) (w 0x10423e8c3bf0e31 0xa7429047d3877e 0x14823ebc3d50fab 0xddc1c947d987fa)) (q (w 0x1f7610482328fb7 0x14821cac3dd0729 0x2643e847df852e 0x1f8e05d80ce8fc3) (w 0x1af436687a50f99 0xbbc17e84fb09ca 0x13ea3d2c45109d2 0x41406b445188a2)))))) (q (q (q (q (q (w 0x1f9e04c821a8fcb 0x16e23f4c1e9056d 0xf9e1f3831f0e5e 0x36203bc1d500ed) (w 0x2ec39a472f80e2 0x1fb608084108fd7 0x1b723e5c2650f95 0x14a422887a50a72)) (q (w 0x2ec11d445188a2 0x87426f84308fdf 0x1fce0f982c48fe3 0x1fd613386fb0f95) (w 0x6823fbc3f70a39 0x7ec16347f983f6 0x12c026823c8ff7 0x129c25487508ffb))) (q (q (w 0x200626e844c8fff 0x13ea401c3710625 0x74c0b3480588da 0xe7c11e823b0ffa) (w 0x14e427d48078186 0x1fee13287fa9013 0xf3c405c36b0841 0xb1c0fd8282901b)) (q (w 0xda420f480f8582 0x1dfe061877e9023 0x2fc0b34807900e 0x8e411d811f039a) (w 0x35c01380d29027 0x205629c8804804f 0x1fe240bc0a90475 0xb041638281050e)))) (q (q (q (w 0x200640083928ff3 0x1d7240cc28b0471 0xa143f9475d839e 0x207625785189037) (w 0x116a2aac555000d 0xa6c3af481f88d2 0x1d7e211844a8537 0x3da410c3ef0739)) (q (w 0x75614c823703aa 0x8ea411c1cd046d 0x108c22648258536 0xdc42378310904f) (w 0x42c14182c49053 0x1dfe113877e9057 0x6823f9c2870fe5 0x9aa416c26904c6))) (q (q (w 0x146a0cdc1970336 0xb120e8c82d03a2 0x20a2135c2871046 0x1e8c2cd48238602) (w 0x14722cdc2df063e 0x1da3d1c1a1052e 0x124c25d4045808a 0xc16169830480ef)) (q (w 0x592176c2d105d9 0x47c0b44165823e 0x59e08f816682d3 0x50209fc11d027d) (w 0x124c3b94141823a 0x1d7608e875c8977 0x125a3b9c5390e7d 0x45c0a944978912))))) (q (q (q (q (w 0x55e08b815682a7 0x84a0aac11702a9 0xb2416f42138232 0xbd616582f485bf) (w 0x12b217bc2cb05ed 0xb2416e44ad8916 0x12ae24584aa85bb 0x4c2212c48d0849)) (q (w 0x4540994131822a 0x1dc603087708267 0x1ee21a1c2d10685 0xaec0e847b98332) (w 0xaee24587fe83a3 0x1c423ffc227100d 0x15440034711822a 0x151e2a380068aa3))) (q (q (w 0x652003c54f000d 0x15f40ca454f8af6 0x6562c081948af7 0x84a2bec58b0425) (w 0x163c10945818b1a 0x162e2d5831e8427 0xc7a2c6c5ad063d 0x16cc18f458f8b62)) (q (w 0x16ae2df8424863f 0x1402212c5bd0849 0x176c28045ad8bae 0x16ce2ec85008b63) (w 0x1642280c5d10a01 0x174c2b845918ba6 0x16862e985a08ae3 0x162a2a7c5d30a9d)))) (q (q (q (w 0x174c280458b8ba6 0x151e2ea85468a03 0x16322bdc5d50af5 0x173c2b5458d8baa) (w 0x15d62e785748ad7 0x15f22d2c5cf0b49 0x1724003457d8b9e 0x6562e48194800f)) (q (w 0x169a2cec5bb0b39 0x16ec2a845a78b76 0x163e2dd858e8aa3 0x15e22b7c5970add) (w 0x165c2ad45798b2e 0x165e35280188ab7 0x62193c3270031 0x181c00c42d185a2))) (q (q (w 0xb4e16980188b77 0x62191c3230031 0x18d400c432b8656 0x16fe34f80188b7b) (w 0x622e4c6990031 0x1aac00c45cf8d02 0x174e34d80188ba3 0x622eac6690031)) (q (w 0x1a7400c45d78d42 0x176e32880188bb3 0xcba00cc5e50031 0x18241974017802e) (w 0x36006832e8bcb 0x1792009c013065d 0x18842cb432f8c42 0x44e08985ba8b2f))))))) (q (q (q (q (q (q (w 0x10922d5c11b0b55 0x17e42de411b8236 0x16ee30c85be884b 0x173a2dec60d0b91) (w 0x18a42e845bf8c0a 0x173e30885d28b93 0x175a2e8c6010ba9 0x18542ec45d38c3a)) (q (w 0x175e2fe85da8bab 0x74200cc5dd0031 0x4a43f841d18572 0x4a43ad82188573) (w 0x176e02f88228bb3 0x3400980170d4d 0xbac18945dd8dee 0xb422f2c47b06e2))) (q (q (w 0x116a300c0bf016a 0x6bc0a0460582c2 0x58c23b8771030a 0x182604c83868c0f) (w 0x18d61b884830621 0x12240d383390ea1 0xc3a328c4310866 0x2d405f860105a6)) (q (w 0x19a61b484168c03 0x61411c82950eb9 0xa560b08471030e 0x115a340c4af0a35) (w 0xa3c162469982c2 0x746160882d03a2 0xa3e1bd83790f35 0x1e7234dc1210865)))) (q (q (q (w 0xaf234ec147029a 0xf643b5469f84da 0x1a960a5875e8d43 0x1f02355c2110461) (w 0xedc1c1475b8196 0x1dae1ec84108ebb 0x55c0b74771876e 0x1f06201851c8f37)) (q (w 0x1fc614482910cf9 0x149c20182910a39 0x1dae1dc876a900f 0x3400980170b7d) (w 0x20be0a482329047 0xe12418c5270a39 0xa441614833876a 0x20de200839a906b))) (q (q (w 0x20e60e081c30a21 0x125a41dc0cb073d 0x1706244858b0b82 0x1ecc41c483d834e) (w 0x20d23d9c1c1037e 0x153c2c348358a5a 0x8c21b41ed83da 0xd8c2c585b48b0f)) (q (w 0x20fe17e83988b6b 0x167a420c1a7092d 0xb2401182dd0aaa 0x210e291851885bb) (w 0x148c422c29d0a39 0x21262468430908f 0x1132425c5230a39 0x704117484d89be))))) (q (q (q (q (w 0x45c08a8170909f 0x214e01e844c90a3 0x21560e181bf0ebd 0x215e28f84af0de1) (w 0x214a42cc4230861 0xa743e048538076 0x1c1242dc6950cce 0x12bc269485d8806)) (q (w 0x2186211842e90bf 0x10da2c3c12b0b0d 0x8fa21bc337067a 0x16142e248638196) (w 0x143a432c4891082 0x144a433c48f0916 0x21ae138886989fe 0x1a52436c4f10df1))) (q (q (w 0x1c12437c5230a6a 0x21be43786930a5a 0x11bc438c2fd08a9 0x214a43ac4af10e7) (w 0x148c3e048778846 0x104c1a5850e90f3 0x1224424487b87be 0xce01982d09093)) (q (w 0x3400b80130b75 0x21fe257852090fb 0x1fd613386290fe9 0x208a019c11d0065) (w 0x123421748238d1e 0x12d428c48818912 0x221600b82d29107 0x115a443c5cd0955)))) (q (q (q (w 0x160a444c46f095e 0xad2445c1dd03c6 0x4c2e7488d84ee 0x223e3648017001a) (w 0x224617f80cd073d 0x5c2449c2550561 0xa1428e48958286 0xa1428d48978a5a)) (q (w 0x225244cc52d03f6 0xd3c22648958242 0x52c21184630d4a 0x22760d384309137) (w 0x227e23782fd0621 0x22861b3836d0bb9 0x163a451c29f0a39 0x1452452c3df07b2))) (q (q (w 0xde43ae48a7894a 0x1cd606587348ebb 0x22a60fd81f30341 0x221617c82ff1109) (w 0x22ae19f82ed061d 0x116c22a81d702c9 0xc440158308915b 0x22be0a5816e8057)) (q (w 0x1482176c2ed0615 0x53c11748b18806 0x54411948b384e6 0x11542288456916b) (w 0x14ec27d44518a0a 0x4043e948b788fe 0x20461fa88109173 0x22ee03480a101b1)))))) (q (q (q (q (q (w 0xa24135882d0581 0xa2c0e848bd8176 0x22fe257889883a3 0x35239cc0bd0e71) (w 0x10ba460c23d0086 0xe72461c423092a 0x149c0e848c58186 0x22f629a88bc83a3)) (q (w 0x35a463c06301b1 0x16408288c98172 0x233605984249197 0xb0223cc47909f5) (w 0x18c2467c7fb050a 0x10406c48d18a6a 0x2f406948d381a6 0x235e296875691ab))) (q (q (w 0x23662a1859905bd 0x115a46dc34f05ed 0x1fba46ec4550f4a 0x1240b348df8532) (w 0x238e1b8841e91c3 0xe1216cc2d90711 0xe1a1d5c3a70756 0x8ca472c2c9059a)) (q (w 0xf7445c48e78296 0x193c04c88e491d3 0x1aa427784f10d2e 0x23ae1ba841c91cb) (w 0x1a42f248ed8a66 0x23be1b884188bcb 0x12dc478c2fb08a9 0x1a5c27786a8896f)))) (q (q (q (w 0x23d608082b091e7 0xe4a47bc20909c5 0x1dba47cc2cd0596 0x2643c148fb8a56) (w 0x34a47fc20911fb 0x8043ab4901820e 0x352482c52d1207 0xfdc28f490780e2)) (q (w 0x12d4202851e9213 0x243613a82ae9217 0xe7a487c1070581 0x34a488c39d06ae) (w 0x4143c449138222 0x41403580ce922b 0x245e13a82b080d7 0xad20f5c58903d5))) (q (q (w 0x14f427d458983d2 0x2466024839e8a7b 0x114623684af08a1 0xcfa48dc36f0025) (w 0xd6c206491d85fe 0x14dc088841a923f 0x248e04687849243 0xc2a464c05f1191)) (q (w 0x238a492c36b05c6 0x99c3a2492787de 0x6140f881689253 0xe84009492b8312) (w 0x1c418943a18e3e 0x24941d0492d8906 0xe8602f80c105fe 0x1062492c08d01a1))))) (q (q (q (q (w 0x9d4118492f87ea 0x22b448c845a9263 0x10e248cc47305fa 0x59422b49338242) (w 0x1f9e10487e6926b 0x35a49bc26d047d 0x24ee05f893980be 0x1d3a460c0bf1181)) (q (w 0x424069493d8a66 0x250603880d6927f 0xaba1f9c3f31105 0x6dc09f48838496) (w 0x250e12582b0836f 0x16f24a2c7150465 0x1ae4009800d002e 0x27405085bc928f))) (q (q (w 0x9bc040879c9293 0x252e11788b30466 0x61a0f7c1ef0e85 0xc7a0aec15d03e2) (w 0x11723a1c33d074e 0x9ec3a8445d895e 0x26c2aa494d84f2 0xd9448d494f8126)) (q (w 0x254605d82369237 0x942a44953808a 0x86c1108209041a 0x20bc09845498702) (w 0x15fc2a8856b015a 0xfc1c949558b06 0xbda4abc0ad0466 0xf743be49598692)))) (q (q (q (w 0x32c11e477d84ea 0x2576278862692b7 0x207a4afc4950861 0x2f439b481f85fa) (w 0x258e02880d692c3 0x206c3e54965820e 0x8623e5c8cf0ff6 0x464088860304b6)) (q (w 0x1d1c4ae85fb022a 0xed43d746038a66 0x1d9a40dc95d0bf6 0x206c301476784a2) (w 0x33a301c3770c4e 0x46410e481b80e2 0x233e4ae85fb022a 0xddc30187b10c25))) (q (q (w 0x106a301c95d0bf6 0x182a309c10907ee 0x180e313860309de 0x21ec1a484d90f29) (w 0x21ee1ad84128c17 0xc3a313c4e50c4d 0x1cda4b3c2eb00d2 0x30439b4969816e)) (q (w 0x259c4b4811312d7 0x44e301860f05fa 0x2a406182330bfd 0x180c3078119022e) (w 0x119c0898616822f 0x34a089c6270c46 0xdd420f45ff811a 0x45c4834603821e)))))))) (q (q (q (q (q (q (q (w 0x186a307c8cf011a 0x188c22f84650226 0x44e30785f70c4e 0x2144028811701a9) (w 0x183c2fb821d011a 0x4544ae85fb0232 0xb3c08d41138226 0x45e16785aa822b)) (q (w 0x252208cc5230d01 0x1184413411b814a 0x16ae230875e859f 0x5722fbc46110ed) (w 0x12243a1415d88e2 0x183e23088588bf7 0x1f2a303c0090c0d 0x118c35246178a5a))) (q (q (w 0x18603086068c37 0x181e18780311155 0x188e23284670dbd 0xc7a313c1290e91) (w 0x1eaa352c3b7077a 0x1e723a1c4610846 0x704120808110a6 0x8cc0b7821d0432)) (q (w 0x44c0a582090f52 0x5bc0d282188f3b 0x1e760a582090f3a 0x8243ce801b0439) (w 0x118c3cec17111ca 0x1eae09484230296 0x8723e5c61b0916 0x44c46c4851825e)))) (q (q (q (w 0x23662928518919f 0x1cfa475c52b11d5 0x90c11749498a62 0x1f2422542438482) (w 0x21f6371887c8f93 0x1c12301c3ef0c05 0x6124aec67b0fd6 0xc3a4b3c05d02be)) (q (w 0x119c324496d88de 0x3c00480a692df 0x16342dc83e492e3 0x3e606e80f887cb) (w 0x84605582110465 0x4ca2dcc1a30265 0x28446349738ad2 0x2dc04e80d2918f))) (q (q (w 0x25de25c852092eb 0x4c00680170031 0xfbc1d140198bde 0x1fde14887f692f3) (w 0x8c4117803b0161 0x2402d82ec8163 0x13f41f0850e85db 0x25f6389851092f7)) (q (w 0x10624bfc5a905ed 0xf8c3a848339066 0x21124c0c11307c2 0xcd420849838a4a) (w 0x44c15d43358826 0x1a76089869c8577 0x150a328c1130ca1 0x44c00345438226))))) (q (q (q (q (w 0x151e0898546800f 0x1552147c113051d 0x44c2a545558226 0x154608985508a97) (w 0x16122c1c1130b05 0x44c2bf45858226 0x153e089854e8aff 0x6522bdc1130af5)) (q (w 0x44c3a841958226 0x222e089888a8ea3 0xb720f6c11303d9 0x44c43242dd8226) (w 0x252e089894a90cb 0x15224a6c1131299 0x44c4a745498226 0x44e0898954929f))) (q (q (w 0x255602e815f030d 0x26162a8857702a9 0x261e33884610ce5 0x1d424c4c5510b05) (w 0xcd40f3c5b503ce 0x6bc267498b8826 0x150c2ac41b98372 0x4c42a8856c8ab3)) (q (w 0x263e1f18514931b 0x17524c8c3dd0a29 0x1b5c00b800d0026 0x12741b684ca9327) (w 0x265e2aa831e932b 0xac415b826f1115 0x266e24c84d49333 0x4a410e499d86e2)))) (q (q (q (w 0x61c0148180933f 0x1f0e08f87c28053 0x86239ec5470e79 0xc0c22d49a1825a) (w 0xf5c2d7416382c6 0x70c25549a387b6 0x269614486768387 0x119c4d3c2010c85)) (q (w 0x124c1b884ca9353 0xa2c37f49ab8922 0x26be27986e2935b 0x11a422b49a99352) (w 0x11524d9c6e31363 0x26d62498457009a 0x8040b249b788de 0x674249846f08ae))) (q (q (w 0x26de4d289b7044e 0x26e62d785a505ed 0x1bea4ddc14b045d 0x52c0b949bd89e2) (w 0x24e60608938937f 0x26944ddc2091375 0x26dc37689a704da 0x3624d2c9bd0cbe)) (q (w 0x165a044c0d70112 0x2fc2cb49a78172 0x1c5c33b49b7816a 0x270e05689969383) (w 0x264c07f83bf0829 0x1ae419683250652 0x132c1ad89ab09e6 0x81400c84910926)))))) (q (q (q (q (q (w 0x11ec192832d0652 0x22be45786768033 0x644d5c5350df5 0x271611c86768033) (w 0x165a4e3c4ed0df5 0x272604480d70182 0x165a00cc0190dc5 0x52c2ab49cb813e)) (q (w 0x8ec4708238939b 0x22445d89a691c3 0x26fc028810701ae 0x19dc00c81db08c6) (w 0x26940ce88e10c86 0x50c4a848e18876 0x118c4d281db02de 0x197c32180190252))) (q (q (w 0x197c09488af11c2 0x6423181db11c2 0x25fa00cc2010c86 0x23744c948af8aaa) (w 0x50c22b453d8a7a 0x1bb4249845691c3 0x2d411d497f8032 0x26d42cb8165134f)) (q (w 0x4a4371843905d6 0x25fc0a1816f0242 0x2694248819d03b6 0x6437682010c86) (w 0x59440b87da85d7 0x115c22a89b505de 0x1b2417589a90d72 0x26940ce820110e2)))) (q (q (q (w 0x64376853d0dee 0x124c1928329065a 0x14f604986b885d7 0x6600c846f0dd9) (w 0xbaa40bc9b70475 0x2ac1c840198032 0x12c02380f885d7 0x27c0694047801e)) (q (w 0x269627b865e92ff 0x644d4c9bd0cbd 0x14e41ba84ca8033 0x124424988dd0dae) (w 0x273e27b86b8936f 0x14cc37d49d186ee 0x12444e9c3750996 0x66400c82070926))) (q (q (w 0x124c3eb49d5833a 0x27464e8865e8faf 0x11a4ebc49308a9 0x6740cf82a1065a) (w 0xc404582d2808f 0xe5405480f5122a 0xdcc082806d0626 0x18841c58407008e)) (q (w 0x275436b832d0652 0x275c1778199040e 0x6740cf82a10dfe 0xc0c49a40478032) (w 0x67424980470d92 0x2ec3f2404793ae 0x640cc820700da 0x2742023c047033a))))) (q (q (q (q (w 0x1b8c233816f0252 0xe3c1bb86b909e6 0xbbc4db86f70fae 0xc0e24984570286) (w 0x59418182fd0d91 0x275c0238457136a 0x81c32181db0926 0x11bc0ce80190332)) (q (w 0x17ba181c471008f 0x1a621cac1030406 0x40415a46218926 0x188433b82750faf) (w 0x1b5c0ed83030dfe 0x1f9602380190d1e 0x1f5a49ac7cf045d 0x1b5c3f2852104da))) (q (q (w 0x6434781db0926 0x124c46c86fa8fcb 0x22c06e47e58fca 0x3ec054822501ea) (w 0x243415a823504a2 0x1f9437f82a104ea 0x67c0ce814302ee 0x89c02381db065a)) (q (w 0x124c22b80190d1e 0x37612d82ae8117 0x3d600c868f03b6 0x9b413a85210dfd) (w 0x3d432f42a18926 0x6434782a10116 0x1882045c04708e2 0x11c045867708e2)))) (q (q (q (w 0x124c18184588117 0x3d40bd845481eb 0x272a07ac0470926 0x2a435c80d50146) (w 0xbbc1ea89450e5a 0xc040a181790d92 0x188433b808b05fa 0x115c02380f508de)) (q (w 0x1ca2023c49308de 0x3d6038808b8176 0xad410180fd0bdd 0x6434781db04ea) (w 0x138c1d685ac8543 0x5442a5837d0722 0x15fc21186a30466 0x252a0cac487032a))) (q (q (w 0x4bc0ca80ad045a 0x86410d826f025a 0x76c3518487055e 0x11c37682091166) (w 0x1a3a097c0190d1e 0x17020cac01904b6 0x22c437f43018d46 0x254433b830384ea)) (q (w 0x654157826d0926 0xeb600c868f03b6 0x6434782751389 0x14ac28d45ad84da) (w 0x124c13685ad0dfe 0x6434781db01ba 0x188604d885081bb 0x1a3c0ed83950569))))))) (q (q (q (q (q (q (w 0x37606e86d70032 0x16b40ca812f1389 0xeb436480dd04da 0xada06ec9c70dc6) (w 0x13d4371412f8202 0x16b61c68234875b 0x3744d447e5859e 0x124c136830281bb)) (q (w 0x6a40d684308607 0x252e23089ae9163 0x1bea4d7c29d12a1 0x14c427d49b589ca) (w 0x271605d823c936f 0xc424e5c4631399 0x13ac32f49cd80da 0x1bb40ed86e31396))) (q (q (w 0x272e2738643008e 0x3744e589c50ced 0x52c426878c9397 0x27462aa85a8909b) (w 0x1b5a4eac06d0619 0x81c248849313a6 0x6406e819d0332 0xb3c1be869c93a7)) (q (w 0x275e35184870f2a 0x2a4064877d0ced 0x13e02d8075009e 0x152c3af84a90afd) (w 0xbcc2cb807f0d3a 0x4ac4eb82ef009e 0x1b8c2118433024a 0x1a8c24384f305d2)))) (q (q (q (w 0x21ac0ce8199040e 0x1bb4321846507ba 0x272c37b80dd008e 0xb5400c868f13a6) (w 0x13c47486b8809f 0x13e00c868f13a6 0x664103837313a9 0x13c00c80dd033a)) (q (w 0x9b407c404f8d92 0x1e5400780750e16 0x13c17783050096 0x67c364840707ba) (w 0x664103832d0652 0x11c06e8505033a 0x12e4e984090032 0x76c08089370569))) (q (q (w 0x19dc06580190d1e 0x1bb43218465109a 0x1a3c4e586f7008e 0x12c00c80dd13a6) (w 0x12c17789cc8097 0x6740cc820706e6 0x1d02025c01901ba 0x49c0ba404f8a8e)) (q (w 0xdd429584ca80b7 0x1f5a03ac4910926 0x6434781db0606 0x3e62ac80568193) (w 0x3e417980ad1001 0x1a8c06486c90422 0x7402386ed00f2 0x3264d7867680f3))))) (q (q (q (q (w 0x76c0b7817300f2 0x11c376864308ca 0x12c37f80750dae 0x6740cc80dd040e) (w 0x52c06440758032 0x190c02386ed00ea 0x12e06e804b0dfe 0x12c03ac9b50ded)) (q (w 0x26fc03c816e8097 0x146c14e86770296 0x124c0cc816b040e 0x1bb400c81db033a) (w 0x1e6025845f008e 0x131c03c80dd0c85 0x15ac2bf40798096 0x67e263804a8193))) (q (q (w 0xe14263c0a91249 0x1dba265c3770e12 0x1b5c0cf804b0992 0xa8437f407980f2) (w 0xbbc426419f80f2 0x11c376804b08be 0x190c34780790dfe 0xa860cf83a30032)) (q (w 0x52c15083d51269 0x11c376819f0c86 0x1a3c03c86ff04ea 0x19da0cfc0bd0032) (w 0x1cf20cfc19f12b6 0x16b449a42a18126 0x13260a58275109a 0x190a2acc47b0dc5)))) (q (q (q (w 0x271433b80dd0992 0x11c376804b08be 0x1e437f80190d1e 0x1562025c19f0d92) (w 0x59a03cc2190252 0x269206ec04302f2 0xb5417386e30e86 0x81c1b980dd0616)) (q (w 0x6740b3804d0332 0x1bb432180190096 0xbbc31a4179808e 0x67406e8143059e) (w 0x1b8c02386ed0096 0x17320cfc17909e6 0x22c40e484ad0b0a 0x40c15b82b50482))) (q (q (w 0x108c0ed84870bde 0x1b5c167875f069e 0x252c00c868f033e 0x11c37684f30dc6) (w 0x5e4101804b0286 0xe9c19e85c0833f 0x10bc20a84130356 0xc4416a835b0866)) (q (w 0x3743518103061e 0xbbc2538423033a 0x1d7c10185ef059e 0x5ec4a580190d1e) (w 0x13cc371804b0286 0x5e402386ed033e 0x67c31a86d6833f 0x13cc37182cf05de)))))) (q (q (q (q (q (w 0x12c06e814302f2 0x5e602386ed033a 0x18d410382ed02cd 0x66421382cf05de) (w 0x50c3768019064a 0x674023804b01ba 0x197a0ccc37102f2 0x13741d683870132)) (q (w 0xc4416a82ef089a 0x664371847b1006 0x12c06e814306e2 0x1ae402386ed033a) (w 0x271c371419982f2 0x11c376819908c2 0xe5415b41998dae 0x1a3c0cc81db032a))) (q (q (w 0x76c2ab86430032 0x1b8c230804b0286 0x65602386ed138e 0x5e40ce80dd0c0d) (w 0x271c37182cf05de 0x5ec0a180470dda 0x5dc0ca865f044a 0x94409741778096)) (q (w 0x1a3c0cc81db02ee 0x40434741778032 0x1434208417b8032 0x16142e686a5095a) (w 0xadc15a81c90482 0x190c0b7812502f6 0x76c351848702ee 0x1d7c1a781790d72)))) (q (q (q (w 0x1a3c0cc8461059e 0x1bb44e386e30032 0x1d40258143008e 0x11e09482188033) (w 0x231c2cb80591391 0xb12025c10d12ea 0x50c2d540598512 0xf7c253850e80eb)) (q (w 0x5e62fb855082ef 0x5ee09281e302e9 0x65609582db0865 0x6660a682f3059d) (w 0x67e2bf81490a95 0x1eea0d5c2510a05 0x15ca103c6ff0926 0x160a173c1550af6))) (q (q (w 0x3da138c27704e2 0x1e5c0e14045808a 0xbb62fb87da8387 0x124c299837109a1) (w 0x1b5c37d80190922 0xcf607482b0864b 0x1d5a1cac34f063d 0x1c431a43ad8a5e)) (q (w 0x104c08185ee8867 0x1566192835b06e6 0x8c07c456b899e 0x8641108175041a) (w 0x1a8c08182a70552 0x78c4324585864a 0x9dc2c2825b056e 0x183c19c819910d6))))) (q (q (q (q (w 0x11ec37187430252 0x1564267846f0dda 0x1244249801907ba 0x16164da86f7064a) (w 0x1c1c10c82590601 0x161438587cf0d42 0x4a43a1860f0672 0x11bc23d86ed0dc6)) (q (w 0x12442498559099e 0xf744da86f70032 0x26f432f86ff064a 0x7a43cc43018c86) (w 0x156626b844a8673 0x124424984830ad5 0xc941ee856b8032 0x1fba180c6ff0602))) (q (q (w 0x13cc29e45858512 0x4a409186e30226 0x121c3c382190042 0x9e429ec2090d46) (w 0x26ac161459784f6 0x9b4083801904a2 0x197c2cb83010d1e 0x11622cbc6ff137a)) (q (w 0x1e5437682ef08de 0x1ea438589bb0286 0x124c2c286770b2e 0x197c19286ff07ba) (w 0x190c180868f137a 0x644d582c48b2f 0x1122d6c1070512 0x8cc1b9826d0152)))) (q (q (q (w 0x120c0a184cf0f52 0xca424980710f02 0x82408380190922 0x102420385ad0cee) (w 0xc941c5832d0652 0x1a3c2cb89bd0cbe 0x148c37d40458602 0x81e0228505040e)) (q (w 0xc92180c1010829 0x404192432991ea 0x101e00c88d6865b 0xabc13782730a79) (w 0x14f64d482070cee 0x25142cbc0ad0a95 0x9bc2bf45ad8422 0x7740b685ad0f52))) (q (q (w 0x86429e81270246 0x19dc10486a3090e 0x1a3c12d89a9040e 0x1e2243c9a90c86) (w 0x14b441a84cd04a2 0x642488493020e 0x19dc4d486430412 0x1bea03cc045040e)) (q (w 0x121c1ea82079086 0x15ac022849300f2 0x1e4203868e80f3 0x124c1034079808a) (w 0x11603c83d5008a 0x30c11d826d0651 0x35203cc0450d92 0x1e434742078146))))))))) (q (q (q (q (q (q (q (q (w 0x1b24181832880f3 0x1a3c03c8677008a 0x1ea40b6821880f3 0x158a181c209055e) (w 0x84194c0b1000e 0x1ea410c803b0102 0x101e10487870e2e 0x1b24243c0c30475)) (q (w 0x3fc192453d808a 0x15ae4d584d08ac7 0x124c2b1841306b6 0x158e19280190922) (w 0x17bc08687f50579 0x67600c819d0ac6 0xc943c480ff0bdd 0x15aa2b1c08d01f6))) (q (q (w 0xd6c00c84910926 0x2f419285630826 0x19dc0ce865f0f0e 0x1b2403c826d0a7a) (w 0x234483419d808a 0x1b8c17782ce8ac7 0x26d437b847d073e 0x15ae07f87d288fb)) (q (w 0x17bc48080a50d72 0x11436483250096 0x11436480bd00f2 0xc9407d87d28097) (w 0x1bb409489b28b5b 0x1ea44dd82190286 0x1b8a2e0c4930412 0x1f3c10c812909da)))) (q (q (q (w 0x14f414586ff0df6 0x67403c85c10cee 0x14f6025865f0c86 0x17063e789ad0475) (w 0x1bb4033847d0311 0x8dc0a18161102e 0x87c09082890032 0x19da10fc5c10ac6)) (q (w 0x1b24351821f080e 0x12c32f819d008a 0x270203cc0790a7a 0x1b2403c80a90186) (w 0x12c32f819d008a 0x1ae419687d28097 0xc9203cc325014a 0x1e242f740a58fa6))) (q (q (w 0x67619280fb0206 0x1e40ce80a5139d 0x11436480bd0cbe 0x1e412d804a80f3) (w 0x26ac16340798d1e 0x12c12880190b5a 0x108c3ce404b80f2 0x13bc37d40798252)) (q (w 0x12e02580a58d72 0x1b2402583d50739 0x40c2c4404b808a 0x23f427087b0833b) (w 0x9b40a187a8843f 0x1b2405e804a865b 0xefc3df4045808a 0x6424884930202))))) (q (q (q (q (w 0x12e192804508be 0x124424989ab0999 0x1a3c022845f0032 0x5ca00cc0a50096) (w 0x11617b8039007e 0x12e15b825d04e1 0x29600d812b02e9 0xaba095c3f71305)) (q (w 0x2562073c2b501ce 0x149428e432593a2 0x64c2c084e2880f 0xd3c2564193891e) (w 0x183c0b6875f059e 0x21542e285cd1082 0xbb617982ec88fb 0x23aa179c959071d))) (q (q (w 0xa7408c449187ee 0x14f616b83828927 0x186c108848b132d 0x91c10945818296) (w 0x5d40df81568427 0xfc0b8424782e2 0x170614888308b5b 0x4cc0b9818b02ad)) (q (w 0xab22f7c2470b72 0x6340c581a904fe 0x105213fc5b90266 0x52445745f78666) (w 0x23e413a84c9046a 0x190e1bb8393069a 0x52c4df85b902e1 0x197e2a888af0ada)))) (q (q (q (w 0x16e60b885b902e5 0x233a13ec1c904f9 0x12c15a4677803e 0x1a3e435888b0097) (w 0x198c32b812b0cc9 0x96c11046a18c96 0x125a35cc1290d47 0x1d420d6c221035a)) (q (w 0x23b42f046c985e2 0x96409682208daf 0x14541d483948dc7 0xe562a882710a26) (w 0x15c157817b04e1 0x222c34780fd01d6 0x239418f858f0ab6 0x24ec2df40eb90d6))) (q (q (w 0x2ac33381091176 0x9b44c7407f80fe 0xe3c1a786670476 0x22740b746ed86ee) (w 0x8b413d8583024a 0x143c4c784d709fe 0x155418f834f0dda 0x2394343807f0aa2)) (q (w 0xddc1c7803d0152 0x4940b746ed85b6 0x1bee29987468def 0x1bfe11d81090cf6) (w 0x9d437f823b0cdd 0x3ac1a7898f04da 0xcdc1da80a90dda 0x1c241bb838f007a)))))) (q (q (q (q (q (w 0x42437d40eb85b6 0x3ac32b86630ddb 0xe1c1c283b50776 0x5b43af40eb86ee) (w 0x1bfe41e84ad0c1e 0x1d0633787eb0db9 0x1d0e23783710611 0x1462309c5250c25)) (q (w 0x23ba3b7c4af07ee 0x1e5e084877d87ee 0xed4376879d8e0a 0x1eee1bb80eb070a) (w 0x1eec3dfc4f10db5 0x20063a1865a8f77 0x1a8240bc2ef05e2 0x205c18f85550156))) (q (q (w 0xb5447287bb0cae 0x1c241c7803d066e 0xe1c07583bb05b6 0x1bca075c377070a) (w 0x83c2c147bb8e86 0x186c27181250952 0x172240bc4230c1e 0x34c06b809d00be)) (q (w 0x20c608884f11176 0x20d638480a90f7e 0x195c33187610df5 0x3ac1518835107b) (w 0x3ae1bb8385076a 0x1c0c98581115d 0xc7424684e3010a 0xb6c075848f0636)))) (q (q (q (w 0xe141c3833711ca 0x1c241bb838f007a 0xbdc22084e2800f 0x3ae18c83a912f6) (w 0x1a3c2f780fd00ad 0x156c075859b05e2 0x16742b885a10ade 0xb7c04285990b3e)) (q (w 0xf419b88e5119e 0x1fc4674193871e 0x1fe01e83370c9a 0x239446780ab0325) (w 0x64e1c7803d066e 0x64c03fc07f0d0d 0xddc1c7870911ca 0xc760a1823c8327))) (q (q (w 0x11ac347c8a708b1 0x199c116814b0d16 0xbbc0548689063a 0xc760a18377071e) (w 0x15f40ab80eb0d91 0x3ae2bd85730afe 0x9d426488db0a29 0x78c44585a701d6)) (q (w 0x5c40df831d10d6 0xc00f802502ea 0xf419b88e50326 0x3ae3848377071e) (w 0x11142dc80510e51 0xbc42cd83a909c6 0xb7c2cf856f06ee 0x63c3cd4157866e))))) (q (q (q (q (w 0x7a407e850104fe 0x45418c805709c6 0xddc0ab82f70bde 0x2ac2ce80850152) (w 0x1644472803d119e 0x15bc2cc85a10ae2 0xcdc16f859f0ab6 0x239446780ab0e82)) (q (w 0x239403f803d066e 0x198c276865880af 0x16bc2b080ae80ff 0x154c057415791ca) (w 0xbc41238577031f 0x55e01e83bb02ae 0xbdc27185a70229 0x1eea0c9c3190752))) (q (q (w 0x11ac22e427f8f2e 0x9fc36886dd0da6 0x5c40a181570296 0x15c001801f004a) (w 0xcdc16a83b50e12 0x3ac1bb838f05de 0x3ae099816e80af 0x19dc0a5879f119d)) (q (w 0xe1402b838682af 0x16e202bc00706ee 0x167c271856f088a 0x166c16f80850752) (w 0x9fe01e8337119e 0x99c3fa826b0cf5 0x9ae088853f058e 0x1b6c13385350e9d)))) (q (q (q (w 0x76c41e826b0da2 0x9fc135c02502ea 0xa8c38483b50152 0x9fe1bb838f05e2) (w 0xea4271844112f5 0x7c33b859b010a 0xf419b82f104fe 0x9fe3848377071e)) (q (w 0x167c2b8856f0bdd 0xa8c13582df0b32 0xf419b83b50152 0xe3c054827f12ca) (w 0x263a135c70906ee 0x8ac0c989b9069e 0x233c0128171045a 0xf405581570cee))) (q (q (w 0xddc1c7826b066e 0x13c435041578e12 0x14dc163419392ba 0xeb4382426b84ce) (w 0x1efc135c11104d6 0x19941fb892084ff 0x9fe13f86570cc6 0x233c012817503b6)) (q (w 0x55c0c980ab0cee 0xf419b83b511ca 0x15c3848377071e 0x1c1bb8385070e) (w 0x1b8427686f880af 0x1e003805702af 0x1d4202bc5550729 0x15fa18cc2f1028e))))))) (q (q (q (q (q (q (w 0x172c37f431d8dee 0xe560ee858f1372 0xeb62d982451105 0x8bc26b816d0861) (w 0xaa4155820f049a 0x91427142a99116 0x8ac2148583055e 0x5cc0ba8145045a)) (q (w 0x5ee0bd84970552 0x166c2b38003015d 0xedc19b88e50d4a 0xe141df80068553) (w 0xf0c4cb400786ee 0x1bea220c0970776 0x154e084846b876a 0x25c39e455b8d0e))) (q (q (w 0x6c01081748ac3 0x14541a784408adf 0xf404088e504ea 0x219c3848377071e) (w 0x156e2ad86928ae3 0x2042b7818f1115 0x15c40c7c73d007a 0x23942ad886710d6)) (q (w 0xe3c01e80070102 0x1a1a2adc70906ee 0x4241fb852b0836 0xed41fbc6870d2a) (w 0x20447285608b23 0x1c241bb838f007a 0x17cc08484908ac3 0x123427144918db6)))) (q (q (q (w 0x11bc22e459f891e 0xed437686dc88bb 0x4241da877c8b43 0x49417881168bdf) (w 0x5bc27184410afe 0x8a411685b30b3e 0xddc156826f04e6 0x15541dd80ef01d2)) (q (w 0x20404b85510a96 0x1b544cc4117807a 0x3bc07485a10bde 0xf404080970aa2) (w 0x23943848377071e 0x8a424887048453 0x16442b0811703d2 0xed400388e50ab6))) (q (q (w 0x8a61bb838f0e12 0x2a427889130db5 0x1c04687090452 0xf439e42ad842a) (w 0x23942adc38f0923 0x168637686868b3f 0x39a265c0510995 0x219c43582751116)) (q (w 0xc7c27e88168bdf 0x5c416b842d115e 0x15b42aa83830b72 0x52c45745b98aa2) (w 0x132c41183470b72 0x168408483cf078e 0x167c2f7868d0d0e 0xe0c01180810aa2))))) (q (q (q (q (w 0xe3c01e88e5055a 0x854003870906ee 0x1c241bb855a868f 0x17bc34944cb91ca) (w 0x8c2a883470996 0x1c04082ad0706 0xe3c01e88e5042a 0x15fa156c70906ee)) (q (w 0x2a448941df83be 0xab427886db0e12 0xab610a8007011a 0xd1e09182590441) (w 0x8840ba82a50f9d 0x156e00f8025043a 0x2394150c09b0541 0xcdc2ad80568b3f))) (q (q (w 0x63a02bc387068e 0x21ac040803d11ca 0xd3c01188ae831f 0x13242b885150706) (w 0x1934040818f04ea 0xab447280070cba 0x1c241bb838f007a 0x48c0d28220831f)) (q (w 0xd3c27e831e834b 0x1cf2264c5150a26 0x156e01e84fd91ca 0x94447e893d0d11) (w 0x83410e821b0252 0xddc1c283b50996 0x168609488ce8ae3 0xe3c01e80ab0e92)))) (q (q (q (w 0xe141c383370e12 0x83447e45b986ee 0x16e42b8868700ae 0x1c241c7803d11ca) (w 0x15c61bb838510ce 0x1a1c34482511279 0x49c16d80570442 0xe1c1da85710006)) (q (w 0xe3c01e88e5070a 0x15c6433870906ee 0x63c2b88099031d 0x23405480d28ae3) (w 0x1c15187610e12 0xae22f7c2ad0ae2 0x16e20d6c129035a 0x1fe22dcc749024e))) (q (q (w 0x24f400c86710c32 0xb02350c5370222 0x94435046c98512 0x87410d81290d43) (w 0xe141da84cb041a 0x1a8411046f786ee 0xe1c37b812705b6 0x16e41bb8385076a)) (q (w 0x186445e46a191ca 0x3e237bc0190ce2 0x1cf60ba86ff80fa 0x1c4610481230e21) (w 0x17bc2b880990d41 0x185408388bc8d43 0x23942dc80190cde 0x1c4609487108e83)))))) (q (q (q (q (q (w 0x17bc35080990e81 0x4442ff45718ae2 0xab40038657031e 0x1a4a0c7c7090152) (w 0x49c265820d11fa 0x83402b8692855b 0x239443382ad043a 0xe14384838f007a)) (q (w 0x258c0b9405786ee 0xaf411b81db0286 0xa8c33d87270512 0x2a4106821b04a2) (w 0xc6202bc0570e12 0x15fc2ba82470776 0x82c0d2c1bf034a 0x7c10e817102ea))) (q (q (w 0x1c241c7803d024e 0xddc1c28387066e 0x6fc02b84ca837f 0x239415086f911ca) (w 0x1c241bb838f007a 0x15c04c85b880af 0x15e4728571031e 0x3fc1a4833306c5)) (q (w 0x1f4c2db8383081a 0xf44728555077e 0x1c240408377071e 0x14541a781c2831f) (w 0x1d74116814b077a 0x842b781710706 0x15840c7801b0046 0xe3c38488e5000e)))) (q (q (q (w 0x6e02b886706ee 0x63e27f82410a25 0x15c1bb87b10035 0x11a425784548037) (w 0x1b4409586e880af 0x49c2d041bf8ce2 0x125a0e1c33711ca 0x171446782b91162)) (q (w 0xe141c383370aaa 0x1c241bb838f007a 0x91e10e84df0442 0x7c0b881a502e9) (w 0x70c10e820b048e 0xe141c3833711ca 0x1c241bb838f007a 0x140408a84e2803f))) (q (q (w 0x166c2cc859d05e2 0x4a41dd825705be 0xc106821d0436 0xe1c19b88e5003e) (w 0x7e1bb838f070a 0x7c24482b902ad 0x77a00fc01b000e 0x1d0c34541a583ca)) (q (w 0x200432b41c38d0e 0x135c12641df85aa 0x91e37f817283cb 0x7a126c08109f9) (w 0x2394123401f8ac2 0xe1c19b88ce848f 0x9142d842a1870a 0x49c3a442458752))))) (q (q (q (q (w 0x189c15042ad8136 0x1cf215cc2ad06ee 0x26415c431991ca 0xae605680ab11ca) (w 0x1b5432e826b0d19 0x91c07d80ce86c7 0x1441c188cf0666 0x197c03984410296)) (q (w 0xddc1c780a9115e 0x2ac2a5855d011a 0x1ce4728709015a 0xea605489150be5) (w 0xea427887f70cc9 0x132e3df8656892f 0x10b41c18591092e 0x23941bb80f902ea))) (q (q (w 0x1f20bac08d0e12 0x1a03ec0ed01d2 0x7c38482b9098e 0x12b430d442d80a2) (w 0x125e2aa85cd115e 0x92e117824b09c5 0x131e4578855092d 0x1cc0a5818b01d5)) (q (w 0xc5418b833b115e 0x15b41bb838f119e 0x2b447280ab0aa2 0x21b432e40738e12) (w 0x138c0c685b081d7 0xc6408a822b0266 0xd241a882f1048e 0xeec07480eb0882)))) (q (q (q (w 0xe3c039838301da 0x15442b6855506ee 0x1c2405688e50156 0xe0c18a88ce80e7) (w 0x7a407c82290cbe 0x2b405588e50546 0xe3c15c800700e6 0x6c00f870906ee)) (q (w 0x8bc12480f08267 0x1ec0d2820f0486 0x22bc32f814b01f2 0xe0446783150676) (w 0x1fda03dc8e50a96 0x164413586650a5e 0xd8c265807b0706 0x2ac03981db0266))) (q (q (w 0xe3c15c8007015a 0x7c00d870906ee 0x136c07083ae80e7 0x7240e5822f048e) (w 0x15542db849706c2 0x2394457861b0296 0x26fc2c0842d01f6 0x239405580ad115e)) (q (w 0xe3c15c80070702 0x6c00f870906ee 0xc7203dc07305ae 0x39c116827304de) (w 0x38448081c281c3 0xb5403d831b05e2 0x152c04682ef0152 0xe3c15c800700e6)))))))) (q (q (q (q (q (q (q (w 0x1c2405580ad06ee 0x10ba03dc8e5003e 0x4940ba857f03ca 0x21bc0a2822d0456) (w 0xd4403e82470632 0x3a408b84410692 0x220407780ed01c6 0x1cc2a5807b0706)) (q (w 0xe3c00d82b9000e 0x1c2405580ad06ee 0x5ea03dc8e5003e 0x9bc12a82b101be) (w 0x15440f4888b01f2 0x1f647285550b8a 0x132c0e1826b03bd 0x131c18d82f100fa))) (q (q (w 0x1cc17782d505ae 0xe3c00d82b9000e 0x1c2405580ad06ee 0x1ec0ed88e5003e) (w 0x266413f859080fb 0x22041da80ef01d2 0x1ec0ed807d0706 0xae400380730aa2)) (q (w 0x2ac05683770036 0x25c472801f0e12 0x7c38482b9000e 0x1ce2768688803f) (w 0x16e467867700b5 0x7a03dc6f70d11 0xefc00f407d8fc2 0xf4011824c81bf)))) (q (q (q (w 0x103c07f80f881c7 0x233c18a83330cbe 0x8c01e80e311ca 0x1c240408383071e) (w 0x1f4003801f06ee 0x17140d640e381be 0x3a616d820d0aaa 0x1a4a076c2910231)) (q (w 0x1032078c64d09e2 0xf42aa85a912b2 0x37c1c182db11ca 0x1f40038081071e) (w 0x1c241bb801f01c6 0x45e148851a81f3 0x1992099c7f50449 0x4840788133022e))) (q (q (w 0x125c252816f037a 0x1c1c23e861b0296 0x6c437855b01f2 0xb5c00f87ed011a) (w 0x37c1c182db0aaa 0xddc1c7803d01c6 0x1c384808111ca 0x13b40df400780fa)) (q (w 0x6c3cb86da8037 0x82c445401b876a 0xddc00d8384803f 0x13b442386708037) (w 0x16c00f821c80fb 0x166c0018001024e 0xf6c03e86f90b1e 0xeac1ea88e50036))))) (q (q (q (q (w 0xddc1c38385066e 0x1c1427686e88037 0x6e00380990036 0x16b202dc8450cdd) (w 0xdc0b840398072 0xe601c83930076 0x6e00d80990d71 0x96c47e801f055d)) (q (w 0xcdc0ab858f04e2 0x7e1c28387068e 0x37e084853311c5 0xf841f18099003d) (w 0xddc472801b000e 0xc7c21b853c803f 0xe404d80930aaa 0x7c09486b91092))) (q (q (w 0xddc00d83e107c6 0x1a2200dc00711ca 0x13b403d86d10222 0x13b403e86e8803f) (w 0x1c14422867a80f7 0x1ee43783d500f6 0x1f629985350d0d 0xdd41b4895301ed)) (q (w 0x14fc20e82890176 0x1a4c33d86db0e4e 0x2641c283b5003e 0xf541bb807b07ba) (w 0x87421b80e8803f 0x2640948385070e 0x6c00f81290072 0x6e1bb88e5000e)))) (q (q (q (w 0x6da00fc05b0db9 0x14dc36e402d805a 0x149c292868680b7 0x1ec02d869480f7) (w 0x38e028817280b7 0xa84043c0ab010d 0x86c4ab82ad01ca 0x2641bb83850412)) (q (w 0x1d22074c01b11ca 0x3a409480f78132 0x12bc4d8401b8036 0x3e60a5844e81d3) (w 0x195a099c01b01d5 0x3f402541578a66 0x1614349404b83d2 0x2fc2e441738cf6))) (q (q (w 0x198c27a86e682eb 0x62e472859a82f7 0x1b420c6c5330cdd 0x2ec06941a589da) (w 0x6de05d893e835b 0x1b5a0dec67b0db6 0x1aaa0e1c58f0096 0x1e7436d41cb8156)) (q (w 0x52c07486f083bf 0x6c03f41e58286 0x137c3c9851e80ff 0x52c07c844d094a) (w 0x1fe278807e8453 0x8ae13a81cb0c85 0x5ea077c0ef0679 0x77a03fc01b00fe)))))) (q (q (q (q (q (w 0x64142417b876a 0x68600c81a083bf 0xa0a116c0190685 0x6425142438032) (w 0x92600c880e848f 0x20aa135c0190535 0x64416427f8032 0xa1600c87a28507)) (q (w 0xa5214dc0191049 0x6400642958032 0x4e00c8012801b 0x226200bc019002d) (w 0x6444b42b98032 0xc6600c88a8862f 0x22fa18dc0190c2d 0x6445e431d8032))) (q (q (w 0x74600c81d08677 0xe8219ec0191109 0x640f743438032 0xd1e00c891a83df) (w 0x92a00cc0190f85 0x13b4370424b841e 0x19342e0866486a3 0x4042fb831e86c3)) (q (w 0xd8e01188e50aaa 0x1fd21b4c2f70725 0xa4428f82c10972 0x2cc2e443a18a5e) (w 0xeee00685d6875f 0x1b9a207c2730b05 0x20642e841e583ca 0x10b647283e4883b)))) (q (q (q (w 0x192a0b9c4f102e5 0x3c40838173035a 0xddc1c2808d0036 0x2ac2c0836881e3) (w 0x7042c14173800a 0x83c11a8125008a 0x52401c81990726 0x5cc2a580ad12ae)) (q (w 0xf5c4d1858f0b4a 0xd84331417387b6 0x92c13e87e4835b 0x9f6211861b0296) (w 0x1b6c38283a10de1 0x6b60d6810709e2 0xf3c08488111045 0xfdc343805b078e))) (q (q (w 0xddc13e81ad0d26 0x6b62ca805b87aa 0x7042bd859300b5 0x8d4092834d008a) (w 0xe40cc8393041e 0x152c05689570292 0x5cc04881ad0b4a 0xe0c16b88e505b6)) (q (w 0x3c403f8377070a 0x2602022c0070036 0x83c11a812504f6 0x2b44ab81490072) (w 0xf841f185af0a96 0xb6c16b8091008a 0xddc07883850706 0x11603f88e5000e))))) (q (q (q (q (w 0x198a02dc8bb0b91 0x112078c6571242 0x2e402d4149877e 0x41c36d88310166) (w 0x6c07884f10292 0x52402283b507aa 0x11ac022405b800e 0x16c34381090d26)) (q (w 0xeb427140458292 0x20c1ca89b90846 0x163c12683630726 0x9544a1405b91ca) (w 0x84c44940838b66 0x40404184e30afa 0x16c00280390852 0xb6c16b89a30b1e))) (q (q (w 0x6c1bb83850706 0xf741ed807f11ca 0xefc022800707ae 0xb6c16b8172800b) (w 0x239400383770706 0x5ca02dc00500fe 0x2394003837705b6 0x16c1de800500fe)) (q (w 0x29442085868107 0x170c041838702e6 0x1402d83bd0b1e 0x1c1bb83db07ae) (w 0x1cc2002c07f11ca 0x5c2e8405b8a4a 0x6c0c94083801a 0x13c40de40a5800a)))) (q (q (q (w 0xddc1c2808d01e3 0x12c2f04149800a 0x52432580bb122a 0x2941f083e30b1e) (w 0xe141c1808d05ae 0x239400d800706ee 0x1ca20a4c04500fe 0x163c02585f300da)) (q (w 0x19ec36d80bb0786 0x5241d3800511ca 0x114052800707c6 0x70a0b9c4f10097) (w 0x5cc32b81090786 0xe9c05283e30096 0x239400d8149076a 0x14022800707aa))) (q (q (w 0xb5c002842c8097 0xd3403f83770706 0x5c2e440a5800e 0xd941a3800d0293) (w 0x2941d288fb06d6 0x29600286db0e0a 0xea42a581e901c1 0x2941c980ab015a)) (q (w 0xe141c1808d05b6 0x11403f88e506ee 0x296002817b0096 0x1400d84f10cad) (w 0x4c2e94005814a 0x37a00dc00d002e 0x14052800707aa 0xb5c4e1822a800b))))))) (q (q (q (q (q (q (w 0xf8403f88e505b6 0x9d40e5800707c6 0x1e0258045000a 0x1c1c180ef070d) (w 0x114025800504ea 0xc6a002c13306ee 0x241400285f9020e 0x1404c862c800f)) (q (w 0x12e1048956808b 0x1c6400389050089 0x11604c864c800f 0x253a003c0070d25) (w 0x1fec13f407f8096 0x1cba052c53f0402 0xe140028649011a 0xddc0038695020e))) (q (q (w 0x1c42418802800f 0x5c00983ba81bf 0xb1c0fb81de81c3 0x26433240ef8582) (w 0x4408f841c8267 0x17020b9c0150016 0x98c0f7417b87aa 0x1a077c75701de)) (q (w 0x5c212417b82f6 0x7bc1624193801a 0x3be29380ee8333 0x4ca0d6c4ed0c79) (w 0x5ec1bb838509e2 0x13c4022417b800e 0x1e0bd80070e32 0xd8a022c37700fd)))) (q (q (q (w 0xbbc1c98081015a 0x19ec0388483061a 0x1fac16a83770c8e 0xf5c1ed800506b6) (w 0xc041bb83830e32 0x206a03fc705000e 0x424397417b81f6 0x7060028647037b)) (q (w 0x1432381bd0db5 0x1fe38c808d00fe 0x52600680130291 0x198a0e1c44502a9) (w 0x13c403f42138132 0x93603887288457 0x192a13ec29f12ed 0xbbc386429f843e))) (q (q (w 0xbb41ad83930cb6 0xd8c20a8071015a 0x11408080910c5a 0x239400282d7063e) (w 0x8ac1c2838305aa 0x1c1eb83db06ee 0x11410f8658808b 0x13b4003822b053e)) (q (w 0x2e41dd400780fe 0x206c40683c70166 0x149408488110836 0x2641ea862d0cae) (w 0xe14046807f000a 0x1e00383770456 0x8ac022c1330709 0x1fc423800706ee))))) (q (q (q (q (w 0xddc115804507aa 0x191a022c3bf000f 0x13c40e0407f89e2 0x172402e87288383) (w 0xe4c054807f0457 0x28404e8005069a 0x106a0e0c3770382 0x4240e0829f8a4a)) (q (w 0xf541e183e50f7e 0x11400383a7076a 0x11432b41c191ca 0xe9c1f243018382) (w 0x198c02d8300868f 0x70400383b507aa 0x70602e80d680b7 0xc060f881f90341))) (q (q (w 0x1b6c1ea8523003d 0x5ce0b981d0803f 0x3ba00fc045003d 0x82447e8687020e) (w 0x18ec30a86db003e 0x7e02d8005008a 0x19ea0e8c5690261 0x42400f429f853e)) (q (w 0x191c095862e86c3 0xd843f5829e86c7 0x7c00383b507aa 0x70e0e184e2803f) (w 0x15a427184290261 0x21c2aa85430b62 0x9412b80e504be 0x2643a4821b070e)))) (q (q (q (w 0x7c025820911ca 0xe9c002837700b6 0xa4c0d0401f800e 0x1ab41a3405b8532) (w 0x7c00383c3008a 0xa7e12686dc800f 0x1c1a683930152 0x7c002864906ee)) (q (w 0x2a43844007808a 0x116241830e803f 0xc141ab83590a31 0x2340bd8410868f) (w 0x3fc2ef417b8e32 0x18c420881070f12 0xefc1bb8385011a 0x1c00287090152))) (q (q (w 0x1c24054817a86af 0x10a412284e282f7 0xefc0bd42458aaa 0xd5e003835702f7) (w 0x9121acc4a50e55 0xe1c10e821b10a2 0x40c1b985e0848b 0xf42cf4361861a)) (q (w 0xcb408c4369871e 0x6d4281432d88ba 0x120c0fc849f0312 0x22e41ab41b58a46) (w 0x2a44834357800e 0xff42028992872b 0xe9e483807e8743 0x1c240548385011a)))))) (q (q (q (q (q (w 0xea6003800506ee 0xe121d6c2d501bd 0x18b438480a90ac6 0x1c00283770752) (w 0x5d60ba867a8753 0xe9e00280a9074d 0xe9c04e80a10455 0x8ae00280a900fe)) (q (w 0x8aa1d3c3ad070d 0xd5c3df870909e2 0x1c40da422b800e 0x184c33141b58536) (w 0xea41da822b0cae 0x3bc36d422b86ae 0x1431d8687020e 0x18540da40ef8c2a))) (q (q (w 0xe141da866f0152 0x18ec1bb86db0132 0x8ac1ab8709000a 0x9644d041b5800e) (w 0x3bc47f81b48753 0x8aa077c22b06ae 0x7c4a041b58132 0x191c08881728777)) (q (w 0xd1a0b9c6310c5e 0x241c4b88433052a 0x199c1c5837f00e2 0x1a4c03d801f0222) (w 0xeec00281730222 0x263200fc00502e6 0xe1c01281a9048a 0x2ac3a4821b070a)))) (q (q (q (w 0x7c104804b0e12 0x1c0028377036a 0x3bc115821506ae 0xddc1d3401f91ca) (w 0x5ce12d854880f7 0x1ee002807b06c5 0x20340c9c0130325 0x20e0098082852b)) (q (w 0x1ee0da807b01dd 0x91401282591319 0x82405587490436 0x6d41c2838700f6) (w 0x7c384838f007a 0x141bb822b11ca 0xa040d0401f800e 0x1994278870480f7))) (q (q (w 0x44405240ef803e 0x3bc3f086dc836b 0x4441dd40ef803e 0x1924003869501de) (w 0xa7a077c01f000a 0x2a400286491172 0x7c00380ef0e12 0x1403f862c800f)) (q (w 0x22ec46988cc803f 0x4844af407f81a6 0x8ae29b892881df 0x70a122c4f10c51) (w 0x8c4119850b04f6 0x1b6c31480a48387 0x1f412440a584ce 0xf7408386db0503))))) (q (q (w 0x6d436d8267000e 0x7c122800707ba 0xf740de8686836b 0x2e44a041bd800e) (w 0x27405085bf053f 0x6d43438109037a 0x6d600383dd003e 0x243c16381f70485)) (q (w 0x98c0f7827e837b 0x7de29b81bd04d2 0x195c3b0864d0cc6 0x1c1ee81b50bfa) (w 0x1b5803e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,4649124500410815144021),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1040433780048076967),(13,1035947774888738918),(15,6198651001501764984884),(19,10738647173),(20,1044931881915957381),(21,127557309087877),(22,98967322140813),(25,108312969494662),(28,3837314625581896466439),(34,108864805871752),(35,454896551270432809),(37,391858251249393671),(39,3173137230899041058820),(43,140203236565190),(44,1153027619761291424),(45,105015642783906),(48,1040456870329131143),(50,8560081976655388745861),(53,92918800089233),(57,139101106634816),(58,752167665607172197),(59,1144045712428351662),(60,262474724200294771623815618598),(61,7121303500597706981538),(62,141304223498304),(63,815243902269423656),(65,981897982156128310),(67,26297162090371741957390355),(68,10738622600),(69,15100993672),(82,7121294492298604970080),(88,10256777048639016419346),(100,1319612968828518444),(110,1035925232752582793),(111,15101100201),(112,981897982156111924),(113,617050326775963686),(115,35738289045525),(116,140203236565158),(117,876596),(118,140204712976577),(119,1067443828376248418),(120,99515735212086),(121,7010483406423381401742),(122,15100993705),(123,46732935602212),(124,4058752127206894788649),(137,1182075622925584638699248678375628351238979588),(138,222108194734179),(139,140754603065537),(140,140204712976574),(141,99515802632276),(149,140204712927415),(151,53330676514864),(152,10773348923201055662084),(153,1144013269855019029),(159,810742502202318980),(160,1026919682631049348),(164,138553096519884),(169,10846928735012546469894),(170,10847144907794660253702),(171,1157564204535513140),(174,127005338443912),(177,1044962121572753543),(178,819750800968704134),(179,1035923583082487942),(180,1035927981531652230),(185,230282539526695497486209048582),(186,1134990129024237622),(187,572024229798355023),(188,1002768005627685544232784904196),(189,761161669648506965),(197,32040223973969267557703684),(198,1157564204669730870),(199,69825297096763),(201,981897982156013608),(202,3837377684775725506565),(204,77378373754334914192621728),(205,138551150149807),(206,436884902143926289),(207,17613609726801645310645872814238875652),(208,102266259734690),(210,139103254118496),(213,1153060608667254845),(214,139099496022056),(217,1153052362061512877),(218,299613529878632471329365295156),(219,15100993684),(220,1071984268623061157),(222,9445602263832808669344),(223,9335079391288017813558),(224,92919471194247),(225,48851704946348715154568486831868002310),(229,47832917008403),(232,14315123785353289572356),(234,999899734335553686),(239,1148524020670759074),(242,9408974439677241401383),(243,17614096561584327188230061121174118446),(245,14462468055461750177808),(246,32038895664264827462058000),(247,869296994543542434),(251,9335065917327406284960),(259,117108055801989),(264,47832447107091),(265,138550545391637),(271,53332018733109),(276,633902377325937933076073472041),(277,9335065917328211648672),(278,9445746390018014355616),(289,106115691282594),(290,1482915),(291,77380550686333686760734924),(292,1153027620096721056),(293,441397847418920998),(294,15100878998),(309,1148522920622260386),(312,14905541226988472623148),(318,140203236507823),(320,76471679380603548312797248),(321,1139516821281816738),(322,9445881505701738938530),(326,12953239688),(327,262468981064678267941168398340),(330,633901772974222057192690024488),(333,1148518521837469846),(335,11342708871),(336,247613700556306142509884555268),(340,17614299425298978765985462970919084038),(342,382836208453361669),(348,1148548759816642722),(349,314470321470415540720478142508),(351,1153027620096827559),(359,544992186539229222),(360,887298196832829572),(361,896305396087570564),(364,414377900129812485),(366,3099395315889445421062),(367,1459221259950268420),(368,127557644689544),(371,262474118076930293647676858374),(373,423386199232012307),(374,4464575992130507022343),(377,98531217857769513719308294),(378,1468220762757849094),(379,1468229558850871302),(384,102266461036706),(385,2398355985748178935849),(386,1035945575865442438),(395,1148539963723579554),(396,106115355779234),(397,1148524019999588512),(398,1148544911525945506),(399,15053020595190753755202),(401,923326993851793540),(402,30830597092504843537399812),(403,932334193106534532),(404,212945636320753039272520499204),(405,986377388634980484),(406,9408979015304477073461),(407,119860593524899),(410,53332622811168),(412,292763115588943889),(413,1139516820879065248),(414,8043748802220791185540),(415,127557107761288),(417,125909182636167),(424,16979419236),(428,1076417492459233350),(432,4706009311546751150470867349569569),(436,232759024658543927256024277013),(458,11342610455),(464,1148541065248735328),(468,454899300049502253),(469,52232909922324),(470,15100878917),(471,138548599636100),(477,761196304264781909),(499,311992929939422362203222278210),(505,140754602959055),(515,1148557008301703358),(519,122105418783589787358388268),(530,756685010740740136),(537,15101116585),(552,17114800359),(572,17181909221),(579,14429962423),(584,2619734925730520383492),(585,140204712976567),(597,1648378493358686254),(598,1648386740299874350),(603,140203303690447),(605,1144045712428294318),(612,1010197459362776192571587182654),(613,15033172020),(638,243207025469734916),(674,53332018872340),(675,1769950938648330244),(677,1787965337157812228),(678,414377898519330836),(679,1751958533056086060),(680,1823994134176776196),(681,16980385885),(682,1842008532686258180),(683,3837377660034230853670),(684,554003234286264358),(690,139100301197364),(691,3350807),(693,53332622876689),(700,3350823),(701,1769972931565568044),(703,1783483730447679532),(705,1819512527466643500),(708,292768063391268881),(709,14352044320389790793794),(710,14499618272979467206722),(711,14942340130748496445506),(715,119989097627488584571437060),(717,262473514794756239832709087236),(719,3136189716049103593478),(723,3318087),(725,544996034964398118),(728,1837537925454839866),(730,32039854998555396720312336),(733,1026900988382969956),(734,954843394345042004),(735,864771401797632064),(740,138548264091780),(743,963850593599782998),(744,819735405523927094),(746,1008886589873487968),(748,3837377668281373466665),(749,15503990919),(750,1117012568181407864),(754,15369773189),(765,15053034108739421585474),(767,10738647061),(768,8560113498003617153156),(769,1153061707440644241),(770,1044962120432017577),(771,8560316187477793742984),(772,46734747664437),(773,4685909891720273322016),(775,544994935452770340),(781,495452590638030889),(784,454910295165779973),(785,1035953266741813289),(787,454893802491289620),(794,123708347064456),(808,17282012711237326575327518455906025508),(820,1153045214564942031),(832,140754603008190),(839,70126220825214540153864254),(844,1071984270166646953),(845,743151119899574340),(846,2150190453584585897409895756611588),(847,869298093987987519),(849,35737684967444),(850,123314344747336099095494722),(851,1116972980930379896),(860,454899300049428500),(868,1153027620096893088),(881,454899300049461268),(886,16980386012),(893,139103322210464),(900,51682885672982),(901,69825297276990),(903,3837386676579804168214),(904,172881056005563541084963187352185109266436),(905,67624126308374),(906,51682885394454),(907,34088551882774),(908,50583374045204),(909,2089175),(910,10134519894),(911,123709488226454),(912,130304208306228),(913,16644481144),(914,1482872),(915,138549270413376),(916,15100723336),(917,495453140528439366),(918,51682885673030),(919,11342708884),(920,140752589668572),(921,17181909161),(922,17114521783),(923,15503909014),(924,1843415),(925,8412724170455587283040),(927,2097401),(929,127008694124740),(930,1153027620096778400),(931,140752589652128),(932,30240126828564),(933,16711581748),(934,2039860),(936,262470492037476332793191841836),(937,16979525684),(938,968383332164452484),(939,140754602696880),(940,14429634695),(941,14429986999),(942,53332421550148),(943,495453140528439334),(944,810736450055700532),(945,954851638131720256),(946,127554691555464),(947,1153060607592603709),(948,47834460618772),(949,69825498669088),(950,9445872500154973159629),(951,140754603008225),(952,572010485097603104),(953,2040033),(954,127005875314838),(955,1044930232648499336),(956,1153027620230996128),(957,9445872504002324045993),(959,14429905059),(960,106114214838408),(961,35737685082132),(962,35737819324436),(963,32989040254996),(964,87970997764241),(965,10738647185),(966,571992890495352870),(967,127557107744904),(968,45633759518740),(970,572010484829143110),(972,35737685065760),(976,32989040255012),(978,1121523314164293729),(979,436899746759057425),(980,34088551882790),(981,3911173669917072728105),(982,571992890495377446),(983,50583239802933),(984,53332018872373),(985,69822679752751),(986,752170961121763378),(987,140754603065559),(988,77380034150470326601253037),(990,14698602646),(992,140754602877118),(994,105011884277870),(995,67623992074260),(996,4058752127206357917734),(997,463926290647785513),(998,17249017982),(999,69825297104947),(1000,53332153114644),(1001,53332622876704),(1002,140203706269879),(1003,53330676531248),(1004,140203706245310),(1005,47834460635158),(1006,30240126844950),(1007,140203706269883),(1008,53332153114677),(1009,100616052572296),(1011,46733271162933),(1012,292766963879641105),(1013,2089143),(1015,1556663),(1016,106115690905654),(1017,1153027619761283232),(1018,106115557138606),(1022,13356163207),(1023,126458267099304),(1025,127558449922184),(1026,17181909223),(1027,140204712845505),(1028,16712007905),(1029,1153045214430601376),(1030,1153060607928934560),(1032,140752589545632),(1033,1035932380182225064),(1034,16711999713),(1037,92919471194260),(1038,140754603008222),(1039,127008962699430),(1040,140202833797270),(1041,981897982156210240),(1043,468430992873930790),(1044,127008694124680),(1047,247725470047715335),(1049,68010268644528307246350356),(1051,118211393142934),(1052,69827176046639),(1053,14430027959),(1055,15503966423),(1057,140204713033950),(1058,140754602934455),(1060,58830852235300),(1061,140204712902846),(1062,38387232159441056772317225),(1063,247725470584791078),(1064,454892702778163205),(1065,468430992672219143),(1067,9445881522197634728038),(1068,486445941273698340),(1069,9445701345220747591734),(1070,138553432137854),(1071,9445881511203122577584),(1072,486445941273698372),(1073,118210252169382),(1074,4021732513529488326700),(1075,8523702366),(1076,69825297104955),(1077,69825297129531),(1079,17248010304),(1080,130857454854359),(1081,15973802199),(1082,17114652887),(1083,468430992873545735),(1084,140204712845502),(1085,114905475432480),(1086,1026940575633997924),(1087,140203236507838),(1091,1837529677708247086),(1092,17114652838),(1094,571992890025566240),(1095,981902380337037398),(1096,14429905031),(1098,752191854459822088),(1101,463926292258414633),(1103,127008023117960),(1104,136354073288824),(1105,140754602934447),(1106,122408425186410819356295234),(1109,8560316187477793636484),(1110,8560329690579020873862),(1111,30830486412040401280090116),(1112,468429893160902701),(1113,463906499438460975),(1114,463901001544548359),(1115,2040001),(1116,53332622876737),(1117,12148015237),(1120,12282134663),(1121,1067410293204492356),(1122,14899929271),(1124,1310855),(1125,1187975),(1127,30225949706249592599789572),(1128,1157564203729944616),(1130,14429716628),(1132,1148557009174143198),(1134,1121527164670107745),(1135,1499311),(1136,130857454854183),(1137,140752589668512),(1138,67),(1139,463901001544704022),(1140,572010484829167681),(1144,130857454854351),(1145,688195),(1146,53330676531260),(1147,549493036112338997),(1149,17114603728),(1150,46733606690866),(1151,46733606707253),(1153,140754602696873),(1155,11342626964),(1156,1153061708313141438),(1157,140754602811582),(1158,571992890830938160),(1159,140750441922748),(1160,14430101654),(1162,10067542161),(1163,571992890830938144),(1164,1121523315238158504),(1166,1044953324808372359),(1167,114905475432540),(1169,81917978796085),(1171,1153061707440644256),(1173,70126183859670450447646854),(1174,13960249513),(1175,1013430876397756576),(1176,571992890495352854),(1177,1062977070777794597),(1178,572008833883758630),(1179,100616455241791),(1180,14429716615),(1181,12282232967),(1183,15100723348),(1184,11342708886),(1187,981901280825409620),(1188,2072825),(1190,2576128490155799620174094440783916),(1191,15089819494550180372486),(1192,12752183462),(1193,927845989125062799),(1194,1044935730676441223),(1197,14429905062),(1198,16912465974),(1200,1892567),(1203,1044935730206638215),(1204,15503909011),(1205,15503908999),(1206,127006882168968),(1207,9371702663459204046949),(1208,116560313360519),(1209,14315123789751604518916),(1210,118209648001171),(1212,1148541614467629206),(1213,69826371084375),(1214,572017629976780822),(1215,117108727005331),(1216,2576128491667288936085707345477676),(1218,252559716987521837668862312452),(1219,8486529194685113376822),(1220,262463237744553761983627837444),(1221,144295842370696156140246925981062556663840),(1223,572017631654699070),(1224,572017632325853246),(1226,1153060608801571021),(1227,262470492037476332790507159556),(1229,9445872504003733618864),(1230,9445872504003733758128),(1231,454892702778335252),(1235,12752183443),(1239,17114259622),(1243,16980582632),(1244,262474119257666047147430658054),(1245,463904850171043881),(1247,3837386668332997222408),(1250,1499302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550255,get4 s2550255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf203dc28700f5 0x33c121822502fa 0x89409a811d0152 0x41c0bd80a50e12) (w 0xa02052c01f036a 0x5ec36d817b0c2a 0x2a40e085c882fb 0x5f60be822b0e12)) (q (w 0x7bc0ad805d02fd 0x1fd411186290b92 0x2840be826704c2 0x7c08380a5013a) (w 0x5ec34340a5836a 0x2940da801f0212 0x2960da801f0776 0x195a0adc17b0ec1))) (q (q (w 0x2940da801f02f6 0x19340ad866303ee 0x7c0da80a50bfa 0x1fe084807e803f) (w 0x1400383dd0c76 0x56e084893a814b 0x27405088c90849 0xf7431d8109014a)) (q (w 0x221a052c005000e 0xfc0bdc1550af2 0x25f411a8447038e 0x9d41f183770726) (w 0x7a01fc005000e 0x5ea0bec00711d2 0x24d41a78447038e 0xf400282750a2a)))) (q (q (q (w 0x1c3848377071e 0x2840ad842482f7 0x5ec317807f013a 0x14052817d0c76) (w 0x16c4a8407f803e 0x1c1ee80f0814b 0x56e12686da81e3 0x56a0bec24d0ba9)) (q (w 0xa7a0adc0bb09e2 0x56c33785d10212 0xf74078809d0142 0x1fa078c07f000e) (w 0x7c01f80a9120e 0x13d4368417f81e2 0xb6c0be805d0e52 0xe1c19b831f0aaa))) (q (q (w 0x23404e80a10e32 0x72c05480ad02fe 0x23940788275007e 0xddc1ee83e107c6) (w 0x3c603f8007003e 0xaca0bec1c90955 0x12a415d898b1162 0x1d7a0bfc4230a2a)) (q (w 0x5fc13b850902a6 0xaa4042842309c6 0x2161db8337015e 0x2a40ad824d0cdd) (w 0x3c403f88e90e12 0x3c40bd8007003e 0x3d4316407f803e 0xf7432b864b000a))))) (q (q (q (q (w 0x18b2057c07f000e 0x2340548005120e 0xddc384838701e3 0x1c220a9c07f015e) (w 0xd8404240f181e2 0x1c401e886b0906 0x195c35285670af2 0x196c17882d50866)) (q (w 0x1c2405482ef0eea 0xe3c07887190c9e 0x14316864b06ee 0x7c03f80af02a6) (w 0xdc44194085800e 0x2a4084881b011a 0xf541ee803f0cae 0x1fc316808502f6))) (q (q (w 0x1c0028377003e 0xfe083833a803f 0x1fe34386150db6 0x1822042c10903ed) (w 0x3c600f80af86ee 0x9c44c08839055d 0xbb436941538dc6 0x943ba85550b36)) (q (w 0x96c47e8221041a 0x2ec03f82c9063e 0xf841c08337003e 0x56e00383dd07c6) (w 0x3d40ad80990e31 0x19ba0adc0f1003e 0xf74078815b075a 0x54c16f415b800e)))) (q (q (q (w 0x88426d820b004a 0xe0400f825b11fa 0xcdc2c585990b1e 0xb2400383e107c6) (w 0x14dc14182c082a7 0x17e431881d50512 0x5ee31780bb0212 0x191c0bd81530f5d)) (q (w 0xf74078815b0c76 0x1c002837707aa 0x26c24840f1803e 0x1c241c3838f0126) (w 0x3c400f837711ca 0x56e164817282a7 0xddc1c782ef0865 0xf40ad417381e2))) (q (q (w 0xddc3d8807e82f7 0xddc384838f02f6 0x5cc0a980f1003e 0x5cc1df866e80ff) (w 0xda4384407f80fe 0x1fc1bb838501e2 0x167c1c3407f803e 0xe3c01e801f02b6)) (q (w 0x54e078870906ee 0x18c408886fb0c8d 0x1403f83b502a6 0x54c2cf838482a7) (w 0xddc1c7803d003e 0x18ea078c0f10e12 0x7c1bb80f10f62 0xbda03fc00500fe)))))) (q (q (q (q (q (w 0x142c2d384e3088a 0x70c11982310aee 0x265a078c3e3071a 0xe1c10e8337004a) (w 0x15fc13d84c882a7 0x940d485550a96 0x2640a9415b831e 0xf8c07883930156)) (q (w 0x12c104800507c2 0x7c00388e506ee 0xcdc0ad40f180fe 0x8241c3821d0436) (w 0x1c24055809911ca 0xddc02580f10e5a 0x1ebc03f801f000e 0x1baa003c01f06ee))) (q (q (w 0x122c0a181610896 0x2a411e801f891a 0x1400386410e12 0x3ae075800680ff) (w 0x37c32040f18132 0x26bc37e415385aa 0x54c36a415b87ba 0x7c078838702b6)) (q (w 0x82433a80050c82 0x3ac246848f09c6 0x19d403f800706ee 0xddc24784e30412) (w 0x1600380eb091a 0x1e1b582e50615 0x7e05980b90d4d 0x174203fc0050e45)))) (q (q (q (w 0x120440440b38166 0x19c02e85c881d7 0x1fe275807e81e3 0x26da0a9c0fd0bd5) (w 0x1fc331415b890a 0x140ad866082e7 0xa1203fc07f02e6 0xb8c21c41739146)) (q (w 0xf3c070417b8936 0x824498417f878e 0x7a0dac679031f 0x37c12680d90062) (w 0x7e00280710212 0xc12018c0b9075d 0x706187831306a6 0x7a0e1c4a508b1))) (q (q (w 0x2e4059401f8a72 0x7560e681688167 0x1fc00f87b10db5 0x94434f401f86ee) (w 0x10cc11680de83ef 0x14380422386e2 0x8ae3f0807e844b 0x162126c2f30819)) (q (w 0x4241114059820e 0x7c399822484e3 0x1661008058803f 0x47608e811f0301) (w 0x70a112c1511311 0x941c341c385de 0x166a13fc21d0542 0xe140018281877a))))) (q (q (q (q (w 0xa02142c27f070e 0x32409840018002 0x1407a86d88193 0x4c447f86788263) (w 0x177203fc00500fe 0x1a42098c3c7079e 0x1772140c625010a 0x203420d8811078e)) (q (w 0x1fc14042878212 0x7e002801f0db2 0x177203fc80d0db1 0x103a140c81107d6) (w 0x90c0cc429f84de 0x41c0de826904c6 0x6f614386d88333 0x4240de807f0501))) (q (q (w 0x8ac00f407f8db2 0x6f602d823e803f 0x1c42115c2430581 0x76c071423f824e) (w 0x4a421840e3819e 0x12fc15c42818846 0xa861e38192850f 0x1162115c10b0455)) (q (w 0x127c0ef42a98962 0xace25884d283bf 0x198215cc1070d91 0x143f082bd89e2) (w 0x1403f42db9292 0x1b9216dc94905b6 0x14d416d42ed89da 0x1b6429b807e85b7)))) (q (q (q (w 0x133203fc9490fc2 0xc74257811903be 0xbc6024845a83bf 0x1fe4a4807f0579) (w 0x16a2121c2690485 0xddc1c2824d129e 0xb0c25e8454849b 0x263c209826d01f6)) (q (w 0x140c4dc834f0692 0x9341da83bd076e 0x1e5438482ef007a 0x1b4215ec37707ba) (w 0x1264179c63b08ce 0x117c26984cd06e2 0xcde11586d085ef 0xcdc233822b0c75))) (q (q (w 0xbca115c1fb09da 0xcde163811109da 0x17e423384ed0c31 0xaf41158336868f) (w 0x1fc1a3845f11ca 0x1ec417b422b85b6 0x98c14183190966 0xb6c1bb83470456)) (q (w 0x41c163422b80fe 0x12640a042bd8402 0x12cc0c08029099a 0x9a413182830032) (w 0x854100811d057a 0x1d940f781868283 0x117c0a0822a8303 0x13b4311414185b6))))))) (q (q (q (q (q (q (w 0x8ae30e81990c7e 0x50603f82db0282 0x77c134c96f0dd1 0x77e22f834709da) (w 0xaf6100811d0331 0x1c43b242c788be 0xcde25c845685ef 0x50411582c703bd)) (q (w 0x18b20a0c07f05b6 0x13c40efc65908ce 0x50403f82db09da 0x80408e81990283) (w 0x4760a082db08be 0xc9203dc07b134d 0x10340408097007a 0xddc1c287950e12))) (q (q (w 0x21a040c3bf07ba 0xe1413f821b01ca 0x21e10483770132 0xd42072c5350239) (w 0x187c0cc411d88ce 0x1bd4002811d0c82 0x39629a80e51292 0x26431382b90cf1)) (q (w 0x1b943a9801f0c8a 0x118c176411d89da 0x191431281988283 0x2524072811d0282) (w 0xaf40d6411d8a6a 0x118429a800508be 0x39408e800508ca 0x50608387f2823b)))) (q (q (q (w 0x6060c081d70999 0x66431e899d0c75 0x1422f83190fc2 0xbdc2fc41ad84c6) (w 0x117c08e81ad03af 0x1fc002846108ca 0x7bc0c041ad81ca 0x18b439080710506)) (q (w 0x99c13181ad0bfa 0x1184232845f023a 0x14d4072807f000a 0x1d24215876880ff) (w 0x88208ec00501cb 0x1ca0c0c7690856 0x9c4343407388ce 0x61c0fc80a4835b))) (q (q (w 0x7be17d82a8814b 0x19341bb87b10359 0x1a4400280730c62 0xcda039c07f1292) (w 0xaca00cc1a10032 0x13c403941ad86ce 0x1a24230808080e7 0x252434880050cfe)) (q (w 0x1fc039886f00fa 0xfac006407389da 0x20625888f080ff 0x2162115c4630501) (w 0x9d44dd427f88c6 0x4a435180728503 0x139437286610132 0x50c0e142a989da))))) (q (q (q (q (w 0xace3f0862c8387 0x1d1c408880d0541 0xae629882a18212 0x191415c82b30c75) (w 0x9b43f742a98552 0xae605d89148567 0x35a15ec7b10da1 0xe8442242c78176)) (q (w 0xe14000838685b7 0x8fc10c4001850a 0x3760e680dc850b 0x5ea059c0bb0165) (w 0x11bc0f7417b88f6 0xbde29283f283df 0x202192c52b0c05 0xb34147433788de))) (q (q (w 0xb360d38864851f 0x26fa164c2c9119d 0xb2c457434788ca 0x1ee00a807a86a3) (w 0x26e216dc12b05b5 0xf1c20b42cb8596 0x424408435387d6 0x424408829486af)) (q (w 0xddc3d886d8852b 0xaa407a89490cc2 0x19e4072866081eb 0x2524154801f01ea) (w 0x7c4a482ec803f 0x7340b2401f89e2 0x176c23781ef035a 0x3d6080891681cb)))) (q (q (q (w 0xaa20d6c4a50c35 0x26432d41cd89e2 0xaa604c865883df 0x7a0adc15b0399) (w 0x13c40ad86610132 0x18f4230863e803f 0x23a4179415b8c46 0xa9c3e341cd800a)) (q (w 0x104c28785150b3e 0x1e5401e8349069e 0xa9e1bb83dd0722 0x9341de83b70595) (w 0xa9c1bb8391007a 0x9361bb83dd0f2a 0xbcc15485530709 0x23941bb86e1049a))) (q (q (w 0x140ef815b0876 0x602154c01f00e6 0x14520c0c09904b6 0xf743ca89350386) (w 0x20341a9887c8387 0x14cc1b880e50212 0x19c413a81c305e6 0x140ad845f06ee)) (q (w 0x2072c01f00e6 0x25ec28784db0b3e 0xa9c384803d087a 0x141bb83dd0f2a) (w 0xf74433824c8003 0xbce1b2892e854f 0xddc1c782ef08a9 0x20741ea84af08be)))))) (q (q (q (q (q (w 0x7c002815b0a46 0xd2613a81c282b7 0x73600f81cd00e5 0x1cc0ef81810551) (w 0x7c002815b04d2 0xa520c0c4f1044e 0x604072835308ce 0x9a40e6853306e2)) (q (w 0x13b400f800502b6 0xddc1a482a681cb 0x56e472800508be 0x1b7424987e10cc9) (w 0x4cc08e41818926 0x73637486650cfa 0xff418087b90031 0x12bc40e829708aa))) (q (q (w 0x115a00cc5230232 0x7342578019023e 0x39400f800508be 0xbbc3ed40198302) (w 0x5840de86050152 0x47433e800508be 0x19941b8877b0266 0x1422f86e90c56)) (q (w 0x64299801f01ca 0x6600c85330ede 0x4ce37484610de5 0x6c110849d0355) (w 0xed415e84610856 0x142cf8769070a 0xff414e890b044e 0xf541c8838f007a)))) (q (q (q (w 0x7c1bb8523108a 0x1964230865a8303 0x19cc0f7811c8357 0x140d581bd88c2) (w 0x60415e81cd803e 0x640d5813306ee 0x1b4a0c0c01f000a 0x6f400241ef8e76)) (q (w 0x12c04341bd803e 0xddc09581bd037e 0x23940c084090266 0x7c00280190356) (w 0x185403880a48033 0x58421d845f02b6 0xbbc22d4087800a 0x117c1bb86570f2a))) (q (q (w 0x21e0438161000a 0xb5c1c185fb0869 0x144410b831f09ae 0x24344bd8515131e) (w 0x253c4c287b3038e 0x47402581cb0136 0x1b5433782750f5a 0x239421d837702b6)) (q (w 0x192c1a48656814b 0x1b441a48670823b 0x117c1bb811d014a 0x3940b58087000a) (w 0x21e00f80730032 0x296299827101c9 0x89c1264087810e 0x11840e686eb0da6))))) (q (q (q (q (w 0x1404381ab11ca 0x39600f80730032 0x43ca843f0f59 0xddc36f86e10da2) (w 0x6ac07288e5000a 0x1cc00c8005010e 0x1dda000c0a5003e 0x13b4000401980e2)) (q (w 0x118430e400189e2 0x9ac11c401f8c32 0x1ae4372407382c2 0x2960ee888c810f) (w 0x1c541c9834d06a1 0x251a072c4e1041a 0x177208ec3c7079e 0x6820adc3c907a2))) (q (q (w 0xb342184181839e 0x6fe1698604837b 0x73612a825d0b05 0x73e12b825f0b05) (w 0xc6210bc20b0435 0x1c2c0e1424d84c6 0x48c08941c387ba 0x44e47282090252)) (q (w 0x8643d9816d02a9 0x151c2b9825b01ce 0x1eb413a820911ca 0x5561be82ea81cf) (w 0x98e13d81450f51 0x1dd2134c3c10ea1 0x23c2a84271816a 0xa5e056882e852b)))) (q (q (q (w 0xa9e29983cd0e8d 0x8c01c84fd01c9 0x176411084e1041a 0x39a072c129008e) (w 0x8243c382190042 0x63c0e580ad04b6 0x2542a840e784ea 0x119c07241cb811e)) (q (w 0xaa627686b281cb 0x1dd431b825b01ca 0x194c21d82270176 0x39600084ef0d76) (w 0x10ec07280e70cd5 0x427786bf0ca6 0x39e0e581ce81cb 0x216000860d0109))) (q (q (w 0xaa20e5c6b701cd 0x11c15441cf8c4e 0x98c14b81cf0396 0x18dc19d866b0412) (w 0x23940728683010a 0x194c35f86b10c1a 0x1ac4084800109de 0x216272800109de)) (q (w 0x2142072c209008d 0x83416e41cb812a 0x82447341cf8442 0xb360388780857b) (w 0xa9a16ec25b0ccd 0x44419d42eb8222 0x1e60a580788693 0x88a0d9c1b304d5)))))))) (q (q (q (q (q (q (q (w 0x212403c42238222 0xf0420a40798252 0x186c44d84ac869b 0x5b42d5434f8b8e) (w 0x9e4142416d84fe 0xa16104829702aa 0x86414b8869047d 0x219c1048155050a)) (q (w 0xa1643d84d0847f 0x4a402381cf0bb1 0xd463058412839f 0xd421a9c8670df9) (w 0x78c15b435187ba 0x5f4287436184ba 0xb2a0bec4d90e16 0xf61c78391007a))) (q (q (w 0x5f62c785cb02f9 0xb2e1eb83b90821 0x7aa055c0ab0b2d 0x7ae0f3857b06be) (w 0x1a221a6c35f0699 0x18c21b1c68b08c2 0x42c3a343658216 0x154405588b486d3)) (q (w 0x2ae137829f0afe 0xdae1b3836d0019 0x11a13bc277055d 0x18ba157c99f01ce) (w 0x144a1bec64904ea 0x1cda13cc4ff04f2 0x14b434043818186 0x4a4424438d8516)))) (q (q (q (w 0x1a410343918dc2 0xe4e2328448840f 0x1b1c33a87350df9 0x123c3e284868743) (w 0x40c3f443a78916 0xe9e1d386748207 0x112a1d6c3d50a29 0xebe246848b08ca)) (q (w 0xe821dbc7910709 0x6e21d0c6c7074e 0x65c190836d00ee 0x67e0a2819e832f) (w 0x10620dcc5390db5 0x5921d3c3eb078a 0xeee22b8455009a 0xce21e0c3c70e61))) (q (q (w 0x432a43c381fa 0x42de43c98ca6 0x1dfc30843d189de 0x1844000860c87c3) (w 0x1b2c23386c287c7 0x1dfc1f143e58c72 0xf021a4c4ef0692 0xfc447143e387d2)) (q (w 0x14dc1f9c11107d3 0x33406382d087ef 0x101e1f78406880b 0x13602b804d01d1) (w 0x19aa0f0c1e10b69 0x1a12207c66d0002 0x139435e441d800a 0x59c4b888c08853))))) (q (q (q (q (w 0x3ac11d823d03a6 0x259c03381be8857 0x6fe1388161030a 0x4216c4ef0d61) (w 0xbf408f845a885f 0x13bc1e444318c22 0x92e125857a8793 0x10d617a828f0b46)) (q (w 0x49413f81a702dd 0x8cc107857a834f 0x10d425688530b8e 0x14a439f420f800a) (w 0x1cfc298862884ff 0xfbc46c44358c4a 0x10c62378430886f 0x5400883d10c51))) (q (q (w 0x11940eb443d8016 0x10fe277862883af 0x5400584418b7a 0x117c0eb44458022) (w 0x91612285fc83af 0x44005825b0b7d 0x174422287e7002a 0x54008800b07c2)) (q (w 0x24c04d832887c3 0xf8412244458412 0xdec05843e1887a 0x11261bd8384887b) (w 0x29c069444f8126 0x541f08107042a 0x11561bf800b0e3a 0x7a22cc9410bf1)))) (q (q (q (w 0x116200fc43b09e6 0x41c27985bb00f2 0xf8427486a7003e 0x16f400880150016) (w 0x2c00a871d08aa 0x75c002401f8022 0x7c21f860d086a 0x1e61e5880a803f)) (q (w 0x174414480b3046d 0x440058015003e 0x7e12283e1023e 0x173a059c3c50835) (w 0x173a0ebc09d0142 0xeca05fc0b5017e 0xbc445640db81b6 0xbc61368716848b))) (q (q (w 0x217a1d9c4ef0e09 0x22942c1441b8a56 0xbe400640a5814a 0x7640d0433d867a) (w 0x145420582b483b3 0x134c0dd81d88817 0x1920ddc24f09aa 0x14ec402406583fe)) (q (w 0x7fe038889e83b3 0xdb41aa83fb01c1 0x77e0ef883f03fe 0x15920ffc0cb0745) (w 0x22d21aac66305ae 0x77c1e4443590a6 0x6ae3a586610356 0x3861fd840101c1)))))) (q (q (q (q (q (w 0x24520d5c4ed0355 0xcc18741df817a 0x10fe04685448803 0xd3445240d181a2) (w 0xd3607e865d0c9e 0x55c1b8817f082d 0xd340e641578cae 0x55c07f865d0562)) (q (w 0x12a428682f907aa 0x5fe1e482fd0cb6 0x664325814b0c59 0x113429a85fd007e) (w 0x196421182ef0356 0xf2417e865b09da 0x19920bfc17f0c9a 0xf54252817f1086))) (q (q (w 0x13b432c81ab0e56 0xf2417e865b05de 0x3fc3e9856482ff 0x55e1e482f902ae) (w 0x13bc32b856b0ca5 0xf240bf815707e2 0x231432541578bc2 0x134c241862d0296)) (q (w 0x55c1b98535040a 0x1cac2528423089a 0x6ac17784ed0cb2 0x5fe1e482fd0cb6) (w 0x218a0e6c8c50791 0x7d40fe81a10526 0x73432541fd8bfa 0x5fc326862d109a)))) (q (q (q (w 0x1cac25288430cca 0x6ac17784ed0cb2 0x5fe1e482fd0cb6 0x1bc26780ef0305) (w 0x50c0bf84830406 0x6ac395844d094a 0xbf432d842305de 0xdcc27686590792)) (q (w 0x1a6c0c140ef82ae 0x5fe03782030906 0x108c0bf8143104d 0x120c037831305aa) (w 0xbbc27686590356 0x55c1b982fd0cb6 0xfc432b406f8792 0x52c0fe864a82ff))) (q (q (w 0x6ac0fa8167089a 0x196c21182ff05de 0x13b432c83c905fa 0x736037862d02ae) (w 0x19640d5835909a5 0xbf432d82ef09da 0x7340ab83730792 0xd541d282ba83eb)) (q (w 0x183c430833d024a 0x12942678495093a 0x1934332839310d6 0x7340fa85350a46) (w 0xbbc0d585fd0c9e 0xf2417e865b0846 0x13b432c874b0cc2 0x3bc1ea815706e6))))) (q (q (q (q (w 0x3ba092c06f0c5a 0x3420fac3c901c2 0x194c0ca828f020a 0x5340fa833109de) (w 0x19941c9844d094e 0xbbc0d5865d0a46 0x196417e865b0846 0x3bc1cb815709da)) (q (w 0x18b43a586610792 0x1be092830700de 0x1294268849d01c1 0x196c17781ab0e56) (w 0x13b432c83c905fa 0x734077815706e6 0xf24077817f00de 0x1bc1cf83c880df))) (q (q (w 0x210a037c3c9017a 0x202068c4b507fe 0x1bc331408188d2 0x1e629f807880df) (w 0x206a070c2750339 0x11dc45540ef820e 0x1002092c07105fa 0xa320abc96905fa)) (q (w 0x6c40c0417f817a 0x225421c4181849e 0xfac0a4419d88b6 0x431c41ab85e6) (w 0xb41a241b18c6e 0x73608483a6805b 0x7d616982d112d9 0x2fa08ec3cd0239)))) (q (q (q (w 0x14fc11140bf8186 0x6060c081ba83fb 0x7820d3c463034d 0x11120c8c1e70322) (w 0x118437341bb91ca 0xdc420d41e18de2 0x1f6c046839483cf 0x37c17782d50ed2)) (q (w 0xb40bd40df8866 0x444471402d8936 0x6ac20c42038a7e 0x405786628357) (w 0x4240d540af85aa 0x84c1c283b5005a 0xdc41bb8001015e 0xf2016c4f501be))) (q (q (w 0xec43a3403d86a6 0x9aa057c1110406 0x191a088c29107c2 0x37c0d5c6e708ce) (w 0xb601680050002 0x37e169883b0ba1 0x1b0c101c0010d65 0x84e427816e840b)) (q (w 0x1622111c8150855 0x13bc35a424f81fa 0xfb4334426b8002 0x191c2778636851b) (w 0x2ce1f580b2851f 0x88a075c0eb0c8d 0x5241e580bb09d6 0x108420f83eb07ea))))))) (q (q (q (q (q (q (w 0x1b9a111c10906e2 0x26407584790c4e 0x5241e586bd0cc6 0x108420f83eb07ea) (w 0x88c33d810906e2 0x10240dc84f90e4a 0x6e6116880281d7 0x88e075802d0e01)) (q (w 0x1c1411188e90db5 0x3de07b8662845b 0x1c40c484f50242 0x78423286470402) (w 0x1c04002845f0de2 0x8fc13086628577 0xb0416282510632 0x1de432386290d52))) (q (q (w 0x117c0e1826d020e 0x1b6c38083dd000a 0x98633d82bb0446 0xaee27a87b10cc5) (w 0x1a4c13080590356 0x1c140028377045a 0x16611186db0e02 0x88c36d83770575)) (q (w 0x8b638080050356 0x1c24054843f01dd 0x8b438283dd06ee 0x88c36d80590a82) (w 0x88c3e886da80b3 0x2742e4422d811a 0x6bc14d42618142 0x17240ba896712aa)))) (q (q (q (w 0x4520bac2270c52 0xe0c16b88f71166 0x1a9418f85b10afe 0x94c12c854b0aa2) (w 0x1e84049809b129e 0x82435486f90e92 0x48409a86630096 0x1f7c0d083010312)) (q (w 0xddc31483d507ae 0x88c36d850508be 0x7840ae8059095e 0x12e380800500e2) (w 0x1a4c11188b90db5 0x456199818a8137 0x15141c187a7012e 0x1ae03585f3077e))) (q (q (w 0xf5c11683770152 0xf6c02584270df2 0x1a4c04d82230db6 0xddc37c806a826b) (w 0x12c21383d7045a 0x88c36d809b07b6 0x15c495406b8d26 0xc405c8067027a)) (q (w 0x4d43ed82ef00d6 0x89c04d83db0096 0x1a4c02c800508be 0xc611186db0e02) (w 0x78200cc45f0031 0x4dc09c817504e2 0x19ea00cc45f0032 0x164018804b8fd6))))) (q (q (q (q (w 0x80409e81888063 0x2d40f080f102ea 0x18a400c829b00e6 0x66c15f401988be) (w 0x13d4296804902d2 0x6600c81e1059a 0x6429682910d01 0x1c0400280590062)) (q (w 0x66116803101de 0xf5413e87d50775 0x12bc02b82ef071e 0x191c0d584650de2) (w 0x1422f80590032 0x114400cc3770e02 0x12627386e68063 0x6401886f108c6))) (q (q (w 0xacc28a40318c8e 0xf7400c88dd094a 0x6202bc2230db6 0x22cc0554059916e) (w 0x64094804880d7 0x12607b86630c8e 0x34c2f980fb0b11 0x13e43924073922a)) (q (w 0x1a4a024c0490032 0x10c303405980b2 0x8f40b380730ffa 0x139c32380bb11be) (w 0x1cfc3e680570566 0x164024867b06fe 0x62024c01908fe 0xf743e9405784fe)))) (q (q (q (w 0x88c36d80570e0a 0x1a4c03285f280af 0x29c08080ff005e 0x1c4242872f0112) (w 0x1b6c00c804901f6 0x85402b837f0446 0xc12017c0190e9a 0x39c3a4405788de)) (q (w 0x7fc12240598f42 0x1af2032c3fb0746 0x6ac039c02f09e6 0xb8c1b6830c8113) (w 0x22b402180650292 0x117c040881f05fa 0x1bc40d580890d9a 0x1b341c0864708ca))) (q (q (w 0x191c23286f10112 0xc34028819c8103 0x524171836d0936 0x1af400c86cd00ca) (w 0x13e432384f3066e 0x1cc36640198102 0x172200cc01905fa 0xc2a032c0c1016e)) (q (w 0x1314438407386d6 0x120c495802b0312 0x22417e892a8113 0x19409d80898906) (w 0x1b3448380c30182 0x1c427b86bd005e 0xc441df891e8137 0x1c431a84830db6)))))) (q (q (q (q (q (w 0x172417f839b07aa 0x1b340508065013a 0x26c27b86bd005e 0xbc49c86cc80cb) (w 0x1b3204dc4f70d7a 0x26c130802f11aa 0x208204dc4f70d7a 0x13ac38040a7816e)) (q (w 0xdc04882c88157 0xeac3ae870f00aa 0xf9c0a5834705de 0x294378839b12ba) (w 0x1f4c23d801907aa 0x95412e835f06ba 0xefc0f482b7082a 0x2f408286db0be6))) (q (q (w 0x1aa437c84270212 0x3ec323802f0d9a 0x20427b86bd0136 0x6605580650d26) (w 0x2574378814b059d 0xe6c05282ef05fa 0x105412083d506be 0x93c1b087d30206)) (q (w 0x2f408285f3077e 0xbc36686a90df2 0x1af404d864701f6 0x2ac032869309ee) (w 0x1b6a00cc0190dce 0x41c04d80190212 0x159c05840198136 0xde41bd831f129a)))) (q (q (q (w 0xdc447d405589c2 0x20629f83f280cb 0x1a62048c10d0f15 0x14fc1b4409b88ea) (w 0xb1406e8236814b 0x42c14480bb0e52 0x9cc2a740ab8a7e 0x306270843c8173)) (q (w 0x253206ec52d0ef1 0x1c2c287825f0696 0x13641bc83330f0e 0x103404c87b10712) (w 0x51410940ef877e 0x3de18d806e81e3 0x3fe25784690775 0x1aba082c8130589))) (q (q (w 0x1e1c086c099054e 0x4d61a4866d04a2 0x13b4361810d133d 0xd2433682090c72) (w 0x43409a8744821b 0x4d608c86c4821b 0x4de1e383cf111d 0x80a09cc5330ed9)) (q (w 0xbc35e413b89de 0x714112413d8d9a 0x51610487170466 0x1a44018057000d) (w 0x20417283210012 0x15e1e580a4800f 0x42c20f881100fd 0x1afa03fc3710a7e))))) (q (q (q (q (w 0x1fa0a4c6cf005a 0xb544994007800e 0x1834016861080ff 0x2bc1e9874682bb) (w 0x2be29f83490216 0xb4416987430155 0x2ae1978013002e 0x8da0b4c53f1021)) (q (w 0x5a2020c0430082 0x292021c0ab0216 0x1c0578043078a 0x101416983088087) (w 0x1ad2052c0cd018e 0x1ea055c6c5005a 0x24ec162832303f6 0x57408582890a7e))) (q (q (w 0x1c021808100ae 0x6600c806e800f 0x1b02021c26b0d89 0x4ec3614057885e) (w 0xf44431861080f7 0x540058011023e 0x1b6a01fc289007e 0xe0433740af81d6)) (q (w 0x40b58048818f 0x13a406386c10d62 0x26c260892c8093 0x6fc13887330066) (w 0x139c10a846d00c2 0x12431d86150cde 0xdc40dc40498e9a 0x12640a80488137)))) (q (q (q (w 0x1cda063c4e50cf5 0x14c4063813d014a 0x12446e84c109d2 0x201429d83e108da) (w 0xac3d289c4814b 0x237426080c7014a 0xae402846d0092 0x1b3c017c001005d)) (q (w 0x1840ab80888093 0xac1138071024a 0x124275847306fe 0x12401582271232) (w 0x13a435f404989ce 0x842a840498092 0x86c1d4829f015a 0x1ea411982110432))) (q (q (w 0x10a2030c20911ca 0x139409e408989d2 0x6ea044c08906fe 0x1eb410e80a58076) (w 0x2b61048275031e 0x31e13a83ad0731 0x82411880a5045d 0x63c05483a2814b)) (q (w 0x1262288048819b 0x11d410487b508ad 0xe72075c02b0092 0xa416980b7075a) (w 0x129426180c708a6 0x58c024827501d6 0xac275806f09f6 0xa8c1f0808908ea))))))))) (q (q (q (q (q (q (q (q (w 0x13940ec86928053 0xa5c15740298052 0x4a410488e501e2 0x22605e88368093) (w 0xae01582271231 0x4f205bc0e10bcd 0x139427480290056 0x1a0c00086848053)) (q (w 0x316062839c8057 0x70205cc26f0171 0x13c403740c785d2 0x1e4408819281c3) (w 0x1e615183650166 0xc2059c4ef0c8d 0x22dc32280050002 0x18e440386468063))) (q (q (w 0x192405986370062 0x3ae18e87568063 0x18e401680790c6d 0x20445b86450a7e) (w 0xa3c000864680f3 0x22617c8088823f 0x10441c280fb0bfd 0x18bc38980a9077e)) (q (w 0x144c3858647007e 0x49601880790c76 0x4ee162824d0581 0x23441df841101f6) (w 0x9b432382a30bf2 0x49603c863b024a 0x16342a3809705b1 0x25e1bd80c10abe)))) (q (q (q (w 0x54404b88f701c1 0x191c01f83bf0c5e 0xe2c32086330886 0x1e431d83d9094e) (w 0xc409285070a1a 0x23244ba8424812f 0x30603781071176 0xfc32341518f52)) (q (w 0x143404b81510c5e 0x18fa04bc031024a 0x25e252809710e6 0x13b44a682d70c79) (w 0x5dc28881a90c5e 0xe242a6821b007e 0x191c27084d906f2 0x18fc06087b10132))) (q (q (w 0xc4320863312c2 0x1e431d83bf012e 0xc40d886468063 0x1e6147803186fe) (w 0x79a04bc005051d 0xdbc09c40c188de 0x4e62018172824b 0x54637c84ef0d6d)) (q (w 0x664335823f012d 0x9441ee88f30282 0x1bc002860d0506 0x25e29a84ef04ce) (w 0xcd43b5817d0079 0x14479815106a2 0xf621d83dd0a0a 0x11bc0e1826d121d))))) (q (q (q (q (w 0xcec33580970a6a 0x13bc306803d01f6 0xd5c08e403d800a 0x429a838b00ae) (w 0x476276807a812f 0x506037838b0f96 0x10c01e80ed0d7d 0xf6000838b0282)) (q (w 0x18dc1c584670239 0xf404b40ed8002 0x13c4000863701da 0xe2c02b87630e8e) (w 0xf629a82a30002 0x264438584470f29 0x3b6132806e812f 0x1ba04ec09d00dd))) (q (q (w 0x13d403740a18142 0x4fe10a813e823b 0x21208dc11b00dd 0x75c0374085842a) (w 0x1aec01486b480df 0x3fe07f86c48283 0x42c07085370219 0xb12086c13d0217)) (q (w 0x436240e381c6 0xf8406f41418282 0xf1c1e7833c82af 0x58e3b986ba82bb) (w 0x13a0b4c3f90a31 0x13841bd8233086a 0x4ec121824882e7 0x2e40e8413b8a6a)))) (q (q (q (w 0x1b2c27286cc82eb 0x119407f83e482ef 0x1ea207fc63909f2 0x3720bec1c70392) (w 0x38a0c5c6cf0522 0x52c04687dd0152 0x94407f86c50f0e 0xb1416081f3063a)) (q (w 0xa4411386110a5a 0x62c36781770c72 0x1414367861101ee 0xe3408240e3820e) (w 0xa4406e80e30cda 0x376342852d020e 0x9a2071c3fd111d 0x64415b40f78772))) (q (q (w 0x1e603c863081ff 0x85a082c17d0a21 0xc4318418b84a6 0x6460d187a08063) (w 0x1c5a0c9c099076d 0x4ea01dc7a90076 0x1394323413b820e 0x9543d981ea8333)) (q (w 0xdf407a82b504ba 0x141431986410c5e 0x18dc3e983df0ed6 0x191a07ac1010166) (w 0x1ffc07a419b8542 0x2f43248737082a 0xefc08f86390e36 0x18ec08080b30c6e)))))) (q (q (q (q (q (w 0x2cc31b80310336 0xc429986468063 0x1414070854081eb 0x66410f82a30062) (w 0x2cc31b80f50c76 0x148c323407980f2 0xc601880790c92 0x1e61bf80010219)) (q (w 0x10240fe803d02c5 0xfdc03c82eb0d5e 0x1e613d8104807b 0x1b3a059c3bf0cd5) (w 0x17a207ac6bf0002 0x502000c5e70002 0x118c23383e50052 0xd5a082c20502d6))) (q (q (w 0x4dc376410d8a66 0x374367410d821a 0x4de0c48030823f 0x18720a0c2010061) (w 0x10c40fa401f803e 0x626070801882c7 0xc20ccc1071191 0x240c018405d80ba)) (q (w 0x67624080308337 0xc20d5c4f30ce1 0x25a40b14185830a 0xb4c02241638716) (w 0x1854075404585a2 0x4042ea40eb8a5a 0x17c401685e68363 0x3ec49d41b98bd2)))) (q (q (q (w 0x1bc01685dc8377 0xc9c0ab832b0e9a 0x28404e811b0646 0x6ec0db83e1044e) (w 0x4040a9406f8546 0x3ec05080cf00c6 0x17aa031c0bb00de 0x3ec05d80fd0f12)) (q (w 0x232c0d840a180de 0x3f42f580a1013a 0x18e080806300de 0x112037c4ef081d) (w 0x11bc456404580e2 0x1f74054839e813b 0x89c04e801b0296 0xb4c1e885cf01be))) (q (q (w 0xc4191832b064e 0x10c400f401b8312 0x6a00fc441005e 0x6e2e4801f008a) (w 0x542022c4830061 0x5400f409d805e 0x7e0938112802b 0xc2027c8e5009d)) (q (w 0x11c401840a183f2 0x37e0f88030819f 0xc2038c0710061 0x564018406780ce) (w 0x44e0b0803081fb 0xc208dc15f0061 0x60c0184151830e 0x54e0b581648063))))) (q (q (q (q (w 0x4fa0abc16b02cd 0x5040a8413f82d6 0x57e038830e82b3 0x58634484f30d05) (w 0x596333811b0b7d 0x53e0be814f0895 0xe20a9c1d302a5 0xe610c81cf09c2)) (q (w 0x6120b3c0bb040d 0x1394349416b80e2 0x37c0d0417d916e 0x2406340df8142) (w 0x1c40228310818f 0x4c006801a8307 0x2d44bf4013802e 0xb1c020801a802f))) (q (q (w 0x61e04f801a8083 0x66a06fc0df099d 0x6b4022419b8a5a 0x4fa0d0c4d509a2) (w 0x11ec3c7413f832e 0x2343c1419785c6 0x55e0e98156835b 0x61609b81d50309)) (q (w 0x8e01280230e91 0xe2c012c0570db5 0x6ee08d823c8363 0x7b20dfc4f303dd) (w 0x67c2ab817100a6 0x97c12b8059011e 0x394094899f01e2 0x692029c2090396)))) (q (q (q (w 0x1ac404c86a30252 0x1b6c34384cb09de 0x3c647f842c80b3 0xdb428181810f81) (w 0xed416d8045093a 0x3c43378099076e 0x13bc358861504b6 0x1a1c36d805700b2)) (q (w 0x2c008801481e3 0x461fc80c48017 0x5626a80a10271 0x208c24e8341008a) (w 0x6c068800b0022 0x12741b680148023 0xfe406d4015808a 0x34400880151046))) (q (q (w 0x1532008c00b0036 0x560948099077e 0x13bc07080c58d06 0x201c27686890022) (w 0x2a4178851c8023 0x19c18940db8806 0x26ec3454171808a 0x9b428b84d1050e)) (q (w 0x1ad400a86de8303 0x60428d84a501f2 0x1cc189862305de 0x1a41b582e502e2) (w 0xfe4006849d09de 0xfe4462400d81a2 0x3e6113885a80e7 0x3120b8c4af0f6d))))))) (q (q (q (q (q (q (w 0x5944ad40c589de 0x1f9c004800f0cce 0x1a24062850304a2 0x2424f81388013) (w 0x53c2bf40098016 0xedc22482570a96 0x8243a48621025a 0xed442d80990846)) (q (w 0x1a3433f80350012 0x1a240b8868b06c6 0xc5417a400989da 0x1a7416485a3089a) (w 0xe24224854709ba 0x95c2a681270f62 0x119404c83b704be 0x11408d8158801f))) (q (q (w 0x13cc0f0403580ba 0x49e038817e818b 0xd1a096c14b0f91 0xd24335413983d2) (w 0x6a01ec683007a 0x6120a7c5e50686 0xcc17283d300e6 0x1c417f87551006)) (q (w 0x29c1b880450306 0xbbc05489788067 0xfbc0a58229046a 0x5661f7881c80e7) (w 0x17602e80670035 0x1a0a033c26d0475 0x143364165883a 0x9b4052417f8cd6)))) (q (q (q (w 0x1b6c29180f08303 0x5d40bc814481e3 0x4a0bcc26f053e 0x87c3374185824a) (w 0xe720cfc7350cce 0x13b400880db001a 0x23fc349886f0012 0x260cf800b0a0a)) (q (w 0x67c00488ff0d0d 0x141443780f88013 0x60c0ae8032801b 0x461b8852b0e62) (w 0x2600483ef0016 0x23d2008c3ef0021 0xce061825b00ce 0x5e2033c25b0d05))) (q (q (w 0x1e6447a808f0346 0x1e1c3d080210202 0x1adc019866b00ce 0x1ad435886830d2e) (w 0x2600580110012 0x46004821f0049 0xb4019c10d0279 0x4f2008c0090022)) (q (w 0x2600480110056 0x1d2008c2a90d79 0x76c28d8151094a 0x96c47a879904da) (w 0x19e35e85230202 0x1e0c0e58295053d 0x19a03ac25b11ea 0x1ac435a8011008a))))) (q (q (q (q (w 0x194004868300e2 0x38409e40098312 0x19617783588023 0x22033c1010595) (w 0x44411c40098336 0x1c40b58151035e 0x19ea06dc113019e 0x21bc0b840f991fe)) (q (w 0x21d400441118a0a 0xcb417d80e282bb 0x14644ca80db0cda 0x12bc017813d0a46) (w 0x38e0ae8009019e 0x420acc52b02b1 0x22008c15d01c6 0x23843d440db81b6))) (q (q (w 0x12bc08c826d01c7 0x19ac00486bd019e 0x1dba06dc01101b6 0x38435e415d8a56) (w 0x4600880db02d7 0x36e4dd826d0a39 0x1fe10e807f0711 0xb7a013c0270081)) (q (w 0x8341c3899f077a 0xc049837b089e 0x1b6c08c86d28007 0x24e09a813c8083) (w 0x119c31181190dcd 0x4bc07841358022 0x5c60c4825b0546 0xbc06e800d0ccd)))) (q (q (q (w 0x5e627686f0801b 0x44232813510ea 0x216c403804a826b 0xbc0b880dd10de) (w 0x21d4339404b8a0a 0x13c2cc800282e3 0xebc0b781230172 0xd1c15e814b006e)) (q (w 0x21e43784003855a 0xdc08c80f8806f 0x89c13680110006 0x4d40c4838b0096) (w 0x2e44b9404f84da 0x69c0ca820e8173 0x186c44d8423059e 0x119400140f98296))) (q (q (w 0x15ec1a780b88007 0x4ba05cc27304de 0x7400180b90352 0x11941a3814b02de) (w 0x141401780930d8e 0x13c025801104da 0x141443787c08007 0x9b401780dd003b)) (q (w 0x692001c003009f 0x1b6c02080e10f56 0x12c00186d50022 0xfbc28e400384da) (w 0xc13680418a56 0x19b4095813c8097 0x12e001802d0096 0x1a4a05cc52b0d01)))))) (q (q (q (q (q (w 0x48e203867b000e 0x4ae37880db0031 0xfbc28f84af07de 0x4be008852b080e) (w 0x1b0c0b7c4ed0279 0x12bc055861b0337 0x9b40978909094a 0xb402580110a56)) (q (w 0x2e405540038006 0x10600884650082 0x1f5c33780f100c5 0x12e00182b50546) (w 0x267c0f24063803a 0x6410487a9014a 0xda05cc011000a 0x2e408c80e11376))) (q (q (w 0x18e03180110006 0x215c09684a50a41 0x211433840b99096 0x4b600187d681e3) (w 0x4be33d828b0d25 0x3628287f10019 0x54a031c0630096 0x162026c0e9009a)) (q (w 0x3a609680110546 0x26ec37888070d15 0x4460c481110022 0x442096c2910d15) (w 0x18e07480630006 0x18c06e87d70d81 0x72031c0050006 0x44406e400d801a)))) (q (q (q (w 0xf040c2401d800a 0x3a61f7852b05ee 0xad407d852b124d 0xca088c00300c6) (w 0xce0318111000a 0x374074812f0245 0x18c00280330223 0x3741f780b88247)) (q (w 0x2e62958011000a 0x1cc05c81590259 0x37400181230022 0x18c29580050066) (w 0x1a2c14581348067 0x44232817110ea 0x18c01780dc80c7 0x2e6026867080c7))) (q (q (w 0x12e019804b00c5 0x48e23281790c45 0x38a096c0110066 0x12c019845f0006) (w 0xe0c4812d095e 0x44232829d0ce5 0x12e00180330082 0x12bc05c83710365)) (q (w 0x119c22f800b0096 0xcc020852b0022 0x29c0a7404b8006 0x56402686c2814f) (w 0x1040258227025a 0xcc2338003005a 0xb5c0de40038022 0x11c2ec84df0416))))) (q (q (q (q (w 0x87c0c440338252 0x34151801100b2 0x4f410f80e0801b 0x34360800501ba) (w 0x148c4cd400d800a 0x7a42f683730de2 0x117c232862300c6 0xc0ed8011001a)) (q (w 0x12e47f811c8083 0x189a031c40301b5 0x18c36f80370302 0x1baa01bc011000a) (w 0x122424586e102da 0x1bc43d586e680c7 0xc03180370a46 0x12c0c480378022))) (q (q (w 0x171c0b9824a8097 0x186c21184ad032a 0x52c27686c31136 0x12c36286c7027a) (w 0xc28281dd03c6 0x14008804111ca 0x104027801c8097 0x10600881230096)) (q (w 0x13408c885d10fd 0x89c02080110a0a 0xaac142404b801a 0xf540098303093a) (w 0x384421816904da 0x76c29180d10232 0xa94052404f895e 0x64031c0e50c4e)))) (q (q (q (w 0xc025804f0dce 0x4400680050082 0x81403180e08033 0x64049813d009a) (w 0x14020843b0006 0x66008800d044e 0x9b408c885d0a3d 0x64437801d01ba)) (q (w 0x1402084af0a0a 0x3ac02c400d801a 0x360208011001a 0x4423388750335) (w 0x34020802f0033 0x14ac07880a7001b 0xb40cd800d07de 0x96c019401d801a))) (q (q (w 0xc008818903ba 0xb4088401d803a 0x13b436f4033801a 0x119c00c80418de2) (w 0x44019801d08ca 0x38200cc00d005a 0x4ac00c84ed006e 0x3400c83ef0a56)) (q (w 0xc942f9401d8022 0x7a400e84af086e 0x7600680030022 0x119423381590081) (w 0x76008800d003a 0x3e40d082d71185 0x8141ba80c10156 0x4f40dc84ed020a)))))))) (q (q (q (q (q (q (q (w 0x7a40ee801d0d8e 0xc0ed850509f2 0x44006852b005a 0x1c9c161401d8032) (w 0x1cc06d826d01da 0x14ac204800303b6 0xfbc0748693062e 0x2c016801d01ba)) (q (w 0x1194008800d0032 0x37407481590de2 0x340168011003a 0xc3f5866a8007) (w 0x443d582a8801b 0x1ad407080030d6e 0xc35e8003001a 0x7609480388033))) (q (q (w 0x464136825b0605 0x3400c80030d7a 0x36001816b0022 0x34341852d022d) (w 0xe0018019095e 0xb82006c0a30035 0x1afa008c04500e2 0x2c09d4019877e)) (q (w 0xe2401185468067 0xec05880a50abe 0xde227820911ca 0x1f3a01cc10703ed) (w 0x16c11d4041926e 0x12ec06f404b8016 0xa4c02d836d0942 0x1ef411d80130532)))) (q (q (q (w 0xa4065839f1222 0x4a026c00b033a 0x14cc09283e3051a 0x2a406181b4809f) (w 0x13e1f8804e80b3 0x16e115876701c9 0x4a031c4ef0e01 0x2c30040738f7a)) (q (w 0x97c12b80c88017 0x2643f3821d00f2 0x27c02e40798412 0x23c04a83288127) (w 0x4c402740958412 0x28e0938690809f 0x1b9402d808902b5 0xbb202dc67909e6))) (q (q (w 0x16c35d80990c4e 0x19e437786910a6a 0x1a443ad87010146 0x40412d891680b7) (w 0x133a053c7030147 0x12c03b84a10142 0x2f4022895b01fa 0x1a409f404b8112)) (q (w 0x1de23d819702f6 0x18c35d8099010e 0x1ef445085dd0096 0x2f404480a70cf2) (w 0x258436c805b0e36 0x13a043c08100b7 0x1c0402d80590e3e 0x13e38180870d22))))) (q (q (q (q (w 0x16c02780e90e01 0xd9c17c8182809f 0x1394051870480b3 0x13433d405b82fa) (w 0x8f2026c05b09ca 0x30c3ac823b02ae 0x16c33d40298052 0x2bc272804d0052)) (q (w 0xa6027871b09ca 0x364006c09f0019 0x18c01786ba809b 0x32027c0290d96) (w 0xb1a02dc0d50376 0x18e08481b70126 0x22a02ec0b500b9 0x3cc013408780e2))) (q (q (w 0x2ec14480d312a6 0x864073821c804f 0x27e27986e68117 0x286047806b11e9) (w 0x13a04dc09b0621 0x10a402740a789d2 0xbc0bb404f814e 0xb9a014c04f0052)) (q (w 0x10c378404f8076 0x2ae0858684814f 0x1b3201ec03d0d79 0xecc0a440ab8156) (w 0x1c6c36240af8716 0x1c6c33e40b18de6 0x1c6c36640b58cda 0x1c6c34240b98e0a)))) (q (q (q (w 0x1c6c36e40c18d2a 0x1bc33d40c98d82 0x1e1c0d4874880df 0x9640c8890c8197) (w 0x2ae05586c081a3 0x13e13a804f0f59 0x366374871b0d85 0x36e342803f0cd9)) (q (w 0x1a3a06ec18d07d1 0x1eb4066814307aa 0x27436340cd84ea 0x37e00180f4813b) (w 0x2ac01684ef0079 0x6fc358402d80ae 0x1c6c39c86dc807b 0x2ac27780de8157))) (q (q (w 0x156428740df8052 0x2fa070c4a9028e 0x2fe089823d02ce 0x38e012810d0d99) (w 0x82447280950f05 0x38a01dc2750076 0xbf406640958e72 0xe0433780c9019e)) (q (w 0xcc36d40cd8da6 0x38c04a80cd0d0e 0xbec0e68012812b 0x1c41b888290022) (w 0x4f2066c0950362 0x141404a838b010a 0x57405740cd819a 0xa404a81b1019a)))))) (q (q (q (q (q (w 0x34c04980d6815f 0x2bc1c580a68127 0x2fc3364095812a 0x57c1748162815f) (w 0x33c03882fd12d6 0x1ba057c0af017f 0x1e62057c0af0716 0xb1c0a880fb03b6)) (q (w 0x33c03880af0226 0x10ec0518094815f 0x1f6400940cd815e 0x50c3d4826d096e) (w 0x4406780af1112 0x2fe05f86cf095e 0x96c03081431111 0x2bc37c8705013e))) (q (q (w 0x18606680bf09de 0x132057c4ef0d25 0x41c038804d8332 0x132030c061015e) (w 0x71c205404d820e 0x62c018804f03b6 0x2b405280370242 0x1e340e181430d5e)) (q (w 0xac07a827501a2 0x1c4067813d013a 0x184001843b012a 0xc64b080290412) (w 0x1ea201bc0330279 0x4840a187a10072 0x33c0a0813702a2 0x2712018c03100e2)))) (q (q (q (w 0x18409e40398226 0x13c01c840e809f 0x1ca018c0610062 0xcfc01cc0bd0112) (w 0xc403880cf05fa 0x13e151811e8063 0x282030c0310de1 0x239412d87830396)) (q (w 0x1ce34982090752 0x72c047806b0e2d 0x96c06987870152 0xea403980250212) (w 0x274349809f1246 0x13bc10488e500c2 0x1d2030c071009a 0x37c10483a911ca))) (q (q (w 0x10d436386850d9a 0x13cc06c84610846 0xc403080b10412 0x13e030804f0052) (w 0x176163805d0125 0x352030c0630049 0x2c02d4063801a 0x1bc0228071018e)) (q (w 0x92027c04f0062 0x63c03980a9127e 0x27c04e86931246 0x29c02684ef00de) (w 0x136027803100e2 0xd4063800b00c5 0x91a005c071008a 0x114008818300ca))))) (q (q (q (q (w 0xf74209854106b6 0x13c28284f90812 0x13cc01880c5014e 0x13bc02e80fb013e) (w 0x134030804d0052 0x2e018804d0016 0x2c027803b0d09 0x4600586cd0066)) (q (w 0x81c06a811b030d 0xac413680bb046e 0x17407d807104b6 0x4406d801100de) (w 0x1afa005c00b0d9a 0xc40058009005e 0x25c49a40098052 0x34a008c27507ba))) (q (q (w 0x8240c780a9035a 0xac00880570212 0xc409e80a700de 0x2c01b80090016) (w 0x104c19a80fe8023 0x4043b5825b06a2 0x2447283dd10d6 0x2c09e802b013a)) (q (w 0x2404380568013 0x26008800b027a 0x44004803f0279 0x87c35740098016) (w 0x24071800b0012 0x4f4019802a8013 0x1542004c00b0012 0x160c0a2817510ee)))) (q (q (q (w 0x23c15b826f0346 0x1bf4472810111ea 0x8437982091166 0x30412d87a10f0e) (w 0xe2c05a80310e36 0x2e00480ab0012 0xe2c005803b015d 0x13bc33d400b8012)) (q (w 0x1ce4343400b8016 0x241c5803a8023 0x8410f866a8043 0x23fc05a402f8016) (w 0x1c6c1c5802f0d7e 0x1e2017c00b0012 0x136402a802305ae 0x1ec406583df0712))) (q (q (w 0x239404c80ef077e 0x1c6c34a868d0716 0xbc34186670012 0x42406e402f8016) (w 0x8433d80090cde 0x240178011005e 0x2d447f80c08023 0x2c38d80110d7e)) (q (w 0xf2005c0090716 0x1ce4014803111fe 0x4600580a30012 0x2cc04c82dd076d) (w 0x2c4c384f30cd6 0xf8a010c0310052 0x20c010866f031a 0x261c038819700b2))))))) (q (q (q (q (w 0xc401480110cf6 0x1fa008c00b0012 0x82422f83bf0132 0x1a2c23081610932) (w 0x86014803106c6 0x84343807d07c5 0x1c402c81970026 0x44333869306c6)) (q (w 0x2c01480090062 0x13cc47f86be8023 0x4405a80c10266 0x1c6c1c580310016) (w 0x22005c0290012 0x12a005c00b024e 0x1c6c018803906da 0x582004c0090016))) (q (q (w 0x239412d82dd00a6 0x4a40d5400b8012 0xe4400587870442 0x234004837f09e6) (w 0x19ac05b86828017 0x19ac05186828023 0x199c01181148027 0x10541c483df0d1a)) (q (w 0xefc3e9821f0ee2 0x3ec0058013002a 0x2406a808d01ae 0x2d43c280c08017) (w 0x354046838b0016 0x40c2f1400b817a 0x2bc00480a304b6 0x137421a800e8027)))) (q (q (q (w 0x1a2c346866709c2 0x87c2a283bf002a 0x239400980110132 0x1b401480090716) (w 0x1a402f801b12d2 0x4e42fa400f8016 0x3c37980b50182 0x1a402f801b12d2)) (q (w 0xe2c005805100da 0x2e01480090e36 0xa0405e87370da5 0x2c33780c90d0e) (w 0x17ca005c0090716 0x13bc0ef825b0206 0x2c0048891001a 0x534020808a801b))) (q (q (w 0x4a416780e10286 0x239439b81610d16 0x241c582270742 0x23141ea837f0052) (w 0x2c061839f05de 0xce42f3400d801a 0x2454080821f0012 0x1dc359400f8186)) (w 0x1c6c10f80090d72 0x2c01c800f011a 0x3e0058381001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139528367697166352),(1,17114497145),(2,66527433515093),(3,123708011634809),(4,434216),(5,8265109724507094712373),(6,554662125221832385827640713269),(7,554662124446776388111206719541),(10,454916894383054889),(11,117110270591123),(12,1144030862041161821),(13,9798992004),(14,257522056758416179545309093929),(15,2150150837085366486082543937691666),(18,15034138720),(19,927847638392635536),(20,983093),(21,1139528367697559616),(22,1139528361589866560),(25,2072769),(28,1761484),(31,16980123831),(33,139103657705574),(35,454896551270432809),(36,32040371597466399528099881),(51,53332421566529),(55,14362787894),(59,9371981943266586566697),(61,139103523487844),(64,15101255873),(66,9372085527150213128245),(68,1761487),(69,32038969428723673919160326),(72,12953239697),(77,9445777924561858461832),(78,1753195),(79,16913178724),(92,16912466006),(96,105561572687936),(113,14362083414),(122,1144053407936053374),(123,262472608211071987804788867116),(158,16913187028),(164,9371959417022582866041),(170,51682885427219),(178,7896161332229927927872),(183,15369683156),(191,7896161326732369788982),(196,52),(201,50583239622709),(210,139103254118496),(271,53332018733109),(305,571987392802971689),(315,571992890830880815),(316,69825297080375),(320,4685936901221664596009),(331,391843407506776071),(348,12282134673),(355,12282232968),(415,127557107761288),(424,572010484829118496),(432,35737148137504),(481,35737685008401),(785,1035953266741813289),(808,17282012711237326575327518455906025508),(860,454899300049428500),(909,2089175),(923,15503909014),(924,1843415),(972,35737685065760),(997,463926290647785513),(1009,100616052572296),(1077,69825297129531),(1138,67),(1162,10067542161),(1166,1044953324808372359),(1181,12282232967),(1204,15503909011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2550255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x54344873700ed 0x1c6c00786830072 0x34004800b0186 0x24541e185ea801b) (w 0x1b6a007c0c30012 0x3c04686b9034a 0x3434380090016 0x240ee82768017)) (q (w 0x3e27780b8801b 0x4635f80190325 0x96c008838b001d 0xe2c060871b0dba) (w 0xf0c004400b8016 0x2e39c800a801f 0x4603489690035 0x4e22f805f1239))) (q (q (w 0x2401480770c45 0x4417e833e8033 0x1c6c01c80130032 0x1b9a005c00b08be) (w 0x4600486f10f96 0x44009c0770071 0x2a008c71b0012 0x4c00440198066)) (q (w 0x6400840138e36 0x54277866a8023 0x44338867b0012 0x1f2c36840118026) (w 0x4c008866f0da6 0x20405e87370012 0x24401340118016 0x2f408380890022)))) (q (q (q (w 0x7c045400b8016 0xa5c1ee827902aa 0x824005809d11ca 0x1ea008c00904c6) (w 0x12404f401389e6 0x1bc04e80090d9a 0x5ba00cc4ef0016 0x5403d401f8016)) (q (w 0x4f400486af003e 0x3d400880190016 0x940bf8003027a 0x46014800b0032) (w 0x21400ac00b01c5 0x4f401682810086 0x524204817f0012 0xa400c80030022))) (q (q (w 0xfc34240118016 0x2c27986ae8033 0x23415c85e88043 0x2c00886b9001e) (w 0x8403d80190012 0x6600586cd0022 0xaa00ac4090029 0x44012821f007e)) (q (w 0x2c00c837f0d9a 0x1a400d4015802a 0x41c00b82c71276 0x137c1058650802f) (w 0x4a400e8047062a 0x4043cc809f03ba 0x14472806704b6 0xa400a84ef0012))))) (q (q (q (q (w 0x4400b86928033 0x2c012801909de 0x43c03687e2802f 0x3c35c85f3011a) (w 0x13bc0048693013e 0x5c0088029000e 0xd4407b8410800f 0x96c080800d06c2)) (q (w 0xf7443586b711ca 0x1afc004800b004a 0x5400280070006 0x1b404d40038052) (w 0xdc400780010212 0x1c299800b08f6 0x5400280070d7a 0xae2001c0030052))) (q (q (w 0x3c35c8001011a 0x1c00480110016 0x1c35e80030d66 0x60148015000a) (w 0x1af4008803f02c9 0x1400380010016 0x4a000c0150052 0xa400084670016)) (q (w 0x4233809f0012 0x7c001c0090052 0x1403d813c800b 0xc004800108ce) (w 0xc4800b0052 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h14 h15 h28 h44 h58 h59 h62 h64 h76 h79 h92 h100 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2550255 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1226 120),(R u79 Z2426 79),Z3986⟩,⟨(R u1 Z408 1),Z1580,(R u120 Z2691 120),Z4066⟩,⟨(R u14 Z793 14),(R u100 Z1801 100),(R Z3129 u62 62),(R Z4165 u62 62)⟩,⟨(R Z1037 u92 92),Z2135,Z3522,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2487 u108 108),Z4008⟩,⟨(R u76 Z499 76),Z1601,(R u120 Z2795 120),Z4090⟩,⟨Z883,(R u101 Z1889 101),(R (R Z3263 u123 123) u125 125),Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2221 u108 108) u123 123),Z3642,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),Z2606,Z4028⟩,⟨(R u76 Z547 76),(R Z1655 u92 92),(R u120 Z2893 120),Z4124⟩,⟨Z934,(R u101 Z1933 101),Z3313,Z934⟩,⟨(R u21 Z1131 21),(R u14 Z2344 14),Z3810,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1527,Z2649,Z4047⟩,⟨(R u14 Z676 14),(R u100 Z1749 100),(R u57 Z2928 57),Z4142⟩,⟨Z971,(R (R Z2032 u36 36) u56 56),Z3425,Z971⟩,⟨Z1190,Z2394,Z3901,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),Z2435,Z3992⟩,⟨(R u65 Z434 65),(R u79 Z1585 79),(R u37 (R u21 Z2710 21) 37),Z4071⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R u100 Z1865 100) u108 108),Z3226,(R u79 (R u76 Z810 76) 79)⟩,⟨(R Z1041 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3546,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1353,Z2551,(R Z4014 u62 62)⟩,⟨Z512,Z1614,Z2824,(R Z4099 u62 62)⟩,⟨Z898,(R u101 Z1896 101),(R u120 Z3295 120),Z898⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z3651,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1461 21),(R (R Z2615 u59 59) u179 179),Z4033⟩,⟨(R u79 Z555 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2904 120),Z4128⟩,⟨Z944,(R u37 Z1959 37),Z3320,Z944⟩,⟨(R u21 Z1144 21),Z2361,Z3823,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1541,(R u120 Z2674 120),Z4052⟩,⟨(R u14 Z684 14),(R u100 Z1753 100),(R u122 (R u121 Z2975 121) 122),Z4147⟩,⟨Z988,(R u120 Z2045 120),Z3488,Z988⟩,⟨Z1199,Z2409,Z3908,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1251 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3998⟩,⟨(R u14 Z466 14),(R u79 Z1589 79),(R u101 (R u85 Z2736 85) 101),Z4076⟩,⟨(R u76 Z822 76),(R (R u100 Z1869 100) u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u76 Z822 76)⟩,⟨(R u21 Z1052 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3606,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),Z4019⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2838 120),Z4115⟩,⟨Z906,Z1905,(R u120 Z3301 120),Z906⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3668,(R u85 Z1104 85)⟩⟩,⟨⟨Z141,Z1500,Z2630,Z4037⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 (R u65 Z1692 65) 101),(R u120 Z2909 120),Z4133⟩,⟨Z956,(R u37 Z1971 37),Z3325,Z956⟩,⟨(R u85 Z1159 85),Z2372,Z3865,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1557,(R u120 Z2680 120),Z4057⟩,⟨(R (R u14 Z695 14) u142 142),Z1782,(R u122 (R u121 Z2979 121) 122),(R Z4152 u62 62)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2054 100) 120),Z3498,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),(R u79 Z2415 79),Z3915,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2483 u108 108),Z4002⟩,⟨(R u14 Z478 14),(R u79 Z1596 79),(R u120 Z2790 120),Z4082⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R (R Z3258 u123 123) u125 125),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1064 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3632,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2590 u113 113),Z4024⟩,⟨(R u79 (R u76 Z543 76) 79),Z1634,Z2850,Z4119⟩,⟨Z922,(R u37 Z1911 37),(R u120 Z3307 120),Z922⟩,⟨(R u85 Z1109 85),(R u14 Z2333 14),Z3752,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1511,(R Z2643 u113 113),Z4042⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1730,(R u57 Z2924 57),Z4138⟩,⟨Z967,(R u101 Z1996 101),Z3351,Z967⟩,⟨(R u85 Z1170 85),Z2385,Z3871,(R u85 Z1170 85)⟩⟩,⟨⟨Z353,Z1566,(R u120 Z2684 120),Z4062⟩,⟨(R u79 Z776 79),(R u100 Z1796 100),Z3052,(R Z4158 u62 62)⟩,⟨Z1021,(R u57 Z2070 57),Z3506,Z1021⟩,⟨(R u120 Z1221 120),Z2420,Z3982,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1227 120),(R u79 Z2427 79),Z3987⟩,⟨(R u1 Z414 1),(R u79 Z1582 79),(R u120 (R u100 Z2692 100) 120),Z4068⟩,⟨Z797,Z1811,(R Z3208 u125 125),Z4166⟩,⟨Z1038,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524,Z1038⟩⟩,⟨⟨(R u1 Z44 1),Z1331,(R u57 Z2490 57),Z4011⟩,⟨(R u76 Z500 76),Z1606,Z2804,Z4092⟩,⟨Z894,(R u101 Z1890 101),(R u120 Z3292 120),Z894⟩,⟨(R u21 Z1077 21),(R (R Z2222 u105 105) u123 123),Z3644,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1452 21),Z2607,Z4029⟩,⟨(R u76 Z548 76),Z1656,(R u120 Z2894 120),Z4125⟩,⟨Z936,(R u101 Z1936 101),Z3317,Z936⟩,⟨(R u21 Z1133 21),(R u14 Z2347 14),Z3816,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1530,Z2651,(R Z4048 u62 62)⟩,⟨(R u14 Z678 14),(R u100 Z1750 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨Z972,(R (R Z2034 u36 36) u56 56),Z3427,Z972⟩,⟨Z1193,Z2399,Z3902,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1242 57),Z2439,Z3995⟩,⟨(R u65 Z437 65),Z1586,(R u37 (R u21 Z2716 21) 37),Z4072⟩,⟨(R u79 Z813 79),(R (R u100 Z1866 100) u108 108),Z3227,(R u79 Z813 79)⟩,⟨(R u21 Z1044 21),Z2170,Z3557,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1355,Z2557,Z4016⟩,⟨Z528,Z1620,(R Z2829 u56 56),(R Z4100 u62 62)⟩,⟨Z899,(R u101 Z1898 101),(R u120 Z3298 120),Z899⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),Z3661,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1462 21),(R (R Z2616 u59 59) u179 179),Z4034⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2906 120),Z4130⟩,⟨Z945,(R u37 Z1961 37),Z3321,Z945⟩,⟨(R u21 Z1145 21),Z2366,Z3824,(R u21 Z1145 21)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1551 u78 78),(R u100 Z2676 100),Z4054⟩,⟨(R u14 Z687 14),(R u100 Z1754 100),(R u122 (R u121 Z2976 121) 122),Z4148⟩,⟨Z989,(R u100 Z2048 100),Z3491,Z989⟩,⟨(R Z1205 u56 56),(R u79 Z2412 79),Z3909,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1256,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3999⟩,⟨Z469,(R u79 Z1591 79),(R u101 (R u85 Z2742 85) 101),(R Z4077 u62 62)⟩,⟨Z830,(R (R u100 Z1870 100) u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),Z830⟩,⟨(R u21 Z1057 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3608,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),Z4020⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1630 u64 64) u160 160),(R u120 Z2839 120),Z4116⟩,⟨Z908,(R u37 Z1906 37),(R u120 Z3304 120),Z908⟩,⟨(R u85 Z1106 85),(R (R Z2325 u105 105) u125 125),Z3670,(R u85 Z1106 85)⟩⟩,⟨⟨Z147,Z1501,Z2639,Z4039⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),(R u120 Z2910 120),Z4134⟩,⟨Z957,(R u101 Z1985 101),Z3326,Z957⟩,⟨(R u85 Z1166 85),(R Z2380 u78 78),Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1558,(R u100 Z2681 100),Z4058⟩,⟨(R u79 Z771 79),Z1785,(R u122 (R u121 Z2980 121) 122),Z4153⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),Z3500,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),Z2416,(R Z3916 u62 62),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2484 u108 108),Z4003⟩,⟨Z479,Z1597,(R u120 Z2791 120),Z4084⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),(R (R Z3259 u123 123) u125 125),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1066 85),(R (R Z2218 u105 105) u108 108),Z3635,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2594,Z4025⟩,⟨(R u79 (R u76 Z544 76) 79),Z1647,Z2858,Z4121⟩,⟨Z923,(R u37 Z1912 37),(R u120 Z3308 120),Z923⟩,⟨(R u85 Z1111 85),(R u14 Z2336 14),Z3756,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u14 Z1512 14),(R (R Z2644 u113 113) u123 123),Z4043⟩,⟨(R u79 Z657 79),Z1732,(R u57 Z2925 57),(R Z4139 u62 62)⟩,⟨Z968,Z2011,Z3359,Z968⟩,⟨Z1182,Z2387,Z3872,Z1182⟩⟩,⟨⟨Z370,Z1571,(R u120 (R u100 Z2685 100) 120),(R Z4063 u62 62)⟩,⟨Z777,(R u100 Z1797 100),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z4159 u62 62)⟩,⟨Z1022,(R u57 Z2074 57),Z3517,Z1022⟩,⟨(R u120 Z1223 120),(R u79 Z2421 79),Z3983,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1228 120),(R u79 Z2428 79),Z3988⟩,⟨(R u1 Z420 1),Z1583,(R u100 Z2693 100),Z4069⟩,⟨(R u79 (R u76 Z808 76) 79),Z1817,Z3211,(R Z4167 u62 62)⟩,⟨(R Z1039 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3525,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1335 u89 89) u92 92),Z2511,Z4012⟩,⟨(R u76 Z501 76),Z1608,Z2806,Z4094⟩,⟨Z896,(R u101 Z1892 101),Z3293,Z896⟩,⟨(R u21 Z1078 21),Z2276,Z3645,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1456 21),Z2610,Z4031⟩,⟨(R u79 Z551 79),(R Z1657 u92 92),(R u120 Z2895 120),Z4126⟩,⟨Z941,Z1957,Z3318,Z941⟩,⟨(R u21 Z1140 21),Z2356,Z3817,(R u21 Z1140 21)⟩⟩,⟨⟨Z179,Z1537,Z2656,Z4049⟩,⟨(R u14 Z681 14),(R u100 Z1751 100),(R u122 (R u121 Z2973 121) 122),Z4145⟩,⟨Z983,(R u100 Z2042 100),Z3428,Z983⟩,⟨Z1194,(R Z2406 u15 15),Z3905,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3996⟩,⟨Z459,(R u79 Z1587 79),(R u37 (R u21 Z2719 21) 37),Z4073⟩,⟨(R u76 Z820 76),(R u100 Z1867 100),Z3231,(R u76 Z820 76)⟩,⟨(R u21 Z1046 21),Z2188,Z3559,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1358,Z2560,Z4017⟩,⟨Z532,(R (R Z1627 u28 28) u160 160),(R Z2830 u56 56),Z4101⟩,⟨Z901,(R u101 Z1901 101),(R u120 Z3299 120),Z901⟩,⟨(R u21 Z1085 21),(R u37 Z2290 37),Z3663,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1470 u157 157),(R (R Z2618 u59 59) u179 179),Z4035⟩,⟨Z558,(R u37 (R u1 Z1677 1) 37),(R u120 Z2907 120),(R Z4131 u62 62)⟩,⟨Z946,(R u37 Z1969 37),Z3322,Z946⟩,⟨(R u85 Z1156 85),Z2367,Z3825,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1553,(R u120 Z2678 120),Z4055⟩,⟨(R u14 Z689 14),Z1763,(R u122 (R u121 Z2977 121) 122),Z4149⟩,⟨Z990,(R u120 (R u100 Z2049 100) 120),Z3495,Z990⟩,⟨(R Z1206 u56 56),Z2413,Z3911,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4000⟩,⟨(R u14 Z476 14),Z1592,Z2753,Z4078⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3609,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z88,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2566 u58 58) u178 178),Z4021⟩,⟨(R u76 Z541 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2840 120),Z4117⟩,⟨Z920,(R u37 Z1907 37),(R u120 Z3305 120),Z920⟩,⟨(R u85 Z1107 85),Z2329,Z3689,(R u85 Z1107 85)⟩⟩,⟨⟨Z153,(R u14 Z1503 14),(R (R Z2641 u113 113) u123 123),Z4040⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1712,(R u120 Z2911 120),Z4135⟩,⟨Z959,(R u101 Z1986 101),Z3327,Z959⟩,⟨(R u85 Z1167 85),Z2382,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1560,Z2682,Z4059⟩,⟨(R u79 Z773 79),(R Z1787 u36 36),(R u122 (R u121 Z2981 121) 122),Z4156⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2057 120),Z3501,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),(R u79 Z2417 79),Z3917,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,Z4004⟩,⟨(R u76 Z488 76),(R u79 Z1598 79),(R u120 Z2793 120),Z4086⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),(R (R Z3260 u123 123) u125 125),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1068 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3639,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2600,Z4026⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1653 u92 92),(R u120 Z2889 120),(R Z4122 u62 62)⟩,⟨Z925,(R u37 Z1913 37),Z3309,Z925⟩,⟨Z1129,Z2340,Z3773,Z1129⟩⟩,⟨⟨(R u76 Z175 76),(R u14 Z1514 14),(R Z2645 u123 123),Z4044⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1734 u36 36),(R u57 Z2926 57),Z4140⟩,⟨Z969,Z2020,Z3385,Z969⟩,⟨Z1187,Z2388,Z3899,Z1187⟩⟩,⟨⟨(R Z377 u136 136),(R Z1577 u15 15),(R u100 Z2689 100),Z4064⟩,⟨(R u14 Z791 14),(R u100 Z1799 100),(R u57 Z3117 57),Z4160⟩,⟨Z1027,(R u57 Z2080 57),Z3519,Z1027⟩,⟨(R u120 Z1224 120),(R u79 Z2424 79),Z3984,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1229,Z2429,Z3990⟩,⟨(R Z429 u137 137),Z1584,Z2700,Z4070⟩,⟨(R u79 (R u76 Z809 76) 79),(R u100 Z1854 100),Z3225,(R u79 (R u76 Z809 76) 79)⟩,⟨(R Z1040 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1341,Z2541,(R Z4013 u62 62)⟩,⟨(R Z510 u78 78),Z1609,Z2823,Z4098⟩,⟨Z897,(R u101 Z1894 101),Z3294,Z897⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3649,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1458 21),Z2613,(R Z4032 u62 62)⟩,⟨Z554,(R Z1658 u92 92),(R u120 Z2903 120),Z4127⟩,⟨Z943,Z1958,Z3319,Z943⟩,⟨(R u21 Z1142 21),Z2358,Z3820,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1539,Z2662,Z4050⟩,⟨(R u14 Z683 14),(R u100 Z1752 100),(R u122 (R u121 Z2974 121) 122),(R Z4146 u62 62)⟩,⟨Z985,(R u120 (R u100 Z2043 100) 120),Z3430,Z985⟩,⟨Z1196,(R Z2408 u15 15),Z3907,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),(R (R Z2457 u44 44) u176 176),Z3997⟩,⟨(R u14 Z465 14),Z1588,(R u37 (R u21 Z2720 21) 37),Z4074⟩,⟨(R u76 Z821 76),(R (R u100 Z1868 100) u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u76 Z821 76)⟩,⟨(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3560,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),Z4018⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2837 120),Z4114⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z3300,Z903⟩,⟨(R u85 Z1103 85),(R Z2299 u173 173),Z3665,(R u85 Z1103 85)⟩⟩,⟨⟨Z139,(R u85 Z1475 85),(R (R Z2619 u59 59) u179 179),Z4036⟩,⟨(R (R u76 Z612 76) u92 92),(R u37 (R u1 Z1678 1) 37),(R u120 Z2908 120),Z4132⟩,⟨Z954,(R u37 Z1970 37),Z3323,Z954⟩,⟨(R u85 Z1157 85),Z2369,Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1554,(R u120 (R u100 Z2679 100) 120),Z4056⟩,⟨(R u14 Z690 14),Z1765,(R u122 (R u121 Z2978 121) 122),Z4151⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2051 120),Z3496,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1213,Z2414,Z3913,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1305,(R Z2482 u108 108),Z4001⟩,⟨(R u14 Z477 14),(R u79 Z1595 79),(R (R Z2777 u56 56) u62 62),Z4081⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1876 37),Z3257,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1060 85),Z2214,Z3613,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1388 u89 89) u92 92),(R (R Z2567 u58 58) u178 178),Z4023⟩,⟨(R u76 Z542 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2849,Z4118⟩,⟨Z921,(R u37 Z1910 37),Z3306,Z921⟩,⟨(R u85 Z1108 85),Z2330,Z3696,(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u14 Z1506 14),(R (R Z2642 u113 113) u123 123),Z4041⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1729,(R u57 Z2923 57),Z4136⟩,⟨Z962,(R u101 Z1995 101),Z3328,Z962⟩,⟨(R u85 Z1168 85),Z2383,Z3870,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1562,(R u100 Z2683 100),Z4060⟩,⟨(R u79 Z775 79),(R Z1788 u36 36),(R u122 (R u121 Z2982 121) 122),Z4157⟩,⟨Z1016,(R u57 Z2067 57),Z3505,Z1016⟩,⟨Z1219,(R u79 Z2418 79),Z3981,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1313 u58 58) u154 154),(R Z2486 u108 108),Z4007⟩,⟨(R u76 Z489 76),(R u79 Z1599 79),(R u120 Z2794 120),Z4088⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z3261 u125 125),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1073 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3641,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1393 u89 89) u123 123),Z2604,Z4027⟩,⟨(R u76 Z546 76),(R Z1654 u92 92),(R u120 Z2892 120),Z4123⟩,⟨Z930,(R u101 Z1932 101),(R u120 Z3310 120),Z930⟩,⟨(R u21 Z1130 21),(R u14 Z2342 14),Z3774,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u14 Z1517 14),Z2647,Z4045⟩,⟨(R u14 Z672 14),(R Z1735 u36 36),(R u57 Z2927 57),Z4141⟩,⟨Z970,Z2026,Z3424,Z970⟩,⟨Z1188,Z2390,Z3900,Z1188⟩⟩,⟨⟨Z406,(R Z1579 u15 15),(R u120 (R u100 Z2690 100) 120),Z4065⟩,⟨(R u14 Z792 14),(R u100 Z1800 100),(R u57 Z3118 57),Z4161⟩,⟨(R Z1036 u92 92),Z2117,Z3521,(R Z1036 u92 92)⟩,⟨Z1225,Z2425,Z3985,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

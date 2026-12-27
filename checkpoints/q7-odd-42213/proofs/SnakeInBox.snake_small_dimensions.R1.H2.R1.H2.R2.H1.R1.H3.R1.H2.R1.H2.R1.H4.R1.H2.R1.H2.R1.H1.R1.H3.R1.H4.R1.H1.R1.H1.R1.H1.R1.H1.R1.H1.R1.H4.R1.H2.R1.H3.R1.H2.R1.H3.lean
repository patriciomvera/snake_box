import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 14295801989) (lf 495453140528414758)) (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 7315497029) (lf 16040911023)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 1532083) (lf 46734747664404) (lf 1153058410315284696)) (node (lf 33537051025429) (lf 106115557138605) (lf 6241820749) (lf 3326229))) (node (node (node (lf 1409359877) (lf 139647641436176) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 13893165191) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 5436465167) (lf 1153052362330144944)) (node (lf 6641530511650192507012) (lf 1098977826827436180) (lf 51682885648406) (lf 8255152189)) (node (lf 423372451980984334) (lf 8523341871) (lf 778319) (lf 3178801))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 14564335813) (lf 16712016101)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 1712209) (lf 2007219)) (node (lf 14429642887) (lf 8254890043) (lf 16711885015) (lf 9445881521099734106334)) (node (lf 4362346525) (lf 292768064666468384) (lf 6308986960) (lf 3195205))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 385059) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 29138736029715) (lf 15772319828) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 5839151123) (lf 16443547829)) (node (lf 720660063086346376) (lf 4094124085) (lf 14967070931) (lf 3260675)) (node (lf 29140078370853) (lf 581699) (lf 468429893160960036) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 9663963152) (lf 548871) (lf 548871)) (lf 810742502202318980) (lf 125907840311429) (lf 495452590436827174)) (node (node (lf 9731907717) (lf 15771959336) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 15906513101) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 17046683755) (lf 117108525670547) (lf 117108525670547)) (lf 33538661834773) (lf 117112149942421) (lf 2056315)) (node (lf 121508719763613) (lf 864795044787683500) (lf 121510666338508) (lf 3195173))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (lf 11745419399) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 5301739535) (lf 116561118134336) (lf 5301739535) (lf 5301739535)) (lf 7449600047) (lf 7449862223) (lf 1153051262549885104)) (node (lf 47830433718291) (lf 12819161239) (lf 122610110881943) (lf 8188035132)) (node (lf 4362346525) (lf 12953575599) (lf 8523604059) (lf 3309873))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (lf 128104447402149) (lf 14564335753) (lf 16712016041)) (node (node (lf 5570207763) (lf 876611) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 1712335) (lf 2023603)) (node (lf 13745439023113) (lf 12819341499) (lf 14564368537) (lf 9445881518900173848766)) (node (lf 4362346513) (lf 141300197744801) (lf 6308888608) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 1925325) (lf 13429720636300764741676)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 12953460905) (lf 14295916691) (lf 16712130775)) (node (lf 972865490711134344) (lf 4362575925) (lf 1810525) (lf 3350935)) (node (lf 55528088969221) (lf 1630403) (lf 128108474179749) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 10268844169) (lf 12080144436) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 15906611405) (lf 16040960209)) (node (lf 117108525703317) (lf 29140413874196) (lf 9003002018649834406036) (lf 8523833435)) (node (lf 8117414157133615890572) (lf 864795044384964764) (lf 1826911) (lf 3227943))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 14564253893) (lf 1908967)) (node (node (lf 44531361898505) (lf 12885778496) (lf 44531361898505) (lf 44531361898505)) (lf 11879702671) (lf 14966989007) (lf 811091)) (node (lf 5838659603) (lf 104465551376534) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 270361) (lf 17114325167) (lf 140202699612375) (lf 3309875))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 128104447385737) (lf 1044953874094915720) (lf 893035)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 11215841098488869093392) (lf 14027432081) (lf 1859795)) (node (lf 13745371906056) (lf 12819325083) (lf 6376104027) (lf 17249067201)) (node (lf 106113677861009) (lf 869299194305052832) (lf 15504023779) (lf 3342663))) (node (node (node (lf 22541666164743) (lf 1925155) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 1794243) (lf 1067481769849749676)) (node (node (lf 46730922074117) (lf 139652339056726) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 8043744303020015894674) (lf 2089207)) (node (lf 102814874558611) (lf 33538661785629) (lf 6241869909) (lf 3162383)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 8707908163813707907236) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 10846892702916925472774) (lf 12027664488512300269574) (lf 9076870068535266164902)) (node (node (lf 9887797121271134789636) (lf 125356405981236) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488437388) (lf 1695823) (lf 15906513073)) (node (lf 99516339626117) (lf 134702322458773) (lf 1761367) (lf 16846119099)) (node (lf 6375858199) (lf 4362592303) (lf 6376054863) (lf 3244331))) (node (node (node (lf 10000375941) (lf 10201423896) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 15638077639) (lf 15638257833)) (node (node (lf 7674566190327676371080) (lf 14227767363) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 16040714439) (lf 2023669)) (node (lf 10268893319) (lf 135252682260630) (lf 9076798001593970114710) (lf 141304358985919)) (node (lf 18143888220177) (lf 35738221944865) (lf 139652943790286) (lf 3244351))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 745549) (lf 1941739)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 5839167571) (lf 16712114405)) (node (lf 119307280507029) (lf 35738222026805) (lf 14967087323) (lf 3187075)) (node (lf 319523) (lf 1153027620231053472) (lf 59930430971973) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 105564391079976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 11289668610479358230546) (lf 46734814781461) (lf 2039929)) (node (lf 119859250954395) (lf 95507501207548606221221916) (lf 6241820701) (lf 3178773)) (node (lf 125905692598437) (lf 14295867589) (lf 1892455) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 15369543813) (lf 4058752127208773959718)) (node (node (lf 10268778631) (lf 125355600674856) (lf 10268778631) (lf 10268778631)) (lf 7315234853) (lf 7315628109) (lf 17114718415)) (node (node (lf 99516071190675) (lf 139653412798566) (lf 99516071190675) (lf 99516071190675)) (lf 1466515) (lf 50583239688212) (lf 1121531563521933528)) (node (lf 3394471143134332092428) (lf 106115557138589) (lf 6241820701) (lf 3277083))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 11342766215) (lf 15503909063) (lf 66527500754985)) (node (node (lf 112711552868493) (lf 139650057355316) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 6375989319) (lf 1071986469257216176)) (node (lf 7822230220957683957892) (lf 9002857884217955877012) (lf 47834259308566) (lf 7315628093)) (node (lf 423372451980951566) (lf 11732696719620923932718) (lf 1040479) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277356552) (lf 14027366537) (lf 136904835899561)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 5436465169) (lf 2056439)) (node (lf 963853893275631750) (lf 4228341811) (lf 14564384921) (lf 9445881521099734106302)) (node (lf 35736342700049) (lf 35738289045536) (lf 51683221176352) (lf 3227973))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 1695949) (lf 7315693645)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 102157552558725185994768402) (lf 16443416757)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 16846151899) (lf 3285391)) (node (lf 55528357437477) (lf 680003) (lf 486444291670442020) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 92368640737296) (lf 286739) (lf 286739)) (lf 1026919682631073957) (lf 125908377182341) (lf 131407277777063)) (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 17047576702) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 121510599237781) (lf 1040507)) (node (lf 6936696433977169445004) (lf 864795044787683484) (lf 121510666338460) (lf 3227941))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 15503581351) (lf 118211393151111) (lf 15638257893)) (node (node (lf 9961593105863934074886) (lf 117660629778496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4058562945784431820814) (lf 7449731087) (lf 1007715)) (node (lf 1677910023) (lf 16577454247) (lf 135804250415303) (lf 7248511036)) (node (lf 270365) (lf 17114341567) (lf 69825364418639) (lf 3162419))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 1044953874766020804) (lf 1908905)) (node (node (lf 5570224147) (lf 1925187) (lf 5570224147) (lf 5570224147)) (lf 26941055115281) (lf 14027448465) (lf 2056419)) (node (lf 18143619768329) (lf 12685107379) (lf 136903762026649) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 106115557105825) (lf 6174670880) (lf 3162439))) (node (node (node (lf 1122313) (lf 15301640227) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 1695939) (lf 15906676941)) (node (node (lf 29139004497941) (lf 14362173526) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 14698602707) (lf 2040055)) (node (lf 972865490711117960) (lf 35738221912093) (lf 6241869909) (lf 3178761)) (node (lf 55528894341157) (lf 1728707) (lf 130307497435301) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 47834057990151) (lf 9076870068535266394310)) (node (node (lf 11342585993) (lf 13087703092) (lf 11342585993) (lf 11342585993)) (lf 12684992653) (lf 14832738445) (lf 17248936145)) (node (lf 99516071190661) (lf 270245118056103956) (lf 9002984002601856041108) (lf 8523833403)) (node (lf 2214813719) (lf 1564735) (lf 6376087639) (lf 3309863))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 15637995717) (lf 15638257833)) (node (node (lf 44533509398541) (lf 15772155968) (lf 44533509398541) (lf 44533509398541)) (lf 12819226791) (lf 16040730831) (lf 811059)) (node (lf 5838659591) (lf 135252682358950) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 4362346513) (lf 1144019871287689390) (lf 140202699579599) (lf 3178813))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 1044953874766020744) (lf 909419)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (lf 11215908654132681342992) (lf 14027432081) (lf 1859763)) (node (lf 17593863946248) (lf 16845889723) (lf 6241869907) (lf 17249018049)) (node (lf 88521156264080) (lf 1153027620231151792) (lf 1053968771944571074) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 16643981347) (lf 13745036271621) (lf 13745036271621)) (lf 1925295) (lf 1925339) (lf 1957999)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 1744981) (lf 16577781975)) (node (lf 120407060603027) (lf 4094074925) (lf 6241869853) (lf 3244303)) (node (lf 88255274414894044026257412) (lf 55531042021381) (lf 9003056068993060733092) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 10847144907794593103878) (lf 12027736546106338197510) (lf 9076870067985174806694)) (node (node (lf 86321394720901) (lf 126455917625396) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 5436465223) (lf 17248886961)) (node (lf 117108525670533) (lf 846776247694688404) (lf 52232641470535) (lf 1144052309766652090)) (node (lf 279240770828025870) (lf 69823350956079) (lf 8523604055) (lf 3260715))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 216195324652584968) (lf 14027382921) (lf 16712016101)) (node (node (lf 7674638247921714299016) (lf 14228676692) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 13893165199) (lf 2056437)) (node (lf 118207768879239) (lf 1107989973884518550) (lf 14564384981) (lf 141304358887615)) (node (lf 35736342732825) (lf 292768064666468384) (lf 139652943757518) (lf 3277119))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 876621) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 6107603027) (lf 16712114389)) (node (lf 119307817394327) (lf 35738222026781) (lf 14832853203) (lf 3195139)) (node (lf 417827) (lf 1153027620096835744) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 9740061023700435124228) (lf 11274838056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703013) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 83417800140907063963435012) (lf 139653278580836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482931) (lf 51132995510293) (lf 141303956283609)) (node (lf 119859250946194) (lf 106115557187765) (lf 761933) (lf 3227925)) (node (lf 99517145063557) (lf 15369609413) (lf 61029942616135) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 83572547584016) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 125908377247941) (lf 468430992672604198)) (node (node (lf 11342520455) (lf 126455112319016) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 14027432133) (lf 17114718383)) (node (node (lf 117108257235091) (lf 16643981419) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 121510599237843) (lf 1153058410315186392)) (node (lf 88521223397525) (lf 106115557073053) (lf 121510733455517) (lf 3293467))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 15503532199) (lf 14430036103) (lf 66527500738601)) (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 7449731143) (lf 1153052362329948336)) (node (lf 1237015) (lf 1098981675319459988) (lf 51682885550102) (lf 8188166236)) (node (lf 1318945) (lf 12953575611) (lf 69825364451415) (lf 3244337))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 14564237449) (lf 15638241449)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 26941189333009) (lf 5436448785) (lf 2023651)) (node (lf 1253401) (lf 8254906427) (lf 136903762043033) (lf 9445881521099733975230)) (node (lf 2214797329) (lf 35738154827808) (lf 6308986912) (lf 3260741))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 1679555) (lf 7315693613)) (node (node (lf 29139004465171) (lf 139652204838996) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 14430150867) (lf 17114800375)) (node (lf 972865490711134356) (lf 35738221977645) (lf 14967070875) (lf 3293443)) (node (lf 29139809902597) (lf 811075) (lf 486445941139210276) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 98965710602256) (lf 548883) (lf 548883)) (lf 1026915284316102788) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 10268778629) (lf 139649252048936) (lf 10268778629) (lf 10268778629)) (lf 12684992677) (lf 15906480325) (lf 16040960233)) (node (node (lf 86321931657349) (lf 139654620758136) (lf 86321931657349) (lf 86321931657349)) (lf 32988906012708) (lf 9003002018649834406084) (lf 1007707)) (node (lf 8117288054694580748428) (lf 864795044787617948) (lf 121510666272924) (lf 3309861))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 15503515783) (lf 127008023044231) (lf 128108608659625)) (node (node (lf 113261375774854) (lf 125357211287616) (lf 113261375774854) (lf 113261375774854)) (lf 11879702695) (lf 4058707078566841466894) (lf 1007699)) (node (lf 5838675991) (lf 16577454231) (lf 122609976533143) (lf 2089087)) (node (lf 2214797329) (lf 140200686117039) (lf 6376054863) (lf 3227955))) (node (node (node (lf 1543626759) (lf 116558702215196) (lf 1543626759) (lf 1543626759)) (lf 128104984289447) (lf 972891882010476680) (lf 16712016041)) (node (node (lf 10134659219) (lf 1597547) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 14027448465) (lf 2056403)) (node (lf 144128933447761928) (lf 12685107355) (lf 16711884953) (lf 17249067257)) (node (lf 106113677893785) (lf 141300197728433) (lf 1859683) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 15435874339) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 1794255) (lf 15906676909)) (node (node (lf 46731190542357) (lf 15772336214) (lf 46731190542357) (lf 46731190542357)) (lf 12953460881) (lf 14430134419) (lf 17114783975)) (node (lf 1269787) (lf 4362575917) (lf 761947) (lf 3227913)) (node (lf 55528894275589) (lf 1859779) (lf 9003074085041039229124) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 56630151012359) (lf 9076870068535266394278)) (node (node (lf 11342651529) (lf 116560312827956) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 15906480269) (lf 17248936113)) (node (lf 117108257235077) (lf 32988905898004) (lf 9003002017000365523092) (lf 17114816731)) (node (lf 4228128795) (lf 4362592315) (lf 8523604059) (lf 3162411))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 13356277897) (lf 16712016103)) (node (node (lf 2951623176328392572936) (lf 136352327729216) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11745419407) (lf 14027448463) (lf 679987)) (node (lf 10268893331) (lf 135252682358934) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 270353) (lf 1581121) (lf 122610177982670) (lf 3244349))) (node (node (node (lf 9597689991) (lf 10469859356) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957412) (lf 1044953874766004360) (lf 876643)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 1712273) (lf 1728691)) (node (lf 17593863929864) (lf 9224227824150620029082) (lf 8255168603) (lf 141304291852480)) (node (lf 105563922071696) (lf 1153027620231151776) (lf 1876069) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 17046683683) (lf 22541666164741) (lf 22541666164741)) (lf 1925307) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 29139004465157) (lf 15301697636) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 51132995625029) (lf 2023655)) (node (lf 120409073885339) (lf 4094074909) (lf 6241820749) (lf 3260687)) (node (lf 99517413531813) (lf 11953868503918561476612) (lf 9003074083391570215076) (lf 3162479)))) (node (node (node (node (lf 106662426886276) (lf 15771762704) (lf 106662426886276) (lf 106662426886276)) (lf 11745435815) (lf 14430101703) (lf 1908841)) (node (node (lf 112709673787525) (lf 12080472116) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 6376005711) (lf 17248690353)) (node (lf 117110136348821) (lf 1098981675319574692) (lf 52232641372183) (lf 8255283293)) (node (lf 423355958903881742) (lf 8523358271) (lf 778327) (lf 3309867))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (lf 468400752277372964) (lf 14564253833) (lf 1908965)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 16040845519) (lf 2007267)) (node (lf 14429659287) (lf 4228358203) (lf 136903762043093) (lf 141304358756543)) (node (lf 2214830105) (lf 35738289143856) (lf 6376104017) (lf 3350935))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 745551) (lf 1925347)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 5704933395) (lf 16712114357)) (node (lf 88520954912905) (lf 4362575931) (lf 16846135515) (lf 3227907)) (node (lf 811043) (lf 1597507) (lf 486445941139456068) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 7315529805) (lf 17114718439)) (node (node (lf 83418980732527781374738436) (lf 15435915366) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 50583239802948) (lf 9445854497302812360920)) (node (lf 1286173) (lf 106115557187741) (lf 6241755165) (lf 3277077)) (node (lf 125906229469349) (lf 13758931077) (lf 61029808136231) (lf 3342703))))) (node (node (node (node (node (lf 286727) (lf 85771570872336) (lf 286727) (lf 286727)) (lf 125906229436549) (lf 117111747289221) (lf 495453140528185382)) (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14832771277) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 16644923512) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 119311307530389) (lf 1153058410180968664)) (node (lf 103914654638229) (lf 103915996946589) (lf 121510330736797) (lf 3178789))) (node (node (node (lf 1409392645) (lf 92369177608216) (lf 1409392645) (lf 1409392645)) (lf 127004935774343) (lf 15503777927) (lf 15638257893)) (node (node (lf 1140973575) (lf 13087801408) (lf 1140973575) (lf 1140973575)) (lf 7449468967) (lf 5302181903) (lf 1153052362061512880)) (node (lf 1677910035) (lf 12013854871) (lf 122610110881991) (lf 8188166204)) (node (lf 2214830105) (lf 140200686117051) (lf 6376087639) (lf 3260721))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 15638143185) (lf 2040041)) (node (node (lf 3422724115) (lf 15436636262) (lf 3422724115) (lf 3422724115)) (lf 35737416622097) (lf 1513254010252525584) (lf 2023635)) (node (lf 18143619768341) (lf 4501284810151336230938) (lf 16711885013) (lf 9445881521099197104318)) (node (lf 4362346521) (lf 106115691421857) (lf 51683221176352) (lf 3293509))) (node (node (node (lf 13356032135) (lf 14227767331) (lf 13356032135) (lf 13356032135)) (lf 876603) (lf 1794253) (lf 7315497005)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 106114751733905) (lf 14698586323) (lf 16712130791)) (node (lf 972861642219094152) (lf 35738221977629) (lf 9224371956933029675162) (lf 3326211)) (node (lf 55528894308389) (lf 1614019) (lf 130307497681061) (lf 3342673)))) (node (node (node (node (lf 9518817198302440767492) (lf 105562780467216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026919682362613892) (lf 1630279) (lf 127008828350631)) (node (node (lf 11342520453) (lf 105565196386356) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 13758931085) (lf 17248936173)) (node (lf 99516339658901) (lf 32988906012692) (lf 8117540287063797563540) (lf 1007675)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 121510263619740) (lf 3211559))) (node (node (node (lf 2508919334607006007301) (lf 13087473688) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1035923583082487942) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14027448519) (lf 1007667)) (node (lf 47830433718279) (lf 16577257623) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 4362346521) (lf 17114325179) (lf 8523604055) (lf 3277107))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 1044949476048404616) (lf 1925227)) (node (node (lf 10403094675) (lf 1925315) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 1712333) (lf 2056371)) (node (lf 17593863946260) (lf 16845873339) (lf 1117012018962530456) (lf 141304358969537)) (node (lf 106113677893777) (lf 141300197728417) (lf 6913040483) (lf 3293511))) (node (node (node (lf 22541129293831) (lf 876579) (lf 22541129293831) (lf 22541129293831)) (lf 1925293) (lf 1925327) (lf 15906480301)) (node (node (lf 29138736029701) (lf 136353804124246) (lf 29138736029701) (lf 29138736029701)) (lf 7084346957107568115856) (lf 14698569875) (lf 17114783959)) (node (lf 10404369013426366930962) (lf 4362575901) (lf 6241869853) (lf 3260685)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 9003074085041039229092) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 56630687883271) (lf 9076843046387410583718)) (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 8707854109071898083468) (lf 17248919761)) (node (lf 117110136316053) (lf 103915996881045) (lf 9003002018649834291348) (lf 17114816699)) (node (lf 4228128791) (lf 69823350956091) (lf 778331) (lf 3195179))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 14564335815) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 139650862661696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 14966972615) (lf 67076786634802)) (node (lf 118207768879251) (lf 135251876954262) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 532513) (lf 35738356260913) (lf 139652943790294) (lf 3211583))) (node (node (node (lf 10134560903) (lf 15771861020) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 647245) (lf 1007723)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 1728595) (lf 9224480056518695862450)) (node (lf 88520954929301) (lf 1548349) (lf 4501428942933745877018) (lf 3162371)) (node (lf 303139) (lf 9445602264933595480224) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 128655344124076) (lf 1679437) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 51132995624981) (lf 2023639)) (node (lf 102265051635858) (lf 4094009373) (lf 761941) (lf 3293455)) (node (lf 95119098552453) (lf 11953940561512599404548) (lf 9003074085041038983332) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 15503843527) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 7449747535) (lf 1153052362330144976)) (node (lf 117110136283269) (lf 1098981675319574676) (lf 51682885648454) (lf 8255283261)) (node (lf 423372451980984342) (lf 8523341883) (lf 8523604047) (lf 3326251))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (lf 468396903785332744) (lf 15637995657) (lf 15638241449)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 2007251)) (node (lf 14429642899) (lf 4094124059) (lf 119311441764505) (lf 140203773386943)) (node (lf 2214830097) (lf 35738289143840) (lf 6376103969) (lf 3178821))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 876623) (lf 2056427)) (node (node (lf 15944596496403) (lf 14227955796) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 6107619411) (lf 16443547861)) (node (lf 119307817394325) (lf 33539064504349) (lf 14832853147) (lf 3252619)) (node (lf 1351717) (lf 565315) (lf 486445941139456036) (lf 3178833))) (node (node (node (lf 9731907719) (lf 116559507521576) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 6241755205) (lf 16040911055)) (node (node (lf 83418980840616371454885892) (lf 15772467302) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 50583239802900) (lf 1153058410315284712)) (node (lf 33537319477275) (lf 103916399665309) (lf 761885) (lf 3293461)) (node (lf 125905424130181) (lf 15369674949) (lf 495453140528414790) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e20885990a3d 0xcc619886c90671 0xc9219cc0f3029d 0xcd218dc31b0d82) (w 0x7ec18d432585f6 0x1c2c39a49118232 0x245626c85209227 0x245e146828f0315)) (q (w 0x246639286ad09f9 0x246e1d383ad04ed 0x103248ec6ad0e69 0x149248fc6e10dc6) (w 0xe0c18f49218b3a 0x1bbc2d9852e9247 0x249e2bd85c4924b 0x17c62f886bd0bed))) (q (q (w 0x17de36486d30c29 0x33e0c280cf02ed 0x6340c8834d02f5 0x61635a852082ef) (w 0x143e28b86bf0a1d 0x14ca28bc4d909fd 0x1c2c39449298dde 0x14c436385369257)) (q (w 0x14de20085128a63 0x3ac187492d823e 0x24c60968920925f 0x2252499c5cf0bfd) (w 0x22a249ac8a10a8e 0x238a49bc8b50a8e 0x20c249cc54d0a92 0x24ee49c883d0a8e)))) (q (q (q (w 0x1c1a49ec5491129 0x1ae4382493f8c8e 0x200c3ea47078e0e 0x250e36d86fc9283) (w 0x22a24a2c64d0e0d 0x19142f649478a92 0x252e21185349293 0x147c4a6c6ad0e61)) (q (w 0x7f447b8276929f 0x1094298495183ea 0x1d8e3b1877492a7 0x9da3bac6470e0d) (w 0x45c426495583ea 0x1b2418f4957908a 0x256e087816092b3 0x22824aec2df04ed))) (q (q (w 0xfe4287495f8a9a 0x258e17483da92c3 0x259637286e911e1 0x259e43f811710ed) (w 0x238a4b4c6eb0e05 0x23924b5c8a1022e 0x1f6a4b6c8a3022e 0x9a4230879d0fda)) (q (w 0x196c342827692df 0x25ce111833692e3 0x25d608582ff063d 0x129e25384ab129d) (w 0xf4a255c64d0e05 0x109400e494f85d2 0x25e60fa831a92ef 0x1e7e13487690f3d))))) (q (q (q (q (w 0x109438186bf0a69 0x1394288497b8dd2 0x25fe378833492fb 0x88c19849818756) (w 0x261618183349307 0xf0a4c3c6b30bc1 0x44444a49898726 0xc7a4abc957021e)) (q (w 0x2636371898b85f6 0x263e228848508a5 0x724c8c28704ed 0x153447748d391a6) (w 0x42428749938a86 0x17224cac3f90b0e 0xc0c00e49978b36 0x266e37a86189333))) (q (q (w 0x9da4cec21d0661 0xfa44bb499f875e 0x2686174825a92ef 0x1cd24d1c4d90a01) (w 0x1b5419b49a58e22 0x1bc419b49a78d8e 0x26ae35a85009353 0x1c023cec79d04d1)) (q (w 0x89c12c49ad8dca 0x12e434549af8c72 0x109c4cc83369363 0x159a4ccc2250dea) (w 0x96a4d9c4ef02e6 0xf624dac2df03ea 0x247429049b785d2 0x734087816a9373)))) (q (q (q (w 0x26f637b83369377 0x192c12d82910d41 0x4e409a801c937f 0x192c17482589383) (w 0x270646b89c09387 0x27162bf83750e51 0x1b5a4e3c57f0e51 0x161c4b049c98aba)) (q (w 0x273604881629397 0x273e260806b08a9 0x22aa4e8c09102d1 0x1d3441f49d38ea6) (w 0x275e3a988a893ab 0x276608681010039 0x20524edc10d02d5 0xffc2f949dd859e))) (q (q (w 0x278638c86d693bf 0xfe44f1c4cf08a9 0x279e1ba830c93cb 0x1c0a4f4c70b13a9) (w 0x27b636d89eb8a8e 0x1ca24f7c6b5061d 0x167428f49e993d2 0x27ce0db85c493e3)) (q (w 0x250623089410fed 0x77c11e49f58cf2 0x27e63a686fc93ef 0x1b6c30686e70e05) (w 0x27f61ce83c293f7 0x1ffc3ae49ff836e 0x280e00787991403 0x166c502c39d1225)))))) (q (q (q (q (q (w 0x3c50087d6940f 0x281c4194a0188c2 0x14f437f87531056 0x1b6c30686e713f6) (w 0x25564aa832093f7 0x177a504c7ff0fad 0xbec1904a0b8d56 0x1bfc4fd89d4941b)) (q (w 0x275630686e70db6 0x13644fdc59b0a3d 0x28460e485ca941f 0x1722509c1e70bc1) (w 0x1da43b34a158b46 0x1da617f80da8ecf 0x285e27e86b10bb9 0xc7c08c81070039))) (q (q (w 0x20a441182fb1433 0x286e1ab836906de 0x1ca250ec3010dad 0x15dc03383e91436) (w 0x1d4c41589d51062 0x286e3a6883f0e16 0x1d4c415836913d1 0x15dc50d86dd1052)) (q (w 0x8f24f4c9d51062 0xc0413b4a1b83ce 0x28862c88a04943f 0x288e2bc80f709fd) (w 0x20c426c840f13f5 0x1b7437f4a2593aa 0x28a60ef8310944f 0x27a430686e70dfd)))) (q (q (q (w 0x28b61b487289457 0xe941ea4a2f8e16 0x289421188329463 0x10dc3534a25907e) (w 0xeac4f9882a9467 0x1aec3a087430b22 0x184437385771456 0x28944f489d51062)) (q (w 0x27a60e385c493ab 0x28960d2835707ad 0x1a84257866f08e9 0x1a7a515c3e90d4e) (w 0x11cc13b86a70516 0x149c1d785b5086e 0x1aec3a08743096e 0x1b9c11586ff0e0e))) (q (q (w 0x1bf251ac6110c1a 0x9da51bc6db0a7a 0xda41e24a398e2e 0x28f609681529477) (w 0x28fe35082c10789 0x28fc520c6610e4d 0x184430681c706d2 0xbb440a4a3f8e16)) (q (w 0xb040f3823b00ee 0x290e09281528477 0x8ee43f82130475 0x28ca522c0ad0179) (w 0x22a430882250476 0x225436c88db147e 0x1bfc36d87070dba 0x1b6c472860d0dce))))) (q (q (q (q (w 0x275430686e70dfe 0x3b4422423b946a 0x28fe26085ca9467 0x17bc523c6610e49) (w 0x292e35684fe9493 0x1d763af875d001d 0x23ec3afc6d91491 0x13fa524c1df03ce)) (q (w 0x293e0798a4d8d6a 0xc42528c6d90bd9 0x29260798a4f1492 0x2922527c6d90dfd) (w 0x183c306888d1496 0x3cc51a82250aee 0x2932524c23b13aa 0x1d7c4734a4b8aee))) (q (q (w 0x292c18881df03ce 0x145c307860d0846 0x3cc52485770e16 0xf4a307c23b13aa) (w 0xc423afc2b3055a 0x108c4404a49949a 0x15dc07985170c1e 0x183e4ea823b044a)) (q (w 0x1a8435384890ce1 0x29362d185c49497 0x228c2118a0f112d 0x1ca2529c40f0dba) (w 0x294c37f4a5586ae 0x1b9c51a823b0c1e 0x1dc0a9423b8c1a 0x28d627589e08c1f)))) (q (q (q (w 0x1c92529c79f0ff9 0x28fc3514a578902 0xbec18e4a598aee 0x297617d889e94b7) (w 0xf4252fc22104ed 0x280c1344a6185ce 0x298e1018a5a9407 0xc3a532c753116d)) (q (w 0x28b41b480f30d5e 0x299e43c8877145b 0x29a63a9874d116d 0x1c923ccc79904d1) (w 0x1772535c4ff0d5a 0x1f5c2304a6d8d56 0x29be1bd82768faf 0xdfe1c3837f04ed))) (q (q (w 0x197c367834f12a9 0x29c6356872892ab 0x26ac1884a7389fa 0x29de01e831e94eb) (w 0xc4253cc28d063d 0x3cc5194a7b81e6 0x29f604f82989467 0x140253fc09b0321)) (q (w 0x6f44234a8187de 0x1abc39a4a83838e 0x1d643ab800e950b 0xbec1bf8a188eaf) (w 0x286606c86d68eb3 0x53a543c5790a2d 0x103c4984a89825a 0x2a362bc85c49517))))))) (q (q (q (q (q (q (w 0x2a22547c1bd0b89 0xeac3a14a918362 0x2a5609285249527 0x225c54bca2d13a5) (w 0x2a6636e85771516 0x28e254dc3930649 0x76c53d4a398cbe 0x15dc54b4a9d83ae)) (q (w 0x2754211823b1516 0x2a7e2c885c4952f 0x1ab4394836f13a5 0x8ac3ac884f09fe) (w 0x2a642bb806707d2 0x2a2c54b889711da 0x2a864ea84230476 0x213c3acc22b0eb1))) (q (q (w 0x2a5c44b8aa101da 0xfa454c8a8b11da 0x8ec21189d500ce 0x2a5e18083549517) (w 0x294a54cc0dd029d 0x1cd41548679072e 0x102c2f94a538e62 0x183437389ea9543)) (q (w 0x1712551c6dd13d7 0x24ac4724aa58b36 0xdbc2bf823b0e9a 0x2132553ca8b1546) (w 0x1b744708aa70eb2 0x2a8c54583e900ce 0x2a2c551823b13ae 0x2a8e36083348eb3)))) (q (q (q (w 0x1722553c0ef02a9 0x28ec1648a53093e 0x237c43385f90e62 0x1c2c3a988a9038e) (w 0x23942cd874d11ca 0x2754112887f0e9a 0x2a2c11d8759112a 0x1d661b48a408477)) (q (w 0x2a2c11d842311b1 0x275635787288477 0x1ad44fd4a41861e 0x2a2e38589c494a7) (w 0x1c0a554c2f10669 0x102c2874aab8a7a 0x2abe2d18912955b 0xc400e4ab1873a))) (q (q (w 0x22042cd888c8063 0x13a418186d69567 0x8ec36d89ea956b 0x27ae04380b88477) (w 0x152c55bc6db0e05 0x2aee2a287029573 0xc3255ec0f7061d 0x14cc4784abf86d2)) (q (w 0x29a44f985910b3a 0x23942bb86fb0d7e 0x24844784a698db6 0x103c5348125027a) (w 0x274c2d185249243 0x4942d1840f13e6 0x149446c4a69827a 0x49409e8a690aee))))) (q (q (q (q (w 0x63a534c5a3081e 0xd441a480db0062 0x5940b381cd0766 0x15dc2bf884d13b2) (w 0x6ac2e240318ad2 0x2b0e0d285c49583 0x211a4ecc9d902ca 0x27cc56089d90ea6)) (q (w 0xfa43738aa30062 0x1bec36d86c10d7e 0x248436d8a690b46 0x8ec033822b0dce) (w 0x1bee27285328063 0x1c2c39a839d13ad 0x2ae42078a0f0b46 0x248611d860d0dce))) (q (q (w 0x23642bb89f313a5 0x18343738ab91242 0x1b9c55d85a30476 0x2486018823b0c1a) (w 0x29944e9c59d13e5 0x23942a2857711e2 0xc44908ab90e06 0xc611d860d0dce)) (q (w 0x1d2a490c09b13d5 0xf124ebc717075e 0xdd442349d9859e 0x283e356851e93d7) (w 0x1c0a018c74d0061 0x168c4f94a658dba 0x29ba55dc57714d3 0xa341c64a6f8702)))) (q (q (q (w 0x2b1e06c84f0958b 0xe42564c59d0b89 0x1c121c5c38b04da 0x8ec30686e70a9a) (w 0x152c4a140318062 0xe461f7850e8477 0xf12382c4e50a25 0x1cd24a1c36f0376)) (q (w 0x1ca2565c5af073a 0x2b3e1ba8acd8b06 0x2b4618886b30bbd 0x2b4e35384890d41) (w 0x2b2555c6db1555 0x191c3814ad5856a 0x233c56386d695af 0x2b1e32f84730cba))) (q (q (w 0xf6256cc63b0dfd 0x160c27f4adb85b6 0xb8c346829895bb 0x18a42e886168533) (w 0x440a1468d8dce 0x27c0c84adf8026 0x2b8e360833295c3 0x296a572c68904ed)) (q (w 0x13b429a4a7794ee 0x234a573c6f7027e 0x245444a4ae9827e 0xe1413b4aeb8db6) (w 0xb8c13b4aed86fa 0x2bc617183da95df 0x1f843e0c8030f81 0x2b363858acc95e7)))))) (q (q (q (q (q (w 0x2bd60328067066d 0x296c066803d11a5 0x25ba57bc2fb063e 0x185257cc6750cee) (w 0x18d43814afb8ba2 0x2bfe159822e95fb 0x2c0636a89a7066a 0x2bfa581c05902d1)) (q (w 0x14d419b833515ea 0xd41904aff827a 0x2bb2582c11302d6 0x2c1e1ec83db0752) (w 0xb6c13b8aed1461 0x29ba518cb0705c6 0xe045784b0985b6 0xab409c822e95e3))) (q (q (w 0x276a585c333066a 0x103c30d4b0d811a 0xe4c4894b0f8ce6 0x1d0c30583329623) (w 0x183419b460b8756 0xcda306c13d0a6a 0x592589c213024a 0x1c0a58ac1690066)) (q (w 0xd245624b178db2 0xf62562c321063e 0x49419a4b19855a 0xe941d48aee9637) (w 0xcca577c3d507b6 0xeac1994b1d8456 0xfbc2f04b1f8de2 0xcc01a831a9643)))) (q (q (q (w 0x2c9633986129647 0x2642593c5af1225 0x16c30b4991855e 0x2cae08b85129653) (w 0x2b6a596c5af1229 0x1b4c18e4adb9236 0x19f43a04b2f8d7a 0x1af436983209663)) (q (w 0x1b8c2728b2a9667 0x1d9e3b3800e966b 0x174431386f30c2d 0xea458c8332966f) (w 0x1aec35c8a929633 0x4f459688ec9527 0x8b419b4b39824a 0xf641d48a6e9677))) (q (q (w 0xd241d94b3d87b6 0x1a1433e822e967f 0x2d0637887430666 0xe324cfc3b1133d) (w 0x81c1904b4384e2 0x19cc3a14b458dc2 0x2d2615b8332968f 0xbec19282b3066d)) (q (w 0x2d362e786009697 0xc9258ec6f51639 0x2d2c59f4b4f8dea 0x29e41904b51864a) (w 0x2d4e1b78acc94f3 0x18125aac99f0649 0x2d4418f4b578b9e 0x1bc45aa4b5185f6))))) (q (q (q (q (w 0xeac378832496ab 0x2d6e51c874296b3 0x144c5aec3ff0419 0x18c1994b5f8642) (w 0x2c962078b2496c3 0xe3e1358271071d 0x1cca5b1c6cf0e85 0x1a1451c4b658e16)) (q (w 0x214a5b3c7490e8a 0x28243e14b6986de 0x2dae1fb8a0988c2 0x2c2659e8b0915dd) (w 0x1d2259ec6cb0be9 0x8323a3c7470d86 0x2b523a4c03b051e 0x197c38d4ad580be))) (q (q (w 0x1a2e32d868a8e37 0x174a217c3e9085d 0xfac27845d387da 0x10361f3840c89e3) (w 0x19c248fc3e7123d 0x196c4d846718cb2 0x2db636e8a5a9363 0x28da5b7c6eb0649)) (q (w 0x1b745064a378dd2 0x2dc63758a26941b 0x2cd2555c6e91555 0x43c4914b358a7e) (w 0x19a632886689247 0x86a10cc1d90431 0x76c17c421b83b2 0x138e1f184e285f3)))) (q (q (q (w 0x10621fbc3df07ed 0xf8420d441987c2 0x7be0eb81ee8837 0xfd233dc6530cf5) (w 0x194c33c43f587be 0x7c60eb81f08cf3 0x26ba0f9c1d703e5 0x1b7c4ef49af810a)) (q (w 0x24860e5892093bf 0x2a8a550c6df1541 0x1b8c5954aa38dd6 0x25ee2a0897a9657) (w 0x26fa571c6b915c5 0x9bc51549bf85c2 0x255635d89549457 0x2662580c6c71601))) (q (q (w 0x16ac253499987d2 0x2dce2bf8ac0894f 0x182a306c6f30c19 0x194c57c460b8de2) (w 0x1d963b2800e95f3 0x3a3adc75b001d 0x1e54134400f8ec2 0x1e563cb82688ec3)) (q (w 0xbe2134c79b04d1 0x1ebc17c47978f5a 0x1eb63d882f88f37 0x118217cc7ab05f1) (w 0x1f5423047ab8fa6 0x1ec63ec84608f5f 0x11823e9c7db08c1 0x1fac27144618fba)))))))) (q (q (q (q (q (q (q (w 0x138e3f484e28fab 0x1f2a3b8c8010ee1 0x20043fa47cb9002 0x1d8640087608fb3) (w 0x1eaa17cc80105f1 0x200427147ab9002 0x1e26401878889c7 0x1e523adc8030eb5)) (q (w 0x200c3d747959006 0x1db63ff876c8f5f 0x1e2a3bdc7ff0ef5 0x1ffc3c8478b8ffe) (w 0x1f0e3ff87c28f23 0x1e5a3e6c7ff0f99 0x1fe43e247978ffe 0x1dbe3fc876e8f8b))) (q (q (w 0x3a3d3c7f90f4d 0x1fe4134400f8ff2 0x1ec63fc87b084d3 0x1dfa3bbc7ed0eed) (w 0x1fb43c2477f8fda 0x1f1e3f687c68f0b 0x1f923e7c7ed0f9d 0x1fb43b247db8fda)) (q (w 0x1f4e3f687d28ecb 0x723c0c7bd0f01 0x11ac00e47bd919e 0xfae1f5801c88d7) (w 0x721f3c3e70039 0x233400e47dd90ca 0xf761ee801c8fcb 0x721f4c3e90039)))) (q (q (q (w 0x119400e43ed87da 0x11c6238801c88cb 0x723f4c87d0039 0x22ec00e47eb9186) (w 0x1fd6453801c8fdb 0x723fcc8d70039 0x231c00e47ff917e 0x200e417801c9003)) (q (w 0x72417c8930039 0x212c00e48139026 0x6e00d8474803b 0x11d200ac01508e9) (w 0x1bdc57f40198032 0x212e0f38ad088eb 0x219609c81350fe9 0x1b4439586610be9))) (q (q (w 0x1b7c28785130ad2 0x224e0f385e490fb 0x229e0f389870619 0x22ee17a82f31405) (w 0x22fe18a830f03ca 0x230e31e83ff08a9 0xc8453c80350419 0x6400d88d2918f)) (q (w 0xf9a466c907002a 0x234a467c139026a 0x185a46bc139026a 0x8424c3c2250dea) (w 0x18e44d78257050e 0xe3418f49af844e 0x2b46367871714f2 0xefa57fc99f12fd))))) (q (q (q (q (w 0x4543f44b75873a 0xd9c5ba4b77820a 0x9fc240896e96f3 0x2dee2ef85e10ca2) (w 0x2df6319867d0d41 0x16b62d685a70fa5 0x4e446783e908a1 0x7ec1904b7f826a)) (q (w 0x2b4635d8ad09703 0x2e0e33e86330bed 0x1fa25c2c3ef0bb9 0x20ba5c3c139026a) (w 0x18525c4c139026a 0x2e3633e8b8b844a 0x14525c7c3ad07b1 0x1efc1fa4b9187de))) (q (q (w 0xc6c3a481909727 0x177c3558724972b 0x137426d8a00972f 0xc6c0ef85e09733) (w 0x140c27e80dd0d62 0x2e762c885389737 0x1c024d5c9ab061d 0x2e7e37486db0a7a)) (q (w 0x2e8610a82171405 0x26925d1c39307a1 0x41c3f649a58b2a 0x2e9e2cb85c4974b) (w 0x2ea60ec81d70479 0x2eae2b585950b89 0x2c4e11e8b13029d 0x53a5d6c56b174d)))) (q (q (q (w 0x17125d7c0e3024e 0x16c44664bb18ad2 0x2ed6007877c9767 0x17742ef81e907e9) (w 0x77c06e8b12976f 0x1bdc17d8a5b063e 0x2ee629d85109627 0x47c1ee4bbb823a)) (q (w 0x10842264bbd8216 0x249620e8924977f 0x1d925e0c11f0a21 0x6c3fa4bc381be) (w 0x1fe25e2c0150032 0x2f1e48580150032 0x2f2604d8089017d 0x1d407883f3005d))) (q (q (w 0x4ac0a9402f83d2 0x177c4354bcb80e2 0x214a5e6c1d703ba 0x5043fc4bcf8846) (w 0x2f4e2bb85ca97a3 0x2f5632886570e4d 0x1d2a3d9c7b306f1 0x173c10d4bd78756)) (q (w 0x2f6e32b872497b3 0x13943718bbb108d 0x2f7e03a83f497bb 0x1ca25f0c2430bca) (w 0x2f961b18be38e1e 0x2332496c6e31259 0x144449285850b0e 0x1b8c08e84e50a76)))))) (q (q (q (q (q (w 0x2ba60a08ae897cf 0x2fa614f82a30e65 0x2fae1f183df09f9 0x2fb614f82a30e6d) (w 0x28025f7c6730d49 0x2fce5d68bf18256 0xc8a5fac0dd02a9 0x13c11f4bf785f6)) (q (w 0x1eba5fcc07102a6 0x2fee26387e1175a 0x1e825fec6790e61 0x17925ffc2d30ec2) (w 0x1eac3ef4c018056 0xf945db4c03898e 0x131c3f087c10f5e 0x1bcc211852e8f83))) (q (q (w 0xfd43b387c8976f 0x262a602c3df0056 0x14ec2994c0781ba 0xac0aa4c0989ca) (w 0x30363778c089817 0x1e62607c6550bbd 0x1cca608c3430f2e 0xe045b34c138cf2)) (q (w 0x30563a883ab07a6 0x2f6a60bc6b30c09 0x75c11f4bdb8ca2 0x9f43954c1983b2) (w 0x285a60ec6651837 0x2fea60fc66307e2 0x2fac2e5849d17b6 0x1f6c2634c21983e)))) (q (q (q (w 0x30961ae8be29847 0x306401780e317e5 0x1dc059815502a6 0x2f6c5f58c1f1842) (w 0x131a017c5cb093a 0x1c3c3ed87250cc6 0x2f6c1698bff0f52 0x2ce2e5849d183a)) (q (w 0x2314330867d0d49 0x235430185dd0ea2 0xf841ef83e5114a 0x2f6c2cb8c028c07) (w 0x172c2608603093a 0x11e4536872497e7 0xa745f94c218cc6 0x308416080b30546))) (q (q (w 0x1ea2059c1b10b96 0x178416983f50f8e 0x140eb81dd04c2 0x172c6108c1d0166) (w 0x308c3ce40b38362 0x172c610849d17b6 0x2bcc2634bf3984a 0x7742f083f515e7)) (q (w 0xb0c5f9800503ae 0x308424e8c1d0166 0x1ada059c1b10b96 0x2ed407f4c1d8bae) (w 0x22a460688b6976b 0x2f642f04c0d859e 0x2fc43c981e9047e 0x23525eccc190fa6))))) (q (q (q (q (w 0x30145ec8c2396b2 0x30c60685970256 0x5540a98c19024a 0x30840598077058a) (w 0x172c24e85a3005e 0x2ce5ed85910362 0x2cc5ecc1b10b89 0x303602886048167)) (q (w 0x309e151829d1699 0x30a603a80f102a9 0x2e62615c5cf0bbd 0x2fac27f850307e2) (w 0x128c25485fe985b 0x302e03a8c0a985f 0xfd2606c04f1819 0x19f43534c3188f2))) (q (q (w 0x30d62e785dc9867 0x300261bc16f0341 0x12840554c0183d2 0xb4c12f83a30346) (w 0x1dce3dc87730f4a 0x1eec169825f0745 0x2ac3b887630f42 0x3140cf819d0942)) (q (w 0x53c03a87730eba 0xf4a3b1cbcb02a6 0x120c2f247718756 0x324271477388fe) (w 0x9da27bc4f70aa6 0x1fdc6094553813e 0x19544b787af072e 0x1dcc2ef8c2b0d56)))) (q (q (q (w 0x195c32987308f73 0xe5c38987349827 0x30ee0958bb49873 0x22a261ec4fb1809) (w 0x19f43a34bdd97ba 0x310626a86a2987f 0x108c3094c438c62 0x311e33e8631188b)) (q (w 0x682624c5cf1819 0x1e641ca83bf067e 0x113a19fcbcb0eba 0x49c19f4c4b89aa) (w 0x13dc0658150989b 0x1c9c2eb86b709c6 0x1e845ff8343067a 0x16fc16989131826))) (q (q (w 0x2fa42b68577038a 0x2ff227bc27b0e16 0xb4c05a85bd0986 0x1f643b787a70132) (w 0x13462487790efa 0x5540618bb501fe 0x8e40f484f702a6 0x15fc2bd857704f6)) (q (w 0x244a27bc70b17d2 0x1e542cf85d7873e 0x173c10d878f0f5e 0x30042f0865104fe) (w 0x5540618bb51816 0x1c2c5f4823f02a6 0x19942f24bfd97f2 0x1e843df82d307ea))))))) (q (q (q (q (q (q (w 0x172424f87309803 0x19446074c4f8b3e 0x199413e8726981f 0xb4c03b8bfc98a3) (w 0x6c462787ab0f42 0x15dc18384f7181e 0x2fa42bf856d0af6 0x1ada27bc70b18a2)) (q (w 0x1eac133865505f2 0x30c07f877909c6 0x8e40f4815302aa 0x314e1cb83be97fb) (w 0x303c3dc896f0e46 0x13dc0e38c4f17fa 0x15b42bd8577060e 0x1c2c6288be90afe))) (q (q (w 0x1b8c2728bba89ef 0x2eee45c88490f73 0x1b8c272811d1721 0x219c42085e11723) (w 0x24225fec1d703ba 0x130c3d58bdd16b2 0x1c7460e4c55816a 0x1c7453687268e3b)) (q (w 0x98c17c837907ea 0x1ed404c8c5505a6 0x138c3e2876f0f4e 0x1de43be877b009a) (w 0x49406180ff176a 0xc1c0d8815302aa 0x2ff427b856d0af6 0x15a42bb857f1776)))) (q (q (q (w 0x1360f4823904f6 0x30ea04cc22b06fd 0x71c0a981550186 0xc1c11c81e9009a) (w 0x15dc2bf8bbb17fa 0x30c5da404d8ad2 0xde625085c885f3 0x1d9c23085a1067e)) (q (w 0x1041f3433f838e 0x15ec093833e89c7 0x15fc5fe8bbb0ada 0x2fe460785690aee) (w 0xe543ca433f838e 0x1c8c10d83bf0f1e 0x8fc2f085e50b9e 0xcfc60780751816))) (q (q (w 0x15a42bb857f17fa 0xefa19fc1c717f2 0x6723b7c35d072a 0x25bc2d085c90942) (w 0x2ed406287a78ede 0xcfc0a9814f00ea 0x2eec2b6857b060e 0x15a42bb857f17fa)) (q (w 0xb240e38bf9181e 0xcfe059804d0586 0x98c14f82a1186d 0x1e0c2308c010b42) (w 0x49c00787670eae 0x1e92007cc0f17fa 0x9fc10d82d30f22 0x17842f2829d0b9e))))) (q (q (q (q (w 0x3c03a8c0b047e 0x130c05480b4801f 0x173c10d878f0f5e 0x2ed40138c0b0bc2) (w 0xb1411f81550186 0x2ff4183800f00ee 0x1d8c2e4400f981e 0x303c60087ab0b42)) (q (w 0x9e0a9807700ea 0x9c14f82a10335 0x53c03a8bb5018a 0x6c45fc800f02a6) (w 0x3142007cbfd060e 0x3a013c6651416 0x2ff427b804d067e 0x15ec2b6857f1776))) (q (q (w 0x3e05985690aee 0x15fc46d87b910a1 0x1362b4800f0aee 0x1faa054c22b0675) (w 0x24b428884250216 0x494272853b0a6a 0x53c06e8bb88167 0x14ec49640b589ca)) (q (w 0x13940a0813f0fd6 0x236c37b8c0904c7 0xcfe014823e8543 0x32e07180cb09fd) (w 0x1d943c581f317f1 0x309427bc79d0f32 0x23d418380cb0ec7 0x71c61488c110d6)))) (q (q (q (w 0x53c07187628f07 0x21ac47a83070f06 0x30a416482c31182 0x17142c882a1038e) (w 0x168c47d42a1838e 0x6c00c87ea8ec7 0x30543b14783802a 0x1d8e2c888ad0dee)) (q (w 0x17123d2c27f1835 0xa840d882c10ec6 0x3132007c00f009a 0x17242508be103d2) (w 0x25bc3b087bf0332 0xf141e1833d1752 0xa8633e874a809b 0x1361e183990099))) (q (q (w 0x2ed406283990f4d 0x54c0a7807500e2 0xf0c5d48307009a 0x1772026c3c506da) (w 0x195446f88551722 0x15b42bf8723009a 0x1361e285690af6 0x1d8e0f480750485)) (q (w 0x15a42bf8bbb0099 0x139429d894a809b 0x1ed61cc83c28f4f 0x13600785770099) (w 0xc841c186e31099 0x8f406e81df0636 0xccc0928213029e 0x2392536c2fb064a)))))) (q (q (q (q (q (w 0xeac557885b0f72 0x2f7437b8a6d0726 0xc92536c5690afe 0x3c5364b918dee) (w 0x19f430c404d809a 0x1d441eb4a6d8dde 0xea41d285529773 0x1322a9c3d1017e)) (q (w 0x47428a404d8aee 0xe4c39a4bbb89ca 0x1360d8804c97bb 0x2f8609285910a61) (w 0x1d125e2c8b31789 0x1d743f14bf98ea2 0x1dc61684c701c6 0x285a5fecbeb00e2))) (q (q (w 0x1c9250bc47908fa 0x1f5c27e85550bb6 0x32c027875d1732 0x2ff40a982430482) (w 0x12745f58c2917b6 0x2ea42e585c5142e 0x32e17286a4809f 0x2fca5fec36f0789)) (q (w 0x1eac33288a50f6a 0x131c3ef85970f82 0x12740078ba900ee 0x172c6108bdb0b8a) (w 0xf0c45247df809a 0x30c2cb819917e2 0x1d8c5d4815302aa 0x30845ed85c5093a)))) (q (q (q (w 0x3c3ef81998b96 0x11e457947df809a 0x1e4410d4af39862 0x8d45f786029803) (w 0x23542f082ed0ea2 0x19843d783e51022 0x2bcc26387c10fc2 0x180e1da84c100ee)) (q (w 0x4940938c2317e1 0x168c2cb860302a6 0x1d8c5d48bdb1842 0x180e2e585c5093a) (w 0x1f0632886550bb9 0x13400786030fbd 0x144c245858c8c07 0x134007804e8fbf))) (q (q (w 0x2d2026c1b10c06 0x13da059c6e30166 0xdb46148baf0732 0x230443588f5060e) (w 0x71c1e283c3067a 0x1bbc05988db016b 0x84c19d44f7838e 0x1f8600d83e88c07)) (q (w 0x24b4492852f0032 0x139429d85850b0e 0x2ff405a885111b6 0x17142c886ef11ee) (w 0x3c0e384f70ad2 0x23ea05ac04d115a 0x71c1e180b5073a 0x2d6026800f115a))))) (q (q (q (q (w 0x13de23c847d1231 0x2eb45e58baf1401 0x127427b88119852 0x23d42bb85cb0b8a) (w 0x2d62500c8c110d6 0x98e50088db04c6 0x1b8c42883831625 0x2bce2bf8a4c9403)) (q (w 0x1fc43344a019402 0x13dc1428b138fa6 0x15dc2e5892b0e4a 0x236a5f7c70b1756) (w 0x1c2c6278bef1402 0x98c47d88c111ea 0x28063fe867884c7 0x13405a81b104c5))) (q (q (w 0xca429c400f801e 0x2ebc501404d8e96 0xb0c3b78c291796 0x21ac47a80b58592) (w 0x2cc131c8db1182 0x188c47986f3115a 0x15dc2e24a038c4a 0x1345f8c59117df)) (q (w 0x19f430986cb0da2 0x23ea605c6f314da 0x280c60589fd93fa 0x1bcc30e80b311b6) (w 0x22b431188f30846 0x14ba501c00f0c4a 0x302e272853b153e 0x98a60dca4d11f5)))) (q (q (q (w 0x23cc21186f31816 0x132131c6250c46 0x184c36586d1153e 0x27f43798a6d0cfa) (w 0x22b4501856904c6 0x188c47984230c3a 0x296a026c00f0c4a 0x292c35e83810522)) (q (w 0x1d4433e86a10c26 0x1d0a131c4230de6 0xb8c36589fd9236 0x1d4433e82630c26) (w 0x15dc60d84230de6 0x1bcc47b80b311b6 0xb8c56985888167 0x1d0c3a0891b0ab2))) (q (q (w 0x1d4433e86130d96 0x2cc2b48c0b1836 0x1bcc47b861d009a 0x189431188f30846) (w 0x1ca2007c1b1001e 0x2e1428a404d8e1a 0x1d82059c6d10b9a 0x1aac3df872706ba)) (q (w 0x8e42f285df07ea 0x98e16482c300ea 0x8fc0ef809917ed 0x2cc30a821304c6) (w 0x18c433e86a30cc2 0x13cc475886911da 0xb04427811d0dc6 0x22ac167881709aa))))))))) (q (q (q (q (q (q (q (q (w 0x30140f485e08133 0x55460680c305f2 0x2822131c5cf02a6 0x2d5c5a683f5094a) (w 0x1d411c82370bc2 0x26447485cf04c6 0x23ac45e8869060e 0x185204cc4f30c4a)) (q (w 0x84c11bc6310cfa 0x77c615823d11d2 0xd5c3918bf70166 0x213c08e8099078a) (w 0x22ac2bf857b0ada 0x2fca04cc6e30c4a 0x171416782c30592 0x27dc5fb40b38c4a))) (q (q (w 0x213c5f9811d054a 0x2ff41ab836d00ee 0x2cc1e283c30332 0x1bc404c85c50167) (w 0x1b8c31288ab10d2 0x6661ae8c528133 0x98e16182c90f39 0xf0c1b6839b12dd)) (q (w 0x1f4c0cc8263078a 0x1c2c2bd856d189e 0x22ac47588bd10d2 0x28261cd83c29407) (w 0x2e16340822b0c29 0x2644788a031499 0x171204cc00f11ce 0x18942bb804f005e)))) (q (q (q (w 0x3c04c88d911ce 0x171443480b28133 0x15a437186251156 0x2ce00788e70132) (w 0x2cc46c802f009d 0x189404c85690b8a 0x262a017c00f11ce 0x2661c1804f823a)) (q (w 0x2364371857f109e 0x1b8c04c40b38aee 0x30541718b668133 0x280e3a886f10756) (w 0x2cc5f9c5c50b22 0x5400c87fe9817 0x1d0a606c8ed0036 0x2cc5264c1b8de2))) (q (q (w 0x3c0178c0b11e2 0x1ee442c400f8362 0x23bc2b4857f005f 0x2ce007857711c6) (w 0x21cc5f380b511c5 0x25ba05ac8d1120a 0x23ba605c597184a 0x2d6007890d016a)) (q (w 0x302c1b786630e55 0x172c24e80b510b2 0x241443982c30592 0x2d600788f911a2) (w 0x19f429c86d10c25 0x2042605c6310846 0x1274468890510e6 0x24345f388e30b96))))) (q (q (q (q (w 0x2f9c4718c1f11de 0x2162408c90d11de 0x23e405a881117fa 0x2cc52685c5001e) (w 0x238a059c00f116a 0x15a42bb857f005e 0x2d6365874a805f 0x29b460586130652)) (q (w 0x204621186f30cfa 0x20445f3c5a31219 0x122c0c84bfd8b22 0x18745fe85c4983b) (w 0x23e401786211202 0xbe00788ef0166 0x2ce37b8ae90a65 0x42c5afca7916bd))) (q (q (w 0x2ff649686e305fe 0x1bdc21281410a69 0x133c1fc844c9847 0x14d42d88057119a) (w 0x139437789250a5e 0x30e44b74c2d884a 0x6060c085569863 0x1cda61bc4db09f9)) (q (w 0x246c5b34c3b873a 0x246c5ad4c4d8ea2 0x2d6e3a882e305b6 0x15fc471809910b1) (w 0x2f9a628c5c50aee 0x20425f3c5911406 0x3c5f348118c62 0x19f45694be7805e)))) (q (q (q (w 0x1d4433e8b5b0c62 0x14ec2728bb698a7 0x31563e88418976f 0x114a62bc39307a5) (w 0x233262cc6310846 0x314262dc4c9099e 0x6c4007802f17ce 0xbe2d18bee801f)) (q (w 0x300a5f3c357077d 0x8ba2b7c56f0afa 0x30a43ae457d8282 0x1c025e5cbcb175e) (w 0x1b2c30a4c298e9a 0x18bc3a6867d0e82 0x1d04365861298a3 0x18bc628867d0062))) (q (q (w 0x16543e94c518e9a 0x1c8c2e24c5d8b3e 0x167c2ca87d698bf 0x19fc20f861898c3) (w 0x242c00d8bc698c7 0x139429e8510978f 0x319e3a68a3698cb 0x1712262c4c50b95)) (q (w 0xb6c13b4c698afe 0x1d044854c6b85c6 0x72636c65b0cbe 0xf6a637c11d023e) (w 0xbb440e4c7185da 0x107421287e098e7 0x31d608583e88fc3 0x14c263bc4e51259)))))) (q (q (q (q (q (w 0x10342284c798846 0x42c6374c7b931e 0x1fc26a845298df 0x174e32e85d298fb) (w 0x31fe22980370895 0x2b5a640c10b0a25 0x15043748c838dba 0x15c2264c85801e)) (q (w 0x10940a08530990f 0x322e38587309913 0x2dc2646c6850e85 0xdfc18f4c8f8e9a) (w 0x191c6474c91823a 0x27b401788d8991f 0x323c47886eb038e 0x191c642800f1156))) (q (q (w 0x191c4f64c8f801e 0x27e637289f89927 0x1d4c3238b71001d 0x3132647c00f191e) (w 0x32561e98381153e 0x1d4c64bc64716e1 0x29563848a549933 0xf123dac2c70f69)) (q (w 0x309c1e14c9b86da 0x327e062816e993b 0x1062617cc2f0b91 0x1f1c3f84ca180a6) (w 0xac651c66907ee 0x2462652c4ff050a 0x17fa1f8c66307e2 0x30bc48cc49f0936)))) (q (q (q (w 0x329e33d8b4c985f 0xcca654c2c104b1 0x3244655c21d0762 0xe6464e4cad85f6) (w 0x108c1128a6c993b 0xb341e24a6d8c96 0x32c610e8332995f 0x14ba659c6610e55)) (q (w 0xa0c0f74cb58b62 0x32e60fd825a996f 0x32ee33e86310c25 0x2e32623c6ef188d) (w 0x19cc3004b8d8c66 0x1ca438486ab0e96 0x184c0188614997b 0x1c9a65fc6e50063))) (q (q (w 0xd4c38d4cc186d2 0x151438047398e72 0x119c2c54cc38dd2 0x24b45af458b8b1e) (w 0x2d7e3a987068b1f 0x151c3ba4cc58c8e 0x33260e08a8c998f 0x10ba665c05d0159)) (q (w 0x1b6c2894ccd896e 0x334604187e8999f 0x334e046811302d5 0x2cea66ac5910a3d) (w 0x15a44954b3b8dea 0x1bb433e8b5a99af 0x2ca602c8b2899b3 0x2caa66dc66b0d51))))) (q (q (q (q (w 0x1d3c4d64cdd87de 0xcdc02c8166935b 0x33862bf884299bf 0x2dca671c13d0a65) (w 0x18441174ce58b46 0x5aa308c067056e 0x1d343834ce7810e 0x33ae4d3853499d3)) (q (w 0x20c1f54ced827a 0x2bc448d83d499df 0x33ce1ab8cb299e3 0x33d602085e90419) (w 0x33de0b2805702d5 0xf525aec40116b9 0x13042274cf98ea2 0x1d5c3df83f699f7))) (q (q (w 0x33fe53c820c99fb 0x139c28a4d018642 0x34162ce85c09a07 0x1fa2683c6e3063d) (w 0xe141e84d098606 0x19b410185ee9a17 0x1b9c31786fe9a1b 0x34462ce85c89a1f)) (q (w 0x1d3456c4d13836e 0x18a42e88a509a2b 0x2d2615d8b489a2f 0x1fa268cc4e50a69) (w 0x1a3268dc11f0216 0x2d845b7468d845a 0x2c7a5b7c2fb0dd6 0x3476115868916c6)))) (q (q (q (w 0x2d2468fc063045d 0xeac5498b1f066a 0x1b9436c8d149a43 0x1b9c31486fe9a2b) (w 0x129e25384ac9a47 0x1bfa256c6d915b1 0x1740a14ad98c8e 0x1504211844a9a4b)) (q (w 0x34a6272850c9a4f 0x1c0a695c64113d9 0x28e2696c6410a82 0x267c3a387451692) (w 0x2bf62a08afc9a5f 0x2232698c2db07a5 0xe944c84d338b46 0x34de156822e9a6b))) (q (q (w 0x2b3a69acd3514b5 0x4645a24acf8e16 0x34ee0a08d189a73 0x34f62b685930b89) (w 0x34fe1b687a50789 0xf7c1f180f30a01 0x350e2e886d69a83 0x14426a2c70b0d6d)) (q (w 0x1b6c6a3c50d007e 0x2fae2bb8bea9a93 0xc6c18f82ff09c5 0x3536075814e9a97) (w 0x1a143a34d4f837a 0x354e2ce8ac09aa3 0x355608d84010a1d 0xa826abc3ff1181))))))) (q (q (q (q (q (q (w 0x107c30942a18dda 0x356e31285e09ab3 0x27ea598c6ed1661 0x31126aec3e307c2) (w 0x541ee4c458de6 0x79c6ad4d5f8036 0x8226adc3e507be 0xffc43e4d618522)) (q (w 0x358e04a816690fb 0x252a6b2c5231179 0xffc289494b8de6 0x35a65ab88c49acf) (w 0x284a6b5c3ff0be1 0x14d26b6c3e507be 0x14ca6b7c533096e 0x27e26b8c6e90a7a))) (q (q (w 0x122c2894d738c8e 0x1f7c2884d758a22 0x35de05881528fbf 0x278a6bcc2cf0785) (w 0x1b7418f4d7b87fa 0x35fe33985fe9afb 0x54a6c0c64910f5 0x18ec37e4d83835e)) (q (w 0x14bc03285329b0b 0x10ae21585309b0f 0x361a6c4c1b70785 0x362e37484e50a7a) (w 0x31426c6c0630a69 0x19f465f4c518dce 0x17b26c7c6bd197f 0xd9c1874d9187fe)))) (q (q (q (w 0x359e36f8d669b27 0x11526cac7a105a1 0x15a45614d978992 0x366e26085c09b33) (w 0xefa6cec0dd1acd 0xffc2874d9f835e 0x13b406d4da1822e 0x368e09b810305fe)) (q (w 0x357a6d2c4e90a21 0x10aa6afc8cb0032 0x13a46b3442b8276 0x1bcc21186189b4f) (w 0x36ae08283dc9b53 0x36aa6d6c4ed1295 0x2544634dab822a 0x1b6c0888c649b5f))) (q (q (w 0x36ce05080be9b63 0x172a6dac4c90d4d 0x112a4e7c155139e 0x1074264863d07fe) (w 0x36e60ef85f09b6f 0x11326ddc1c1077d 0x4ec29880830962 0x31642c88d9a9b7b)) (q (w 0x15246d04d9b976e 0x36fe0db83be9b43 0x25f608b853f12f9 0xcea694c3ff1a51) (w 0x13ac2994dc18726 0x17cc6b085ec9b87 0x27c26b0c6bf0da2 0x22f46e2c3e307c2))))) (q (q (q (q (w 0x372611282569b8f 0x5a26d3c1051b4d 0x373609c8dcb8106 0x337a6e7c6eb162d) (w 0x4f46b24cdf8272 0x35961f183e1024a 0xcea6e8c66d0be1 0xa9c33d4dd38dee)) (q (w 0x375e29f8dc69bab 0x35a610982251ad1 0x376636d854b0e01 0x21226c7cd8f0dfd) (w 0x6946af8c690b0e 0x164428781650ab2 0x13942998535096e 0x22f429f86f7027a))) (q (q (w 0x36642864d5f9b8a 0x2bd402d86c102d2 0x14d42c88d5f1b56 0x1bdc29f84e50a66) (w 0x357e6e288bd027a 0x22e26ccc3ab0661 0x89443d4ddb97d6 0x377630f8625118a)) (q (w 0x36026afcd5f1bb5 0x35b630e88c11ada 0xc826c0c225066d 0x252a6efc1170dc6) (w 0x16c6764de18d7e 0x16e26f1c6f700b2 0x1bac55c4de588ce 0x1bac6b68ab89bcf)))) (q (q (q (w 0x35b62ea8d5b11a2 0x37a637586491571 0xef26b4c3e11ad1 0x9546f5c3930582) (w 0x17840ef8d690662 0xcda1f2c3e507be 0x266437a89870da6 0x377430f88c50802)) (q (w 0x37a4468864b07ca 0xf966af8d6d10f6 0x2d545a886f71b8d 0xbec08b86e314f2) (w 0x232c45283e51122 0x4445b9884887cb 0x139429985911ac6 0x371445e86f70a7e))) (q (q (w 0x1bee37b86fa9ad3 0x37142e288bd0b22 0x734424857f034a 0x1d4c6ec43e587ca) (w 0x20c6d54d6d8dd6 0x375c1f2816502d2 0x36ae21a816687cb 0x36ac08b8d5b1121)) (q (w 0x14d46af8d6910f6 0x35a66eb84e50dee 0xdbc44889571319 0x26361ab84f306d2) (w 0x23446e28d691179 0xf944c688a51ada 0x2de21f2cd5f1aae 0x35941f2498d8352)))))) (q (q (q (q (q (w 0x1bac3208b1687cb 0xf946ed4b798a9a 0xbec370832087cb 0x59422281609aaf) (w 0xeee16783ba9abf 0x1b840fe81030641 0x35a604a81689acb 0x8226b6cdaf02cd)) (q (w 0x5cc06d4daf851e 0x19b42f7417389de 0x371e29d8dc69baf 0x376a6ecc1fd1aad) (w 0x23c12b4dc79b8e 0xda41df4ddb8c72 0x37a6044844c9bbb 0x37b608181130fd9))) (q (q (w 0x1bdc31d8545162d 0x7f417e831c962f 0x257616a895c9bdf 0x88611082d704b1) (w 0x148a6f8c6f50665 0x1bb43094df389b2 0x120c2a884609beb 0x1e9e37987a69bef)) (q (w 0x186250ec6f51439 0x8226fcc67d0dda 0xa9c10c4dfb8082 0x261a6fec5ff0c0a) (w 0x3e43b34dff8ba2 0x15dc5394e0181ce 0x6400d880294e7 0x1da2701c83b002a)))) (q (q (q (w 0x9da702c4e90216 0x22ec1874e078692 0x34a636f8d289177 0x32d637784eb1969) (w 0x5aa704c3730e51 0x383604a8e0b8a92 0x1482707c1b50b91 0x582708c4d9025a)) (q (w 0x18b46ff4e138122 0xc34141872a9bff 0x126c20d4e1586e6 0x38663a688749c2f) (w 0x2afa70dc59d1229 0x1f7270ec1d703b6 0x387e0b28b150202 0x1ada70ece1d10bd))) (q (q (w 0x6dc5f74e2189ae 0x26e2712c59d1c47 0x21aa713c5af073a 0x188c30f885d1bb2) (w 0x1504255885c9c53 0x12ae36e8869190a 0x219c642c12d1659 0x1bac2558c931c57)) (q (w 0x12ae71586eb1a56 0x34ae18f80cd0fb9 0x1f74715c1131689 0x38b617d8139026a) (w 0x53a255c4ab1c31 0xe4c1df4e19835e 0x28662e98a189c5f 0x1c0c2a084ab10d1))))) (q (q (q (q (w 0x1bac36e8c970c8e 0x325e1d48cb08957 0x1c0a658c36f077d 0x1bac36e86470a9a) (w 0x1ada255c4ab104a 0x33742f04e3189b2 0x337626c886b10ce 0x1bdc43486b70c7a)) (q (w 0x7740eb81db0d8e 0x163a719c61d0e16 0x219c32586e3022e 0x1adc26b82fb09b2) (w 0x163e0ed81dd0e16 0x21a471ac13d0a69 0x764302840f0b1e 0x187435b84d71c66))) (q (q (w 0x163e0ed81dd0e16 0x18343138cdd10d1 0x1adc26b858f10da 0xbec0ee81d703b6) (w 0x8ba2c7c61d0e16 0x14e4313863f15ea 0xcdc1c989130b22 0x21a437b83251696)) (q (w 0x1adc26b82fb09b2 0x38b40ed81dd0e16 0xd5c66b85148c1b 0x377c18f85e919af) (w 0x1b843068867022e 0x1c2c35b84d705f6 0xc7a306c1db03ba 0x335e371811719ae)))) (q (q (q (w 0x219c26c854310d1 0x21ac2f083ef19ae 0x163c35b84d70c1a 0xbec0ee81d703b6) (w 0x21722c7c70b0c3a 0x136431e864b191e 0x1c2c0ee81db0d6e 0x1eac26f84188c1b)) (q (w 0x21b430086050cea 0xfd43df86310f96 0x21ac5e685e10cc6 0x76c0ec863d0d6e) (w 0x7740eb8007000a 0x1c2c30e886f10c6 0x163c412860d19bb 0x1b8c08f8b808b1f))) (q (q (w 0x25ce0a089728c1b 0x29e4124899f0665 0x1bc417d88710642 0x38de0d4814e9c67) (w 0xcdc58f812510c2 0x20943ee82231c73 0x38cc06e81170216 0xbec4388cad1082)) (q (w 0x1b8c2c788750de2 0x38ce3788e38995b 0xe4c71cc36f1b75 0x18c5ac897f10c2) (w 0x47441288411c66 0x38ce17d80dd022e 0x29e45aa899f16c1 0x1bc417d88711c66)))))))) (q (q (q (q (q (q (q (w 0x18f41064b618dc6 0x1f74085832114f2 0x163c43a82fb16c2 0x19ea5b0ccad0dc6) (w 0xfd420887bf0fb2 0x17843318b57169a 0x18c44358bcd10da 0x75c00281d90c7a)) (q (w 0x32b630e826103ba 0x31da5b0cb6110cd 0x163c6564c778a76 0x2d844338c7710d2) (w 0x6f43a88c9496c3 0x7046344c958afe 0x153c28c800e995b 0x18141f7840f089a))) (q (q (w 0x1354435886d0bc2 0x1ac404863d0c62 0x5145d4823f059e 0x18740ee81d703b2) (w 0x1f643b5400f89e6 0xb3c25280790cf6 0x2ea411f86010c0a 0x140ec863110da)) (q (w 0x9840ee81d7000e 0x2d842c7800f0c3a 0x192c42e400f8956 0x88c3ee400f801e) (w 0x359419b811304c3 0x1f6617d8e2d1bb2 0x2092695ca771a55 0x49406e8157029e)))) (q (q (q (w 0x16445614e33834a 0x30543a88b091c77 0x29bc42082ad0b06 0x2d8437888710706) (w 0x3c43082fb163e 0x21a25b0c58f10ea 0x2d64092813d1c36 0x1d7c305822e982b)) (q (w 0x34ac35d8751163e 0xbec58f806316c2 0x21d4007886116b2 0x1d441e94b618b1e) (w 0x8741268a6f1c7b 0x21841d58b1f16c2 0x21c42c78875001e 0x4d43ee400f85f6))) (q (q (w 0xe4c593458f8272 0x1f74111833116c3 0x1bc443a81030226 0x265a71fc6f710d2) (w 0x113c0d289978982 0xfbc207809502c2 0x75c0ec85e10c0a 0x1bc443a800f03ba)) (q (w 0x21b471486f710d2 0x38fc6ec886b0dea 0x2e0271fc4ab10e6 0x1ae471f858f0226) (w 0x164465e4b8185f6 0x210443a8583122a 0x87430f837f165a 0x95c1ab886d0652))))) (q (q (q (q (w 0x22c433831b1b92 0x21a4306811303f6 0x764092813d0b1e 0x21ac00782fb10e2) (w 0x12ac4398b810fb2 0x96c1448e068fb3 0x21c40fd808b0636 0xa2404a825a965b)) (q (w 0x29bc1bf8349071a 0x2d2c00788710636 0x381e5c087d9064a 0xd445a886bf01b5) (w 0x7d45aa8277074a 0x21c459687dd1c0e 0x88c1928b4b001e 0x2e0417d87d9066e))) (q (q (w 0x40c08987dc965b 0xcdc1118b2d1c0f 0x1f6617d8b810fb2 0x21d2596c1bb1961) (w 0x2cb44308b59155e 0x41c5c0c8410726 0x38fe19287d9104a 0x38fc3ee81191701)) (q (w 0xbec19b83250446 0x95a5c0c7d9104a 0x21d271fc1fb0066 0x34d44cf88611c4e) (w 0x96418c831703ea 0x50402b886904ae 0x21c41948e3f0fba 0xc660668125001e)))) (q (q (q (w 0x38dc69ac2e910c1 0x464019884104b6 0xccc03187dd03f6 0x2e0409280cd0632) (w 0x1f64412800f05f6 0x389c69a431981ba 0x38fc3ee805704b2 0x3c09280cd065e)) (q (w 0x1bdc43486f110ea 0x7142e44b818632 0x13544048d358b36 0x19cc17486a30982) (w 0x7645e686010cc2 0x3906435861f03ba 0x3c255887303fa 0x1bc443a87d9104a))) (q (q (w 0x1bd443686f710d2 0xea44ce4e438632 0x390c18e8a6f1c8b 0xc6435c82fb10e2) (w 0x4b47134b819702 0x2e04723c8611c87 0x1bc437b887510d2 0xc663ec88250632)) (q (w 0x1b8c43384d91a89 0x50a5c0c1dd03b6 0x18c11286e31432 0x3b44bf833310ce) (w 0x21041df814f0726 0x21c41ab895506fe 0x146418c8dd905f6 0x21d437881af025a)))))) (q (q (q (q (q (w 0x25563ec88251c86 0x88c50cc0d50285 0x267c13b833306aa 0xc6c35d81f516aa) (w 0xbec4388955063e 0x21d437885190632 0x32ac3ec88251c86 0xbec72188750de2)) (q (w 0x9524aac7d9104a 0x4fc15787dd03f6 0x3c10e8b4b0666 0x32ae17d86f712e6) (w 0xdfc0a780ed1081 0x18340fd88670636 0x49409f87dd035e 0x25cc3ec882510e2))) (q (q (w 0x21a465582fb0dee 0x21026a2c31912aa 0x2cb618d8b2d06fe 0x1f64412887103f6) (w 0xc941c98cab0632 0x255443486f71a8a 0x9dc0fa8b2c9c93 0x1f7427680db06a2)) (q (w 0x351419283931c92 0x21a437b89731956 0x209417d887112aa 0x9824aac3190fb2) (w 0xd54192833301aa 0x7ec0fa8277074a 0xc7c18d86b90d76 0xc6417d887114de)))) (q (q (q (w 0x21d2130c95510c2 0x2c7c434886d1c82 0xea410e8cab1be2 0x37644aa886104c2) (w 0xbec3ec88250632 0x98600784ab10e6 0x24ac2b48b5d0a29 0xe0c4208acd10ce)) (q (w 0xc8436382610633 0xc7c1ab86f110ea 0x2dd23ecc2fb0d72 0x1f644308955836e) (w 0xd5c378887504d6 0x1f6617d86b9063e 0x1a8c22785eb0e91 0x103c40484d50176))) (q (q (w 0x8fc30282cf00d6 0x7740eb81d91752 0xc644304b2d90ba 0xd5c130800f165a) (w 0xc6625588731c52 0xec443a85af1371 0x152449649b98726 0x32ac48a88669957)) (q (w 0x49409e88690b1e 0x4f4434859d1696 0x351641287d91696 0x38a63a585910a41) (w 0x38a443a85af0a41 0x26e46a286cd09ae 0x21a409282fb1692 0x1f645a58825027a))))) (q (q (q (q (w 0x1f745a28c8e9a8b 0x2d2c4348141027e 0x98442e82fb0fb2 0x8ac57d4e419a8a) (w 0x2d24596886095f7 0x1f645d482c1001e 0xbec190826110ba 0xb044388c94965b)) (q (w 0x1c2c7108318992b 0xe0c4208c9510ea 0x76c18f8321165a 0xb0417d8b4904d6) (w 0x98442e81dd1752 0xad415987d91a8a 0x21d426c8e288633 0x1aec3718b8110ce))) (q (q (w 0xbec5a482b30632 0x39043ec8b4b024a 0x26e64dc83328633 0x26e4115831910d9) (w 0x1f645a5812505f6 0x2bec43543199c82 0xc64311862510da 0x21cc17d87d91692)) (q (w 0x98442e800f0956 0x1f660d78b748633 0x34ac0898357104a 0x1af43ee886110ea) (w 0x3341d483b100ca 0x2d2c19986190c2a 0xbec37a822b1692 0x202230cc319001e)))) (q (q (q (w 0x2f3416786611882 0xea415788611752 0x20224dcc5d50c46 0x53c0dc8e33016e) (w 0xcc41281b99082 0x1f7408980390232 0xccc15a82ad0452 0x21b406e800f1372)) (q (w 0x217425588730c32 0x49417d8b4904c2 0x26e618c8b4b019a 0xe408c80330371) (w 0xad415682290fba 0xc64066812501ba 0x26e44358e2d104a 0x386443040399696))) (q (q (w 0x209401c83330752 0x4944dc886b1c5a 0xc6406e82fb1696 0x19cc69282be8073) (w 0x3345d486010582 0xc640ee81d9065a 0x217430c886d0c46 0xe437b814504c2)) (q (w 0x391a0dcc4ab10e6 0x21d40dc83310752 0xe437b88690de2 0x1ac20780688373) (w 0xcc415c823f0c0a 0x40c089858f0fba 0x75c0ec81b9104a 0x21b4311831903ba))))))) (q (q (q (q (q (q (w 0x217425588730c32 0x312c404406984c2 0x1ac03b83ef081e 0x136411f85010c0a) (w 0x188c0ee81d703b2 0x47c08587dc8373 0x381c41281b910ce 0x1bdc43480690452)) (q (w 0x37430c886d0072 0x3c25588730632 0x2cda01cc26110ba 0xffc2a740698846) (w 0x114c3308c2b10d6 0x202426a86a3089e 0xb3c035840f0ce6 0x8fc30286010582))) (q (q (w 0x7740eb81d91752 0x168c39841b98a32 0x184c43a86730e16 0x174437a8423188e) (w 0x188c436862510d6 0x17b42b48a46855b 0x1c2c2cd87308573 0x19f4196c8750633)) (q (w 0x1c6400d45018ce6 0x80c33587dd04ee 0xffc4ef85ed040e 0x1c2435b84d910ce) (w 0xe40ee887103b6 0x107c30a822d0dc2 0x189443585d10c26 0x188c43686f5001e)))) (q (q (q (w 0x98442e84ab10e6 0x1b5c26b89f08a9f 0x1404309840f0a9e 0x188c43685d10dea) (w 0x21ac37082ad10d2 0x3c130885d0c4a 0xab617d84ab10e6 0x21d42bc85a31581)) (q (w 0x11e4601454f96b2 0x13fc28185cb09b6 0x218416785790382 0x181430084a50a9e) (w 0x8b4433884110da 0x3747038117021e 0x2ea4437886303ba 0x98442e82ad03b2))) (q (q (w 0x21022c7c2fb066e 0x7440e588611962 0x2c9c4344619834a 0x21845ac854310ea) (w 0x58430c8809059e 0xc941c9858f02ce 0x76411f806b1752 0x98442e82ad03ae)) (q (w 0x21042a788668b1f 0x29bc4c58923022e 0x1ae401c82fb10e2 0x1d54353454f8b1e) (w 0x2184167880909aa 0x21b430086730a9e 0x7742c786f10dea 0x12ac5d482c1001e))))) (q (q (q (q (w 0x98442e82ad03b2 0x18043398c408a9f 0x344a2c7c1dd03b2 0x19f435186198982) (w 0x202443a858f10da 0x26e616082cf1c4e 0x2e044338c1510e9 0x2184537898b0dc6)) (q (w 0x21a42ef86611372 0x4e409e886b1c0e 0x21c42a781251c5a 0xe400781dd03ae) (w 0x98442e82ad1752 0xb041d58e3c8a9f 0x98442e82ad1752 0x26e601c887114de))) (q (q (w 0x53c64881a71081 0x262c26c80dd10ce 0x76c3858b810d6e 0x29bc09282fb03ba) (w 0x53a596c03910e2 0x2cb443a4b378362 0x26e62a788251372 0x21d24a6c94d0a41)) (q (w 0x1354351867d1c86 0x26e443081b910da 0x20245d482c1001e 0x8fc2a7882500ee) (w 0x217415681d703b2 0x1aa2596c4ab04c2 0x1354351867d0eaa 0x76411f80771012)))) (q (q (q (w 0x21b45d482c103ae 0xab441288610372 0x3c130885d0a9e 0x15bc4204c158956) (w 0x21b461785c90b8a 0xf4437a81a5039e 0x77439a8393064a 0x2ea4160886f10c6)) (q (w 0x153c41280771012 0xab40eb81d9047e 0x21c4537826110ba 0x15be5ac88750072) (w 0x2d6443a859b0e16 0x1722596cb2d182a 0x103c0a585eb19f6 0x2e044fd852114b6))) (q (q (w 0x166c2b786ad179a 0x29bc4dc8b5910ea 0x1ac01c800f10e2 0x76411f854f104a) (w 0x98442e82ad03ae 0x1d520a5cb2d0cc2 0x15be26b86d71472 0x1c2c2c889d710e9)) (q (w 0x103c2b786b70a3e 0x9dc28086a70c26 0x2f34370866d0ba2 0x6e443684d50dea) (w 0x2cb4330814b10c2 0xbec0ee887103b6 0x2ea41608039001e 0x153c41280771012)))))) (q (q (q (q (q (w 0x75c0ec84ab047e 0x52e130885d055a 0xcca0dcc5d1188d 0x267c0dc83250afa) (w 0x21c4385866d10ea 0x1bdc130803905f6 0x19845e6814b10d2 0x5046954501855a)) (q (w 0x15be13b83a5064a 0x1bdc17d8a5b0522 0x15f601c887114de 0x219a2f5c6e11799) (w 0xdbc42087b90aee 0x218439287270ad2 0x198428085eb0afa 0x14060a58869055a))) (q (q (w 0x15f62e88c470ea9 0x19cc2be860110d9 0x76426a86a90d46 0x15ba2bec2c103ba) (w 0x15f45378a5b0406 0x12ac17d88710dc2 0x1bdc1568039001e 0x52c4348501191e)) (q (w 0x153c41280771012 0x75c0ec8ba9047e 0x3e156826110ba 0x103c2118b5710d9) (w 0x55201cc45303b2 0x543ee414b80ee 0xab66f1816884c3 0x1f72255c6d50641)))) (q (q (q (w 0x140600a80190036 0x13942a7c53b1acd 0x15f636889de8adf 0x9522f5c7b10fa9) (w 0x1b7466147b183ea 0x26e62078b9c8fab 0x38c2130c01904c1 0x145a4ebc1dd03b6)) (q (w 0x12f400c4b2d8aee 0x2e062748bfc897b 0x2e76370837b1bdd 0x33c45788adb14dd) (w 0xc4c1ba884095b7 0x75c0ed80dd0222 0xfd2578c00f10be 0x142f085df0cc6))) (q (q (w 0x2ae25fec1dd03ae 0x189443688730dce 0x217260ac61d0c42 0x1f145fe8c151c1a) (w 0x73418880fd0efa 0xda41ba88611082 0x75c005800503b6 0x2bc40a2800f10be)) (q (w 0x359c435830d10ce 0x217c0eb81db0a92 0x164338af1001e 0x12005c3ab136d) (w 0x76c0ee86b709ae 0x1df60078e1c800b 0x2ea23e2c6eb1925 0x1d4442e83d30582))))) (q (q (q (w 0x337443a83ab0c96 0xd5c3be88610c3a 0x75c007885f061a 0x13542a949b783b6) (w 0x1ac03b8809039e 0x7645d4823f0582 0x17122a9c1d710e2 0x146c4048af1838a)) (q (w 0x174443686050b1e 0x15a439286610bda 0x76436f83ff0a2a 0x1f7228dc4d703ba) (w 0x1614280458f8032 0x1492280c8710b0e 0x17042e2849b028e 0x1c8c3df87ab0b32))) (q (w 0x21ac5e6866317fa 0x154c42e82e90a36 0x1adc26f886f10c6 0x3743be886103ba) (w 0x3ac420830d06ae 0x217c0eb81db0622 0x209443389b7001e 0x51b800a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,84120827494435),(5,1153061705292783776),(7,1482787),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,468429889872437284),(23,8523522080),(24,9187586565073144701154),(28,574469468155712412719998869539),(38,6174761020),(39,1098995419684708509),(52,127008962699430),(76,117110941851805),(84,9076838520244573429910),(89,74961592143371466978656376),(90,9408947493957323702462),(101,9445804952206936744081),(103,102265387180181),(165,184665178586120209),(185,8080475631340185878675),(187,66498963579883003948712076),(192,302085782737004513073710735381),(194,51682885394454),(204,69823350923296),(220,140203236565207),(247,10773132750418941878276),(248,10773348923201055662084),(249,10773348927599370608644),(268,1324083581899038726),(269,1324114368627269638),(272,1044962118888398984),(283,1148553160413692070),(285,9445854497302006898841),(304,8634058124478225989667),(305,122105418783587037975224354),(308,14794766160564486242338),(332,72241914774010535626440844),(336,1148555359436914878),(342,7969961801733610061959),(348,73753035317191155203473530),(380,1703885830509216145508482672541700),(396,8523726935),(397,103366241058964),(402,135252682383510),(406,139645359415331),(408,12752044182),(412,382835107532316694),(415,3837107435808439205893),(444,51682348367887),(447,1053946228801650845),(453,105565801316508),(455,103915929854108),(456,990910679572709445),(477,2398355985747239239697),(494,80273342496835),(498,1253443),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(504,55531511914573),(506,1459212463857246212),(507,1459221259950268420),(518,1026937276964839556),(524,1468220762757849094),(525,1468229558850871302),(533,8191327264457945718919),(535,1035945575865442438),(560,15053020595190753755202),(562,112709740839044),(565,113809252466820),(568,120406322233476),(570,69521204589670400624230553),(595,38387453479846891496267846),(597,1098994319703179412),(598,140754200477925),(606,8818597632156148269191),(610,50582702522385),(625,108312969494662),(632,981902380739747986),(635,50583239794765),(640,995412629462949923),(647,990910679573102740),(651,50583374045204),(653,549496334983004195),(664,999917878962077846),(667,9002984002601855647877),(679,1031442526463738004),(695,125908511531156),(702,1044961021927252132),(709,14832795804),(711,70730204155725627308146723),(726,14942340133497879494722),(745,15436906723),(747,8523595835),(757,2150158273189152981948456065581074),(760,1062977070777794724),(763,1071984270166614182),(769,1107989973884387367),(773,77380661420841874503508146),(774,959366238378991749),(775,184665178586136593),(776,131404995559591),(780,14026465345),(820,1639370194458083372),(824,130307430383788),(828,1648378493358686254),(829,1648386740299874350),(837,1144045712428351662),(838,1121523316177813639),(893,999917878962200726),(898,9002984003701568995476),(899,140754200363224),(909,139654822838458),(910,4021845122763840700453),(924,141304090280127),(931,1153061708313116862),(932,125355601207437),(939,14351864145614343290884),(940,130300315705397),(941,14499438098204019703812),(942,14647012050793696116740),(943,1153027620096827559),(944,14352044302795457003554),(945,3837377657284981891077),(946,14942159955973048942596),(947,15089733908562725355524),(948,7748447747163028619411),(950,3252489),(951,4362559520),(952,1153061705292939440),(953,468429892825489444),(954,17181909208),(955,3318031),(957,3252501),(958,532515),(959,3318037),(960,3350805),(961,8634103167071704154212),(962,3318043),(964,3219749),(965,3252517),(968,3252519),(970,14499618255385133416482),(971,1787960941393371154),(972,14610298719827390726178),(973,1801471740275482642),(974,14905446625006743552034),(975,15089914065743839068194),(978,6174416941),(979,127008023158934),(981,14352044320389790793794),(982,1819486138784964626),(983,14499618272979467206722),(984,8560104498502420471974),(985,117268165960611931365933084),(986,35737282281489),(988,990910129817165981),(990,129202415255684),(992,58830852235332),(993,3252549),(994,2040021),(995,3318085),(997,3187015),(998,3252551),(999,3318087),(1001,14942340130748496445506),(1002,1153058408234393753),(1003,14610298737421724516418),(1004,69823350931481),(1005,3318097),(1006,80273342496803),(1007,73752518749803148616106132),(1008,8634058129426028748932),(1010,80273342496875),(1012,756685010740740136),(1013,1026900988382969956),(1014,954843394345042004),(1018,864771401797632064),(1020,1143994578694602878),(1023,963850593599782998),(1024,1035908187637710950),(1025,684627416702812184),(1032,140203236507863),(1033,657604719426961424),(1047,810728206269186100),(1061,3984965149811403989012),(1074,864775251229179968),(1086,8449581680387482091580),(1097,3984965149812410720297),(1107,3837377668281373466665),(1117,17613609731752801004877582749682155524),(1119,17613609731752801004877586598912491526),(1121,1031443076219535496),(1123,73752887527039391577047177),(1126,1117012568181407864),(1127,108312164229252),(1129,1116972980930379896),(1131,1116976830361927800),(1159,56630687973455),(1160,846776247090651269),(1161,8523595838),(1162,51682885672982),(1163,6383316631413488566420),(1164,468430992672694351),(1165,1148546560793501868),(1166,69825297276990),(1167,1103494072113733764),(1168,7674552683927042113669),(1169,9002880402216092672153),(1170,1148536666665402575),(1171,6308864032),(1172,9408839395470833500310),(1173,8523579452),(1174,972894631594729605),(1175,270245118056046617),(1176,5839044633),(1177,495453140528439366),(1178,977380083239649332),(1179,977386680309416000),(1180,119307280253012),(1181,119305065365528),(1182,977380085454241844),(1183,140754200461528),(1184,13540387581146570522690),(1185,35737349365785),(1186,140754200232105),(1187,977386682524008512),(1188,9003074083391570215081),(1189,1040450275608510614),(1190,572017632124526614),(1191,1153027620231151785),(1192,6863004042621361627236),(1193,999917878961684615),(1194,8523358268),(1195,689132662241525788),(1196,1112523260997050516),(1197,6678442016945168629896),(1198,1053948428160475305),(1199,977380085454536756),(1200,990910679573176468),(1201,1153027620096778400),(1202,136905774579798),(1203,6198795141428650868776),(1204,136905574121688),(1205,9150274193224595308596),(1206,9371635122109512581172),(1207,2150158270771006118241827568320546),(1208,140203773083820),(1209,1108003717779890311),(1210,1098995419684708499),(1211,118210855846020),(1212,846776247359185044),(1213,1121523864993710215),(1214,9003002018100078354585),(1215,140200484683926),(1216,140200686010518),(1217,104464947265671),(1218,135252682129555),(1219,1044962122311188649),(1220,105007722922016),(1221,134153036538004),(1222,69823350874141),(1223,1044953874564694152),(1224,1053947328648847525),(1225,119307280253014),(1226,972894631258988691),(1227,114907488641056),(1228,1040440926672175236),(1229,1071984270166769830),(1230,104465350074518),(1231,140203437580460),(1232,1044941227764777096),(1233,47834460618772),(1234,8523571262),(1235,14161330326),(1236,140199679279254),(1237,382843355748802580),(1238,1148554810553467073),(1239,69823878608783297181966468),(1240,1144045712428294318),(1241,9224371956933029240979),(1242,8560158544446727987336),(1243,15637053475),(1244,9076766473643772076103),(1245,7969862734086948462728),(1246,118209446723734),(1247,1153052358101770376),(1248,1143998428126150782),(1249,106114214838408),(1250,8187715613),(1251,8187772957),(1252,74357940935342691024781490),(1253,972894631258988692),(1254,7969714099905612644497),(1255,70125667413844441306439700),(1256,972865490711134353),(1257,6174728257),(1258,6174507059),(1259,67076048461859),(1260,292766963879641105),(1261,7969714102104837128325),(1262,7822068051783042080809),(1263,1044961022799683748),(1264,74357940935341590908985522),(1265,1044953874564677768),(1266,1044953875101622408),(1267,29140413874205),(1268,51683221053465),(1269,864776894657568821),(1270,136905708339413),(1271,45633759518740),(1272,5839142982),(1273,6308986945),(1274,274854729019115366590001463342),(1275,743151116342337574),(1276,1148554810553598168),(1277,69824827506758),(1278,633902378359595186578936832172),(1279,8523358256),(1280,1837529677708247086),(1281,140202632290485),(1282,8523595841),(1283,8523538497),(1284,571992890025566240),(1285,554002134774620196),(1286,136901345706132),(1287,67626274054214),(1288,50582904119313),(1289,3837377684774584754217),(1290,8523481120),(1291,3837377681477190950989),(1292,963855542610223238),(1293,3837377660034230853670),(1294,9224471042172615540923),(1295,128654874362028),(1296,14966317121),(1297,46734747541533),(1298,9445602264932789231649),(1299,1153058410315186357),(1300,90713266470932),(1301,77380034150470326601253037),(1302,414377899324776473),(1303,69825162911797),(1304,1153050160420618397),(1305,810733700538114069),(1306,74357940935341591244529842),(1307,1153058409375523029),(1308,140204578291884),(1309,35737685065760),(1310,47830903496712),(1311,14026506272),(1312,50581561843732),(1313,83015275585544),(1314,515045322516465976012119801990),(1315,15905800284),(1316,414377898519330836),(1317,77380034159485224383545516),(1318,8523579424),(1319,1153058410315186405),(1320,9187541525778134745284),(1321,69824827408435),(1322,16845873244),(1323,67076383940677),(1324,8781713156152966684704),(1325,134153036538020),(1326,15772049460),(1327,8634116660276118233255),(1328,7121298999746523037841),(1329,1099004215777730733),(1330,1121531562716496053),(1331,58035080926024056462180377),(1332,8523579457),(1333,59379802611732),(1334,140203236450473),(1335,1053948428361834670),(1336,6174695484),(1337,5704810556),(1338,382843355278901268),(1339,1098981675319574661),(1340,1098977826827509908),(1341,382835108740366361),(1342,71333560125763489279221905),(1343,66497856775238581375606917),(1344,108307600261140),(1345,105563585519641),(1346,69825297104947),(1347,47834460299284),(1348,47830903496724),(1349,8523259933),(1350,51682751021085),(1351,51683220758553),(1352,5838675988),(1353,1153061708783009985),(1354,83019436843078),(1355,1126004373065261210),(1356,81915763957782),(1357,135252078149695),(1358,46732801237017),(1359,14966030368),(1360,8560320698775009263749),(1361,136905640886422),(1362,69825163092000),(1363,238708374114467845),(1364,135252682129459),(1365,136904768676053),(1366,8449599696438547349637),(1367,1040446),(1368,1040449),(1369,1144031964371345448),(1370,9224480056518695886995),(1371,1121531562716496085),(1372,1121531562716471449),(1373,8523522113),(1374,382838957232504861),(1375,35737685082148),(1376,6308986909),(1377,10805297244),(1378,73751559406503730701631636),(1379,74357940975871238910394519),(1380,6174728224),(1381,69827176357953),(1382,69824693108765),(1383,69824693051421),(1384,9408969986663605567636),(1385,1153052362061488304),(1386,13825794191),(1387,136905708437720),(1388,140754200477940),(1389,9445881512300083847328),(1390,46734747344916),(1391,117657945956485),(1392,66497856833787026402869393),(1393,16443228326),(1394,9408915966561176993964),(1395,118761685827731),(1396,1117010915222388856),(1397,75264671986306399617843222),(1398,1053948428361777309),(1399,1153050160420847776),(1400,51683220725777),(1401,8523087901),(1402,135253286338695),(1403,74962403673991224975474808),(1404,2576140873485644109582156943425570),(1405,9076870068535266418863),(1406,1121531563521925335),(1407,1148546559786713238),(1408,1035943924047462534),(1409,7969745628951496278151),(1410,73752444805181622010978437),(1411,9445786914166779674781),(1412,1153050160420790432),(1413,74357424264355398253084825),(1414,972865490979594373),(1415,9076838540034976899143),(1416,12818833502),(1417,269902968788186869195566759980),(1418,972865490711134341),(1419,136904567349401),(1420,9445840957362442461344),(1421,135252682358807),(1422,127006345150639),(1423,140200686010534),(1424,887266307975430180),(1425,103366240837765),(1426,9076843046387409870919),(1427,8523538494),(1428,9076843046387410083975),(1429,7969952822025031950489),(1430,5839167508),(1431,124807187701924),(1432,1153061709118496990),(1433,124806717800596),(1434,968391031027835033),(1435,1677901844),(1436,1058430035206070357),(1437,127005539614855),(1438,9261364533069014925476),(1439,1144019871287713966),(1440,77380661420818231446536326),(1441,864795044049420444),(1442,1031423832416747653),(1443,9445881521099733713007),(1444,135255970693295),(1445,135252078354582),(1446,495453140528439334),(1447,127006345175190),(1448,76775866442597092035838100),(1449,69824693149725),(1450,1148546559988039830),(1451,468430992873930790),(1452,140200686035094),(1453,9408947493957793226929),(1454,959375034069352613),(1455,136904768684225),(1456,12818833495),(1457,9445881518900173586611),(1458,8523726910),(1459,9445881518899099844780),(1460,1035913683047817277),(1461,262473514794756239832709087236),(1462,136901815607460),(1463,136901949825159),(1464,140754200363189),(1465,770077),(1466,69823350931488),(1467,7859069664260307075112),(1468,16711983257),(1469,141574248130456179305083031190782160961570),(1470,9445881513402145570985),(1471,8560262111843518054532),(1472,972894629648466067),(1473,1148544910586355878),(1474,1108013067185963183),(1475,756688860172288040),(1476,810732055700734004),(1477,9076870068535266394281),(1478,1148553160413692073),(1479,9445881489758954578080),(1480,118210252152982),(1481,1747442840008957956),(1482,564567155771003225575670390932),(1483,486445941139406884),(1484,2150145892881844370974053398265860),(1485,56826191711672146827321412),(1486,1031430430090764457),(1487,140754200223957),(1488,17614360195764927671581866039235985412),(1489,869298093987987519),(1490,64079746868077093224218708),(1491,6174760992),(1492,57177826205731),(1493,69825095966752),(1494,6107602976),(1495,46731391868947),(1496,14831829024),(1497,77078171589914098054824056),(1498,1703885830509216145507382959587332),(1499,127008492937429),(1500,9408708776786176376992),(1501,73752592532275842887622813),(1502,959366236432547907),(1503,7969930302377627287687),(1504,73752592536779443454517381),(1505,1002751380351690879196421210116),(1506,981897982156210240),(1507,1144034165945630846),(1508,7674638256169058181253),(1509,119989023840504593890148377),(1510,125351574175779),(1511,968383331761438748),(1512,9371914346387263750270),(1513,5704908832),(1514,876604),(1515,9408965512754617893057),(1516,6308986905),(1517,876636),(1518,105011884277854),(1519,97926090784100853938855945),(1520,972895730300346391),(1521,6174507067),(1522,6174498845),(1523,103908211408928),(1524,69827176046639),(1525,696387),(1526,69825296998447),(1527,6308929568),(1528,14965973024),(1529,1148524019999014944),(1530,81915763957768),(1531,1098981675319459988),(1532,9408965512753543913662),(1533,262468980990891291646330404880),(1534,1459223460651368483),(1535,262462633281657466569179283472),(1536,1787985130246430726),(1537,32039854998555396720312336),(1538,25390246427773483916345350),(1539,134153036537877),(1540,1108007568553975958),(1541,9408947490108697403542),(1542,981902380337037398),(1543,58830852235300),(1544,262462330828850641226625728530),(1545,8523702366),(1547,468430990793400358),(1548,57177356394504),(1549,1153061709118554302),(1550,61964717119179488180207756),(1551,468429892758446157),(1552,468429892758413389),(1553,118761685926023),(1554,6174548027),(1555,468430992873758767),(1556,1148554810687914200),(1557,486445941273698340),(1558,77078171558388901132427384),(1559,468430992672677920),(1560,172881056573550245101896349177195809570850),(1561,9445881511203122577584),(1562,486445941273698372),(1563,50583642480708),(1564,69825297129531),(1565,69826371108929),(1566,28110329521906399559434246),(1567,1153061707843354814),(1569,1071986469189845137),(1570,1071984270166999255),(1571,140203236540631),(1572,468430992873545735),(1573,1044943978355630216),(1574,9408947491757964665004),(1575,69827176292384),(1576,140204444541150),(1577,9408947491758568743105),(1578,1837515932202229766),(1579,1153027620096835647),(1580,1040450275608494216),(1581,136354073288824),(1582,14942434715137905098818),(1583,59929692446752),(1584,14610393321811133169730),(1585,1108013067185807526),(1586,9187577547977144311956),(1587,1148554809748152533),(1588,6308495389),(1589,128655813984433),(1590,1153056760309465214),(1591,959366236432547868),(1592,1153027620096704657),(1593,129205569724432),(1594,7859209291241918349444),(1595,118211795656837),(1596,1040453574210543766),(1597,70126110225840184721735812),(1598,1044953874094497927),(1599,1044953874766020741),(1600,73752444949314404689027219),(1601,136905708208309),(1602,69824827531289),(1603,7969930297429825085575),(1604,122060287959175),(1605,8523726942),(1606,9445881521099733713071),(1607,1026920226614485017),(1608,73753109032085114106265757),(1611,1107991623152033961),(1612,16711688373),(1613,35737349496864),(1614,3837386693622905561120),(1615,10404369013426366930965),(1616,1468220762757849127),(1617,4021840609817492029444),(1618,269901155104287026273338302525),(1619,906210193757602915668940144678),(1620,1044928033423687729),(1621,959382181498790021),(1622,6308765725),(1623,292766964148076561),(1625,15905554492),(1626,1148538315999994054),(1627,10773389459995748507652),(1628,8560104498502151766149),(1629,1148553160413692102),(1630,5172623582532897584992720542728230),(1631,1148554809748283618),(1632,67077457584181),(1634,16711876801),(1635,17181909205),(1636,51682751291421),(1637,113261375840399),(1638,1035950524204638342),(1639,9187451443338951557268),(1640,6198795139782940852264),(1641,972877036053012613),(1642,122601385640006),(1643,64383048409795006278344831),(1644,1148546563343655089),(1645,9445777926760882086064),(1646,128101628149795),(1647,9076770959651415163015),(1648,92369446477864),(1649,9076798002144061571225),(1650,1040413),(1651,7969714099905478402181),(1652,140204444549336),(1653,9076770979995400323222),(1654,9076770979995400323225),(1655,950343643813716100),(1657,15906349148),(1658,1049447026616762533),(1659,972865490711117959),(1660,1148524020603781280),(1661,1044943978355556433),(1662,247610979993596671374374518788),(1663,604183654621506695800311414916),(1664,73752887527039391577047172),(1665,9003002020299101733012),(1666,6174728272),(1667,959370086871089300),(1668,806236701269721128),(1669,7121298993149721706653),(1670,9003056068993060610221),(1671,140754200461543),(1672,5839126560),(1673,5839126593),(1674,17114800357),(1675,1121526065091354820),(1676,9076770979996407218326),(1677,7859128219301800099880),(1678,77380661402826373932236975),(1679,1035923583082487959),(1680,633902378212016725988834951336),(1681,1153058410180960485),(1683,9187523510828929777860),(1684,1031445275444175061),(1686,1121531563521908951),(1687,77380661402828025145737388),(1688,1153027620231151791),(1689,139649251794984),(1690,572004986800775185),(1691,1035925232349929606),(1692,1031423832416821381),(1693,9076770979996407218311),(1694,6107619360),(1695,50581897322528),(1696,46733740908569),(1697,75566940623003906559590578),(1699,9003002018649834406021),(1700,9187469459386929922181),(1701,9002898420463094104198),(1702,238708374383042582),(1703,29139004497942),(1704,1153061707239112879),(1705,6174728221),(1706,990910679572783237),(1707,125906229428372),(1708,9076870068535266394319),(1709,544991084745760809),(1710,8523538499),(1711,887297097791094932),(1712,70126147096801536703266948),(1713,972870438513459348),(1714,8449424035159406223507),(1715,1031443076219551892),(1716,972870438983245974),(1717,1062977070777933988),(1718,604183655912792297255614988436),(1719,9076770979996205965462),(1720,9187478466036428849302),(1721,140204444647640),(1722,9002984002601856114836),(1723,2988516668874395099151),(1724,292768063391268881),(1725,1044953874564186245),(1726,1121499673456427156),(1727,1076417492459208774),(1728,1108012513872912534),(1729,35735805804552),(1730,9445854497302812336344),(1731,9076798002144061571207),(1732,4362584112),(1733,1121518367436087431),(1734,74356907868128918665224327),(1735,9445881520549978243303),(1736,9003074085041039229141),(1737,292763116192899092),(1738,14314894102872073764880),(1739,1044953874698895496),(1740,140200685912214),(1741,8523368657785120161884),(1742,1031443076219551765),(1743,35738289143833),(1744,1031445275242569881),(1745,968373436022988947),(1746,9003002018649833898131),(1747,1031443076219084947),(1748,1071984270166909094),(1749,7969889764480537247892),(1750,1040450275608019091),(1751,810740302977540228),(1752,9187469458837173674137),(1753,62871706577752443885592712),(1754,1153052362061504688),(1755,1031443076353794255),(1756,1062977070777794597),(1757,35738289143837),(1758,65289927291495658212761735),(1759,4362584124),(1760,1107983376009314367),(1761,9076798003793396162710),(1762,712771),(1763,1777731),(1764,1044962118485704840),(1765,972865490711134343),(1766,118757994471559),(1767,136904768790744),(1768,1044961020786090148),(1769,968378385436033174),(1770,1648386740299874343),(1771,9003056068993060544676),(1772,125906229469332),(1773,1040424433796546693),(1774,35738289086496),(1775,959366238378950809),(1776,1103508916796055702),(1777,972895727280791687),(1778,139652943691981),(1779,136904768659609),(1780,7969930297429825036421),(1781,105015239254076),(1782,7822234722908043788372),(1784,127006345150630),(1785,47834460635158),(1786,9408911461862038323398),(1787,123314455468334038047637570),(1788,1148545463832068262),(1789,887308094182588581),(1790,88859885128367218314510342),(1791,127008962560169),(1792,123615801299355078483943430),(1793,981897982155882520),(1794,959366236768223379),(1796,67076383744045),(1797,959354691829006472),(1798,959359640101134484),(1799,6308888593),(1800,51682885672985),(1801,720660063086346385),(1802,50581092057133),(1803,1468229559052197894),(1804,35735805804564),(1805,5839167510),(1807,65287897924442826694770723),(1809,6308929601),(1810,5839167553),(1813,1031423832416788613),(1815,105007723020320),(1818,9076770979996205891737),(1819,292749920375586836),(1820,4362584093),(1821,14966595676),(1823,8560104494653659848837),(1825,69824827367449),(1826,106114617516182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8944c3843d1385 0x187c312886d10ba 0x143c35e86df10d6 0x1af428845538a2a) (w 0x270c21a8445130e 0x1894436885d044a 0x154c1ff886b0c3e 0x21741128c628aa7)) (q (w 0x218e30f862510da 0x1a8c3a886730659 0x188c42e82e90d52 0xffc2f685d110da) (w 0x1984431886b0dbe 0x15a428084c90e4a 0x1adc26b851b0aa6 0x3743be886103ba))) (q (q (w 0x76c18880eb1082 0x26dc007885f03ae 0x209443387c510e6 0xffc28a4005800a) (w 0xffc15c432d8dbe 0x146c30f886b0aa6 0x1b1437a886d136e 0xc4406e80050d72)) (q (w 0x219c0eb87c510e6 0x3c42f86b709ae 0x1df443081db03ba 0xcb42e882b8800b) (w 0x21b443586df07fe 0xae630e86230c4a 0x13242f185010721 0x19f45be86a70cc2)))) (q (q (q (w 0x359c435861f10da 0x140630e81dd03ae 0x1c8428dc1b11591 0x14042a48825061a) (w 0x75c0ed82e90ea2 0x1c2c43a800f10be 0x76c18683751082 0x2184007885f03ae)) (q (w 0x1a0c6da45018efa 0x19ac0ff858e8aa7 0x21b430f886b13be 0x21c435386a90cfa) (w 0x154c27484e70da2 0x133c130458f8c3a 0xba43a885530b1e 0x13a4273861d10e2))) (q (q (w 0x140406e831084c3 0x76c3be886104c2 0x21d4007885f03ae 0x151c4fc42618e16) (w 0x21d413088730db6 0x1bf2130c61d0e16 0x1b6c2a386e50e9e 0x19b43a889fc8a03)) (q (w 0x1b7c1ff85d10bda 0x21b443586ed0cfa 0x140443986230c4a 0x98442e877d10c2) (w 0x1c2c43a870910e2 0x73c5dc42618c3a 0x38345d4885c8a03 0x7341d583d10582))))) (q (q (q (q (w 0x21843858875104a 0xd5c18880dd0efa 0x75c18683751082 0x984007885f03b6) (w 0x2fe2130c867000a 0xeac37885210b22 0x1ab43848261025a 0x1df4430870b10ea)) (q (w 0x2c9c43a4005800a 0x2102130c3930756 0x2ae22c7c1cd19ca 0x27b22f1c6e70c5e) (w 0x33e443a47218dd6 0x7344eb870b04c2 0x218407b83571082 0x76c3be8311061a))) (q (q (w 0x14007885f03ae 0x218e17483d084c3 0x76c1ba80f70625 0x21be007885f03ae) (w 0x26de0078a9d10bd 0x160028261104a 0x386a130c57709fd 0x2540b049d7824a)) (q (w 0x75c0ed831093fb 0xf4a55cc00f10be 0x1bac37f4b7d86ae 0xe4606e83909753) (w 0x2f624f4c59b13d1 0x6c42e44bb98b36 0x126c35689fa97f3 0x1bd457d4c15989e)))) (q (q (q (w 0x1494587894c95f7 0xcc419981250da6 0x363a620c59b0dea 0xf12631c74d0c5e) (w 0x18bc65f4c93838e 0x32c62bb8728992b 0x1c1a65fc64912d1 0x33c63248cc38a82)) (q (w 0x1d4c0028cc310d1 0x11d267cc77d10c2 0x33e2692c6bf0d82 0x15dc5204cf98c8e) (w 0x351609e81649a57 0x363e201808d08a1 0x12f26d6c1371b59 0x252c298898f09d6))) (q (q (w 0x36b43ee813b1652 0x174421186131b1e 0x1443488710de6 0x1409e8868897b) (w 0x1aa4259868a931f 0x12f443544b38d42 0x12f667c88730c4a 0x252a594ca9d10cd)) (q (w 0xe44354d8f8a86 0x14ec00288691ace 0x1dc4048cdd09aa 0x21a415c8c1900d6) (w 0x77435b84d7000a 0x76c3858cf910e6 0x3c42f8a9d10ce 0x168c62b89128073)))))) (q (q (q (q (q (w 0x218401c885d05d2 0x75c18683570efa 0xe60ed800f10be 0x1df443088711461) (w 0x210401c88250b1e 0xc3455c837501ba 0x3c42f81d703b6 0x31aa01cc77d10c2)) (q (w 0x4f41ec83350602 0x1df443088710756 0x21a401c88750dde 0x279c42042b9800a) (w 0x75c0ed82b9039a 0x1df4430800f10be 0x187c2a7886a8573 0x3cc433860109ca))) (q (q (w 0x19f44368ab901ba 0x7740ec87430ce6 0x21a401c88750dde 0x21cc15c8825000a) (w 0x776007885f19f2 0x75c0ed8b7d0619 0x1c5c635800f10be 0xe443a83ab03ba)) (q (w 0xe63be886110e2 0x7763be875110c1 0x150c29d8b291049 0x3c42f800510d2) (w 0x41443788668573 0x378c70f87dd1082 0x163c0b28b1502d2 0x14434813d0572)))) (q (q (q (w 0x10643e587be8a9f 0x2d345ab8bfd094a 0x1400381d90c3e 0x1f72003ccf910e6) (w 0x89409f89c3011e 0x21ac003886d0f4e 0x139415c8d671846 0x3cc002886910ce)) (q (w 0x153c4128ab901ba 0x21820ecc00f10be 0xe20ecc1d90efa 0xe60ec887503ba) (w 0x187431184bd10d9 0x217415c8cf910e6 0x263c0b341d98072 0x37460c806b0572))) (q (q (w 0x76c01c885d0622 0x7760eb800f10be 0x1c3918d9b10d9 0x13946b3886b179a) (w 0x77441289b710ce 0xc34188806b01ba 0x21a40eb81db1832 0xe442e82b9000a)) (q (w 0x3672003c00f10be 0x26dc4338ab909ca 0x18940ec886b104a 0xae401c885d000e) (w 0x144348cf910e6 0x1e1f2882c800b 0x35c2007c6db18c9 0x3504003403989ca))))) (q (q (q (q (w 0x76608b8dec83af 0x369a0edc53b1a51 0x1b8c4be41dd8a92 0xf963768c628573) (w 0x2eea25ec5431b59 0x187c5ab454f8dc6 0x1df630f8b4c8b1f 0xc23eec61f1891)) (q (w 0x1bb45c640318dce 0x20963738afc9013 0x2f02416c6f71a75 0x1bdc4b948418dc6) (w 0x886319822090bb 0x37da42fc53b1b6d 0x1ae44ac48618ca2 0x21a63778c0a90cf))) (q (q (w 0xfc2435c61f1855 0x1bdc67643f18b02 0x6ce0d987b490db 0x314a3dac011135d) (w 0x14ec616486f8dda 0x21ce3718c9090e3 0x347243ac75115b5 0x9ec01349598dea)) (q (w 0x25ce3788d2e804f 0x16de2db846d0b75 0x1ed22ddc2ff1ac9 0x11a443747b5810a) (w 0x25f62c08c1e90df 0x25624c7c47b142d 0x11ec61049598762 0x13de2c084f6935f)))) (q (q (q (w 0x31ea4dbc13d1b55 0x23ca50bc451007e 0x234a54ec6230c4a 0x118255cc88b010a) (w 0x284a2b5c56b0aea 0x3a45e145758b9e 0x187c2ba4a13800a 0x85c038823e95b7)) (q (w 0x2ca60028cfc95fb 0x148a5abc7db0fe1 0x2ea25c6c4e10252 0x23dc3c14bbb8c92) (w 0x2f0637886d68f07 0x30125e1c0490431 0x140aa81530186 0x2ff60948520979b))) (q (q (w 0x302e040822304ad 0x306609d81370ff1 0x48a60fc6251119 0x31d2610c0170022) (w 0x10c42884c2d823e 0x314e61685150863 0x315e37784eb0a71 0x318e230857109f9)) (q (w 0x31962c08a5709f9 0x143ab877901f5 0x31d60898ce681f7 0x324609b810302c9) (w 0x45c3718cff1bbd 0x339e17d860c99bb 0x11c41f3858d0a29 0x16744784ced88ca))))))) (q (q (q (q (q (q (w 0x15fc4034cf98b46 0x33fe67c85c499fb 0x5aa68ec21f04a5 0x962694c3cb049e) (w 0x45c2a48d29012a 0x9dc15b8a4a9a53 0x257468e82769a5f 0x1f7c67684730102)) (q (w 0xdec1c186d505fe 0x1b8c18d83210702 0x34762a48ce7022e 0x34ba676c3eb19d9) (w 0x33b427487df08e6 0x339c371837b079e 0x92412281f503fa 0x59c031816b1376))) (q (q (w 0x152408b8d1d048e 0x92608b86e31316 0x144c1f380811385 0x1b8c18f86d505fe) (w 0x9242a48ce7022e 0x34be634884e99db 0x33b469482511385 0x201a124cd1d0492)) (q (w 0x2b92128c1ab036a 0x6c4094ae58cb6 0x33b640e8019002a 0x14c20e1c1c3195d) (w 0x37a2657c05700b6 0x16943984d1d8802 0x169c2904d298e22 0x1f4420d45a7825a)))) (q (q (q (w 0x16942d5896e9a77 0x1b4428a4d41800a 0x4b46c14d658d7a 0x2be60028af89ae3) (w 0x2e8245fc005117d 0x145bd4ba1800a 0x1d5e002875696f7 0x2e623adc0050eb5)) (q (w 0x143b34b99800a 0x1d76002875c8ecf 0x1e723b2c0050ec9 0x143cf479d800a) (w 0x1e6600287988f3f 0x1e523b0c0050ec1 0x141344795800a 0x30c60028c3084d3))) (q (q (w 0x30424b7c00512dd 0x141314c11800a 0x2ffe0028bfe84c7 0x30f25e5c0051795) (w 0x145da4c3d800a 0xbe600282f8976b 0x22ea602c0051809 0x1470048bb800a)) (q (w 0x366e2ac85b4800b 0x23ba6cec1090fd1 0x20ca6d3c83d0a7e 0x369e6d3853d0a96) (w 0x2046d5c22304b1 0x23642a288309b5b 0x40408688d29b6b 0x37a609285209b6f))))) (q (q (q (q (w 0x1e726f6c5590b71 0x3140cf4def8eca 0xb344b7419f8186 0x17244938df79806) (w 0x381e09985209c03 0x36d637c8da71b69 0x220270dc5f7066d 0x1a8a70ec8e703ce)) (q (w 0x1daa70fc291050e 0x388603d876b8eae 0x8663cc87910431 0x1cda713c54112d1) (w 0x1d9c2304e298b36 0xf5a718c49b1c5b 0x4fc2994e33839e 0xc4271ec4ed0dee))) (q (q (w 0x121c2264e4183ce 0x96401a82549c8f 0x1b1c09e83349c93 0x4f437d4e4b8daa) (w 0x393e10285f09c9b 0x1abc385830f1145 0x6bc5444e518e52 0x3956095875c9ca7)) (q (w 0x3ea4e6c5431399 0x164c3eb40fb8186 0xa8c33c4e578b32 0x2bfc10e8a1e9cb3) (w 0x3dc5204a1f8662 0x1d2a72ec5831cb7 0xd9c55e4e5f933e 0x360637a8d80957b)))) (q (q (q (w 0x454730c5490a1d 0x18bc0184e638802 0x2222732c65d0cb6 0x39a63128e6785d2) (w 0x3642735c3ab1215 0x197432c86df0c56 0x39b667c89129b23 0x14641c983ab1216)) (q (w 0xeac557890a9cdf 0xba46fd4e718726 0x9bc36f85ef0bda 0x23dc30e865d0cb2) (w 0x1d843df4e739cd2 0x39de37a8b8a9ceb 0x2caa73cc6270c29 0x19c3094e7b8daa))) (q (q (w 0x39f632e865b0c2a 0xc7c36b80d30f79 0x39fe32e865f14ee 0x3a063eb87cd0835) (w 0x29da741ca8710ad 0xcda742c6b90d92 0x25444444e87827a 0x9d413986230c3e)) (q (w 0x43c74188e09d13 0x31b2741c0dd022e 0x31b6239846f0b6a 0x5aa156c13b0559) (w 0x1ef2745c169019a 0x399a746c1350272 0x1dc6394e678c46 0xffc36f85ec98e7)))))) (q (q (q (q (q (w 0x2be2747c65d0cb2 0x16a639989130b52 0x1a7c383844114a1 0x196432d87530c76) (w 0x15e42e54e918cba 0x238442b8e93837e 0x3a5e0e285ca9d2b 0x3a544dd8e030aee)) (q (w 0x3a3c220844311c2 0x17bc34f8dfb0982 0x196432d826f0bda 0x11bc1768ced0cba) (w 0x54a220c46908e6 0x18f42204443835a 0x15dc60385028883 0xfbc6fd83ff11c2))) (q (q (w 0x1a6c1e685ed0bde 0x197432c826f0882 0x15dc2d185c0879b 0x196c31e869f0982) (w 0x84c19944418cb2 0x1d0c220890a9377 0x140a220c65b0cbe 0x77c18585f107de)) (q (w 0x15dc49589bb047a 0x11043a8869b1216 0x1b8436f889f11c2 0x399c1e686b90d82) (w 0x19641608e91120e 0x1ef21e6c8891ce2 0x110674581690276 0x301e37486d91a59)))) (q (q (q (w 0x306a1e6c3cd11ed 0x1d0a676c65b0cbe 0x1ef2696c74f0dca 0x39c460d4e67820a) (w 0x306e3a8865f0cb6 0x9cc1988de3045d 0x2bcc42b4de38bf2 0x378c0b481a5039a)) (q (w 0x306c485813d1ce2 0x3846024de38a86 0x3a5663982429d23 0x380c647889f03ce) (w 0x18842ea82c11bc6 0x11bc2398c0d1112 0x5a26f1c3cd08d2 0x103c67d4e99827a))) (q (q (w 0xccc68f833499f7 0xbec74183209d37 0x2b3466b88e09d3b 0x8340208e8506ae) (w 0x1b1c49188571d3a 0x9bc17d8b0b0d72 0xf342ea85f91ce2 0x2b366f18c1b1216)) (q (w 0xf3431082c11d29 0x15fc42b4cd79112 0xd5c1c1892b1d2b 0x3a7e0ef831d1d3b) (w 0xbec1928d1f0665 0x3a7e17d8e9e9a3f 0x335a742ce850419 0x9cc68f86b91d3e))))) (q (q (q (q (w 0x2b3470185f91ce2 0x242c234846f08e6 0x32ac66e4acd9836 0xc442708c0499af) (w 0x16bc48a81850a42 0x84c10b8331024a 0x2b6c4358481047a 0x242c3108e710582)) (q (w 0xf340f38de31836 0xf36566889f1112 0x2b62566c54711c1 0x1bac74d86c10ea6) (w 0x39c413983cd120e 0x4540b543cd8bf2 0x139437b86d695b3 0x1b8c17d865d0cbe))) (q (q (w 0xf3617483cc9bc7 0x84c0f38a5d1be1 0x23fa52ec2410486 0x1d0a732c3cd1cca) (w 0x1bd43094e9f8dda 0x323c44f4ea18cba 0x34ee3b38d3a9d47 0x2802752c70b0e49)) (q (w 0x103c54a4a018f3e 0x18c447f4a958676 0x1bd430a4ea7879a 0xf3437a88fe9d53) (w 0x29ec0ef85ee9d57 0xcd444f82f10d82 0x23846f98125064a 0x311447686591b22)))) (q (q (q (w 0x197432d8613081e 0x39a46398a5c9d5b 0x22247558ead0f06 0x23fc7538e710582) (w 0x380c7328907079a 0x11a6234846f08e6 0x1e0e32d865d1715 0x17b2234c2e908d1)) (q (w 0x196413785ef1bf6 0x19747544a5d8cba 0x2e2e1e688ff0cb6 0x39f43de81350669) (w 0x17c435c86c10806 0x77c0f388f70bde 0xb045c58213047a 0xba44448e710cb2))) (q (q (w 0x19741e688ff08d2 0x103c58d8df29717 0x297435c86c10c26 0x39a473988f711c2) (w 0xba462288ed1716 0xc448383071ce2 0x196c32e83cd11fe 0x2c6e3a5890a94bb)) (q (w 0x2e2e29285910b5e 0x2612639c10d02c1 0x29724c2c7bd1d1a 0x15a42e54a5d9d4e) (w 0x184c2078b8a9be7 0x49409e88ed1d4e 0x196c32f86f5064a 0xf3447f8e710cba)))))))) (q (q (q (q (q (q (q (w 0xf3652e889f08d2 0x11a608181130f79 0x59a52ec0631605 0xc2581c137020a) (w 0x23825c5c65d0cb6 0x135c26c86d70dc6 0x3a82732c65d0cbe 0x108c4764e698cb6)) (q (w 0x39ce1c98d889ce3 0x39f644f82fb1cc9 0x22cc16089ff1215 0x39f2753c3cd1d43) (w 0x23dc312823d03ce 0x147c26c88e11b22 0x103c5c589070b3a 0x197437686150426))) (q (q (w 0x4041f44b8b8cb6 0x39f60e58163021a 0x39a47538b8b1ce1 0x33725c5c8890582) (w 0x18c45c54cdd85f6 0x724175881c9717 0x23dc4a885ee9cd3 0x197432c827504e6)) (q (w 0x197432d8e7692a3 0x39de4d385329ce3 0x2e2e5c586331ce1 0x22ca733c1151ccd) (w 0x23b2753c3cd1cd2 0x22cc1ce86f7164e 0x2c8428a4ea9879a 0x3aa4378890a9643)))) (q (q (q (w 0xf341b488b29d53 0x20742608a109d57 0x196432d82eb0d3e 0xf12508c3cd1166) (w 0x22cc1608eab036e 0x16d43a54ead879a 0x3ac60fd87bc9d5f 0x37ae1e68deb1165)) (q (w 0x37ac759c2fb0665 0x37ae756889f1d52 0x254647b86e112a1 0x20ec75ac1af0785) (w 0x24441c98e8d1d6f 0xdbc42b8333066e 0xf3445982c10d82 0x114275cc357113e))) (q (q (w 0x2b1c57a85070a12 0xcdc73f86d7049e 0x197c17d898b14b6 0xa40f745098cba) (w 0xd5c75c8508958f 0x3ab444f8ea91bd6 0xa0414285de8a13 0x217475882569bd7)) (q (w 0xbec19b813f05f6 0x1424756889f1d52 0x4f46c1883a9cff 0x1ac17d8337024a) (w 0x3ab444f85091cfe 0x14261e688b31d52 0x39fe30f8e8f11ed 0x27fa754c0f31ca5))))) (q (q (q (q (w 0x15dc5164eb18582 0x3aee1b6896e9d73 0x3ac61e68eb11165 0xf3445982c11ce5) (w 0x11bc09e85b49ce7 0x3afe1988ebd88e6 0x23da03cc76b00f1 0x300c74789190b9e)) (q (w 0x171449388e10ada 0x193c0e38bef0b92 0x22cc5c588ff1196 0x3afc41d476b879a) (w 0x39cc3a585910ed6 0x196c32f86230de2 0x2bc4448b8b11fe 0x14241778eb11216))) (q (q (w 0x1426139826f079a 0x1b943a085910b81 0x23842bb865b0cbe 0x1a7c26086e50476) (w 0x8ee32d86590e9a 0x8ec41d81c70b91 0x1d0434f85910982 0x142448386e50e9a)) (q (w 0x196c32f8eb11216 0x8ee1e688b30cb2 0x1d2a284ce7319d9 0x1a6c2844ced9d7a) (w 0x1e2c3cc423b8476 0x15c4392450983de 0x4f41984ebd8e1a 0x1c0636e87009d7f)))) (q (q (q (w 0x3b0635c86c90639 0x3a8273bc6f71ced 0x8ba11dc3cd0476 0x20b2125c0590496) (w 0x3632750c22f00ce 0x9142f74d8d80ce 0x8ec32e8659049a 0x14ec7504ec38dbe)) (q (w 0x1d0c34d876a9d43 0x196c32f859d1ce6 0x152463e476b8de2 0x1dac3a1883b0d36) (w 0x3ac448586f11ce6 0x2224311865b0cbe 0xf3417780af11fe 0x23b4117806704de))) (q (q (w 0x9cc5c5823b1d42 0x1dae3cf87fc815f 0xcf46f582a90cf6 0x20740e483c50786) (w 0x12942e782c10c9e 0xf34459858f169a 0x3b0c47b824d1cfe 0x84c5c588ff015e)) (q (w 0x1b8c52d4c7d8476 0xd5c1b4889f1ce7 0x152441d81c7078a 0xf3445982450582) (w 0x31f2750c23b015e 0xf0263ec0af05d6 0x120c3978af906ba 0x172c2e482830aa2)))))) (q (q (q (q (q (w 0xfbc26085e10bba 0x3a840e4845108a6 0x9cc12582c11196 0x20742c7840f0b9e) (w 0xf344598b4d05d6 0x8ec109824d1cfe 0x23fc63e8ec311ee 0x17c2057c0af1716)) (q (w 0x2daa63ec24d048a 0x1c345948605082a 0xac07384810d56 0x290453987290e56) (w 0x84c465864f06d2 0x17545c588ff0476 0x23842bb83cd1166 0x27dc2f74415815e))) (q (q (w 0x19644a886e11112 0x8ec10982c10cba 0x105444f4ea18baa 0x29ca20ac63d1d42) (w 0x31f444f83ef06d2 0x1054311888912a2 0x8ec32c85d50c7a 0x2bc4708b8b11fe)) (q (w 0x284220ac3cd1166 0x2bc470869d0aee 0xf1234ec3ef089e 0x22cc1608eab1cd2) (w 0xb0450d8889079a 0x23dc30f823b0426 0x28465c588ff082a 0x39a61e681b71165)))) (q (q (q (w 0x103c139824b0d39 0x23fc20a88f70b1e 0x8ec12682131716 0x1a742bb8b9a8d3b) (w 0x23dc30f80af11c2 0x227c5c588ff082a 0x39a41e2469d9422 0x22cc160869d06ae)) (q (w 0x256c42b469d879a 0x6940e381c11076 0x8ec12583cd1166 0x1712125c2731716) (w 0x1ff42b5867b0e5e 0xf0c154833d0f3e 0x18c0f1824b078a 0x1a74444822f047a))) (q (q (w 0x193c1398a11113e 0x2bc47082c11196 0x187c2c78b4d094a 0x105447b83cd1166) (w 0x8ec1098b8b11fe 0x1ef408c838c815f 0x2db450686d701a6 0x197c13786eb05f6)) (q (w 0x9141e6865d04ea 0x8ec05789070dba 0xeca122c23b0446 0x1afc55185330e7a) (w 0x9d409e854512d2 0x8ec1268273079a 0x92e05789070dd6 0xb0455183930781))))) (q (q (q (q (w 0x9344b483691d4e 0x227c05789070476 0x9d61e688b3048a 0xca45038ced1215) (w 0x22cc32d865f04ea 0x241c375823b079a 0x153412588ed015e 0x1c1a125c0af120e)) (q (w 0x2bc483824b0a9a 0x2382125c23b049a 0x227a13ac6db1d72 0x2aac4708245145a) (w 0x2bc483823b049a 0x92c41d83cd1166 0x93455588e10aee 0x105605789070476))) (q (q (w 0x227c34ec0f309fd 0x1364125883b048a 0x2b342bb841511da 0x241a20ac0af120e) (w 0x8ec12680af12d2 0x92c41d8275082a 0xf344598245113e 0x1a7a122c0af120e)) (q (w 0xbbc32c865b09aa 0x9bc1228273079a 0xb043ea8eb68497 0x2dbc1c983cd1166) (w 0x197c17d86d709e2 0x227c36e86eb0cba 0x5c05789071d5a 0x8ec1398245045e)))) (q (q (q (w 0x93627984731716 0x13c4126869b12f5 0x227c36e82fb0dae 0x11cc32f84f31d5a) (w 0x8bc03180170cba 0x8ec13982450dd6 0x8ee05789071716 0x8ec470869b0e41)) (q (w 0x191c12580af120e 0x1c9a057c0af120e 0x196c350423b8e16 0x1d4c122c0af0cb2) (w 0x9163a682448497 0x1b74126c54d12d1 0xbbe1b4895484eb 0x914485824b1166))) (q (q (w 0x1a8a13ac275113e 0x2aac47681c7132e 0x22cc05786590cb6 0x242c13a883b0496) (w 0x196c0e38a58879b 0x92c45980af0cb2 0xf3447082751076 0x15b457c4245848a)) (q (w 0x1ef403e84408497 0x9d60e88c9118ea 0x215a122c6470489 0x166c2e043cd8706) (w 0x110626c84fc882b 0x1632278c0f31355 0x1a6e2868ccf0222 0x242a397c11102c9))))))) (q (q (q (q (q (q (w 0x79c186495b8b46 0x28460798e90932f 0x23b2516c6310d41 0x4942c8859b0a62) (w 0x1dc0e281530b92 0x111c26a8889103a 0x1304350864b0872 0x2bc32c865b0d4a)) (q (w 0x15b42e044399216 0x232c3278c610fae 0x20740e28a1494b3 0x2bc35184c109aa) (w 0x1df250ac6590cb6 0x28544854aab8426 0x177250ac8b31836 0xc32566c5e1196e))) (q (q (w 0x39946f44b6d85e6 0x2e2e17d86f5066a 0x167e2cf86750e61 0x29ec18880ef07e9) (w 0x31d65f48bfe94f7 0x1d45538763038a 0x29ec17982f50eba 0x242c465864f0f86)) (q (w 0x29ee0f388b31836 0x1f5c263856d15e1 0x29ec3f18a5918c2 0x21ac57e86630cca) (w 0x232c32781e715b6 0x914483870b0b3e 0x29664598c1b1216 0xe4c68f8e851d81)))) (q (q (q (w 0x3a74647859b1226 0x222447f8a59113e 0x18f4325863111ee 0x306c4858a150c3a) (w 0x20ec139826f1166 0xbe601582f884df 0x285644f8d71191d 0x1fba52cc571186d)) (q (w 0xe4c6ee4a7b8ec2 0x1bbc3dc874b113e 0x37f2578c65b0cbe 0x306e2e787dd0a3a) (w 0x17842ee80e1196d 0x8403683f50ece 0x23b460d8153029e 0x1e343c987c315e2))) (q (q (w 0x30bc3e984610fae 0x39fc74788f70b9e 0x15fc2c888e110ae 0x15a42b685770af6) (w 0x232c32785cb0b92 0x17761228907038e 0x177447f86ed0f05 0x130426a8755103a)) (q (w 0x196c118864b0d46 0x9141da80af0cb2 0x2bc468988ec8bbb 0x15fc2c888e110ae) (w 0x172c2e485690aee 0x2f3456d4783838e 0x54c3ee8eb915e3 0x9144838a15038e))))) (q (q (q (q (w 0xda47514a1591ee 0x15b42e287290b26 0x285403b8c030e1a 0x23dc2e789af185e) (w 0x1e0c26086a30c7a 0x1964327865b0c46 0x241c0e380af1196 0x13046884a15848a)) (q (w 0x18c462386a311da 0x71c3aa8a1511fe 0x2bc32e86590cb6 0x17744448245076a) (w 0x85c20b858e8bbb 0x9bc2ee883a942b 0x13043c184388bbb 0x2bc32c865b0d4a))) (q (q (w 0x9be41d826f0bba 0x23da21cc2a70f3d 0x4bc3b345dd9b22 0xd8439347838252) (w 0x1bc4636483b8e1e 0x71c6ee4c1b9216 0x2a3e2bf8a8e98c3 0x31b61cd83970f39)) (q (w 0x196c32f86f117ad 0x32de26c8c6497af 0x2382667ce8304dd 0x40408288571cba) (w 0x59452e87bd04de 0x29761378331162a 0x17c2556c11b1559 0x238221ac43f086a)))) (q (q (q (w 0x9bc59c8e8d0c1a 0x72440e443f85f6 0x2ce626084d50b92 0x30bc4d282c31c01) (w 0x193c1ce89ff036e 0x23dc2e78c391196 0x1a8c31888ff0c7a 0x196c057859b1672)) (q (w 0x33b648588890cb2 0x2e2c4c586b91d35 0xbec7378ccf1d3a 0x2e8a139c59b04e6) (w 0x2e2e05789131d3a 0x242c67682731165 0x333e59c86a284e7 0x1aac5f68c2f1c01))) (q (q (w 0x2b2c4ff81b7134a 0x30e4465864f073a 0x10fc6c088ff0b36 0x10fe139890b05f6) (w 0x166c5c581a517dd 0x10fc459824911c2 0x9ce485826f04e6 0x333a21fc6ab0c01)) (q (w 0x2bc32c865b0c96 0x333e24f896e9717 0x26941b28bed124e 0x27fc0db8d130e6e) (w 0x193c61c839d12aa 0x227c485859b1196 0x3a3452e49ff84e6 0x15dc47085491cc6)))))) (q (q (q (q (q (w 0xf441ab892b0ad2 0x171252ec26f015e 0x29740d281cd1d2a 0x242c2cd890b04de) (w 0x27fc4598273113e 0x9ce4ff88b31cde 0x27fe3cc877b01f9 0x196c32f83931d5d)) (q (w 0x1464378847308de 0x15b44b74a5d84e6 0x249c16482c30ede 0x344c24d83c30b8a) (w 0xbec732851f036e 0x167437888cb0c9e 0x232e0db8ddc8c9f 0x9cc444864f113e))) (q (q (w 0x2e2a327ca5d1166 0x1d4432788b30b3a 0x9cc39685191836 0x196432d8c4284e7) (w 0x15ec262464f815e 0xa941548600898b 0xc941c98dbe94bb 0x23b437b826f027a)) (q (w 0xbc43014b8b84e6 0x306e08a81668c07 0x20744e6c1cb1399 0x215c47082cf0222) (w 0x27cc6568577078a 0x9bc09e8889036e 0x30e6459827311da 0x374045854302cd)))) (q (q (q (w 0xc0c111830f0f7a 0x30e419a833105e2 0x23b437b826f027a 0xe4c5c5889f04e6) (w 0x36fc4594b8b9166 0x10cc29a4b8b9716 0x23dc2fa85ef0a86 0x196418681df03ce)) (q (w 0x9cc476826f0cba 0xcd444f82f10d82 0x4f437b8e4b1722 0x222413988ed04de) (w 0x6fc1e683d08867 0x23821e6c0af034a 0x17142b482b90aee 0x2a321e6c26f079a))) (q (q (w 0x238442b85f58356 0x9d41e8853f0706 0x2bc1e6881d03a2 0x9bc13988ed04eb) (w 0x30e61c98432879b 0x9cc476839304e9 0x238213acb8b04de 0x14fc2e288570af2)) (q (w 0x5840b381a5039a 0x2614045830f01ba 0xcc419a822305e2 0x23b41c9813d0dee) (w 0x2e2c1378c3904e6 0x358a13ac275113e 0x3741378c398a86 0x23dc207858e9887))))) (q (q (q (q (w 0x241c2a186450a6a 0x2e2a676c26f048a 0x244c48543cd879a 0x9d45c58d638756) (w 0x2a3442b43cd879a 0x364613781a5039a 0x9d45c58d630865 0x2a1473583348867)) (q (w 0x33b412d4ddd85e2 0x8944c288ff0116 0xcc472582130446 0x261637b826f015e) (w 0x30240b48d9111c1 0x16e41378543012a 0x11cc23789850756 0x310c18981df0dee))) (q (q (w 0x9cc47686f71bba 0x10cc1e6889f04ea 0x23b4137813d1716 0x388c470427584e6) (w 0x227c13988ed1bc6 0xf341b48274879b 0xbc451443cd9166 0x2bc111885d04a6)) (q (w 0x4043de826f0102 0x10ce13780dd021a 0x6cc4c2c4c312dd 0xf441c98d629453) (w 0x9d41ab80af1b22 0x13042264275879a 0xcc41d585b89717 0x14fc239846f1c9a)))) (q (q (q (w 0x399c1374c4384de 0x6945d8850e99db 0x36346768165136e 0x139437b8c430a6a) (w 0x23841e6826f0a7e 0x4f413988ed04ea 0x9d613988ed04de 0x1cba1e6c5431ad1)) (q (w 0x2c04299472f839a 0x9bc2a1864f1912 0x23b437b82750b22 0xf0c167881d04e6) (w 0x1bdc1928393036e 0x193e444827311da 0x227a4dbc5a31635 0x26da327c8b30c9e))) (q (q (w 0x164432d865f0726 0x9cc47686f704ea 0x26de0e48d788cbf 0x193c459865f1195) (w 0x2af435a8a228c9f 0x16445eb895a8cbf 0x2f5e2bb892a9637 0x193e13a8b1b0c9d)) (q (w 0x139429f892912b5 0x43c61c495b91c2 0x193c13988ed04de 0x9bc2198c389887) (w 0x227c327827311da 0x109422644339886 0x140c04083ef0a86 0x23b413780dd08d2))))))))) (q (q (q (q (q (q (q (q (w 0x172c2608c3904e6 0x193c13988ed04de 0x215c2bc88b30382 0x197c44f44698866) (w 0x22cc219885708d2 0x10cc58d82748867 0x9cc476826f12b6 0x9bc09e82750b22)) (q (w 0x2ce2139c27311da 0x1a8c62288ed0b3a 0x196c444862311fe 0x1874057865d0cb2) (w 0x9d6122890704e6 0x16740808c3911d9 0x197c2e487bd10ae 0x96c40e81ff0392))) (q (q (w 0x227c04a84c109aa 0x187c47b89510d46 0x196c7388dad11fe 0x187413780af0cb2) (w 0x9d4122890704e6 0x10ce07c875c84eb 0x1d4448585770829 0x196c35186a10982)) (q (w 0x9cc30e80af0cb2 0x11a613a88b311da 0x196c3118c4511fd 0x187412289070cba) (w 0x7341e6464f84e6 0xf36137864f1112 0x1d4409185b91c79 0x23fc350803d1d12)))) (q (q (q (w 0x31142a18c3904b6 0x11cc237865b012a 0x241c057865d0cb2 0x2224139861d048a) (w 0x11a41e6826f0c9e 0x2be27982751166 0x2bc092859d0a41 0x4f4476412389b2)) (q (w 0x2be13780af0246 0x39fc47f86250bb9 0x91448380af11c2 0x2222091c2730c3a) (w 0x39fc47f81231ce2 0x91448380af11c2 0x902057c2730c3a 0x48e20d804b00a6))) (q (q (w 0x147c07dc05101f5 0x91600384d9122a 0x1e0c3b384170a45 0x9ce3cd86b684df) (w 0x9d63e483f718c5 0x16ac28f84a51915 0x148c2518122879b 0x1362b8804c8247)) (q (w 0x8fa1fbc6650e4d 0x1674708441b80a6 0x11be387872688d3 0xc52239c0251651) (w 0x1bc448145dd8e46 0x22c2327c3370dea 0x194432b86599982 0x19763b287ac8cb7))))) (q (q (q (q (w 0xc5232fc1c70b95 0xfda3cdc36503d6 0x2bc5aa47ad86da 0x2076318844a8f7b) (w 0x215e08783831729 0x1e62237c35d08dd 0x18ac22748899802 0x2084481809109aa)) (q (w 0x73442b489f91f6 0x22ce1d5833490af 0xcd2470c22d0c2d 0x1b0e361870917ba) (w 0xcd41d283a904ed 0x8419f48ed815e 0x840148242867f 0x23fe17d89a891ef))) (q (q (w 0x241e32b86550d6d 0x1e62485c6311bf1 0x2bc5774951858a 0x1c4c19e873492b7) (w 0x19f42e88df48e27 0x1bc419d49a98c4e 0x267e057899e95df 0xb2c4a84aef95de)) (q (w 0xa7403c823e92a3 0x1c3ae879912a2 0x25461b08b6c80f3 0x2c6e1ca83990f31) (w 0x1c5d080790479 0x134386818080f3 0x9d20c0c58309b2 0x3e4002849b08f2)))) (q (q (q (w 0x13fc27e8bdb0b82 0x245428f80510aee 0x9d6234800709b2 0x2ca40d584790b85) (w 0x14401580c3000e 0x13f428f802b048a 0x2cb423484d9122a 0x3ea122c57704ea)) (q (w 0x245427e851f0056 0x13207dc00709b2 0x385c03c846106c2 0x2e5c2e086650936) (w 0x39c3e8857707e2 0x14413080f9000a 0x79c48a8c0f0a3e 0x914234800709b2))) (q (q (w 0xfcc0c08e3080f3 0x2f6c27e80fb0b82 0x147c028857707e2 0x1c26c89150186) (w 0x606596824508d2 0x17d407d407980f2 0x148c025841a848b 0xec6d742758266)) (q (w 0x7841b8831487e7 0x1f4633e8e9e8837 0x19a2594c2150c0d 0x2d563958b398902) (w 0x1bb42e8867d1cf1 0x1bc41d5874496db 0x17b2621c7511803 0x246a622c5d10c4e)))))) (q (q (q (q (q (w 0x2bc13b491b815e 0x292e0578a4a84ef 0x29ba1bfc0af06fd 0x2bc5764a6f815e) (w 0x2c1e0578b0695db 0x2642584c0af1611 0x2bc57f4991815e 0x56057801495ff)) (q (w 0x6a00cc0af0031 0x2bc5ad401b815e 0x31360578c4c96b7 0x31aa439c0af10e5) (w 0x2bc43a4c63815e 0x31ae0578cd890eb 0x1f82518c0af1461 0x2bc4b947e1815e))) (q (q (w 0x2576057895c92e7 0x297a66cc0af1cbd 0x2bc50f4a5f815e 0x1e62ce8078815f) (w 0x248a50fc015105d 0xa945b24ced8dc2 0x1d843d94d63854e 0xbec53c89728f67)) (q (w 0x1e423488269ad3 0x223c34e882a9af3 0x36b616a8aec9b23 0x29ba6d7c06b0299) (w 0x19b448d4ddd843a 0x6c00c8a1e9bc7 0x18fc0fc8dd6943f 0x18fc0fc8dd09baf)))) (q (q (q (w 0x1bc44cf8b669ba3 0x5400d87e896cf 0x10e04d80429c03 0xc3204dc3690e55) (w 0xd943ce4e178d5e 0xdbc4214e3186b2 0x399670b87289cbf 0x37542c74e678bb6)) (q (w 0x173c2f04dd59266 0x208c07b88289cd3 0x3cc41a4a339466 0x39be0d3814e9cd7) (w 0xefa738c08d0fd1 0xdfc4bc4e7986ba 0x54a4bcc3b1133e 0x4e44c14e7f80da))) (q (q (w 0xb5c17082769307 0x3a160968d4e9d07 0x296a744c12d1cdd 0x602746c6e103fa) (w 0xb7c6854e8f8b3a 0x69409283ab015e 0x2cb45f789151466 0x13646c883071af2)) (q (w 0x16747478577060e 0x17240358b8a815f 0x388c0574d0b82aa 0x70407d40af8b3a) (w 0x3ee26c84ff0b8a 0x15dc0a282450a2d 0x12dc25c8740848b 0x1647384d79885e))))) (q (q (q (q (w 0x37442181cd02c2 0xcc418184ff1446 0x21e437883ab1166 0x27f2459c07909b2) (w 0x145c06e85c5034a 0x245409288b31447 0x364608081649167 0x2bc12285771165)) (q (w 0x49451142458b3a 0x1f9c26348b3922a 0x1423c849b1447 0x170427e80fb0392) (w 0x14400385c50a2e 0x15dc48a84d90a3e 0x2bc0a2859d048a 0x3ee0968828815f))) (q (q (w 0x200a122cc270781 0xf0641181070232 0x360228bc70d0aad 0x647004e718606) (w 0x3a3e1d282769c03 0x38462ce8e11107d 0x15dc4594e91815e 0x3a562bc885a9167)) (q (w 0x2234748859d1165 0x261a057c0af00f2 0x22ce6c086d30c66 0x602748c2fb1b01) (w 0x16bc05741818b36 0x6060c080ae9d3b 0x96a750c2251be1 0x7f45ce864512ba)))) (q (q (q (w 0x3a9e43383249d47 0x1d9a747c3a91d1d 0x19e2755c0e301e2 0xa0c18646798552) (w 0x1ccc72c83bc9d5b 0x3abe5f483bc9cb3 0x1c4c07380f91bdd 0x15dc49584ff1c12)) (q (w 0x147c64580510552 0x1c2c48981d7122a 0x3a740c080af09b2 0x39241088254815f) (w 0x22ce4cc88b28303 0x84c112860111f9 0xcdc4ccc6550ca6 0x2bc4438915024a))) (q (q (w 0x1bc4484407980f2 0x194c2ce873100f2 0x136432b86b705e2 0x2c1a03cc0af0caa) (w 0x20f2057c9631b5a 0x185a4b1c85901da 0x1d345d44dad95ea 0x94c144899e9753)) (q (w 0x2fba74ec6f10666 0x235c3de4eb1838e 0x29e44768b509d6f 0xa143d94ec385f6) (w 0x29ba762c2a90f67 0x6945524ec7992e 0x15dc5524ec98aee 0x3b36747899c9d97))))))) (q (q (q (q (q (q (w 0x1852763c2fb1d8d 0x87c12c4ecf8d02 0x73c1e8421f85ae 0x43c1bf831a9da3) (w 0x3b563ae8e569da7 0x17c276bc22311a5 0x312a76cc66b07f6 0x1a145254edb8126)) (q (w 0x243276ecaed070a 0x2d4c42c4edf940e 0x3abe1cd8eae9dc3 0x114422a84af085d) (w 0x16ac20885249dc7 0x26ae01689aa9dcb 0x3b9e35c86c50be5 0x29ca774c1c9098d))) (q (q (w 0x2bd41f44eeb87de 0x3bbe67c89f29ddb 0x11326e4c62d1b91 0xd5c5d144bb8976) (w 0x1a762bb869c9747 0x2c6a53dca7b0cd1 0x2b7442c4ef18eba 0x3bce26786a895bb)) (q (w 0x293a77aca071055 0x2bb41ed4a4f8c86 0x10f412c4ef7839a 0x1a7221ec225130e) (w 0x10447164ef989b2 0x2b942fb4efb882e 0x3602572cdf10602 0x3b3c13b4b839706)))) (q (q (q (w 0x3b3e049825a9b03 0x170a07bc0f710b5 0x15343ba4efd836a 0x21946c887f49dff) (w 0x183a6c8cdcd161a 0x7140a5460f838a 0x3c0e06683369e03 0x3a6a782c0ed1d11)) (q (w 0x22fa3afc3330ebe 0x3b4737441b8836 0x3c2633f899a9e0f 0x26d2639c08d18e5) (w 0x20c46949b5812a 0x100c10385f29e17 0x307e60f88fa9e1b 0x20d2787c6890c29))) (q (q (w 0x189443b4f118c4a 0xf41074f139132 0x1b0e36786c29e2b 0x3c220c0c21d0301) (w 0x297c7874f09883e 0x2f1a52fc6ed04ee 0x386a787c67d0cfe 0x2347854e1b8dea)) (q (w 0x356633f8d589e17 0xc42615c6211855 0xe5c57c4f1785ea 0x172278cc7350e62) (w 0x1c40a94f1b8986 0x3c7e179896e9e3b 0x29fa344c68915f5 0x16c462b4a7f821a))))) (q (q (q (q (w 0x315e29f8e4c95f7 0x3b62715c2fb1c55 0x18c47844e4d8c7a 0x30f623f8c3c9db3) (w 0x2c0a2bac6210ae9 0x1b847864b038a7e 0x2e1637a8b849e13 0x2e626acc6311ab1)) (q (w 0x137c2d343e387c6 0x2e663788cd88b4f 0x11ca66cc3e11a75 0x1d44005447387c2) (w 0x314e3718c528017 0x3a025b5c3df16d5 0x18e421e4d3b87c2 0x3a061f08efa887b))) (q (q (w 0x3b720c0c26b0301 0x12c2394edd8ea2 0x39761ba8e5c88e7 0x207a77dc421089d) (w 0x71c41143bb8776 0x1642274f0d8382 0x54c035844e9e43 0x38ac53c8eb69e47)) (q (w 0x21c0b14eb785f6 0x220c30f88849e4b 0x188c41b4f27953a 0x3c444134f29904e) (w 0x223431189029e23 0x1b1436983349e57 0x23ec30f89029e5b 0x226430f889a9e5f)))) (q (q (q (w 0xcec1c987369e63 0x185c4cd86d30ce6 0x27ec290840f024a 0x147a799c59b0dea) (w 0x187c41b45fb8bf6 0x187c4284f35906a 0x6c00a83ec9e6f 0xc0452f4f398032)) (q (w 0x8944cf8df10da6 0x1bf62a386fc94bf 0x207a79dc49b1805 0x4a40a74f3d80ee) (w 0xc540f688ba9e7f 0x12410d41ed8f36 0x1e6e0e78b068437 0x2a8445dc03d0a1d))) (q (q (w 0xd641314aa18816 0xc3c1c98aa886b3 0x18ac4ef4aa9877e 0xa441084f418ba2) (w 0x9da7a1c2551c92 0x15a428d42af855e 0x266c2fb8a949e8b 0x247439883930ce6)) (q (w 0x1bd42cd8f330d5a 0xfb41f48986952b 0x3cce1468276930f 0xd6e1ad836b0f39) (w 0x169426f87110aad 0xd7c1b8879c86d7 0xdc601285e086bf 0x37c2388c2f3061d)))))) (q (q (q (q (q (w 0x19cc1c9861b0da6 0x14944a6891d081e 0x20ba4a6c6f50a42 0x4244694f478212) (w 0xc5413d83c49e93 0x18d44f64f4b86ca 0x2a561128a949e9b 0x98a78ec12f1e39)) (q (w 0x3d3e1e283bf072e 0x17225f3c39317cd 0x119c2da4f5199f2 0x137c290446788c6) (w 0x1d5c3bc80fc9ea7 0x2c3c28f4f55800e 0x39c609a8e70961f 0x247648e8b0f0e6d))) (q (q (w 0x79c45383910629 0x1b1c3648cd68723 0xc5417a8c04961f 0x3d5e0f3886a99af) (w 0x35327acc0951385 0x1b541994d4d825a 0x1ac428f4f5b8d8e 0x135c3588b209ebb)) (q (w 0x3d7e0fa831c9643 0x1bf27b0c54b127d 0xa745ff46fd8c8e 0x3d962a389449ec7) (w 0x2a227b3c3ef1125 0x45c18f4f6981ba 0x38b626f8e2c9ed7 0x14927b6c0cd0241)))) (q (q (q (w 0xb0c1e14f6f8b22 0x3dce2a481649ee3 0x1df266ece6319b9 0x1fa2119cc2b0466) (w 0xe6c7b84f75956a 0x3dc60d588468737 0x9da7bbc2c10179 0x86c11e42dd85ba)) (q (w 0x208c0df88048437 0x3dee048844c9ef3 0x3df62a4809108a9 0x39ea7bfc1d107b1) (w 0x143273dcf6b0a92 0x359a7b5c3ff0a92 0x9a43dd4f818a92 0x3e0e08b85148f77))) (q (q (w 0x3e16178812512fd 0x79c4cb8cd7114d 0x1e0e03a878299af 0x17227c3c075154d) (w 0x304c4844c15982a 0x30562cd8c149f13 0x3e2e7318d610a19 0x34ea33cc6790e61)) (q (w 0x14628f852100a2 0x3c8a398c1110a1d 0x398228ec40f0a3a 0xe8439b4e6187fe) (w 0x143c46781668e6f 0x25432284549e47 0x1d9a7c6c3ff0a92 0x113a7c7c0ef01c2))))) (q (q (q (q (w 0x277a7c8c64507fe 0x12142f64f938c8a 0x187c45644858912 0x541f54f95915e) (w 0x1cc62a487309f2f 0x112a1adca1306b5 0x20fa02dc45500b6 0x47c401496d92da)) (q (w 0x3e6e0708f3e9f33 0x3e7626484cf0029 0x2a5a5fec4e117f9 0x1bd47594f9f874a) (w 0x255c0b54eb3844a 0x3e8e1098dc09f43 0x242447e8a6d11d5 0x4f46c74a6d910e))) (q (q (w 0x184c51582769f4b 0x1b2c38a8717170a 0x1d4433e8c6b1d3e 0x76c46f4a2b8756) (w 0x3a7e5ed85690aee 0x227442a87b911bd 0x33041b785690aee 0x195c3288bd517b6)) (q (w 0xf4a7d3c8b111d6 0x1d44635895914de 0x3ea648488fd0756 0xc6a7d5caed07a5) (w 0xbec11281fb1d3a 0x24245ac8fa69d3b 0x23d40f38c0e9f5b 0x1bdc7d38a2b0c4e)))) (q (q (q (w 0x303e475890911fa 0x3e9e21186390c2d 0x20e27d7c3e51211 0x374092813d166e) (w 0x3747378854966f 0x20e43f28b450232 0x49409e813f0282 0x6e447a4e6f85f6)) (q (w 0x3ec6475890911fa 0x242437b86331455 0x221c32c88fd11d6 0x196632b8651181e) (w 0x3ebc482862514d9 0x221a536cfb111fa 0x3740358c8f1d3a 0x1f940d7814f02a6))) (q (q (w 0x4f409f81411072 0x3ea47d688b1024a 0x17545368659113a 0x23f448488eb1f62) (w 0x1b6c3a686fc8cb3 0x29b60468c1a8dfb 0x237a304c2130c11 0x23ac5ed85770a76)) (q (w 0x306e74f88f4981f 0x194c17d8aab066d 0x26642078cea9557 0x21ac0f388871266) (w 0x194430f8aab113a 0x266660d86f70ca6 0x237c556856917b5 0x53c6a780f310aa)))))))) (q (q (q (q (q (q (q (w 0x39bc44e4aab8362 0x5043f281251556 0x32c446f4aab827e 0x221c18d860d06ae) (w 0x21ac6478b3703be 0x1f9432b865105f6 0x23d4475813f0282 0x24cc0258c048c1b)) (q (w 0x3cc07081530f82 0x187c306889d029e 0x4940d88aab11ea 0x194c22d8c0f1332) (w 0x2e7a306c65911d6 0x192474d47c18e9a 0x2a4c38386c11692 0x22c41d5874f135a))) (q (q (w 0x1f0446f85411d72 0x1f062fc89090dee 0x23ac36e86f71851 0x237c2bb8bda9333) (w 0x22744cc853d135b 0x23ac30689050f82 0x183641c86591212 0x14c473b840f0c11)) (q (w 0x182609e86550ca6 0x237c15c8cc11139 0x6dc2e285690aee 0x2c5232ac6570ca2) (w 0x2dcc3f28855039a 0xcc472583031b1a 0x195445883ab1302 0x4f437b86090b22)))) (q (q (q (w 0x19562c889f28c13 0x1834304853f1359 0x182647589090cb2 0x14ba306c1c913b1) (w 0x1b7449f46578d7e 0x1f0663f83e68cb3 0x182439685a31f11 0x26664f784fe8c13)) (q (w 0xeac67c891311c9 0x26b637583350726 0x23744ecce811261 0x34f418c86730062) (w 0x213451881a5124e 0x237c07780eb01c2 0x225437c8b5f1276 0x1d4c37f86bd16e2))) (q (q (w 0x3eaa4f7c59b0dd6 0x53a555c21d05d2 0x21345188b37834a 0x23642cd89ef151e) (w 0x1bfc36089ad024a 0x2d7c37c893b0dd6 0x103476d49ef8ea6 0x2c56f846703a6)) (q (w 0x18c2178e9b1556 0x34b458f86830d0a 0x23941f283ab1802 0x1b0436c89ad13de) (w 0x1bfc2a0854d0d76 0x1bac454875316be 0x12747ae49ad8c8e 0x192467449ef9232))))) (q (q (q (q (w 0x303e1bd8c62973f 0x1184093812b0ecd 0x6b44074aa7954e 0x19c19d4c1b835e) (w 0x3a3c05482769853 0x33ae37b8e348153 0x103232bc6b90cad 0x16e2696c4530c7a)) (q (w 0x158629885350ac2 0x38d61ff86450be1 0x10a634384291be9 0x1a1e0a0813f07cd) (w 0x860a98021029d 0x1e6264dc2c91935 0x1472737cd3f184a 0x2fa73bc3ff0c7a))) (q (q (w 0x163274ec4d505ca 0x1b8c28785130ab6 0x3a7e048880c8ab7 0x3b6e36086d51ae9) (w 0xe327aec1bf18d1 0x249c79d4fa9869a 0x16742d389311a26 0x3eae2b684609e77)) (q (w 0x13fc023802507c5 0x11e0a781550a06 0x54c024804b0c09 0xb1c60140498fba) (w 0xc0c09f80da87c7 0xfac29747dd89da 0x153c00e4fad87d2 0x15a42bb857f0fda)))) (q (q (q (w 0x3ebe03c88aa8a9f 0x24ea641c6eb1905 0x320c7d8c1450df2 0x56c0af8ec29907) (w 0x3ed63a98b089f67 0x182a7dbc6290be5 0xa2413b8a390696 0xeac4ac83d907aa)) (q (w 0x25663a98a308c17 0x23947dcc74d0ee9 0x22547d8836912aa 0x16746344c839906) (w 0x25660e689589f63 0x26b27ddc30118c5 0x34544724c839906 0x3efe17788e49f7b))) (q (q (w 0x94a7e0c1cb1029 0x3340a14fc383ee 0x24fe3a9893e9f8b 0x3f1e07583750629) (w 0x77c35787590be1 0x1d661b48315061e 0x95c605808b130d 0x25ba4c3ce71044a)) (q (w 0x19244d04c0b853e 0x3f262b48cfe9ce3 0x3f2e2d985b1143d 0x150c2258d8d0f81) (w 0x1f0621186f3097a 0x315a7e6c74d1dfd 0xda45eb4fcf8b22 0x3f46251896e97af)))))) (q (q (q (q (q (w 0x13fa219c0e70865 0xf42073c0e709ba 0x1d4c77f44dd85da 0x29c653884fe9dff) (w 0x32863008ca10bfd 0x1d927e9c6611d49 0x14327eac0e301e2 0x31bc28a4fd78dc6)) (q (w 0x3f6637185690afe 0x14325e0c2fb1781 0x152c34d4fdb8a8e 0x1b8c7c1469b8db6) (w 0x54c17c81549f07 0x340e3718d0285f3 0xd2413583ad0719 0x3f7608a8512871b))) (q (q (w 0xbec5ac8063163d 0x40c08987fe9fbf 0x4d409c87fe9fc3 0x341e08b8d069fc7) (w 0x3f96040808b0ffd 0x9123adc0e10eb5 0x1422122c5cf14ba 0xd145bd823904f6)) (q (w 0x3412283c5077e 0x329a006c5cf0006 0x1ff43c381ef046a 0xc3cf87610e16) (w 0x1c7c2ef40038682 0x346f58c9d0006 0x31c35b89070aaa 0x173c0a9814f01c2)))) (q (q (q (w 0x360798a888007 0x265a0f7c9d50625 0x152443e423593aa 0x77c44681e711f6) (w 0x3a0467c851e8473 0x240c71a88fb0cc6 0x1c3435685191212 0x1cac33081df0e52)) (q (w 0x394075883f0472 0xc1c72880dd01ea 0xdd472e88e51cca 0x18cc4c340e58afe) (w 0x20fc11c80e503be 0x399472880dd01d6 0x15fc72e837511ca 0x188461740e5860e))) (q (q (w 0x1b6c65f42398b9e 0xc4e2a388e4848b 0x12ca1a0c6e71e99 0xd1613582870522) (w 0x142647287c51219 0x155602085e9041d 0x14346a383ff041d 0x190478a850e8f8b)) (q (w 0x10445d45558aaa 0x15541ff8d608c83 0x190410786db0f8a 0x2fc25a80b68aab) (w 0x1d4c25644b5839e 0xb6457644ad8dd6 0x1f1636d8f6085b3 0x84243ecf9d08a9))))) (q (q (q (q (w 0xc0413b48bb868a 0x2f840a7490791da 0x1fe24c3c1bd1a16 0x139441f81dd1846) (w 0x23942b7803d0a76 0x4241ba885a9513 0x139418a8c230ff2 0x261a5bdc0dd0a76)) (q (w 0x42c42d87f9084a 0x2a245bd88a3023a 0x3741ff853b03be 0x261e472856f007a) (w 0x2f42544cfcf0b89 0x161400a4b7b827e 0x12d44104bd18b0e 0x161441f8bc70c1e))) (q (q (w 0x216c45b813d0b0e 0x494732837506d2 0x228c10582870ad2 0xd43a4888d03be) (w 0x329e647883e97c3 0x1902685c519166a 0x1046858be10a76 0x329c1074be1911a)) (q (w 0x223428c8be11832 0x252c734890297c3 0x20fc29f8b3507de 0x14640ef820f191e) (w 0x307c44688fb09ca 0x2394284898717c2 0x329e1ba8e649833 0x12dc5e3858710b6)))) (q (q (q (w 0x1ae429a85330ab2 0x77c32085130ad2 0x14ec01e804109ca 0x30640208d0b1146) (w 0x23944c38be1111a 0x1b2406d87f897c3 0x157c2988533084a 0x3cbc7344c198ab2)) (q (w 0x77c4a58d0b9206 0x1a1c1f788fb09ca 0x14244c3853b0082 0x342c47d4e3591ca) (w 0x15640668d649a17 0x91c5e387f91f4e 0x1324267803500ae 0x108c5db844b08a2))) (q (q (w 0x3cbc29d86f30f4e 0x306428742478c3a 0x54c0aa812501ba 0x13242678bc7038a) (w 0x387a60cc4e50896 0x3202728c26b1362 0x39441088c818dc6 0x1fe460c84230876)) (q (w 0x24c042883f1042 0x13940358035012a 0xa1c12c443b8c96 0x84c3fc8c810422) (w 0x39941af885a9833 0x228c2b485850f8e 0x7c0fd864107ea 0x24cc24082a71832))))))) (q (q (q (q (q (w 0x173c2f085df0c0a 0x10942678903178e 0x1154207841d0846 0x2424325843b08a2) (w 0x91c47d84e503be 0x14244c38be11c6a 0x91e472853b11ca 0xd7e142827f0789)) (q (w 0x10ee4ba82230ff1 0xbec3718ec70666 0x54c03589c2930f 0x3a3c4c3832f034e) (w 0x216c09281f503f6 0x37468049878132 0x1b8c0a28adf1d12 0x261c04c885b05f6))) (q (q (w 0x261e472824711e2 0x13a45e3cfc90659 0xccc3638bc697c3 0x3745f087f900c6) (w 0x81c74781a71d12 0x216c17d89870406 0x239412388f10132 0x3a8406b87f8930f)) (q (w 0x7e46ff8e8f00ca 0x33406a818a81af 0x15c02e80b6978f 0x20840e78bc70ff2) (w 0x8243078287051e 0x3a1442d80d7111a 0x2b7a02ec8a3024a 0x12d46654be1828a)))) (q (q (q (w 0x9ac143828f016e 0x3a3c5308208896b 0x2f840d68821096a 0x53c0a881a500d6) (w 0x228c7e3885b024a 0x3a3c431415183be 0x208426289d8835b 0x240c0d681a5039e)) (q (w 0x2424108820900ba 0x169c0ef8fc710b6 0x126c3eb405d9146 0x1314498875d0b92) (w 0x54c410806d19f2 0x235448481a5039e 0x5ea0d6c8f10b4e 0x2f1c0c8817b8abe))) (q (q (w 0x9b414781ad122e 0x3f1c42d812500ba 0x38406e81df11e2 0x2b7c451815101de) (w 0x105c61e405d828a 0x3a844818d0b1cca 0xbd4178831503fe 0x1c9a0a8c1df061a)) (q (w 0x1d9c0d6ce6510c2 0x128c0a8888d04ea 0x1ad417a81850a46 0x77c46a830d0d5e) (w 0xd5c451812511e2 0x261c02e828d1d1e 0x546123801f0a12 0x2e1417a826f1205))))) (q (q (q (q (w 0x2bb429184a3035a 0x1abc35a81851aca 0x3f1c186856910b6 0xf40a8861d1cca) (w 0x77c46a801f0082 0xd5c451812511e2 0x2394123898700ba 0x9bc25181ac82a3)) (q (w 0xbd40c280ef0a46 0xc3418a86af0d6a 0x82406b8903035b 0xd5c14681510422) (w 0x4944c388a300ba 0x91c47881df11aa 0x17246bb81a280bb 0x33e41c98821025a))) (q (q (w 0x2bc1e9879b034a 0x240a057c2e911e2 0x249c11280211d02 0x4b42d3893117fa) (w 0x6941e48cf90662 0x300a06bc8f11212 0x249c0d1849b0162 0x6c449881530b92)) (q (w 0xe4c09685a70b3a 0xba405780d707a2 0x216c47888d51212 0x2be0ef88a31f8e) (w 0x2bc1468ecd15d9 0x77c4518fc710b6 0x8fc0a481ac815f 0x2a430e82131206)))) (q (q (w 0x198436385ed0676 0x1b7c6b287270a2a 0x15a417886af01ba 0xc54747820b1bf6) (w 0xa341be8e65061a 0x3f1c42d88d506ae 0x2a644681df1146 0x73c410812d0c1d)) (q (w 0x35c7a2819081af 0x35e0ef8fc710b6 0xc440968cf90309 0xfcc05480d701ba) (w 0x77c45180af111a 0xa991e2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,141574580498314734954767695205386313449491),(2,15089819494550180372486),(3,548888),(5,140200685936800),(6,391859900382445593),(7,1121517267924459668),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(16,17593863946245),(19,57181383041069),(23,8523522080),(24,1121527164670107874),(28,1121518367436087446),(33,59243416400319521383055493),(35,262471096758649569834780794900),(36,299612925378856203508879925255),(38,6107603004),(39,1098995419684708509),(40,262474119405294048980687765580),(45,1044953874766004359),(46,76773910731918364581199897),(52,127008962699430),(60,6980034645),(76,117110941851805),(77,59379802447925),(84,5152261942046759578870366795186201),(89,74961592143371466978656376),(90,9408947493957323702462),(101,9445804952206936744081),(103,102265387180181),(114,1143983580423561245),(115,50583239565331),(123,9371648620261259255829),(125,810731501649297431),(145,6612323053149729590709282486427670),(165,184665178586120209),(185,8080475631340185878675),(187,66498963579883003948712076),(189,121508518387858),(192,8560316169884131516585),(194,51682885394454),(204,69823350923296),(207,423372451980943379),(217,4362461201),(220,140203236565207),(225,292766964148019217),(235,5704802357),(236,815235655193903188),(237,125908847091925),(238,125908376821907),(246,2150185501824687082370019671310342),(247,414364154623983636),(248,10773348923201055662084),(249,10773348927599370608644),(268,32038674249289998237229062),(269,727940178934465571109608914953),(271,1044931332159897735),(272,127005338443912),(281,36574064813484140019458089),(282,454914143926263849),(283,1148553160413692070),(284,463926292258299936),(285,8523710524),(290,136903694917801),(291,1144032513926086740),(292,959372835650085017),(293,314470321470429051519360253996),(294,136905574121625),(296,10470162465),(304,5704925204),(305,14905446628855839596585),(308,1806001728584532012),(313,120897083408414749952999442),(314,3837314625581896466439),(315,12483674284),(332,72241914774010535626440844),(336,1148555359436914878),(342,972895727750684807),(343,105015844151468),(348,990910129817165977),(364,869298643810885777),(366,102266461061265),(375,8523358261),(380,1703893262381356327245135279620102),(393,1144051209113419860),(396,8523726935),(397,103366241058964),(402,135252682383510),(406,1031445275242807444),(408,12752044182),(412,382835107532316694),(415,468396903785209861),(416,16711999701),(418,9445877007603427811493),(428,122105418783588687511167017),(429,2150098845719558013830939430526982),(431,59927746158624),(437,572007736318550042),(440,3837377684772436910085),(444,51682348367887),(447,103915996954781),(453,105565801316508),(454,1148522921024938140),(455,103915929854108),(456,544758907138607916221928480809),(461,571992889958408224),(477,614061785242566088755213836320),(480,6678405983748827086872),(486,69824827506767),(494,80273342496835),(497,2150158271677774314969489882882095),(498,17114800359),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(504,6778691661),(506,1459212463857246212),(507,67076987781165),(518,1026937276964839556),(522,69825163092048),(524,1468220762757849094),(525,2150098844208105591414070947512326),(532,9408884439714182652111),(533,8191327264457945718919),(535,1035945575865442438),(536,73752592523266994566897812),(537,14647097636781151133702),(538,1062975419496824969),(540,15089936610131060293671),(541,5152336218448932238751923438649470),(542,1040455773300588713),(543,554003234286264358),(544,50583374045252),(545,13745371881480),(560,15053020595190753755202),(562,112709740839044),(563,14967029965),(564,5839167513),(565,113809252466820),(567,7248289851),(568,120406322233476),(569,3689691127350883926025),(570,69521204589670400624230553),(578,9003056068993060839629),(595,38387453479846891496267846),(597,1098994319703179412),(598,16711983297),(601,77380624464302782478155950),(605,7969930302377627345032),(606,127008022667411),(610,5167644689),(622,869299194304921745),(625,108312969494662),(632,382843355748802585),(635,5704917069),(640,77076142299432356880294033),(644,139646433427540),(647,990910679573102740),(651,423388948615282714),(653,6174728217),(654,574467049602587974962543591449),(664,999917878962077846),(667,9002984002601855647877),(679,64986994743195018181247069),(681,1153061707910340784),(682,75263749811297727909527717),(685,65289853491007463974207636),(688,76775866316508948531298454),(693,15053020596840490975298),(695,125908511531156),(698,463926291520200745),(702,1044961021927252132),(709,14832795804),(711,544992186539229222),(719,69827176489039),(723,6107619353),(724,314473646016356425058098823212),(726,14942340133497879494722),(731,17047478486),(733,1031423831812808851),(745,15436906723),(747,8523595835),(750,490943490231140372),(753,136904701550745),(757,2150158273189152981948456065581074),(760,1062977070777794724),(762,6308929565),(763,1071984270166614182),(765,4095650118955552137298),(769,1107989972004528167),(772,876630),(773,9445881511752878268576),(774,35738154770449),(775,22541666271249),(776,131404995559591),(780,14026465345),(800,990910679572848773),(807,801732003204415590),(810,14966030401),(811,1103503968993730758),(812,140754200232117),(813,12885778485),(814,19949416080169151068422148),(815,50582904119321),(820,1639370194458083372),(824,130307430383788),(828,110621398517228527652814911),(829,1648386740299874350),(835,118210721669252),(836,1148545463832322223),(837,1144045712428351662),(838,1121523316177813639),(845,75263676010808986532610201),(846,46734747541529),(865,137998776655966),(893,999917878962200726),(894,140204444664021),(896,1153058410315055285),(898,9002984003701568995476),(899,140754200363224),(904,32989308690452),(905,69825297096763),(909,139654822838458),(910,4021845122763840700453),(912,16712007893),(919,7969952812676565639318),(920,990909029164490905),(923,69826371108911),(924,141304090280127),(931,1153061708313116862),(932,125355601207437),(939,1751936540138848260),(940,8560320682272401825812),(941,118779396986059571631013892),(942,1787965337157812228),(943,633899657538392573543294845096),(944,1751958533056086060),(945,3837377657284981891077),(946,1823994134176776196),(947,1842008532686258180),(948,7748447747163028619411),(949,1652879341253935148),(950,3252489),(951,4362559520),(952,1153061705292939440),(953,468429892825489444),(954,17181909208),(955,3318031),(957,3252501),(958,544996034964398118),(959,3318037),(960,3350805),(961,123615875086324775648419849),(962,3318043),(964,3219749),(965,3252517),(968,3252519),(970,1769972931565568044),(971,1787960941393371154),(972,1783483730447679532),(973,1153027619291373713),(974,1819512527466643500),(975,1842030525603495980),(978,6174416941),(979,127008023158934),(981,14352044320389790793794),(982,67076987822125),(983,14499618272979467206722),(984,8560104498502420471974),(985,269902967459890680502558244892),(986,1040456870329131143),(988,990910129817165981),(989,1436706559140151340),(990,140199880654998),(992,70126220901799928511389849),(993,3252549),(994,140754200207513),(995,3318085),(997,3187015),(998,3252551),(999,3318087),(1000,1153061709118496958),(1001,14942340130748496445506),(1002,1153058408234393753),(1003,14610298737421724516418),(1004,69823350931481),(1005,3318097),(1006,118207835963539),(1007,73752518749803148616106132),(1008,981902929958592644),(1010,80273342496875),(1012,756685010740740136),(1013,1026900988382969956),(1014,954843394345042004),(1018,864771401797632064),(1020,1143994578694602878),(1023,963850593599782998),(1024,1035908187637710950),(1025,684627416702812184),(1028,140203236540585),(1032,140203236507863),(1033,657604719426961424),(1038,1040450275138650308),(1042,136905574113495),(1046,972895731307823239),(1047,810728206269186100),(1053,7248240693),(1056,8117540287063797440645),(1061,3984965149811403989012),(1067,68916889154720540321357977),(1070,118209446748295),(1071,125908511531215),(1074,864775251229179968),(1075,135802303979668),(1076,1148544913472413846),(1077,544994935452770340),(1078,972895730300928153),(1079,140203236368577),(1080,9408956488511254487160),(1081,959366238379032733),(1082,140200686035104),(1086,8560271153680408969349),(1092,32040297616812779986280454),(1097,3984965149812410720297),(1103,628933389016856900706113454096),(1107,3837377668281373466665),(1113,127004935635076),(1117,633902075463985433172879122564),(1119,2150098844208105591415721020260358),(1121,1031443076219535496),(1123,73752887527039391577047177),(1125,4362584117),(1126,1117012568181407864),(1127,108312164229252),(1129,1116972980930379896),(1131,1116976830361927800),(1136,9076843046387410583687),(1142,1107991623152009366),(1147,468400752277233669),(1151,140199880605846),(1155,1107991622883573910),(1157,140203236311206),(1159,56630687973455),(1160,846776247090651269),(1161,8523595838),(1162,51682885672982),(1164,468430992672694351),(1165,140200686117036),(1166,609136323133165828765366542398),(1167,1103494072113733764),(1168,7674552683927042113669),(1169,9002880402216092672153),(1170,1148536666665402575),(1171,6308864032),(1172,9408839395470833500310),(1173,8523579452),(1174,972894631594729605),(1175,270245118056046617),(1176,5839044633),(1177,495453140528439366),(1178,977380083239649332),(1179,977386680309416000),(1180,119307280253012),(1181,119305065365528),(1182,977380085454241844),(1183,136905573990593),(1184,13540387581146570522690),(1185,35737349365785),(1186,140754200232105),(1187,977386682524008512),(1188,9003074083391570215081),(1189,1040450275608510614),(1190,8523143429417253658646),(1191,1153027620231151785),(1192,3959857188),(1193,999917878961684615),(1194,8523358268),(1195,689132662241525788),(1196,136902150955161),(1197,140750441906336),(1198,106115355779241),(1199,977380085454536756),(1200,990910679573176468),(1201,9150287705672744869909),(1202,136905774579798),(1203,6198795141428650868776),(1204,136905574121688),(1205,9150274193224595308596),(1206,9371617095063800545304),(1207,262470492037476332793191841836),(1208,140203773083820),(1209,1153061707239014572),(1210,1098995419684708499),(1211,118210855846020),(1212,9408699764637844086932),(1213,1121523864993710215),(1214,57181383336013),(1215,140200484683926),(1216,140200686010518),(1217,104464947290247),(1218,2150158271677700482952799449350161),(1220,105007722922016),(1221,134153036538004),(1222,69823350874141),(1223,468429892288651341),(1224,105015844151461),(1225,119307280253014),(1226,972894631258988691),(1227,454896551270432809),(1228,414377898989232148),(1229,1071984270166769830),(1230,104465350074518),(1231,17114325164),(1232,1044941227764777096),(1233,47834460618772),(1234,8523571262),(1235,14161330326),(1236,140203236565190),(1237,3136216737647807332357),(1238,136903425425472),(1239,57181383303245),(1240,1144045712428294318),(1241,9224371956933029240979),(1242,8560158544446727987353),(1243,35738288988177),(1244,9076766473643772076103),(1245,135252682358823),(1246,118209446723734),(1247,1153052358101770376),(1248,1143998428126150782),(1249,106114214838408),(1250,8187715613),(1251,8187772957),(1252,74357940935342691024781490),(1253,972894631258988692),(1254,7932807100959311429777),(1255,70125667413844441306439700),(1256,972865490711134353),(1257,6174728257),(1258,6174507059),(1259,10134151253),(1260,262474421489161483198283268100),(1261,7969714102104837128325),(1262,7822068051783042080809),(1263,1044961022799683748),(1264,74357940935341590908985522),(1265,1044953874564677768),(1266,1044953875101622408),(1267,29140413874205),(1268,572007736049934361),(1269,864776894657568821),(1270,136905708339413),(1271,3837386685927398170694),(1272,5839142982),(1273,6308986945),(1274,274854729019115366590001463342),(1275,743151116342337574),(1276,1148554810553598168),(1277,69824827506758),(1278,761196308224721044),(1279,17613974810171790883760327713186004996),(1280,33551602663459632861003820),(1281,140202632290485),(1282,8523595841),(1283,8523538497),(1284,571992890025566240),(1285,554002134774620196),(1286,136901345706132),(1287,67626274054214),(1288,2804215876716876439558),(1289,14942159953224739758086),(1290,4464575992130506661895),(1291,70126110225840184721842312),(1292,963855542610223238),(1293,3837377660034230853670),(1294,9224471042172615540923),(1295,981897982156111924),(1296,14966317121),(1297,1837513183423201296),(1298,9445602264932789231649),(1299,1153058410315186357),(1300,2150158271677700482956648545353745),(1301,1148553160480841921),(1302,1153052362330136752),(1303,69825162911797),(1304,140750441676957),(1305,810733705034899477),(1306,74357940935341591244529842),(1307,1153058409375523029),(1308,140204578291884),(1309,35737685065760),(1310,47830903496712),(1311,14026506272),(1312,50581561843732),(1313,83015275585544),(1314,515045322516465976012119801990),(1315,15905800284),(1316,414377898519330836),(1317,9445804950009255690412),(1318,8523579424),(1319,1153058410315161769),(1320,9187541525778134745284),(1321,69824827408435),(1322,16845873244),(1323,67076383940677),(1324,6107603012),(1325,134153036538020),(1326,468430992672546863),(1327,1148545463831855273),(1329,1099004215777730733),(1330,1121531562716496053),(1331,58035080926024056462180377),(1332,8523579457),(1333,59379802611732),(1334,972894627769270405),(1335,106115557138606),(1336,50583239622676),(1337,5704810556),(1338,382843355278901268),(1339,1098981675319574661),(1340,1098977826827509908),(1341,32947139744644019507281964),(1342,71333560125763489279221905),(1343,66497856775238581711151237),(1344,108307600261140),(1345,105563585519641),(1346,69825297104947),(1347,47834460299284),(1348,968391028141424672),(1349,8523259933),(1350,51682751021085),(1351,6308470809),(1352,5838675988),(1353,1153061708783009985),(1354,1044962118485401687),(1355,1126004373065261210),(1356,81915763957782),(1357,135252078149695),(1358,1035953266741813289),(1359,14966030368),(1360,70126147164368727669645445),(1361,136905640886422),(1362,69825163092000),(1363,17614096554156082120614525743688507400),(1364,74354472222288771794862100),(1365,9445602264932320338077),(1366,8449599696438547423365),(1367,1040446),(1368,1040449),(1369,1144031964371345448),(1370,9224480056518695886995),(1371,1121531562716496085),(1372,9150242661430939549736),(1373,8523522113),(1374,382841706011574301),(1375,35737685082148),(1376,6308986909),(1377,10805297244),(1378,73751559406503730701631636),(1379,10773132750418941878293),(1380,6174728224),(1381,69827176357953),(1382,722988418740655753939327975428),(1383,69824693051421),(1384,9408969986663605567636),(1385,1153052362061488304),(1386,13825794191),(1387,136905708437720),(1388,7969952794534355206277),(1389,4464575992129231691817),(1390,9150287688078209990676),(1391,117657945956485),(1392,66497856833787026402869393),(1393,16443228326),(1394,9408884439711766380710),(1395,118761685827731),(1396,1117010915222388856),(1397,75264671986306399617843222),(1398,106115557081245),(1399,1148515773058433174),(1400,164713781448911313975101715432678474448902),(1401,8523087901),(1402,135253286338695),(1403,74962403673991224975474808),(1404,314470321470415540720478142508),(1405,1148538315932745878),(1406,3837386660635610390535),(1407,140199679328406),(1408,1035943924047462534),(1409,968391028141875336),(1410,73752444805181622010978437),(1411,1153027619291398301),(1412,140750441848992),(1413,74357424264355398253084825),(1414,972865490979594373),(1415,9113718510237695410329),(1416,12818833502),(1417,269902968788186869195566759980),(1418,972865490711134341),(1419,136904567349401),(1420,9445840957362442461344),(1421,1783483730917580844),(1422,127006345150639),(1423,140200686010534),(1424,604181237950323944081884602404),(1425,103366240837765),(1426,9076843046387409870919),(1427,8523538494),(1428,4058752127206894723113),(1429,7969952822025031950489),(1430,5839167508),(1431,124807187701924),(1432,1153061709118496990),(1433,124806717800596),(1434,968391031027835033),(1435,88512363937812),(1436,1639370194458026028),(1437,127005539614855),(1438,9261364533069014925476),(1439,1144019871287713966),(1440,77380661420818231446536326),(1441,864795044049420444),(1442,1031423832416747653),(1443,9445881521099733713007),(1444,135255970693295),(1445,135252078354582),(1446,495453140528439334),(1447,127006345175190),(1448,76775866442597092035838100),(1449,69824693149725),(1450,13429680096205456506924),(1451,2990417),(1452,140200686035094),(1453,1148553160883183793),(1454,959375034069352613),(1455,136904768684225),(1456,12818833495),(1457,9445881518900173586611),(1458,8523726910),(1459,140754602934444),(1460,1035913683047817277),(1461,32040223973969267557703684),(1462,140203236565158),(1463,136901949825159),(1464,140754200363189),(1465,770077),(1466,69823350931488),(1467,7859069664260307075112),(1468,16711983257),(1469,1144032512986611838),(1470,1153027620231053373),(1471,8560262111843518054532),(1472,972894629648466067),(1473,1148544909915242646),(1474,127558852821167),(1475,756688860172288040),(1476,810732055700734004),(1477,972886384317628497),(1478,47833453633555),(1479,9445881489758954578080),(1480,118210252152982),(1481,1747442840008957956),(1482,564567155771003225575670390932),(1483,486445941139406884),(1484,1148555359906676908),(1485,56826191711672146827321412),(1486,1031430430090764457),(1487,140204444418217),(1488,2150190453584585897409895756611588),(1489,869291495843684413),(1490,64079746868077093224218708),(1491,6174760992),(1492,140204444647656),(1493,69825095966752),(1494,6107602976),(1495,46731391868947),(1496,14831829024),(1497,77078171589914098054824056),(1498,207993875794555023565875363844),(1499,127008492937429),(1500,69825163091993),(1501,140754200461481),(1502,959366236432547907),(1503,7969930302377627287687),(1504,9408965511654300860597),(1505,1324083581899038729),(1506,981897982156210240),(1508,7674638256169058181253),(1509,14647097636780345917465),(1510,25390246427772384673071110),(1511,968383331761438748),(1512,995412629462950021),(1513,5704908832),(1514,876604),(1515,69824693149749),(1516,6308986905),(1517,876636),(1518,105011884277854),(1519,97926090784100853938855945),(1521,6174507067),(1522,6174498845),(1523,105016044560416),(1524,69827176046639),(1525,696387),(1526,69825296998447),(1527,6308929568),(1528,14965973024),(1529,1148524019999014944),(1530,81915763957768),(1531,1098981675319459988),(1532,6308888601),(1533,262468980990891291646330404880),(1534,51682885181459),(1535,32038895664264827462058000),(1536,1153061709118423233),(1537,32039854998555396720312336),(1538,3099395315889445421062),(1539,16711983319),(1540,1108007568553975958),(1541,2150158270771006118244577152737324),(1542,981902380337037398),(1543,106115557138609),(1544,32038858743756181790359570),(1545,8523702366),(1546,69824827482144),(1547,468430990793400358),(1549,105562780213273),(1550,61964717119179488180207756),(1551,9371972902526926135401),(1552,954862087519248519),(1553,118761685926023),(1554,6174548027),(1555,468430992873758767),(1556,9076694405056497369223),(1557,486445391383175204),(1558,959376134184804486),(1559,468430992672677920),(1560,21103644601263457654040081686669410348),(1561,9445881511203122577584),(1562,486445941273698372),(1563,50583642480708),(1564,968366838886088852),(1565,69826371108929),(1567,1153061707843354814),(1568,1040435978668335191),(1569,140204511576257),(1570,1099008066954502340),(1571,140203236540631),(1572,468430992873545735),(1573,1044943978355630216),(1574,1148553159809441964),(1575,69827176292384),(1576,140204444541150),(1577,8117526774614909689990),(1578,1837515932202229766),(1579,122060220833945),(1580,1040450275608494216),(1581,136354073288824),(1582,14942434715137905098818),(1583,59929692446752),(1584,35738289086489),(1585,12953534641),(1586,67075914219597),(1587,1148554809748152533),(1588,6308495389),(1589,140203236270257),(1590,14905541226988472623148),(1591,959366236432547868),(1592,1153027620096704657),(1593,720662262310944901),(1594,314473646126982841905908645904),(1595,118211795656837),(1596,1040453574210543766),(1597,70126110225840184721735812),(1598,8707894634869595381927),(1599,1044953874766020741),(1600,7969952822025031950483),(1601,136903425990740),(1602,69824827531289),(1603,7969930297429825085575),(1604,122060287959175),(1605,8523726942),(1606,9445881521099733713071),(1607,1026920226614485017),(1608,7969961813278951940243),(1609,35738154827801),(1610,140204444541154),(1611,1107991623152033961),(1612,16711688373),(1613,35737148137504),(1614,3837386693622905561120),(1615,10404369013426366930965),(1616,98531513050719486512644174),(1617,4021840609817492029444),(1618,269901155104287026273338302525),(1619,50581091942429),(1620,1044928033423687729),(1621,959382181498790021),(1622,6308765725),(1623,999917878961578119),(1624,8187977788),(1625,15905554492),(1626,1148538315999994054),(1627,67076048461901),(1628,8560104498502151766149),(1629,1148553160413692102),(1630,5172623582532897584992720542728230),(1631,136905573990569),(1632,67077457584181),(1633,140754200363223),(1634,16711876801),(1635,17181909205),(1636,51682751291421),(1638,1035950524204638342),(1639,2251609936497483573855380341899308),(1640,6198795139782940852264),(1641,972877036053012613),(1642,122601385640006),(1643,257522056647699677509469937670),(1644,3763487110841554223108),(1645,9445777926760882086064),(1646,8412706206639713484953),(1647,9076770959651415163015),(1648,92369446477864),(1649,9076798002144061571225),(1650,1040413),(1651,117110136447109),(1652,140204444549336),(1653,972895731106496665),(1654,8449478080004806123673),(1655,950343643813716100),(1656,140754200223913),(1657,15906349148),(1658,1049447026616762533),(1659,972865490711117959),(1660,17047404639),(1661,1044942874816946247),(1662,85771571404816),(1663,139652338778144),(1664,73752887527039391577047172),(1665,8117553797861740028052),(1666,6174728272),(1667,959370086871089305),(1668,806236701269721128),(1669,76775276074692851381338148),(1670,9003056068993060610221),(1671,140754200461543),(1672,5839126560),(1673,5839126593),(1674,17114800357),(1675,1121526065091354820),(1676,9076770979996407218326),(1677,7859128219301800099880),(1678,7969952820925654245509),(1679,9076834016645147377832),(1680,633902378212016725988834951336),(1681,1153058410180960485),(1682,9039940542793661087897),(1683,9187523510828929777860),(1684,69826371084375),(1685,46733271146516),(1686,534854177714488231954710855812),(1687,963856088473190432),(1688,1153027620231151791),(1689,139649251794984),(1690,572004986800775185),(1691,1035925232349929606),(1692,1031423832416821381),(1693,32040297760945562395926534),(1694,6107619360),(1695,50581897322528),(1696,2576128491667288936085707345477676),(1697,75566940623003906559590578),(1698,972895727750684820),(1699,9003002018649834406021),(1700,9187469459386929922181),(1701,9002898420463094104198),(1702,391842306787090457),(1703,29139004497942),(1704,1153061707239112879),(1705,6174728221),(1706,990910679572783237),(1707,125906229428372),(1708,135255434215631),(1709,544991084745760809),(1710,8523538499),(1711,887297097791094932),(1712,70126147096801536703266948),(1713,8523210791),(1714,1022438075987951764),(1715,1031443076219551892),(1716,9445881517799588143252),(1717,1062977070777933988),(1718,604183655912792297255614988436),(1719,9076770979996205965462),(1720,47833118089224),(1721,140204444647640),(1722,9002984002601856114836),(1724,633902378359595182179548192902),(1725,1044953874564186245),(1726,1121499673456427156),(1727,1076417492459208774),(1728,74357498236005666696560806),(1729,35735805804552),(1730,9445854497302812336344),(1731,9076798002144061571207),(1732,4362584112),(1733,1121518367436087431),(1734,9076770979996205637767),(1735,1040449725516685462),(1736,7969858218942449000512),(1737,292763116192899092),(1738,14314894102872073764880),(1739,1044953874698895496),(1740,140200685912214),(1741,122610379309262),(1742,64381498707634834069553192),(1743,35738289143833),(1744,1031445275242569881),(1745,968373436022988947),(1746,9003002018649833898131),(1747,977398225181523992),(1748,1071984270166909094),(1749,1044931881915711623),(1750,74357498236005666159640711),(1751,617010742813704212),(1752,9187469458837173674137),(1753,62871706577752443885592712),(1754,1121515609998917656),(1755,9150292209824074612856),(1756,1062977070777794597),(1757,35738289143837),(1758,65289927291495658212761735),(1759,4362584124),(1760,1107983376009314367),(1761,9076798003793396162710),(1762,712771),(1763,1777731),(1764,1040457419346706568),(1765,972865490711134343),(1766,118757994471559),(1767,136904768790744),(1768,125907236135081),(1769,968378385436033174),(1770,906210194384796718875747663942),(1771,1099004218327802025),(1772,125906229469332),(1773,1040424433796546693),(1774,869298644079419559),(1775,959366238378950809),(1776,1103508916796055702),(1777,1148548212476879039),(1778,139652943691981),(1779,136904768659609),(1780,83019436843090),(1781,468429893160902701),(1782,139652943814862),(1783,262463237744553761983627837444),(1784,127006345150630),(1785,14831714336),(1786,9408911461862038323398),(1787,17614096561584327188230061121174118446),(1788,1148545463832068262),(1790,88859885128367218314510342),(1791,127008962560169),(1792,981897982156013608),(1793,981897982155882520),(1794,959366236768223379),(1795,51682885648391),(1796,67076383744045),(1797,959354691829006472),(1798,959359640101134484),(1799,6308888593),(1800,1143997876692246613),(1801,720660063086346385),(1802,50581092057133),(1803,67623992074276),(1804,35735805804564),(1805,1071984270166507670),(1806,8412679160296561352741),(1807,1071984268623061157),(1808,19948751844240868136501252),(1809,6308929601),(1810,5839167553),(1811,136905574121687),(1812,69826371051582),(1813,125906229338245),(1814,2150150844642001512495151921020932),(1815,105007723020320),(1816,14905446628856040955950),(1817,77378373754336014173970577),(1819,292749920375586836),(1820,4362584093),(1821,14966595676),(1822,122060287959187),(1823,8560104494653659848837),(1824,454892702778335252),(1825,69824827367449),(1826,106114617516182),(1827,8154433770812364849288),(1828,1044931881915957381),(1829,118211661512857),(1830,15369609380),(1831,8707908163811694452869),(1833,47833118089236),(1834,14647012045846229434372),(1835,14610298740171107565634),(1836,906210496653136089734894305340),(1837,414377898989232157),(1838,5704687645),(1839,756690503667785768),(1840,1031445275242340500),(1841,120960574496901),(1842,50581561843748),(1843,4021845122213212553269),(1844,468430992873914404),(1845,8412399899736201928725),(1846,139652339064894),(1847,14610298738520363483168),(1848,1121502421430075528),(1849,117110606307492),(1850,1463728156904374316),(1851,567040920966872069368646467609),(1852,35738289135648),(1853,9002970482455648575641),(1854,534850246823776878918754173062),(1855,144128933447737351),(1856,262474421489161483201370275844),(1857,12483698857),(1858,47832312815641),(1859,1108003717779865753),(1861,972865490711109768),(1862,125906699329705),(1863,12953575596),(1864,127005741097110),(1865,46734613127185),(1866,1144000075715551317),(1867,50582903791633),(1868,972895727750684808),(1869,9076834016644946051240),(1870,779210706197250184),(1871,810732054760554512),(1872,127006345150633),(1873,1031430429688012936),(1874,8523710556),(1875,855787295441338516),(1876,391859901187923993),(1877,15089819494548301324294),(1878,490925348289396781),(1879,572024227247915055),(1880,51682751291417),(1881,127006345175209),(1882,35738289045529),(1883,631424382439402579008385351800),(1884,46733606690841),(1885,2150158270771006118245676865765422),(1886,7248502869),(1887,118210252030105),(1888,135802303979684),(1889,9372054009105351884948),(1890,2251617368972795316747496375877660),(1891,1107991623890280617),(1892,88519209574485),(1893,69824827531296),(1895,1044931881915941009),(1896,7121298999746992775313),(1897,815247201072816281),(1898,262472003526792244403747471364),(1899,9150346260715983110264),(1900,15503843494),(1901,972894631259168916),(1902,77077581316609641717039261),(1903,1144050652847726657),(1904,9150287691928849522753),(1905,70126184012817578937352326),(1906,572013783364001814),(1907,1112516666678870180),(1908,12396576851988689985569),(1909,13221142588),(1910,1107994921686679684),(1911,139652338778177),(1912,262463238002884740209226858500),(1913,1153051262549860528),(1914,864774699862384664),(1915,9445602257236074406041),(1916,47834460495897),(1917,8560226112736332939399),(1918,51683221176337),(1919,16711688345),(1920,22541666254865),(1921,1107983376009306259),(1922,47834460299289),(1923,46731190542358),(1924,1044961022799421573),(1925,1116976830026424440),(1926,85772108046369),(1927,1076487319165960318),(1928,8412471985919958523928),(1929,8412526037911579992116),(1931,29139474219027),(1932,2576168108166656024956687278940204),(1933,51682348367889),(1934,391835709717291015),(1935,2150158270771006118239079124811820),(1936,8560226107788530868359),(1937,66498890031595290337804420),(1938,65287897906426778783719557),(1939,1035953269896061033),(1940,8486258962214796730392),(1941,9371981909726180876393),(1942,15235268758),(1943,9371981942711529709673),(1944,8486529193585601749044),(1945,103916332499109),(1946,8486529178192438960152),(1947,8412417925680926089244),(1948,124809201172684),(1949,32039744250529810273738768),(1950,9150233644879728287753),(1951,391830761445163027),(1952,127008962683044),(1953,71637415128336662732808358),(1954,14831771673),(1955,64381941429492603098791988),(1956,74961259836229473207877752),(1957,292763115857379348),(1959,122106193731489567527477280),(1960,139652338679840),(1961,51683154124822),(1962,25388475337673277540712452),(1963,4464598511229094764585),(1964,106114214838425),(1965,14161526950),(1966,6308470801),(1967,9002857884217955950761),(1969,32038895664264827327799312),(1970,140754200207529),(1971,7268503610982702424105),(1972,81919455002649),(1973,9003042553245503996057),(1974,6641530511650326749316),(1975,122601385541654),(1976,105563585773601),(1977,959354691829022868),(1978,5071211541165059897254848165347368),(1979,7674566190327676338225),(1980,702645114417455128),(1981,7969930297429825101969),(1982,8560248631284225745041),(1983,9445602264932789985425),(1984,1031441426750316692),(1985,8117526774614708363417),(1986,140200483643415),(1987,238713322386694149),(1988,17046528094),(1989,40546159957511018193840255936633307289),(1990,1031441426616230041),(1991,15089733919008555704326),(1992,8449568166842102784136),(1993,1031448573777354916),(1994,8486529200182671515712),(1995,8043730788922128744582),(1996,64381978300462753186365464),(1997,391842306787057683),(1998,14631444613),(1999,1126006022332702874),(2000,65287897906419077906595868),(2001,1107983374934859815),(2002,127008023134361),(2004,864795043847962779),(2005,15053020596840021196866),(2006,74357129233564148096352388),(2007,963875880353570880),(2008,5838733341),(2009,76775866442610835931275417),(2010,136902151151776),(2011,75264635322576059558822052),(2012,17114800344),(2013,12953477297),(2014,1121522215524745300),(2015,1144030859222327349),(2016,7822144653114787659792),(2017,6494033129601170997381),(2018,963853893275656326),(2019,29139474292761),(2020,139652809539616),(2021,9408843898519966613556),(2022,17114800281),(2024,2150170653798176453410861072367660),(2025,15905841244),(2026,14942245541958624911366),(2027,8117540287063797563573),(2028,7859258839086304116829),(2029,9187577547977010069700),(2030,73752444949314404688797829),(2031,140200686035079),(2032,7896021699202881994838),(2033,963854443031330902),(2034,7895967656007152246870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c5ae8f450a29 0x53c06e8ec314f2 0xbec371812d034e 0x2a4478809910b6) (w 0xcc4537843a815f 0x7d40fd8e8f133a 0x17405486e3015e 0x320202ec24711ca)) (q (w 0xdbc42d40a989d2 0xb0416b83c510e6 0x1aa42608f50815f 0x192c3aa81b1015e) (w 0x2be45188b70df2 0x39fc16840d785e2 0x1e543b287a3025e 0xf141df829f0f3a))) (q (q (w 0xc5407781af0293 0x35c1b482f505e6 0x77c46a8909111a 0x335a06bc8b711e2) (w 0x39d20a8c62506d2 0x1d8c1fa82a50686 0x1d5a0d3c23d077a 0xfd43df876105ee)) (q (w 0xac0d78154835b 0x235448481ad00ea 0x77c12388f104ea 0xb0c35a805d116e) (w 0x1acc2f08909034e 0x142402e88b70c4a 0x1f1c5ef41a783be 0x82e1dc826305f2)))) (q (q (q (w 0x4a45fe87cb0245 0x6b432e87bf042a 0x82c11e876307ea 0x5440d3835d06de) (w 0x35c31285e104ea 0x235448486650cc6 0x91c47888e503be 0x1acc284805d116e)) (q (w 0x394a06bc6610d6a 0xa943ce8765018e 0x8f403a8eb50686 0x235448482750486) (w 0x3112063c6b503be 0x8c436f8f2b07fe 0xd741a18d9e8247 0x242433487ef0ec2))) (q (q (w 0x54606b805d116e 0x4a45fe851d0a45 0x1e5c1ff84d50c7a 0x1ca43cc83690772) (w 0x20840a88483184a 0x242406382cf0586 0x17445b824711e2 0x23ec09186b50d5e)) (q (w 0x2394284866101ae 0x31c0e3835e818f 0x612063c05d116e 0x1e743b2812f0b5a) (w 0xd7c1e283bf053e 0x39940778483035e 0xda417a82f3062a 0x31c44681fd1146))))) (q (q (q (q (w 0x235448480d711f6 0x22dc12388f103be 0x1b8c02740c780ba 0xd5c1b788a310b6) (w 0x31c3938cc1009f 0x17445b88e50d5e 0x77c55f804e818f 0x239402e88b7018e)) (q (w 0x13e02e88b71926 0x35e4468123183d 0x172c2e2849d098d 0x198c2d38d3a8247) (w 0x39dc25188fb0006 0x2ed45fe84e10a46 0x1c403a812d029e 0x35c41084d51ae2))) (q (q (w 0x23544848231059e 0x13c0ef80c7157e 0x91c47888e50cc2 0x5f402e88b70a12) (w 0x35c057888c81af 0x31c55f88a305f6 0x17445b88e503be 0x6bc3308509048e)) (q (w 0x3cea057c05d116e 0x242444682cf035e 0x23c402e88b711aa 0x88206bc04f048e) (w 0x21ac6b8890300d6 0x35c0fe88fb10e6 0x2afc45182fb015e 0x22dc47281df018e)))) (q (q (q (w 0x142412388f100ba 0x3cbc0138148815f 0x8c40fe8eb311f6 0xefc1c988d51212) (w 0x1c4509826281af 0x8406f80d7111a 0x4b46b8876f1ca6 0xdbc0dd88d51212)) (q (w 0x5267d48e0481af 0x13c05780d710b5 0x22dc0638abf1146 0x91c47881df00ba) (w 0x104428f404f8a12 0x15cc3ce896f0b5a 0x1ca4481827f0906 0x1abc35a8ea10e4e))) (q (q (w 0x17646a890905e2 0x341c4e081490ff1 0x228c17d81f503f6 0x260c3b7805d157e) (w 0xed4027883f03be 0xefc14f839302fa 0x23c4472836f078a 0x20c3fc405d848e)) (q (w 0x166423e8c02815f 0x1c343958cad0b96 0x15fc1e28729059e 0xdbc44688d51212) (w 0x17612388f100ba 0x90c60f81dd015d 0x254035888d059e 0x77c01a80911042)))))) (q (q (q (q (q (w 0x342c4e088b2815f 0x444730873107de 0xc52063c1df1f92 0xbd416682c713fe) (w 0xda455f83c505e6 0x31c00f81fb1146 0x13c41f81df1212 0x216c28488e5048e)) (q (w 0x33e470340c780ba 0x1ad417a83151eaa 0x7ec4518369157e 0x91c47881df003e) (w 0x58206bc05d009e 0x72c06b81499382 0x2bc08880c71042 0x13c41f805d10b6))) (q (q (w 0x522063c8e50a12 0x15b44c240d78222 0x344c49381b306da 0x2084306876f13a6) (w 0x235448481cb19f2 0x340c1c4414991e2 0x6440bb834d051a 0xed44e98569031a)) (q (w 0x35c01d80410026 0x2bc063888d0292 0x20fc02e885b0222 0x239412388f1009e) (w 0x20fa009c1b70a12 0xee472804f1ee6 0x25b408880e510b5 0x20fc472824711e2)))) (q (q (q (w 0x270441f405d809e 0xd470540af809e 0x174027883f015e 0xee02e803b11ca) (w 0x73442d8cf918d1 0x20fc123803b034a 0x4e00988b7009e 0x3eda01dc36f0c19)) (q (w 0x952027c6d90ba2 0x10047ee405d85d2 0x31e2c28510815f 0x1adc0f484e11c59) (w 0x42c28840d78bc2 0xfa2072c6e309d2 0x2fc20a4c03d01a2 0x2c6c1e14151838e))) (q (q (w 0x15dc27b85ca82ef 0xe6c62e879c831b 0x6b63378ef2834f 0x16320ddc1370a69) (w 0x1ca2105c46308da 0x137c386855702fe 0x15fc72b87d70b8a 0x1f8420e80148443)) (q (w 0x12c42438a1e848f 0x255c288426f8ab2 0xb1e27985690afe 0x20ba166c10d02c5) (w 0x248217bc13b026e 0xbe604684cb0976 0x9da1a1c42f1c8d 0x2b4c7e542bb8576))))) (q (q (q (q (w 0xfce00881208713 0x10ee0a0813f105d 0xaea251c6d91b09 0xd2435486a7052a) (w 0x6ac51888448577 0x12d62d18bef034a 0x168c25dc1b117dd 0x10b44164509912a)) (q (w 0x148e6f088248a3b 0x32322abc5411989 0x1aec3a786e5075a 0x4b457588a08ae7) (w 0x225c2ce88971052 0xf541d38c628b5b 0x2bb42d681cd1dee 0xe9e450874f0ae6))) (q (q (w 0x1d3c37f86471141 0xe9e1d388a10dca 0x287c34281ad1471 0x1c5463185530d4e) (w 0x18bc1c445738e2e 0x1d3c33e8c5118d6 0x16b62a08d728713 0x3eec1e9465d8d76)) (q (w 0x1a145768e9b0e2f 0x8c41d5865d0e86 0x1b943a783a70712 0x3b743b843899142) (w 0x21dc1748a4f0c92 0x2284372874f0712 0x7345c78ef68713 0x155e2ab88a0874f)))) (q (q (q (w 0x22542a68a33150d 0x225c1c488451142 0xe2645085470aae 0x22841c4874f0ee9) (w 0xc435e87028713 0x12d444a45578dce 0x22843a9893f0db6 0x225a1c4c3891146)) (q (w 0x15042bb88290a36 0x228425ac93512be 0x1b6469143898712 0x2c1c16c8c708cbb) (w 0x322c592851e85b3 0x1bd451588a30b5e 0x226c2e8861d09b2 0x8c403c8f130c46))) (q (q (w 0x6d42e545af8712 0x15dc12885c48eaf 0x318c2c883a71efe 0xcd436783010e8a) (w 0x228c37783ab027a 0x12ea1d3c5af112e 0x12ee1d388290b22 0x12742cb8bcb0fad)) (q (w 0xf5c0d28bef17a6 0x22442bb872906ae 0x11dc1d38829113a 0x1c2438a8683143e) (w 0xeac25d8c010e8e 0x12ec62643a79146 0x228c37783a705c6 0x336a1d3c5af112e))))))) (q (q (q (q (q (q (w 0xc1406d44bb899e 0x14cc2b186d6860b 0x3112068c0cd01a2 0x9bc22545af8cd6) (w 0x76a137cbb70846 0x161442281bf1be6 0x1354267880d143e 0x1d8e0ed885f0982)) (q (w 0x20343cbc1c502a9 0x3e3403580931052 0x15bc06e876308aa 0x226c311887707fe) (w 0x18741ff81db04de 0x20a4221880c84df 0x316403580950126 0x110e272894b024a))) (q (q (w 0x130426a8e0f1019 0x3c4c5db85910886 0x9be29d826f1e62 0x338a221c1ff1f25) (w 0x1f2e2a187638dee 0x223a3f0c6f11899 0x1d44598465f8cbe 0x13543ab880c905b)) (q (w 0x21862b487578982 0x3112431c1c717a5 0x1cc442248b38cda 0x24860e38a4c922f) (w 0x2daa4afc5a31875 0x25b627e84ff0056 0x14e24c1c5a317f1 0x14c2193c6d5064e)))) (q (q (q (w 0x2346774985848e 0x27fe2318de4930f 0x6c44488bcb10ed 0x29424b4a139052) (w 0xbb471940a587fa 0x19e633c8734892f 0xcf43928ec51915 0x293e38589131256)) (q (w 0x3832530c7511145 0x3132543c89512ae 0x4fc19b4abf8dde 0x3e42575c6f70606) (w 0x25b2583c0850842 0x14524b6c4d90b26 0x1b7c1ff84e90212 0x14ec2728c22964b))) (q (q (w 0xbde04682f69663 0x363c417830308e9 0x13945988095011a 0xfa217bc2f70a7e) (w 0x2c0c0b381151662 0x14fc37b853505ee 0x3d1a17bc4e5027a 0x28844474b8f8236)) (q (w 0x20a2510c6f90712 0xe2444782f71242 0x1b6c28885690df2 0x191c22a492189ca) (w 0x351c01f803310c2 0xe44908b8f1eda 0xbdc2728a211b16 0x2f6441440398db6))))) (q (q (q (q (w 0x21862b4859105ee 0x199439382810bc9 0x249c627856d12de 0xaa40d8839f0b8a) (w 0x226438589131916 0x144428786df07de 0x2274448859110c2 0x9bc17b882909ca)) (q (w 0x20ba01cc0391142 0xe459884011c7a 0xa060de8a4e8073 0x15a42f2c5a317b1) (w 0x20a401c850f10c3 0x2974399403985ee 0x159c06a84709243 0x159e27282470802))) (q (q (w 0xa062e281c70501 0xa02510cb31171d 0x288401c42818afe 0x5e00b83f29443) (w 0x3740a781250df5 0x288442281bd0072 0xa0201cc2f71052 0x288442280390b22)) (q (w 0xe617b8829113a 0xe21f9caed07a1 0x6c441440398a76 0x15fc42246fb85ee) (w 0x1aec1fc85669443 0x14bc5c785110a1e 0x139429d8c091662 0x159e01c88a30dde)))) (q (q (q (w 0x143a5e3c751187d 0x2cc429d83f9171e 0x228c51085671f96 0x3f6a2b3c5690072) (w 0xd7c4b74a218db6 0x3aea598cc35193a 0x1dbc75a83c50732 0x25c45cc4b8f838e)) (q (w 0x149c295874a92e3 0x100434387a68a57 0x309c0248dee97bf 0x3bc3ad4be18b9e) (w 0x27be24d89ee8eb7 0x2fe609c81350fd9 0xabe1a48289055d 0x89431b8e3f1419))) (q (q (w 0x1ae411b463783f6 0x3ac42742378d7a 0xaa43b54c199066 0x34a448986790e26) (w 0xfd261dc70b0b4a 0x4ac7784c3d804a 0x49c72a4c3f824e 0xe641ca876098a3)) (q (w 0x1bd421388e098b3 0x272627789c898e3 0x320637085d11a19 0xc7a277c4ef13c1) (w 0x2d3a4f0c2fb0692 0x1b8406989e101b2 0x262c0668b4e81b3 0x36436b834f06a6)))))) (q (q (q (q (q (w 0x1b8417d85d10dea 0x22a41b7884c81b3 0x8ac686827686a7 0x278606c86e10ba2) (w 0x1bd44f082fb1e05 0x17bc14a8322969f 0x2d3c6c086e10406 0x174437a80d913c2)) (q (w 0x3c241f440d985f6 0x1bd430a8613045a 0x19f44f0c0d90ba2 0x1bd41168dac969f) (w 0x1fe2665c2fb0ba2 0x36466587ff0632 0x3c245a789e10ce6 0x10b447049e18ba2))) (q (q (w 0x19fc00a442d8dea 0x3a92204c3e70812 0x19842328f0f0a9e 0x10242f985ed040e) (w 0x8ac6408277146a 0xbec37a86170c26 0x278421680d90dc2 0x189c4f084230ba2)) (q (w 0x3a3c5378a6281b3 0x4e459d422b8dc2 0x23860a08b3a8813 0xbec53c8aff16a1) (w 0x186c39f833a93c3 0x225403c88968c37 0x298e05d81d4946b 0x144c2868585002d)))) (q (q (q (w 0x15c428b4b4f89ce 0x15444fa44db89b6 0x1cd439982a30952 0x33042418bd5077a) (w 0x145e1b4892b0e16 0x3e624c8c3011321 0x15245364b518216 0x1b7c1ff88b294db)) (q (w 0xa7c23e896e9167 0x30941e283bf0e56 0xcf43d94bd59a7e 0x39642418940867b) (w 0x1544385892b0e4e 0x244c254870b0e52 0x1b7c6a147b396ca 0x32066c1888e9283))) (q (q (w 0x1c243558d7f0e95 0xef413f87269997 0xaa464543bd86da 0x4f47f14cdb9226) (w 0x25d6371897499c7 0x29fa5a8c11716a1 0xe047af4a7f8396 0x342e36f8f6a99df)) (q (w 0x6ea25dc63d0975 0x150429141bb89da 0x8ae1d4822a8a47 0x39ea66ecda119b9) (w 0x1bc45154d0d8dc6 0x15562a385549457 0xcf215dc2af0575 0x194c500433d8ca2))))) (q (q (q (q (w 0x348e3708eb69403 0x3c5a69dc1b11a21 0x1b7c7c54d4381c2 0x37dc13283e29ae3) (w 0x35de5ed8e6e87c7 0x2f52024c61f0091 0x187c5f04bd597b6 0x2586084896097c3)) (q (w 0x2fc05c82b10159 0x3a3c4ae87b08173 0xac61128eb3074a 0xac41d5822b1e5d) (w 0x19846dc47b18c3a 0xfbc27d809b1cca 0x5d47cf44fb86d2 0x16ba0bac71915da))) (q (q (w 0x3e2402845af87f6 0x3af46528c368e33 0x136422c8571009a 0x5ce1818172809b) (w 0x11661ab86610475 0x380a2fdc5fb1915 0x30da652c83f0aa6 0x15c475e804d0bb2)) (q (w 0x9ac5a1404d80f2 0xfa41f58cea8ae3 0x289e3a98a268bb3 0x15443944b438c92) (w 0x9ec2ef45518e1a 0x33ae7478332986f 0x2be4154849f1401 0x35fe4898c8b0b82)))) (q (q (q (w 0x36063a883ab129d 0xc6a497c375125d 0x4246d24d838226 0x127c24e8c8a9b0b) (w 0x363e6eb82769b17 0x374a4cecf2d133a 0xc046c74da58282 0xc044ce4d8f8da6)) (q (w 0x45c705499d866a 0xb9c7674dad8122 0xa9415486069baf 0x2c641178b1e9bc3) (w 0xb3258cc1390c16 0x257412a42cd811a 0x2c825cec1fd173a 0x150c63c4b218ad2))) (q (q (w 0x17472488ba98f3 0x28c202ec2e9163e 0x7fc12d48bb839a 0x26a420789f09bcb) (w 0x2d640ad8b1893e3 0x1bac5b8865905f6 0x1844790822e9633 0x37ce318842e9bdf)) (q (w 0x26da619c7511865 0xe4c6dd4df7873a 0x381e7ce844c9bf7 0xbec08981031dd9) (w 0x383e2d087d29c1b 0x5e2716c6bf0955 0x372a719c5330aca 0x26f26e5c13b0a86)))))))) (q (q (q (q (q (q (q (w 0x16843eb49bd85f6 0x38fe1e787449c6b 0x3f0a61ac61f1869 0x25761d28e8f12ba) (w 0x228c295c6110a55 0x16440d383270a66 0x2fbc0c68c251a7e 0x227411881c70aee)) (q (w 0x1b5436786f71122 0x284c6bb41a7866a 0x5141e182c30aee 0x69a308c1c70462) (w 0x69e37b86110726 0x159c2e285911811 0x71c37b81a7112a 0x98c1cc8eb4834f))) (q (q (w 0x34fc78e8fd50f3a 0x13fc0e38891113a 0x225c44a8c2509b2 0x53c3c181548c23) (w 0x391e36d8d728f07 0x24d644a88a1126a 0x22646ea8c9d0ed5 0x103c0a780dd0ade)) (q (w 0x24a4297889b024a 0x17142c8849d176e 0x9bc32f8d3f184a 0x14ec45189350dde) (w 0x22742b384e50072 0x197e44a81c7076a 0x15fc73189571e45 0x21dc04a88950ad2)))) (q (q (q (w 0x3e8c120476b93a6 0x260444782cf136e 0x144435c86c11712 0x3c4c43b8e9f00d6) (w 0x41449a809503ba 0x234041882f09d2 0x223a724c895127a 0x2e24181898113a6)) (q (w 0x20c41782f7112e 0x39242b48895011a 0x3946088816a9c93 0xa5e14b84950ce1) (w 0x12562e281ab149d 0x37ae3328deb0475 0x1714495817f149d 0x5fe2cd856d06d6))) (q (q (w 0x2f621b5c59b19b5 0x2df43944cdb8b22 0x1d441d587450e12 0x10e43fe4b7d85da) (w 0x1fec6ea8b128873 0x1c94142847d0fa6 0xe4448889d0e52 0xeac6654e5584de)) (q (w 0x226c20785971caa 0x127429d8bb70a5e 0x159c66d85c50b96 0xbdc414826f09ca) (w 0x1bec01c88a30dde 0x7444e8426f8712 0x27463d58b928df7 0x184231ac6351a4d))))) (q (q (q (q (w 0x5da308c4f30aee 0x2f2c58d41779796 0x1e0c3e48c3c9727 0x332e78e8c05179a) (w 0x15a42bb87311129 0x15dc2b388949a4f 0x101e203850e9cab 0xb7272ccb491d35)) (q (w 0x281c45142dd85ca 0x39be2d0896e9cc3 0x1c1c3a68a691145 0x395437c8389111e) (w 0xe6c5e587989cab 0x10940488e7c9ceb 0x20ba73dc5311cef 0x261c21282471af6))) (q (q (w 0x14cc2988dc309da 0x39563238e549af7 0x71c4488f3f1995 0x143c06e857b112e) (w 0x223c308889507de 0x15a472a86f90712 0x28842aa857c9997 0x358401a89de8aab)) (q (w 0x2a94451457d8da2 0x1b6c3238ccb13f2 0x223c0e38611112a 0x395444b86f90712) (w 0x288412288769443 0x2e7c76588a2848b 0x1be41c4888f038e 0x395444b8245112a)))) (q (q (q (w 0x1102122ca2110ee 0x1b6c44a84418aee 0x91472a8897197e 0x1f4c6368912848b) (w 0x22744f4856d189e 0x1eb42cd89271122 0xe2444781c70e16 0x288672a88970df2)) (q (w 0x184451089351145 0xe24447824510ee 0x155249ace550df2 0x166c0e383ff1762) (w 0x18ec4fc88a3112e 0x225436d89351132 0x223c12288770c22 0x91672a86f90712))) (q (q (w 0x39822aac6471bcd 0x1be41c4888f1f9a 0x9144148e55112e 0xe265c68bb4848b) (w 0x3c62308c6730631 0x18ee385859b0f5a 0x91637c84b50489 0x8ea25ac1f71bb5)) (q (w 0x1c2c33c493586be 0x313c3e987fb0b36 0x1c2c2fc8891113a 0x166c2e2857b0ada) (w 0x3a9419e87288ff7 0x6c43fd433d8e16 0x1b046c747fb9146 0x225c01c850893f3)))))) (q (q (q (q (q (w 0xcc201cc8a30ff6 0x2aec44a45099622 0x6fc2e247fb9146 0x1bec2d1880d149e) (w 0x28d409e85770a86 0x228c118889d1e26 0x223c12288a1112a 0x6fe01c88290ff6)) (q (w 0x4f42a184230ac1 0x17446ac80391052 0x3b2a510c6f5037e 0x225c451880d036a) (w 0xbb40488a44997f 0x288465f84d503a2 0x225437a8d59170a 0xe441487fb111e))) (q (q (w 0x6fc31585d118e2 0x8b4536882e837f 0xe4c19a83310606 0x225c2cd86f51226) (w 0x20a445181bf05ee 0x104c50047fb8072 0x1e643ae85250632 0x14841cf83a109c2)) (q (w 0x166c448889d1226 0x14542b484948827 0x166c44e852109ae 0xbdc44b86df0816) (w 0x1ac42ef440b822a 0x104c290866503c6 0x7c20588991e26 0xed43fd81251712)))) (q (q (q (w 0x225c2cd82310bf2 0x20a40df82f71146 0x78e12288a10072 0x1c2c0f18acb111d) (w 0x228c0df82f7112e 0x31020dfc0391052 0x386a0f1c59b1622 0xe4c39986730c66)) (q (w 0x78c44b813d0662 0x89401c88290e16 0xe645181bf10ee 0x10d20dfc2251706) (w 0x7e412a8dc90516 0x8946ff862d14be 0xf0c0358ca883c7 0x223c1c981af1902))) (q (q (w 0x20a41818b1f1d42 0x297c25a8b89105e 0x4940f186390f6a 0x6fe1128039037e) (w 0x53c0f1c0211769 0x2ff40e38cad1e3a 0x1b2c3a5812d0b22 0x19f403c88911bea)) (q (w 0x225c31288290c62 0x1bd401c82451142 0x3c72145c1bf10ee 0x2ed4729440b838e) (w 0x225c31280791122 0x6fc43b82451142 0x1a8c330846e8827 0x2034160826309aa))))) (q (q (q (q (w 0x1d94209803b1286 0x18c433e8891113a 0xee0df88770072 0x20bc11f83031375) (w 0xec00f807503d2 0x103c2138b8d0816 0x189437a88290516 0x914450889710ee)) (q (w 0xb1c3ab403b837e 0x37d422986bd0da2 0x28d42a486310cfa 0xa2e44b80791c92) (w 0x1c5406d85650e95 0x287c18184e9020a 0x10041fc8b89105e 0x107c213861908aa))) (q (q (w 0x18c42a48e490516 0x19f403c8a350dea 0x225c43b86250072 0xec0df82451142) (w 0x135c66a874a8077 0x18c451540db8d9a 0xe401d888f0517 0x9dc51c8a1c8077)) (q (w 0x174436f88b3058f 0x32da205c62b0d12 0x16643a5896d0e12 0x13642bb851f0b22) (w 0x103c06d840b112a 0x1bd444e867d1352 0xec44c88970072 0x3f2c2678c7e8077)))) (q (q (q (w 0x2044318853b0846 0x3e940a8882881b7 0x311c51586d1111e 0x225401c88110c62) (w 0x1d2c367897e82a3 0xec06d81508817 0x1d441d340db8072 0x164471141518e5a)) (q (w 0x544447840b074f 0x21dc01c86f50cfa 0xec06d843b037e 0x223c0d383308817) (w 0x225417b882904de 0xec06d843b0816 0x204201dc1bf10ee 0xbdc414856719b6))) (q (q (w 0x684098816e81b7 0x1e1460184a10346 0x32b4493879d0ada 0xb0c3b785c51a26) (w 0x6dc2ce83c3059e 0x227444a80db112e 0x36e43b82791122 0x1dbc0c68e6f1c45)) (q (w 0xb0c0b7c1b7175a 0x9e4448889d0786 0x223c06d8877036e 0xec1c9899f0756) (w 0x1e6201cc039037e 0x36e5e5803b8586 0x300c64d81b302dd 0x91c2e5887708ee))))))) (q (q (q (q (q (q (w 0x35ec2988dc30c96 0x388c2c885a10b2e 0x224444e813d0a86 0x69e2bb81b70dee) (w 0x218c2d081b31805 0x6345d68e2302de 0x69c414816f9a7e 0x6dc448889d0aee)) (q (w 0xa8c21f8724834f 0x32741e18669053a 0x1dbc69f896f0732 0x225a0d9c7d30fe2) (w 0x39ea0d3c1a71c4a 0x43479241bf8a86 0x2d3430186b68817 0x1dbc59844138b9e))) (q (q (w 0x342c287889907de 0x15a42b689ef12ae 0x274c6898cad124e 0x225c2ce8891113a) (w 0x10ee0db889505ee 0x24f421d86230ed5 0x228441482f7112e 0x225401c889b048a)) (q (w 0x32b40f142f7834e 0x4b4729841717fa 0x78e0e389310b3a 0x22440f1865f112d) (w 0x2f542e5443b9136 0x12d62bf836f08df 0xbdc0d380390875 0xa74151860685ef)))) (q (q (q (w 0x159e6f083c30877 0x3a02301c0211d01 0x249c290856d0262 0x163c0db859d13a6) (w 0x20bc00f84431132 0x226c44e82130446 0x13a436884d70072 0x225417b84e5112e)) (q (w 0x181e12288a1034e 0x16746f489a705ed 0xbdc272889709ae 0x181e30381a7112a) (w 0x32b44148569122d 0x22442ce81e313a6 0x2cc444c41e3912a 0x249c2b683ef07fe))) (q (q (w 0x16743b789d303c6 0x21dc311890f036e 0x135c27288970c0e 0x22740d3889505ee) (w 0x226c12288a11122 0x1cbc42241a78072 0x20a43ae893d0442 0x1484092812d0262)) (q (w 0x226c448889d121e 0x16740d3888f0072 0x78e03c8519146a 0x64c5d08723068d) (w 0x14942c785c1032e 0x35c74089ef185e 0x1ad435684df09c2 0x198c33281e903c6))))) (q (q (q (q (w 0x173c50a8c351cd2 0x22741f783ff1132 0x188c51a859d1122 0x146445080391136) (w 0x84c6cc4193848a 0x14942c788a3024a 0x91445084110b3e 0x69c44780391136)) (q (w 0x2e246cc41e38b3a 0x3c042eb88291146 0x84c10a82d312de 0x177c11f82430cca) (w 0x9401687a9003e 0x35c3e98c0513a2 0x69c4478891113a 0x1ad431180790b3a))) (q (q (w 0x285427084df0d62 0x1ab40f180391136 0x170206bc2451142 0x167406b857b135e) (w 0x228401c889b0c46 0x11f439240d7848a 0x3e820f1c57b0b82 0x6d40d5893d1d3e)) (q (w 0x146c2e28829034a 0x2a4441442218b3a 0x1b7c28a8d0b01ba 0x28d426b80d71132) (w 0x8842b481930a32 0xe444d862300f2 0x148206bc2451142 0x211406b8d2701f6)))) (q (q (q (w 0x16740c982210afe 0xe444d862300f2 0x300a06bc2451142 0x243c0da804d09ee) (w 0x15dc26c8bef0b82 0x1674448889d112a 0x4b45fe860281f7 0x64e2ce81b11262)) (q (w 0x64c41481cd150d 0x15ec2b6857f108a 0x21dc07d84f30442 0xe444d889d01ae) (w 0x3e4201cc1a7111e 0x228a06bc4d50126 0x54445140fb8016 0x5460da85c50b46))) (q (q (w 0x5442d180fb10ed 0x22540da85770b8a 0x223c01c889704de 0x168c07d4221834e) (w 0x1f5a07dc1a7111e 0x20a450981b1031a 0x14aa122c891113a 0x366429c87630d9e)) (q (w 0x1bdc09e8e4b1302 0x3ec12282f78756 0x16842cb85a31146 0x225c13788950b22) (w 0x3ee0d3888f0072 0x211416c849514c1 0x203444e85c50356 0x9bc44a85770442)))))) (q (q (q (q (q (w 0x69c4478039112e 0x15e456140fb81f6 0x225407d81cf108a 0x223c01c889704de) (w 0x2df44514221834e 0x15e437b85910b46 0x3ec40681cf108a 0xe444b826f112a)) (q (w 0x203411081a7111e 0x1d442b98c008443 0x168c43b88a30c96 0x17140a884c10b22) (w 0x69411085770b96 0x225c137889501f6 0xe60d3888f0072 0x3ee72289f90669))) (q (q (w 0x90a0a8c08f1bc9 0x12d2012c025005a 0x33e42fa402d8382 0xf5460783d8834f) (w 0x39b447842218ea6 0x1c2c65888d8848b 0x38ac671832484df 0x172413e8cce85b3)) (q (w 0x2fb44d285d7124e 0x6dc1e18b7512be 0x21d401c427d873a 0xf647dd8b0a868f) (w 0x14ae5378038892b 0x301223fc47f14ad 0x366a2b9ce690902 0xac4e846038416)))) (q (q (q (w 0x15fc2bb884c8c0f 0xd3e1a782768c33 0x2eca315c3831d4d 0x2f7c228462d8b66) (w 0x197e56880388c73 0x1423abc2fb1bbd 0x74a028c59b079a 0x1ea61e9876b95da)) (q (w 0x2c2436e8b191f65 0x1ed637587531686 0xf3c6be81570649 0x1bac32c82fb0792) (w 0x1fc67da80388cb3 0x3cca29bc11b0a6d 0x11244e18e710566 0xf641ed83490576))) (q (q (w 0x191c3a982e9128a 0x1fee1d58cf88693 0x170e46c85770b85 0x170c0068d4d1099) (w 0x3a3c1c282510ff6 0xf6c15d84c109aa 0x1d4c663864707b2 0x34aa15dccc50a82)) (q (w 0x71463445c381e6 0x236440a884d0b36 0xf9474d47fb8b86 0x20a6472880d8dca) (w 0x23c2406c2db1019 0x20a4079880d165a 0xd5c1be834b0ff6 0x318c17683a507aa))))) (q (q (q (q (w 0x331c1a482bb05b6 0xaee66285410ea6 0x13541eb8de30d51 0x2ce4281434b85da) (w 0xaee15d87f086fb 0x3bfc15d84ad1069 0x1be449d8cc4874b 0x28cc1ab81ee87ab)) (q (w 0xf542bb8a3112b6 0xd2441383a503ce 0x1fc41838eff0576 0x3be444042bb8ea6) (w 0xeac67f434990fe 0x15dc19c8125066a 0x20521d2c6eb034a 0x3ac42681cf0c1e))) (q (q (w 0xe9446c812d166e 0x1bfc2a086c10692 0x191c3a986eb16be 0xd263a98cc70576) (w 0x32144268b611555 0x2eec360805d1eca 0x12b43a983070c8e 0x2aac1c98244874b)) (q (w 0x1cb467883a5109e 0x191c5dd86c100ba 0x1762568753060e 0x112434889bf0ce1) (w 0x375c0e94245899e 0x1a2c2318671068a 0x5f425982450d4e 0x1cb43a9894500ba)))) (q (q (q (w 0x12b418382e90302 0x1af421e405d8c8e 0x25141748bbb00ba 0x844738405d8ea6) (w 0x1720c0c011010a 0x1761a482bb1dfe 0x3d944788ef911c9 0x1dc21d2c75319e2)) (q (w 0x113a1eac0930ed6 0x19c40c08ccd091a 0xf547388291189a 0x9147a186a7056e) (w 0x2514678864705d2 0xf9468a86e50ea6 0x135448d87a88303 0x9141468770848b))) (q (q (w 0x1a8422486851ce2 0xe940c0c1810d52 0xd24174894500ba 0x1d4c15d8eff0c8e) (w 0xc1c0c0405d860e 0x1d4c4a282e90c8e 0x604552883e8303 0x33c441888330aee)) (q (w 0x6063a981a51eca 0xf9437f86c11a41 0x20cc765883f0dca 0x331c66288310a82) (w 0x1740c086470ea6 0x17615d81a51dfe 0x6061c186191549 0x17602e8c990071))))))))) (q (q (q (q (q (q (q (q (w 0x1c542d889b312ed 0xaee1b08be2848b 0x143a1a4c4811945 0xe962b487231ece) (w 0xf5637785b11b85 0x30721f2c4210895 0x1046a5891f091e 0x28e41aa40418636)) (q (w 0x30e2246c2770756 0x2e72259c103026e 0x15fc4ea468b9bba 0x33623b5c92f06ea) (w 0x249c24d804b0326 0x167469e89310b92 0x1dc60d8802102a6 0x2fbc0c685a1008d))) (q (q (w 0x1ea60d880f30aee 0x1fc62308e571e35 0x1fee03380590899 0x19c238bc7170ebd) (w 0x108c63f44918922 0xb8c0d6475f8c62 0x20360798a48835b 0x20a633083ef1b71)) (q (w 0xcc2417cb090071 0x112a422c05900ae 0x50409f868707d2 0x21de09f84648d0f) (w 0x136a447ca030071 0x17140f18d7f032a 0x1c2c2d189130e26 0x1c4e2bb8ea5050a)))) (q (q (q (w 0xf62305c60b1455 0xe2448c3ab0ea2 0xa0c18a48958132 0x3a32141c3730476) (w 0x2d5c334468b8d16 0x262a263c47d098e 0x148244bc6e11532 0x6c43b8814f0192)) (q (w 0x168c46f8899825a 0x4fc54d89129137 0x21fc488885d0fda 0x1bdc1c182fb191e) (w 0x2e4244ec09911b2 0x22741158897024a 0x6c42d1889b11b2 0x144244bc0990706))) (q (q (w 0x139429d8c2318de 0x19041f5489b8dc6 0x396371851101ca 0x1b1c27481431d85) (w 0x8744e141438dc6 0x50c7ec844516ba 0xc7c1908a6f01ca 0x1b8c17d8c6f14f2)) (q (w 0x3962b4857f1136 0x15c19689c30419 0x29bc11483311eb6 0x29e418f83211d1e) (w 0x50e00886e305f6 0x4b40d88f3f0ee1 0x213c072814301ba 0x225c42a884d1136))))) (q (q (q (q (w 0x17942b485770afe 0x3960a2872d0072 0x20e41da85a3149d 0x208c04c88310aee) (w 0x78c6bf40998072 0x24ac1bb836302fe 0x3b0a0a1c57f0e16 0x308c4018b51027e)) (q (w 0x1b8c2728c770a76 0x1bdc0d58a8d1062 0x2642d181431066 0x1cb401c83b51072) (w 0x12f41174099800e 0x7642ec8c3902ff 0x27fc20643638a86 0x150c1b18c890ff6))) (q (q (w 0x1bdc09e83371696 0x8046c1437785f6 0x109426485608ee3 0x2d2c2a1836306ee) (w 0xbec37b813d066e 0x944087816486c7 0x32247d64377834a 0xddc2e285911c7a)) (q (w 0x341c3b883630aee 0xc944838a6f0456 0x4f42a186fb1696 0x1fee39682fb0dee) (w 0x2540e68cdd1099 0x15fc4ab816702ca 0xddc2e285690aee 0x2643fd8cf90df6)))) (q (q (q (w 0x2e5244bc72d0072 0x734676838313fa 0x15dc2bf8957109a 0x18aa44dc0390ad2) (w 0x1c2c709825117ba 0x18ae0d2872d19f2 0x22764898ba31255 0x18ac087825105da)) (q (w 0x152444d85c5034a 0x1cb417d8cf9112e 0x18ae01c80990ff6 0x7ec1e8815b16fd) (w 0x87412d832914de 0xba43258f59012a 0x226e2bb8d52912f 0x4e46718bf9003a))) (q (q (w 0x18642e248a1826a 0x33e417d8d071147 0x3e7435249118e5a 0x3374655849109ce) (w 0x12463ff82d904de 0x2a940c0856919b9 0xca45a484908303 0x4d409c82fb065e)) (q (w 0x9bc587833314de 0xf2c3ff83c71c56 0xd5c1c083cf0302 0xbec0d281cd1222) (w 0x9be09a81390ff6 0xcbe1c18b73109d 0x9446d686190e51 0xd5c1c1832f0302)))))) (q (q (q (q (q (w 0x6063968cf90e16 0x24441e882ed04a1 0x22846c182011d1e 0x293a100c2fb1a0e) (w 0x113c20785250c12 0x8bc267808d0c62 0x9c42c48ceb041a 0x62c0bd855f04da)) (q (w 0x1ae418d85690e92 0x248c08788570082 0x341c100817d19da 0x33e444b826f0302) (w 0x18ac0928139026a 0xed407280990ff6 0x106396803905f6 0x176204cc64b1369))) (q (q (w 0x160c53840e582fe 0xba43258cb882f7 0x6062b4832c82ff 0xf4c4a78c6b1a6d) (w 0x56c3ef88a28317 0x21da100c1a502ae 0x19c405d84670112 0x1a9c352863d052e)) (q (w 0x158c10081d309aa 0x2d0454985910d9a 0x1d4443a8a0316b2 0xe04747838305f6) (w 0x8a410e837b18c6 0x22653782b7056a 0x1fdc3d786670f29 0x180430284a50cf6)))) (q (q (q (w 0x1ca45f286ab0e1a 0x216c481857f0e56 0x22448488d51e56 0x3a3c14d8b1d043a) (w 0xd5c17d821314de 0x23c2044c3810706 0x33ac2bf86f71aa6 0xe040448b1f10b6)) (q (w 0x23c2044c2fb0706 0x270400982019c22 0xccc53b8a5b0dee 0x9be17d833115c6) (w 0x296c4e08e110025 0x307a14dc2fb14ee 0x239215ac22b0f62 0xad414d80790dc6))) (q (q (w 0x2574647888c8537 0x4f45bd883f1646 0x9bc115829b11e2 0x23c403c80128537) (w 0xbec19b89bd1d82 0x9be13782b50536 0x15dc1bb8a9f1911 0x150c1b186fb01ca)) (q (w 0x2234647883f1a0e 0xca411583a905f6 0x26e45f740e58a32 0x20fc2c788e50362) (w 0x26448186bf0dc6 0xbec32582b119de 0x323c3b8883e8133 0x146404c888d01ca))))) (q (q (q (q (w 0xcac1948e8f0426 0x39ca04cc22b11f6 0x3caa072c8e50026 0xa6e30e8f2f0d16) (w 0xa6c75980d9183d 0x5fc446429b856a 0x29dc59186e1191e 0xc9409e8b7b107e)) (q (w 0x1e447886f70132 0xbec13780e50536 0x62c58f40998112 0x2641d587511fbe) (w 0xe417d80410112 0x22667c8bd88083 0x120450840999066 0x15d457e8c2b1e02))) (q (q (w 0x239c70e8833102e 0x3d5c41b40e59102 0x30f20bfc827106a 0x9be4358e690902) (w 0xbb426a81cf1791 0x214c40d88010537 0x79c2b9886a8563 0x1fac14d8818856b)) (q (w 0x1c415882b510a2 0x355214dc0e10c1e 0x1794158c53b0ad2 0x223442187e910fe) (w 0x53c0a983390536 0xa6e0d88f271a9e 0x1f0c1fa87131961 0xe841cf87990aea)))) (q (q (q (w 0x7c33186651226 0x200c0bf870b0b46 0x20d441f8827106e 0x50409f829b000e) (w 0xa6e28c8609024a 0x1dec389802b01f9 0x265c18885750192 0xe841cf86b70f32)) (q (w 0x168c33289e71226 0x5fc38581e70b9e 0x20d441f8827106e 0x2bf415a40c9800e) (w 0xe9215ac0e103ce 0xad446e85e50a76 0xade4cb8e4101ba 0x14ec29b8c230fd5))) (q (q (w 0x1dac15b885111b6 0x240c15a8e40856f 0x23ea15ac2b711f6 0x75c720830f0e26) (w 0x2be215ac2b501e6 0x322c15bc5d71bd6 0x168c2e7857b0ada 0x21ec44288830bca)) (q (w 0x32479382b5111a 0xbc436086d50606 0x31d215ac5190c12 0x18244a880270e16) (w 0x79c11f80771436 0x309c5ff432b9e4e 0xcac4818951004e 0x79c50d823f00ee))))))) (q (q (q (q (q (q (w 0x8fa195cf270c12 0x300c57c807703c2 0x15ec2b68c8b0bae 0x17942d189830b3e) (w 0x230447d88f30e16 0xcae79386090656 0x1df42bd856d056d 0x220c2f285a30b9e)) (q (w 0xcac446887b110a 0x12c20c42b79e4e 0x1e6411f858f0f9a 0x244c20983a10cea) (w 0x168c33286b505e6 0x5fc064870b03ce 0x20d441f8827106e 0xad419d8213056e))) (q (q (w 0x1041da8f270536 0x32628c86090dee 0x3d3a0bfc57b0495 0x92e3b2839b1c62) (w 0x4a14dc6950879 0x325415ac5ef05de 0x18a42e880d90072 0x13bc00d42b78db2)) (q (w 0xcac20183e68657 0xadc336866b04ee 0x19fc5c286d90dce 0x3ae431485d10062) (w 0xcea15bc0d90072 0x8b434680651c5e 0x71c1b486e7056e 0x330215bc0d90072)))) (q (q (q (w 0x13c33080130e16 0x174464a82b71a2e 0x13e06c80391d72 0xc0413b866d0569) (w 0x17445c28c95009e 0xe475c86d90c52 0xbbc41f404f81b2 0xade01c854b056b)) (q (w 0xadc195cc831061 0x1a3c7758a50856f 0x174431480310cba 0xcbe06c803906d2) (w 0xada19cc2ef11e1 0x174464a804f065e 0x13e3148dcf01b2 0x22aa15bc689058d))) (q (q (w 0x12b445b8c070632 0x17440188673192a 0x3302027c04f0c52 0xda418682c78d5e) (w 0x212c06e83a4865f 0x1e7a1b1c1e7172e 0xb1c187437786da 0xe442b48234858f)) (q (w 0xf1e1d88b1c8723 0x2c721e7c37f063d 0x323c01c43a98752 0x79c1d28b968827) (w 0x10f60d28d10874b 0x1852233c13d0a45 0x236214dc2250536 0x22aa240c8e50632))))) (q (q (q (q (w 0x124675c80f3165a 0xc6441944818902 0xe402e8481107e 0xc43398c9516e2) (w 0x153431786db0d7a 0x330a240c62f0e0e 0x120668784810c5e 0x1a4c3fa83fd0c69)) (q (w 0xc42168d59178a 0x18bc37386d109d6 0x108c57384810ea6 0x1a4c2ab40318a82) (w 0xc461187f518fe 0x18bc2a0842315ce 0x22a2018c4810ea6 0xc445583fd88d2))) (q (q (w 0x1b9c4f684810ea6 0x184445544a58c5e 0x18bc2a680310aae 0x12043a984a51056) (w 0x129675c84128063 0x25a447083ed0535 0x1b9c36e82fb0c6e 0x89457584810c5e)) (q (w 0x13be17780308537 0xbec4f08b3b18dd 0x1d3467c8cac8a47 0x2e922abc4810062) (w 0x3bba2b1c84d0232 0x158c1e745738aee 0x213417d8b6f163a 0x15cc46c859b1622)))) (q (q (q (w 0x1d3441283410aae 0xe2018c0310902 0xc6018834189de 0xc601886dd0681) (w 0xd064a5875f0d0d 0x129401c829b1119 0xc445b804f1d72 0x146424087530e9a)) (q (w 0x18bc3738ab6809f 0x299401c8eb911ca 0xc445b86e70c5e 0xa6e24087530e9a) (w 0x320c1e7ce2511e1 0xa6c41f85e308ce 0x1d4c3a68031116e 0x119e2a6829b8902))) (q (q (w 0x1d3401883130535 0x33e45f7429b8902 0x20fc0e3829b009e 0x1d3401888b708ce) (w 0x12d2018c4810ea6 0x42c191404f8aa2 0x164c7a9429b85fe 0x139429e850c8627)) (q (w 0x2f4420344678db6 0x139c0634407802a 0x12065058cc0818f 0x2e6c252c35714e5) (w 0x190425544b58aee 0x21e2255c841023e 0xdbc42744ef9cbe 0x15b439445579156)))))) (q (q (q (q (q (w 0x162600c8f968ae7 0x1c9a2f1ceb911b1 0x21e2308c3731d5a 0x10047714629835e) (w 0xe0e1c180388c57 0x18be10183810639 0x34343638e3f02d5 0xffc6b38b81130e)) (q (w 0x1b3438a87de8c6b 0x19063848a468c6f 0x36ca32ec1111395 0x2582333c1cf05da) (w 0xe2338c5870a76 0x2e1c6af467f9fb2 0x73473181110e62 0x221c44c4687904e))) (q (q (w 0x15dc43f86870d13 0x16742b4857f1086 0x19c41ea82468d17 0x35543f4813f15ce) (w 0x1a36272853b1846 0x210c43f868b1102 0x1a2e2b4857f0aee 0x135c725869d104d)) (q (w 0x1a3e5ac80390756 0x308c2a187a9104d 0x2d6401c88870d1e 0x1a4e18189808d1f) (w 0x1a3443f868f0fd2 0x50409f87e88d1f 0x104445468f8d1e 0x221c3d4469580ba)))) (q (q (q (w 0x4f42a182cc8d3b 0x1a74166c827039a 0x1a3443f868f0d2a 0x26046e58d088d1b) (w 0x209c16681cd027a 0x1a3e34e8694859b 0x161c2c289251c01 0x21fc34ec4e50a76)) (q (w 0xb3634682cd0d1e 0x3b6a346ca8d10fd 0x36644c08d8d16ee 0x1394378813d0a7e) (w 0x14a442087e88d1f 0xe45c88fdf027e 0x139434788270ed6 0x1a362c8868d0756))) (q (q (w 0xbdc413876b111d 0xe2346c8430d1a 0x1a3c413876b17e6 0x210c0d5868d0b16) (w 0xe40d58bf28b17 0x3802346c8430ed6 0x209c17b85b10b66 0x1a2c166858b0d1a)) (q (w 0xbde2c88ac0859b 0xdd42c5ca770071 0x26043948b8706ae 0x310c35d86cf0e12) (w 0x146c345882705ee 0xbde16688810d16 0x584639830319a1 0x275c346c1cd1302))))) (q (q (q (q (w 0x37434a8ef9104e 0xbdc4218881165a 0x21c705468f859a 0x16742e281b51016) (w 0x734088868d170e 0x210c440868b104e 0x1a3c43f82cd05ee 0x1aec3668512810f)) (q (w 0x220428d808685ef 0x21e446868b059a 0x1c4c495402f805e 0x21c43d82cd8aee) (w 0x1a2e48980868a27 0x21fc2b4868719c1 0x444048816a8d0f 0x6ac0da88431016))) (q (q (w 0x51434385c5034a 0x21c2d1887f0a92 0x322289c51302d7 0x27d444085f910be) (w 0xe8444c856d1916 0xbc43f868b0726 0x168c0d885e5124e 0x21ec24c8513104e)) (q (w 0x174445872d110e 0x18c41a0402f810e 0x260c1c984c10192 0x1cb4343868b028a) (w 0x21c2d1805d1116 0x15a40ed853b09ca 0x4ec3f440c990fe 0x3dd21a0c7a7097a)))) (q (q (q (w 0x308c5c386c31a4a 0x398c1a085d30dee 0x139404385a3104e 0x179443f81db0a76) (w 0x1d8a1a0c0c9010e 0xd042f288271bda 0x1cb4272853b0192 0xbe43f8087005e)) (q (w 0x220444c816b104d 0x21c2d18887005e 0x362c26d896e805f 0x78c14283a1032a) (w 0x244c39485c50b82 0x175c2bb870b1d4a 0x18c46d440c98b46 0x21ec064802e82d7))) (q (q (w 0x36f2017c087110e 0x168c13e4195883a 0xa1649a8c6c84fb 0x22621a0c11b1b39) (w 0xf8c43144db8b3a 0x3c9c2b7887f031a 0xb42289c88710f6 0x1d844b787a1098a)) (q (w 0x16842cb85130ace 0x221c26d888110f6 0x144e0d788850ede 0x159e2a483ff1ae1) (w 0xda4343c11d0071 0x1dd2345c87909de 0x2232346c74d0a82 0x17443c868d1562)))))))) (q (q (q (q (q (q (w 0xefc1c98b6e8d1f 0x259c08e8d1b1e1a 0x13cc02e88790d16 0x151c4e5411d8072) (w 0x1f6468a888c8d2b 0xc7c56f83571a02 0x1b6c37582fb13c2 0x21e40a2811d0072)) (q (w 0x3a6a361c68f00ba 0x143c2c38ac50ae2 0x29e43638a6519ea 0x3b6c6ba8d071bbe) (w 0xc436188270a96 0x47401c86db00ba 0x15fc0758a40823b 0x210c7b486948ae3))) (q (q (w 0x21e41b481c70ae2 0x15fc520457180ba 0x1f1236cc3690d87 0x34f431d888d0e9a) (w 0x161c28784051106 0x21ec36c88430222 0x21e4018888508ee 0x15c4413854b00ba)) (q (w 0x152e4e98878880b 0x18ee2bf857180ba 0x37431d86951085 0x4740db8881080a) (w 0x476347805d10f2 0x101643f85770ae1 0x4763478881023a 0x29022b8c10f0071)))) (q (q (q (w 0x374596469586d2 0x44436c88428dcf 0x21e4373887f12ce 0x223236cc0dd00ba) (w 0x35bc70085b105de 0x13945bb8d870276 0x210a373c87f12ce 0x1bee02e887916a6)) (q (w 0xf5470085b30855 0x1fa409d86fb111a 0xe4089810f0206 0x151437385770d2a) (w 0x21e436c88810dd2 0x43e06e811d00ba 0x15dc3468a691119 0x21e2215c05d10f2))) (q (q (w 0x1a2e02e868b0fb2 0x209c3458e471119 0x10ae087842b10fe 0x3744408e5310f1) (w 0x135c130468b80ba 0x2bd475885910a72 0xbec4de8b4b045e 0x1ba443c80dd0062)) (q (w 0x21fc2bb8a670d16 0x14f4092882700ba 0x43c413868b0856 0x21e40e380dd029e) (w 0x43e087882700ba 0x10ae3a686dd1ad1 0x391a17fc2ff0071 0x15a432a468b8a8e))))) (q (q (q (q (w 0x340232ac05d10f2 0x12ac71687030bd2 0x144436a86c70a1e 0x12ae2a380390db6) (w 0x1d9c0228d550fd1 0x3bc2bd884308c2 0x53c2e280e101d6 0x21ec0e3812d1a7a)) (q (w 0x17443c8591110e 0x337c3f446d98932 0x3c7c18746e7803e 0xefc1e2829f1e96) (w 0x21e4443887b0df7 0x15b42e2471380ba 0x21e41b487130e93 0x1644493859100ba))) (q (q (w 0x1e0437380fc8e27 0x30c49384610c76 0x21ec29087490e26 0x1b1c2798591110e) (w 0x1b6441384990daa 0x1b6c28884d709d2 0x139c70081b71102 0x195425585470a22)) (q (w 0x47402e88790db6 0x2204202868f021e 0x10ac44640c38d1e 0x17443c8039140e) (w 0x3894345887e81fb 0x17443c82ef111a 0x1ad430840fd81fa 0x220406180fc823b)))) (q (q (q (w 0x2cf2061c10f0d1e 0x4940c240fd8d76 0x330413d8e16821f 0x9ee1b2835f078a) (w 0xe21afca83029d 0x7d401c4387870e 0xc7618e803883eb 0xe2190c3210071)) (q (w 0xc7c01c4325864a 0xdee1bd8038863f 0xe21c0c3810071 0xc8c01c4117822e) (w 0xc6e18d80388647 0xe2090c3070241 0x41c01c41198232 0x40e0818038820f))) (q (q (w 0xe2085c10b0071 0x47c01c41138226 0x101636e8038823f 0xe2215c6e30071) (w 0x7ec01c44ab8dc2 0xbee17d803883f7 0xe217ec2fd0071 0x80c01c41fd83fa)) (q (w 0x81e10380388407 0x83a104c3070411 0xc1c108420f860e 0xe2e183838a8423) (w 0xe218bc3170071 0xdfc01c461194b6 0x18ee506803886ff 0xe232acb710071)))))) (q (q (q (q (q (w 0x2d6401c468f94ca 0x1b7659580388db3 0xe2370cb350071 0x2b1401c46e394f2) (w 0x1c4e57b80388dcf 0xe23afc7bd0071 0x2c1401c47719696 0x1e065a280388ef7)) (q (w 0xe23d7cb2f0071 0xc1c1c747b19666 0x1ef64638038871f 0xe23eccb910071) (w 0x262c01c47f797ee 0x209649680388ff7 0xe2420c8730071 0x2dbc01c485f98de))) (q (q (w 0x21d6669803890e7 0xe23dcc7b90071 0x352c01c48779b42 0x22666d18038912f) (w 0xe2450cbbd0071 0x1f5401c48c79a72 0x7660ec80388fab 0xe2479cd6d0071)) (q (w 0x381401c47698ed2 0x245e1838d609223 0xe248fcc770071 0x355c01c49239bb2) (w 0xae615c8038925b 0xe22ddc5bb0071 0x314c01c486790ce 0x9261248038925f)))) (q (q (q (w 0xe249acc910071 0xc1c610493d985a 0x252e6738038928b 0xe24abcd1f0071) (w 0x38ac01c495b9d82 0x215e42b803892bb 0xe247fc8ff0071 0x3b1c01c495f9d86)) (q (w 0x259e751803892c3 0xe21e0c3c10071 0x3a3401c496d9d22 0x25e64bc80389317) (w 0xe24d9ced30071 0x3c2401c49b59a46 0x26fe68380389373 0xe24e0cb0f0071))) (q (q (w 0xc1c7b6454f8a9e 0x156e2ad803893ab 0xe24ebcfd70071 0x3e0c01c49e79782) (w 0x2a6054803893fb 0xe24bac9750071 0x340c01c4a039fbe 0x36606c80389417)) (q (w 0xe2115c22b0071 0xc1c5a749e193c2 0x28465a88038941b 0xe200bc307002d) (w 0xc1c2be49bd937a 0x284e71680388afb 0xe250ace0d0071 0x1d5c01c42d985b2))))) (q (q (q (q (w 0x196632c80388eaf 0xe250eca270071 0x3f8401c42218442 0x148e2918038943f) (w 0xe214dc29b0071 0x12cc01c45638ac6 0x1ed63da80388967 0xe2380c7010071)) (q (w 0x18bc01c44b5896a 0xe631a80388c5f 0x2372183c3070acd 0x287a2b3c8e30062) (w 0x18d60b281690106 0xc52510c35714e1 0x23c24d5c0f91356 0xd5c1914a279256))) (q (q (w 0x28d64d7896e9467 0x17ca51cc55f02f1 0xd741bb47b18f62 0x2f4420e865686ef) (w 0x139429d8d550a6e 0x156424388cc8a6f 0x29166aa8f488caf 0x291e272853b1249)) (q (w 0x3462527c5d91005 0x1c2c2d44a57990e 0x296e13f8c368b53 0x1bbc38a85b10e81) (w 0x8f413f823a8e83 0x14ba52fc1e106e6 0x1f5a530c435088a 0x3bc0a3875d124e)))) (q (q (q (w 0x299606c8412828f 0x1fea23ac2fb08e9 0x18f42f64a678956 0x338a537c3fb0cd6) (w 0xa441044a77961a 0x19a6241866894f3 0x2a1e1b487291982 0xe2548cc4f12dd)) (q (w 0x1b7c31b88770c06 0xe0c1c68249022e 0x34c201cc5490a56 0x246c13b838d8ea2) (w 0xc6c18f820305fa 0xe608b86df0072 0x180e08b86df0ff5 0xd5c01c857f144d))) (q (w 0x22ac3018383109e 0x180e31e887c8073 0xce231bcabb11b1 0x264c326868f173e) (w 0xce647786eb1156 0xce4326c05d11dd 0x21f667c8b108673 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,141574580498314734954767695205386313449491),(2,15089819494550180372486),(3,548888),(5,140200685936800),(6,391859900382445593),(7,1121517267924459668),(9,139649050722388),(10,119860593524869),(11,702645114753835061),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(16,17593863946245),(18,468412297619251205),(19,57181383041069),(22,405366851846545437),(23,12953387048),(24,2040039),(28,69218899338751906981347380),(29,119687567144357779625836585),(32,12953002036),(33,59243416400319521383055493),(35,262471096758649569834780794900),(36,36573806527539157284364295),(38,6107619413),(39,28714866205196255150473245),(40,38387305941924748576047180),(45,1044953874766004359),(46,2040001),(52,127008962699430),(60,6980034645),(67,106114147401768),(68,139652338778137),(76,1144031963297579094),(77,59379802447925),(82,8707854109071897763973),(84,972894630654926900),(87,9002984002601855688837),(89,74961592143371466978656376),(90,9408947493957323702462),(92,62871743399174749788635270),(97,16711483432),(99,9002997515050206601364),(100,69826102599746),(101,9445804952206936744081),(103,102265387180181),(104,4990076945549871644891738849583251),(107,1031441425945141393),(108,15504023604),(109,17613995112394178078243426199903928345),(114,4624919278749887882005991018643509),(115,50583239565331),(123,9371648620261259255829),(125,9076829514695391387798),(126,1130533264211607716),(129,84122639949876),(131,86321663205428),(133,117107988783156),(135,83019436843059),(137,84122639835188),(139,117108257234996),(140,86321663090740),(142,67075779764269),(143,117107988668468),(144,5756068780064155664437),(145,1513260057431900176),(161,314468809981086112810663313437),(163,144295343829038384193987801877995967365126),(164,896314743211597958),(165,184665178586120209),(168,1044961019443880069),(181,130857387614374),(183,32039928803539492259758105),(185,986374640124461203),(186,986394433817002141),(187,2150145887743429896153079233118233),(189,46733270949908),(191,38387490413870733156892716),(192,1031441426750275677),(194,51682885394454),(197,77380661164113053357498502),(198,5704884256),(201,3911173663871906447385),(202,7969961827575019020423),(204,69823350923296),(207,423372451980943379),(211,139652338720797),(214,1153049061714567341),(217,17614380569792371797104262987611906080),(220,140203236565207),(221,9076770979995400216723),(223,8191322728968857239697),(225,292766964148019217),(235,5704802357),(236,689132665597231156),(237,125908847091925),(238,125908376821907),(241,8188051533),(246,2150185501824687082370019671310342),(247,414364154623983636),(248,10773348923201055662084),(249,10773348927599370608644),(250,95119098552372),(253,92919806599220),(254,125905424130100),(256,1144031963297857621),(257,125905692565556),(259,125905155432500),(260,774711505958502453),(261,14832754844),(263,1026913085091250229),(264,1026915284114505781),(268,32038674249289998237229062),(269,727940178934465571109608914953),(271,1044931332159897735),(272,1121502422839328820),(277,125907034955828),(281,36574064813484140019458089),(282,454914143926263849),(283,140204176105638),(284,463926292258299936),(285,8523710524),(290,77077138554231571340304516),(291,119861197504711),(292,959372834844647476),(293,21103644531931258745191346492688875524),(294,136905574121625),(296,10470162465),(304,5704925204),(305,14905446628855839596585),(308,1806001728584532012),(311,802221719300356454291347898377),(313,120897083408414749952999442),(314,3837314625581896466439),(315,12483674284),(317,35737685041184),(318,69826102444097),(320,4685950427963263787033),(321,69822545502228),(322,122106193731489567728959520),(325,17114652865),(331,15906668685),(332,72241914774010535626440844),(333,9002970478055991173172),(336,1148555359436914878),(342,972895727750684807),(343,12819341489),(344,968391028410196061),(346,1143997872598327320),(347,631423173070870140202614669484),(348,990910129816936500),(349,6174498869),(355,486424497910882324),(358,8523522114),(364,9076829513043640238132),(366,12483698833),(375,8523358261),(379,1130522268021588116),(380,65289632094028340084744325),(381,1466420),(382,12550823988),(383,12013690932),(386,7748474768760792842387),(387,70126147137343278393008181),(393,6107619350),(395,103914923008052),(396,8523726935),(397,103365100077108),(398,1098981675118133300),(399,1098981675118002228),(400,1098976176620339252),(401,9002857882567748780084),(402,135252682129460),(403,9076798001593164652711),(405,136903425425432),(406,1031445275242807444),(407,59377990410276),(408,12752044182),(412,963863239258472534),(414,38386789261939053112442908),(415,468396903785209861),(416,7859069666459330330664),(417,4665501443627138729097132665536646),(418,9445877007603427811493),(419,140200685862964),(420,490947339595644932),(421,633902377695435813989628772497),(423,138001394286764),(425,954868684588482621),(428,122105418783588687511167017),(429,2150098845719558013830939430526982),(431,864776892040003604),(433,534854476256143907571915726889),(437,8523538479),(440,3837377684772436910085),(443,1842030526073380910),(444,51682348367887),(445,106115557187636),(446,110016271425549869557055508),(447,103915527053364),(448,106115557072948),(449,106115556941876),(451,103915459944500),(452,14457058349899221552708891417581240324),(453,105565801119797),(454,1148524020603781295),(455,103915594154037),(456,65289853040595266313822249),(461,571992889958408224),(466,4381527881579736674460804709785641),(467,14965973057),(468,127006546477231),(477,614061785242566088755213836320),(478,67074571878445),(480,5608481308422950846488),(483,140203236147375),(486,69824827506767),(487,1144031961552691265),(490,1148538315999994006),(494,80273342496835),(497,2150158271677774314969489882955825),(498,8560262142083846406279),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(504,6778691661),(505,7121298993149788815517),(506,1459212463857246212),(507,67076987781165),(510,954868679957807129),(514,16712114228),(515,65894427121817113412665477),(516,127005539639431),(517,65287897924442826694860933),(518,1026937276964839556),(521,1026867997530464281),(522,69825163092048),(524,1468220762757849094),(525,2150098844208105591414070947512326),(532,9408884439714182652111),(533,16443416628),(534,1044962122311327879),(535,1035945575865442438),(536,73752592523266994566897812),(537,14647097636781151133702),(538,1062975419496824969),(540,13540410107939457957927),(541,468430990793383983),(542,10805239888),(543,554003234286264358),(544,5839167556),(545,1031448573777354885),(556,15906349183),(560,15053020595190753755202),(562,112709740839044),(563,1121517267924459716),(564,5839167513),(565,113809252466820),(567,27808614616386797918715936),(568,120406322233476),(569,3689691127350883926025),(570,69521204589670399953018932),(575,8187912261),(576,3984965149812209393700),(578,9003056068993060839629),(582,77076142290419659933319322),(584,963875879078240281),(586,633899657538392573541952520345),(587,9445602264933595324561),(593,1153058410315161816),(594,12684271684),(595,38387453479846891496267846),(597,16443547700),(598,16711983297),(601,968366838886064180),(602,468429892288544820),(605,140752857964720),(606,127008022667411),(610,5167644689),(611,4021840612566875078672),(621,7114252313),(622,869299194304921745),(625,108312969494662),(631,864783497901350952),(632,382843355748802585),(635,5704917069),(637,70126146529278156947759125),(640,77076142299432356880294033),(644,91269532475486),(647,990910679573102740),(649,313087694357271101164160956334890423746585),(651,4685932398172464201781),(653,6174728217),(654,1040450275608535175),(657,609140252326758721967651979292),(661,106115557081140),(664,999917878962077846),(667,999917329071710341),(677,864783493606596648),(679,64986994585562434018975796),(680,6376087612),(681,1153061707910340784),(682,16711852185),(683,963875883843239997),(685,65289853491007462296420404),(688,76775866316508948531298454),(689,7822090597270244720668),(691,116556286443604),(693,15053020596840490975298),(695,125908511531156),(696,86321931657268),(697,8188026940),(698,463926291520200745),(702,574473397090852727758504665141),(708,981900731069595794),(709,1098981675117879348),(711,544992186539229222),(719,69827176489039),(723,6107619353),(724,38387195144353520189653036),(726,140204444647639),(727,134155922612429),(731,17047478486),(733,1031417233669251124),(737,46733271146521),(745,15436906723),(747,8523595835),(748,7969961797884849471620),(750,490943490231140372),(753,7896161273952053141529),(754,8523579417),(757,2150158273189152981948456065581074),(760,1062977070777794724),(762,6308929565),(763,1071984270166614182),(765,4685945929314257789010),(769,8449590689238151659653),(771,262470492258846274375257702421),(772,876630),(773,1153061707843117216),(774,35738154770449),(775,22541666271249),(776,134153036398644),(780,14228357213),(781,5172623585254309380679531505172630),(788,864783490116493337),(789,574473699433001616000639090821),(790,9408956492909435781240),(791,9003042538399747907636),(794,65289890186313586208063540),(795,963886877013360705),(796,70126220906306277253628040),(797,136900204724276),(800,16846266460),(806,117660697165910),(807,801732003204415590),(810,140754200363060),(811,9150589484786903531640),(812,9187451432340546592820),(813,12885778485),(814,972894631258988697),(815,9408969986661927780404),(819,7674768878700193783944),(820,1639370194458222636),(824,968391031631618195),(828,13503588686185123004494),(829,1648386740299874350),(831,7859258839083149664308),(835,117108525670452),(836,756656420283547673),(837,17114800341),(838,17114800343),(839,1121531562716495924),(841,140200685781139),(842,50581897388052),(845,75263676010808986532610201),(846,77077175429704218657923112),(865,32988905840660),(876,140200685781044),(878,7969952822025031721012),(880,968391031027605556),(881,1098976177224319028),(883,73751559406502079957729332),(893,17614096554156082120668584334258864148),(894,140204444664021),(896,1153058410315055156),(898,9002984003701568995476),(899,140754200363224),(904,32989308690452),(905,74962403673974731160092724),(907,77380329289354562200109224),(908,628904371033766610350828535884),(909,139654822838458),(910,4021845122763840700453),(912,16712007893),(919,7969952812676565639318),(920,990909029164490905),(923,69826371108911),(924,141304090280127),(928,1153061708313092311),(931,1153061708313116862),(932,6308978720),(939,117108995465268),(940,8560320682272401825812),(941,14499438108649850052614),(942,1787965337157812228),(943,140199276494900),(944,1751958533056086060),(945,999917878962176153),(946,1823994134176776196),(947,1842008532686258180),(948,7748326147773932134452),(949,3557007385),(950,3252489),(951,4362559520),(952,135251675496500),(953,468429892825489444),(954,17181909208),(955,3318031),(957,73752444791660927054290996),(958,544996034964398118),(959,3318037),(960,1031422181135917108),(961,123615875086324776118198292),(962,3318043),(964,3219749),(965,3252517),(968,3252519),(970,1769972931565568044),(971,13745237663752),(972,1783483730447679532),(973,1153027619291373713),(974,1819512527466643500),(975,1842030525603495980),(978,6174416941),(979,127008023158934),(980,58279820959769),(981,14352044320389790793794),(982,67076987822125),(983,124807187562548),(984,73753035317174658703458356),(985,38387305941911552959955004),(986,1121515617180131380),(988,990910129816969268),(989,1436706559140151340),(990,73752887513523093794529332),(992,70126220901799928511389849),(993,3252549),(994,140754200207513),(995,3318085),(997,122060220809369),(998,3252551),(999,3318087),(1000,1153061709118496958),(1001,14942340130748496445506),(1002,1153058408234164276),(1003,14610298737421724516418),(1004,118210251898932),(1005,3318097),(1006,118207835963539),(1007,73752518749803148616106132),(1008,140202632290476),(1010,80273342496875),(1012,756685010740740136),(1013,1026900988382969956),(1014,954843394345042004),(1016,8276203598840850579724092932620305),(1018,864771401797632064),(1019,1098981674178478132),(1020,1143994578694602878),(1021,134153036267572),(1023,963850593599782998),(1024,1035908187637710950),(1025,684627416702812184),(1028,140203236540585),(1030,414377898519330841),(1032,140203236507863),(1033,657604719426961424),(1038,1040450275138650308),(1042,972894631594336308),(1044,1044961014946766885),(1046,1148555359436914881),(1047,140750441676852),(1053,7248240693),(1056,959364588843016244),(1058,12751806599),(1061,3984965149811403989012),(1067,68916889154713392757547060),(1070,118209446748295),(1071,959348643239198748),(1072,14832099353),(1073,46734613422105),(1074,864775251229179968),(1075,135802303709236),(1076,1148544913472413846),(1077,544994935452770340),(1078,972895730300928153),(1079,140203236368577),(1080,9408956488511254487160),(1081,136901949448244),(1082,972865490710994996),(1083,1031445275242340404),(1086,139652339589247),(1092,32040297616812779986280454),(1095,140202632290356),(1096,140200685994144),(1097,3984965149812410720297),(1098,117110941655092),(1099,9002898420460879396916),(1100,968358592548855860),(1101,5839167517),(1102,7121235933955757949020),(1103,628933389016856900706113454096),(1104,959348643239321652),(1105,116558702297120),(1107,3837377668281373466665),(1113,127008962683053),(1117,140750441652377),(1119,2150098844208105591415721020260358),(1121,1031443076219535496),(1123,1031422181739896884),(1125,4362584117),(1126,1117012568181407864),(1127,108312164229252),(1129,1116972980930379896),(1131,1116976830361927800),(1136,127008022872199),(1142,1107991623152009366),(1145,604183655912778772712636186676),(1147,468400752277233669),(1151,140198873841716),(1155,1107991622883573910),(1157,140203236311206),(1159,56630687973455),(1160,959351393092788276),(1161,8523595838),(1162,51682885672982),(1163,70126147096801535897665589),(1164,468430992672694351),(1165,140200686117036),(1166,609136323133165828765366542398),(1167,118211795263540),(1168,38387896273771601955930159),(1169,125905423990836),(1170,1148536666665402575),(1171,6308864032),(1172,9408839395470833500310),(1173,8523579452),(1174,125905088446516),(1175,8117526774614909304884),(1176,5839044633),(1177,495453140528439366),(1178,7969961801733610037300),(1179,977386680309416000),(1180,119307280253012),(1181,119305065365528),(1182,959376132037197876),(1183,136905573990593),(1184,75566940564456010818404530),(1185,35737349365785),(1186,954848892909838389),(1187,977386682524008512),(1188,9003074083391570215081),(1189,117109330845748),(1190,8523143429417253658646),(1191,1153027620231151785),(1192,3959857188),(1193,999917878961684615),(1194,8523358268),(1195,9076834016644677566516),(1196,136902150955161),(1197,135802303840308),(1198,125904350126132),(1199,9372054009103271493684),(1200,1107991623890182196),(1201,9150287705672744869909),(1202,136905774579798),(1203,1031430428882436148),(1204,136905574121688),(1205,9150274193224595308596),(1206,127004935634996),(1207,262470492037476332793191841836),(1208,1148555358832640172),(1209,1153061707239014572),(1210,117110606028852),(1211,118210855846020),(1212,9408699758039968940084),(1213,1121523864993710215),(1214,57181383336013),(1215,140200484683926),(1216,140200686010518),(1217,8523481113),(1218,8191336272207493562518),(1219,116008745582729),(1220,105007722922016),(1221,125906699231284),(1222,69823350874141),(1223,468429892288651341),(1224,105015374389413),(1225,119307280253014),(1226,972894631258988691),(1227,454896551270432809),(1228,414377898989232148),(1229,1071984270166769830),(1230,9076897088481011245206),(1231,17114325164),(1232,1044941227764777096),(1233,47834460618772),(1234,8523571262),(1235,14161330326),(1236,140203236565190),(1237,46733271146501),(1238,136903425425472),(1239,57181383303245),(1240,1144045712428294318),(1241,783716505653289012),(1242,77078171616901607065583668),(1243,35738288988177),(1244,1044961022799028276),(1245,135252682358823),(1246,118208641286196),(1247,959370086669557812),(1248,9113718510236822872116),(1249,106114214838408),(1250,8187715613),(1251,8187772957),(1252,74357940935342691024519315),(1253,972894631258988692),(1254,7932807100959311429777),(1255,70125667413844441306439700),(1256,262470492258846274375257702404),(1257,6174728257),(1258,5756068781163868618805),(1259,8117540287063797563444),(1260,262474421489161483198283268100),(1261,7969714102104837128325),(1262,7822068051783042080809),(1263,1044961022799683748),(1264,9076897068137361604660),(1265,1044953874564677768),(1266,1044953875101622408),(1267,9408965511654300860468),(1268,572007736049934361),(1269,864776894657568821),(1270,136905708339413),(1271,468430991934496847),(1272,1148544913941127250),(1273,6308986945),(1274,274854729019115366590001463342),(1275,743151116342337574),(1276,125906095292585),(1277,69824827506758),(1278,8117526774614708133940),(1279,17047478477),(1280,4095636594410358423596),(1281,140200685658164),(1282,8523595841),(1283,8523538497),(1284,571992890025566240),(1285,8117553797861739757620),(1286,604180935829842289423585173557),(1287,67626274054214),(1288,959348643239198744),(1289,116009483796532),(1290,1107994920008982580),(1291,70126110225840184721842312),(1292,963855542610223238),(1293,3837377660034230853670),(1294,1121531562716307508),(1295,7895895596213285339188),(1296,103910023536660),(1297,1837513183423201296),(1298,9445602264932789231649),(1300,2150158271677700482956648545353745),(1301,140203303690433),(1302,1153052362330136752),(1303,69825162911797),(1304,140750441676957),(1305,9002812838873819226164),(1306,17614380564840006845011535748560961580),(1307,1153058409375523029),(1308,121508518396059),(1309,35737685065760),(1310,47830903496712),(1311,14026506272),(1312,50581561843732),(1313,83015275585544),(1314,614084758375580213839393767544),(1315,140202162692303),(1316,414377898519330836),(1317,9445804950009255690412),(1318,8523579424),(1319,7969961794035753451544),(1320,9187541525778134745284),(1321,69824827408435),(1322,16845873244),(1323,609131789255725618004038811783),(1324,6107603012),(1325,468429893160804397),(1326,468430992672546863),(1327,4685941398223551012902),(1328,4990057139416048119476405323202697),(1329,515041091276038775815627964552),(1330,1040378796412575769),(1331,125906699059252),(1332,8523579457),(1333,59379802611732),(1334,117108257243269),(1335,134155788370125),(1336,50583239622676),(1337,5704810556),(1338,382843355278901268),(1339,7969714102104837251158),(1340,1067445481737584693),(1341,32947139744644019507281964),(1342,71333560125763489279221905),(1343,8117414155484079988869),(1344,108307600261140),(1345,105563585519641),(1346,69825297104947),(1347,13429779179795036676140),(1348,968391028141424672),(1349,8523259933),(1350,51682751021085),(1351,6308470809),(1352,21103969149527676949783974749835460640),(1354,1044962118485401687),(1355,1126004373065261210),(1356,81915763957782),(1358,1035953266741813289),(1359,14966030368),(1360,70126147164368727669645445),(1361,136905640886422),(1362,69825163092000),(1363,17614096554156082120614525743688507400),(1364,74354472222288771794862100),(1366,8449599696438547423365),(1367,1040446),(1368,1040449),(1369,1144031964371345448),(1370,9224480056518695886995),(1372,9150242661430939549736),(1373,8523522113),(1374,382841706011574301),(1375,1148539965200146604),(1379,10773132750418941878293),(1380,6174728224),(1382,722988418740655753939327975428),(1383,69824693051421),(1385,1153052362061488304),(1386,13825794191),(1387,136905708437720),(1388,7969952794534355206277),(1389,4464575992129231691817),(1390,9150287688078209990676),(1391,117657945956485),(1392,66497856833787026402869393),(1394,9408884439711766380710),(1395,118761685827731),(1396,1117010915222388856),(1397,14429765779),(1398,106115557081245),(1399,1148515773058433174),(1400,164713781448911313975101715432678474448902),(1401,8523087901),(1404,314470321470415540720478142508),(1405,1148538315932745878),(1406,3837386660635610390535),(1407,140199679328406),(1408,1035943924047462534),(1409,968391028141875336),(1411,8449568166842706763911),(1414,972865490979594373),(1417,269902968788186869195566759980),(1418,972865490711134341),(1419,136904567349401),(1421,1783483730917580844),(1422,127006345150639),(1423,140200686010534),(1424,604179119931864728865178542116),(1426,1031445275242373267),(1427,8523538494),(1428,4058752127206894723113),(1430,5839167508),(1439,1144019871287713966),(1443,9445881521099733713007),(1449,69824693149725),(1450,13429680096205456506924),(1453,1148553160883183793),(1454,959375034069352613),(1457,9445881518900173586611),(1458,8523726910),(1459,140754602934444),(1460,1035913683047817277),(1461,32040223973969267557703684),(1462,140203236565158),(1465,770077),(1466,69823350931488),(1468,16711983257),(1469,1144032512986611838),(1471,8560262111843518054532),(1475,756688860172288040),(1477,972886384317628497),(1479,262470492037476332793661620249),(1481,2150145887743429963707073643675673),(1483,486445941139406884),(1484,1148555359906676908),(1488,2150190453584585897409895756611588),(1491,6174760992),(1492,140204444647656),(1493,69825095966752),(1494,6107602976),(1495,46731391868947),(1496,14831829024),(1498,207993875794555023565875363844),(1499,127008492937429),(1500,69825163091993),(1503,7969930302377627287687),(1505,1324083581899038729),(1506,981897982156210240),(1507,1148544913472233662),(1508,7674638256169058181253),(1509,14647097636780345917465),(1510,25390246427772384673071110),(1511,968383331761438748),(1512,995412629462950021),(1513,5704908832),(1515,69824693149749),(1517,876636),(1520,1349339381350536310497796526711815125044707332),(1522,6174498845),(1523,105016044560416),(1524,69827176046639),(1525,696387),(1527,6308929568),(1528,14965973024),(1530,81915763957768),(1532,954847243776589908),(1533,262468980990891291646330404880),(1534,51682885181459),(1535,32038895664264827462058000),(1536,1153061709118423233),(1537,32039854998555396720312336),(1539,16711983319),(1540,1108007568553975958),(1541,2150158270771006118244577152737324),(1542,981902380337037398),(1544,32038858743756181790359570),(1545,8523702366),(1546,69824827482144),(1547,468430990793400358),(1548,7895909108658213396501),(1549,105562780213273),(1553,118761685926023),(1554,6174548027),(1556,9076694405056497369223),(1559,468430992672677920),(1560,21103644601263457654040081686669410348),(1561,9408884439712974512304),(1562,544994935452770372),(1565,314468810276252043934337310764),(1566,1459212463857246217),(1567,262463238002884740209696759812),(1570,1099008066954502340),(1571,140203236540631),(1572,468430992873545735),(1573,1044943978355630216),(1574,1148553159809441964),(1575,69827176292384),(1576,1787965337627713540),(1578,1837515932202229766),(1579,122060220833945),(1580,1751958533525987372),(1581,136354073288824),(1582,14942434715137905098818),(1583,59929692446752),(1584,35738289086489),(1585,12953534641),(1586,67075914219597),(1587,1148554809748152533),(1588,6308495389),(1589,140203236270257),(1590,14905541226988472623148),(1596,1040453574142926998),(1597,70126110225840184721735812),(1598,8707894634869595381927),(1601,136903425990740),(1602,69824827531289),(1604,122060287959175),(1605,8523726942),(1606,9445881521099733713071),(1609,35738154827801),(1611,1107991623152033961),(1613,35737148137504),(1614,3837386693622905561120),(1615,10404369013426366930965),(1616,98531513050719486512644174),(1618,633895425855351596469057470488),(1619,50581091942429),(1622,6308765725),(1623,999917878961578119),(1624,8187977788),(1625,15905554492),(1626,1148538315999994054),(1629,1148553160413692102),(1630,5172623582532897584992720542728230),(1632,67077457584181),(1635,17181909205),(1636,51682751291421),(1638,1035950524204638342),(1643,257522056647699677509469937670),(1649,84122774044758),(1650,1040413),(1652,140204444549336),(1653,1107991623152009382),(1657,15906349148),(1659,972865490711117959),(1660,17047404639),(1661,1044942874816946247),(1662,85771571404816),(1663,139652338778144),(1666,6174728272),(1669,1031445275242807449),(1672,5839126560),(1673,5839126593),(1674,17114800357),(1676,9076770979996407218326),(1678,7969952820925654245509),(1684,69826371084375),(1686,534854177714488231954710855812),(1687,963856088473190432),(1689,139649251794984),(1690,572004986800775185),(1691,1035925232349929606),(1693,5839126553),(1694,6107619360),(1695,50581897322528),(1696,2576128491667288936085707345477676),(1697,29139474259987),(1698,972895727750684820),(1699,9003002018649834406021),(1700,9187469459386929922181),(1704,1153061707239112879),(1705,6174728221),(1706,990910679572783237),(1708,135255434215631),(1709,544991084745760809),(1710,8523538499),(1713,8523210791),(1714,1022438075987951764),(1715,1031443076219551892),(1717,1062977070777933988),(1719,9076770979996205965462),(1721,140204444647640),(1722,9002984002601856114836),(1723,1783476034336047136),(1724,633902378359595182179548192902),(1728,140200686092457),(1730,9003002018649833971859),(1731,9076798002144061571207),(1732,4362584112),(1733,8523489359),(1736,7969858218942449000512),(1737,292763116192899092),(1738,14314894102872073764880),(1739,1044953874698895496),(1740,140200685912214),(1743,35738289143833),(1746,968378385436033159),(1747,977398225181523992),(1749,1044931881915711623),(1751,617010742813704212),(1752,9187469458837173674137),(1754,1121515609998917656),(1755,9150292209824074612856),(1757,35738289143837),(1759,4362584124),(1760,1107983376009314367),(1761,9076798003793396162710),(1762,712771),(1763,1777731),(1765,118208238657671),(1766,118757994471559),(1768,125907236135081),(1769,968378385436033174),(1770,906210194384796718875747663942),(1779,136904768659609),(1781,572014334059495469),(1782,139652943814862),(1783,591805464962388550286618984615),(1784,127006345150630),(1785,1049456374747553926),(1787,69823350775825),(1788,1148545463832068262),(1789,105007723020317),(1790,88859885128367218314510342),(1791,127008962560169),(1792,981897982156013608),(1793,981897982155882520),(1795,8043753302521682133125),(1796,67076383744045),(1799,14942340133498080821314),(1800,1143997876692246613),(1801,720660063086346385),(1802,50581092057133),(1804,35735805804564),(1805,1071984270166507670),(1806,8412679160296561352741),(1807,1071984268623061157),(1808,19948751844240868136501252),(1809,6308929601),(1810,5839167553),(1811,136905574121687),(1812,69826371051582),(1815,105007723020320),(1816,14905446628856040955950),(1817,609131789255712095107709886614),(1818,14610298740171308892226),(1819,292749920375586836),(1820,4362584093),(1821,14966595676),(1822,122060287959187),(1824,454892702778335252),(1825,69824827367449),(1829,118211661512857),(1830,15369609380),(1831,8707908163811694452869),(1832,7969952794534623781000),(1833,47833118089236),(1836,9076874571032630280360),(1837,414377898989232157),(1838,5704687645),(1841,120960574496901),(1842,50581561843748),(1843,4021845122213212553269),(1844,468430992873914404),(1845,8412399899736201928725),(1846,139652339064894),(1850,21103644578973282912289126157457293337),(1851,65289927255444318319722641),(1852,35738289135648),(1855,144128933447737351),(1856,262474421489161483201370275844),(1857,12483698857),(1858,47832312815641),(1859,1108003717779865753),(1861,972865490711109768),(1863,12953575596),(1865,46734613127185),(1866,1144000075715551317),(1867,50582903791633),(1868,972895727750684808),(1869,9076834016644946051240),(1870,779210706197250184),(1874,8523710556),(1876,391859901187923993),(1877,15089819494548301324294),(1879,572024227247915055),(1882,35738289045529),(1884,46733606690841),(1886,7248502869),(1887,118210252030105),(1892,88519209574485),(1893,69824827531296),(1896,7121298999746992775313),(1898,262472003526792244403747471364),(1899,9150346260715983110264),(1900,15503843494),(1901,972894631259168916),(1902,77077581316609641717039261),(1903,1144050652847726657),(1904,9150287691928849522753),(1905,70126184012817578937352326),(1906,572013783364001814),(1907,1112516666678870180),(1908,12396576851988689985569),(1910,1107994921686679684),(1914,864774699862384664),(1916,47834460495897),(1917,8560226112736332939399),(1918,51683221176337),(1919,16711688345),(1920,22541666254865),(1922,47834460299289),(1923,46731190542358),(1925,1116976830026424440),(1926,85772108046369),(1928,8412471985919958523928),(1932,2576168108166656024956687278940204),(1934,391835709717291015),(1937,66498890031595290337804420),(1939,1035953269896061033),(1940,8486258962214796730392),(1942,15235268758),(1943,9371981942711529709673),(1946,8486529178192438960152),(1947,8412417925680926089244),(1948,124809201172684),(1950,9150233644879728287753),(1952,127008962683044),(1957,292763115857379348),(1962,25388475337673277540712452),(1966,6308470801),(1969,32038895664264827327799312),(1972,81919455002649),(1975,122601385541654),(1976,105563585773601),(1979,7674566190327676338225),(1980,702645114417455128),(1981,7969930297429825101969),(1982,8560248631284225745041),(1983,9445602264932789985425),(1984,1031441426750316692),(1986,140200483643415),(1987,238713322386694149),(1991,15089733919008555704326),(1994,8486529200182671515712),(1997,391842306787057683),(1998,14631444613),(2002,127008023134361),(2005,15053020596840021196866),(2006,74357129233564148096352388),(2007,963875880353570880),(2008,5838733341),(2012,17114800344),(2014,1121522215524745300),(2015,1144030859222327349),(2016,7822144653114787659792),(2018,963853893275656326),(2019,29139474292761),(2022,17114800281),(2024,2150170653798176453410861072367660),(2025,15905841244),(2034,7895967656007152246870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa513c95d19c5 0xbec0af815b0dc6 0x57e37284050e02 0x15dc0af83690469) (w 0x1f1468a88d911ce 0x23bc32688ab0e9a 0x213a0afc3391102 0x22ac0e683399516)) (q (w 0x1b960af88f105de 0x22aa32cc7b50cb1 0x23c467c8659140a 0x57e47786e502be) (w 0xbbc4788fcd11dd 0xda427d8a728dcb 0x205a27dc5770d2a 0x2de16082cf016e))) (q (q (w 0x264c31a887519c5 0x18d6372815f82be 0x1b6c0a28db5127d 0x23bc31a88ab11b2) (w 0x22aa0afc15f1cba 0x213c477863512b2 0x1bc4478415f82be 0x36fc1c9839d05b2)) (q (w 0xd5c3fd40398072 0x45c255803905b3 0x80c3af81a68073 0x44c4278ce30c22) (w 0x23642558a670ae2 0x213a31ac3570072 0x6940d481610ae2 0xe4c17d897e8353)))) (q (q (q (w 0x6a45ba83bf11e2 0x16ee2dd8fe50c6a 0x16ec09c8a1f1259 0x72c70945bb83fa) (w 0x289c30688170ae2 0x1b9631a85bb1102 0x205c03e8a1f1c25 0x16ec4408a270c1a)) (q (w 0x6a4717407d8c6a 0x2da0d4c05f0662 0x15e41e28183012e 0x37450f81a90382) (w 0x289c46c807d02c2 0xe431a85bb1102 0x69a03ec6e5109e 0x6941df839312fe))) (q (q (w 0xbec372884f00fa 0xe446c8635144e 0xe402088aa8073 0x79c334403982be) (w 0x1f612f89511076 0x16440d281cd1a5d 0xeac3a88bc70c16 0x18f470e8ca6812f)) (q (w 0x6b460640b78c96 0x2a7c6008b670e2a 0x15fc02080b70aa6 0x6940af87510796) (w 0x2de45581cd109e 0x2dc0c1c94f0e2d 0x1d441d586f1012e 0x2c24a40b79156))))) (q (q (q (q (w 0xeac3788097016e 0x213a005c8ab0ea2 0x1c5c04bcaed0ed6 0xeac3a8867d12ae) (w 0x183a05bc8330de2 0x130c2b68077154e 0x78c2e485c5102e 0xf5c42781a5092e)) (q (w 0x23ac4ab80970ed6 0x1bc41d58751117a 0x1644384828b1102 0x1d4405b87470e86) (w 0x2de41986f10756 0x25c24685650b69 0xc044ab8b670d06 0x318c63582e316b6))) (q (q (w 0x1bc41d58751016e 0x60446c40b79066 0x2fbc2e280dd01ca 0x188c40b81c51e02) (w 0x1e6a072c8331102 0x1644547884f0ea2 0x69c0728040834f 0x35442c882db1066)) (q (w 0x2dc34287430d9a 0x2de37883ab0ea2 0x2c05b828b11d1 0x2d8c64b40b79156) (w 0x36044b080970d0a 0x1d441d586f1016e 0x193400588331156 0x4447c0400b9156)))) (q (q (q (w 0x17142cc804e812f 0x13e44084ef1086 0x7744c385491185 0x396243858c816f) (w 0x16220d3c63d060d 0x2dc0d4c4870992 0x1b0a183c1dd09ce 0xc1c0d343cb86ea)) (q (w 0x12242578588834f 0x1b7c322894908a2 0x139c368854907fe 0x69c05b81dd130e) (w 0x69c0d48876834f 0x2de0ee84e7016e 0xfa20d3c4cb177d 0x6a622a844b0106))) (q (q (w 0x15a404b82510b95 0x6a426a8d0b0982 0x77436f80af0c7a 0x25e1ff8549016e) (w 0x2be427876b1065 0x2de4118e97100d 0x1dac0eecf790b95 0x130426a80b7012e)) (q (w 0x18f404b83ff0896 0x1bd44a040b78ad2 0x139c2ae8d670292 0x10bc7a085af0b1a) (w 0x2dc36f85190416 0x25c4308822816f 0x7141a58806860f 0x216c3a889cf034a)))))) (q (q (q (q (q (w 0x29044238357060e 0x25c1ff88230eb2 0x15bc06e85690c7a 0x5444ea80fa860f) (w 0x374431e80971d1e 0xf2a07dc2e907fe 0x6f44e7434b81ba 0x15bc1a58306890f)) (q (w 0x213c2438832860f 0xffc05b83071832 0x2de2b4863d012e 0x23c019857d1acd) (w 0x2a2c486430787fe 0x16bc217434b90b2 0x29bc2c6448788c6 0x5c5068d670da2))) (q (q (w 0x25c1ff86df016e 0x13a45508120816f 0x2dc286850f0da2 0x18f404b83ff0dbe) (w 0x2146cb8018816f 0x139c48b83eb14de 0x14345568d850da2 0x2dc31e83ff0dbe)) (q (w 0xfac2648b068913 0xffc2748589122e 0x13241f2448d8c7a 0x7144e743e58032) (w 0x200c22584d51026 0x359c06e810907d2 0xf942b48097091a 0x2dc24485870b0a)))) (q (q (q (w 0x180a24ac3ff0c7a 0x12242c28495060e 0x2de31e83ff016e 0x16241f289b908d5) (w 0x272c6b380c70da2 0x2a431e86df0d0e 0x275a063c3ff016e 0x2a423283eb0b1a)) (q (w 0xc1e06383ff016e 0xf961f284cf00b5 0x12264dc86d11049 0x12241ff83e5060d) (w 0x3bb2183c63d016e 0x18f424486c50da6 0x12561ff80b70152 0x13040ee825102a9))) (q (q (w 0x25c24a845100d6 0x15a46b380dd018e 0x16c26a84e713ae 0x2a4244830708e2) (w 0x12561ff863d016e 0x172c0d283db1505 0xc5c34c869703ba 0x135424a89df0bda)) (q (w 0x275c2b4805b0982 0xc1c27384711ace 0x2dc05480c70912 0x18f404b83ff0dbe) (w 0x2de0da880480b7 0x25c2e580c78362 0x135404b80c6860f 0xc5e6888832818f))))) (q (q (q (q (w 0x2082244cd3b0015 0x2acc78088170b36 0x3743ac85c90912 0x18f41ff84e7065a) (w 0xc1c06383170ad2 0x16c29d84c109aa 0x29e42f64317812e 0xc5c7ce8f3913be)) (q (w 0x133c31e83ff0dbe 0xfac33f43178992 0x133c7ce80190036 0x52c42144898992) (w 0x1a1c67e857f1046 0xc5c2448a0b01ba 0xffc1838569018e 0x31e26a84c1012e))) (q (q (w 0x31c02d84371bfd 0xc1e3968cf88297 0x6941ed8c1b1055 0x135426083070b92) (w 0x1c2c66086970d32 0x25c330823b06ae 0x31c0fe805b0a76 0x359406e8282860f)) (q (w 0x105418c858502fe 0x260c41988371046 0x17b479c8a8b12a2 0x18f404b86df060e) (w 0x132426784c10a76 0x16c6e3814b07fe 0x52e06381fd03be 0x602183c8b109b5)))) (q (q (q (w 0x1d640c0ce6501ba 0xc5218bc3ff06d2 0x360418341818302 0xc5c005818106ae) (w 0x77c02d853b0c7a 0x52c00980c703fa 0x27e419943db89e6 0x3342388063043e)) (q (w 0x18e378899f133a 0xcb42b4858503b9 0x1b7c1ed8e0300c6 0x1354260863d012e) (w 0x374422484c9099e 0x31c0ff805b07fe 0x18e279814b0026 0x96a0a5c99f0e85))) (q (q (w 0x18f403185f10d32 0x16c1ff80c70892 0x13a4273858880c7 0x133c264806303bb) (w 0x87e519872a80c7 0xf6e23580851df5 0x1a0c22784b71731 0xba43a884ba886f)) (q (w 0x6061b481808893 0x113c20789bb0c09 0x1b1472780351d1e 0xffc2f685cd0da6) (w 0xcea235c6df0c7a 0x1226227805900ae 0x17c2032c0651851 0x2d224ac66d0406))))))) (q (q (q (q (q (q (w 0x139c24640b58d8a 0x25c41c58a96891b 0x16142ac855f0fc2 0x17c21c5c99f0e2a) (w 0x6041b481df1966 0x14142b4863d07fe 0x112465244af80b6 0x25c396838b0ea2)) (q (w 0xba41ff8dd10c7a 0x17140d2889c8997 0xba4265883f0b36 0x25c41984af1056) (w 0x132e2b4805b0a76 0x139e02d853b0111 0x139c286c51b0015 0x132c2b4805b0a76))) (q (q (w 0x26c422744e7876a 0x1aa434f824f05ae 0x31f4199424f8eaa 0x300c0368ed48abf) (w 0x54c01085c5093a 0x2a0c1898d430b96 0x3ce423b8587015e 0x3cb435181250d06)) (q (w 0x93c4cf838b0abe 0x1b1436981df17b6 0x1b7c2f68c450be2 0x18c29d863d012e) (w 0x132c1ff8dd10ad2 0x16c2a384e71b8e 0x15a43848724849f 0x6060c08bc48abf)))) (q (q (q (w 0x6042c28369108d 0xc3418880eb07b6 0x1b7c55a86d705e2 0x14140ef855f0bce) (w 0x93c330866b03fe 0x16c03184cb09ce 0x4a0c0c3ff0c7a 0x13cc0c086f11d4a)) (q (w 0x60612786610ad2 0x2e642c88c1b0b89 0x3ce421b86830126 0x22436585690716) (w 0x6044ef85690a76 0x132c273824f0cd6 0x16c31e83ff1ba2 0x15a4286408980c6))) (q (q (w 0x60428d88f08303 0x14ec2b48ea50136 0x1d0c3418e028303 0x20fc1d587510716) (w 0x6042578ea51056 0x17c436586610cda 0xffc7738e4d13be 0x16c04b85690c7a)) (q (w 0x1a0c18c883e8303 0x3f4c41f424f8ce6 0x3ca441b87e108d6 0xd4227841f096e) (w 0x380c1278e1f0412 0xdd441185870b0a 0x20cc257882b1cca 0x18c29d863d07fe))))) (q (q (q (q (w 0x16c04b80890ad2 0x4c430818103be 0xcd2127c4f30302 0x12dc3a586cf15be) (w 0x1bc41c580150972 0x113c243824f133e 0x1b7c1048011006a 0x18c29d863d07fe)) (q (w 0x2240c0805b012e 0xf6e39d8e9a849f 0x3a6c1c98e290131 0x1b1436983db0026) (w 0x387c2f686a90ce6 0x9ac459866d050e 0xffc36f84f3049e 0x15a4031853b0c7a))) (q (q (w 0x2240c0805b012e 0x19cc67c8c8a8113 0x15a475286610d3e 0x93e1ab872a8133) (w 0x4c2f88cf30fed 0x1043aa85690132 0x151c29d86df09e6 0x22402d850b00c6)) (q (w 0x35da04cc3ff0c7a 0x180465082150f9a 0x8562e680b50ce6 0x8542f6864113cd) (w 0x172c2e2849d0b22 0x2c4748623038e 0x85606c88331102 0x248c24a899f13a6)))) (q (q (q (w 0x141404480990a16 0x18f402d853b0ad2 0x10de36f83ff012e 0x85421b83071055) (w 0x248c24a899f0082 0x141404480990a16 0x18f402d853b0ad2 0x22636f83ff012e)) (q (w 0x26666686830169 0xa1c70f83db0d51 0x19b42f685f10da6 0x1b7c1358dd11166) (w 0x1bc4031863d07fe 0x1960328488842b 0x21415f8061089d 0x82434282d7043a))) (q (q (w 0x1b4c18089df04ee 0x18c31e83ff00ca 0x18610a899f0de2 0x1bc436f899d0411) (w 0x1847e28215133e 0xafe04b805b0a76 0x323204cc099085d 0x3cb44ef43db8ea2)) (q (w 0x25c0308fc5057e 0x267c02d853b0c7a 0x2642274061842a 0x4401e803313be) (w 0x14ec31e83ff00c2 0x8544cf806300b6 0x1842e882b680c3 0x141c31e86df042a)))))) (q (q (q (q (q (w 0x1e5c409406180b6 0x31a441140999006 0xade5298310842b 0x85215fc0af081e) (w 0x35c035825102aa 0x2bc2cd82bf089e 0x37403180970212 0x4c0ef805b0a76)) (q (w 0x19b410484f300c2 0x277c01e83ff0bda 0x26210ac6df0c7a 0xfa422780d700d6) (w 0x3740318097042a 0xffc2f6866d0412 0x18f44ef803d0dbe 0xc5c4e188aa8133))) (q (q (w 0x214227840f056e 0x19b410480990446 0x17b40ef803d0026 0xffc36f84f313be) (w 0x141c06e80630c7a 0x26602d853b00c2 0x4243ff887d00c9 0x18c31e8097015e)) (q (w 0x4c01e86d30d8a 0x16c29d806109e6 0x3cb206bc09907fe 0x1cd40c28393024a) (w 0xc4435780d70b36 0x4c0ef809901ba 0x19206bc4f300c2 0x42439a83ed0726)))) (q (q (q (w 0x1b1406e83cb1046 0x18c31e870b0da6 0x20cc2cd83ff0132 0x18441f805b0a76) (w 0xf2c4114185812e 0x37404b81850236 0xa0c0bf8318830b 0x20ec42d88531d4a)) (q (w 0x46c057c0af0ed6 0x39b445b421581ba 0x2ba15bc3931d1e 0xadc03283ed0212) (w 0x371c0c282150eb2 0x35c2f886610cda 0x26436286d30ba2 0x25c1ff80dd00c2))) (q (q (w 0x18c02d853b0c7a 0x5fc594879e80c3 0x15b42bd837308c2 0x20ec752823b0c46) (w 0x27ec47588e91102 0x12e45cc80131b8e 0xd4227840f199a 0x19b424c8d590022)) (q (w 0x77424681ff0cc2 0x29bc36386cd09ae 0x359419689df0bda 0xffc36f84f300c2) (w 0x18c02d853b0c7a 0x19cc5b240618112 0x4c2db8055097e 0x10841c9899f089e))))) (q (q (q (q (w 0x13a40ee83eb00ca 0x277c53789b90d8e 0x1b7c2798d65065a 0x18f424a808900c6) (w 0x14ec03082fb07fe 0x39b4009405580b6 0x30c204cc393133e 0xdac2cd859f06da)) (q (w 0x155c42a8853108e 0x8ec2b6857f0af6 0x4c330870b1d4a 0x2be36286f10bda) (w 0xc94508812506bd 0x13cc04c80af00ca 0x18f424a80630dbe 0x14ec06c82fb07fe))) (q (q (w 0x371c02a868701ba 0x2be02d80610082 0xadc4898cad10b5 0x1941c9899f19f2) (w 0x2bc77389df07da 0x154343810b023e 0x18c030849505f6 0x16c29d863d07fe)) (q (w 0x267c736890c80ab 0x3b9c24a80650726 0x151c29d805507fe 0x18f44ef86d300b6) (w 0x234c127829a80c3 0x87a031c6d10cfe 0x1b4c36f8063023e 0x18433f85f10cc2)))) (q (q (q (w 0xffc02d854700aa 0x18631e89df0da2 0x52c4868d351275 0x13543488697103e) (w 0x17c436580610982 0x23bc2798ee713be 0x16c29d854700aa 0x1861ff863d092a)) (q (w 0xbec4ab822919d5 0x1840fe80c680c7 0x31e2cd8a8e815f 0x157442c89e7121a) (w 0x274c49b40d78b0a 0x141406b858d112a 0x23bc279893b0ad2 0x23ba06bc53b0a8e))) (q (q (w 0x151c02a853b13a6 0x267c76f414b80b6 0x13a44698065030b 0x2164343832d0d8e) (w 0x35c17d814b0afe 0x14ec47780af14de 0x125403082070a8e 0xffc31e805b00aa)) (q (w 0x2d6c35340d78dbe 0x243437887511cb2 0x22541158859018e 0x24ec31e80d7116a) (w 0xbec03081fd09e6 0x14ec02a88ef01b2 0x31e057805b0a8e 0x255c72c82db0d45)))))))) (q (q (q (q (q (q (q (w 0x35e17d80d90456 0x39641998d370d45 0xbec06c83ff00ca 0x2bc06386c50bce) (w 0x61431e806103fa 0x1b142f380d7126e 0x23bc27980af018e 0xffc31e84950a76)) (q (w 0x16c2a3806103fa 0x1674477406180aa 0x31e5dc890c815f 0x31a06bc18100c1) (w 0x195c60040c78ad2 0x17b435485530d96 0xffc36f866d050e 0x23bc06b80c70ea2))) (q (q (w 0x154279893b0a76 0x35e31e805b0a8e 0xbb40a5cf3d02a9 0x3ac22484bb1116) (w 0x1d4442c858d037a 0x1a0c54f87468303 0x6042c381b1119a 0x1d4406b891b0716)) (q (w 0x23bc279893b018e 0x1542b480610a76 0x2b22063c05b0a8e 0x15a40638937038e) (w 0x15447784f31276 0x31e02d853b0a8e 0xcb46b28a6f03b9 0x35e06383ff0dbe)))) (q (q (q (w 0x442218adf1601 0x1b1c5378d59091a 0x3da41968d6501ae 0x23bc04b83ff0dbe) (w 0x24ec0e380c70a76 0x13cc49b80610a8e 0x21620c0c05b00aa 0xf4c1ec81871f8e)) (q (w 0x12ec246832d1d1e 0x31c0ef84f31276 0x18402d854700aa 0xba40ff83ff1ba2) (w 0x2ae46d541858302 0x2164592823111a6 0x1d44486859b151e 0x24ec0ff82e9030a))) (q (q (w 0x60429d88ef09e6 0x151c02a863d018e 0x2c9c486418580b6 0x3a6a0c3c3930756) (w 0x17b436986c504d6 0x82445981870cda 0x1b7c1ff863d030a 0x14ec47780610302)) (q (w 0x61602d854700aa 0x333462689fb1219 0x13246ac844f081e 0x359406b86c709ae) (w 0xf41028035065a 0xffc0c081850022 0x151c02a88ef0c7a 0x35e063805b0a76))))) (q (q (q (q (w 0x1940a5c4d50295 0x13cc0d8893a80cb 0x37ba0c2c05b00aa 0x246c3a18aef0d0a) (w 0x15fc552890d0ea2 0x33608480cd10b2 0x113c48687511af1 0x4842bf8033154a)) (q (w 0x5e4778859002e 0x46c4698e8f00c9 0x37447780cd002e 0x246c3a140179116) (w 0x6140a5801680cb 0x3b9c29d84f31276 0x19b436986cb1e82 0x277c6b280dd0be2))) (q (q (w 0x31c1ff863d01ae 0x151c4458061012e 0xb1a00bc05500b6 0x5c49b80cd86d2) (w 0x16c02a806109e6 0x359406e85f10cc2 0xffc31e80d713be 0x2c9476b4017818e)) (q (w 0x3a3c07d833302a2 0x18402a805b0a8e 0x277c6b286d31dce 0x35c2f8866d018e) (w 0x5c174863d07fe 0x1fc0d340178302 0x1e0c78e8f8e80b7 0x31e2d3819280ff)))) (q (q (q (w 0x210c0e0887b009d 0x13e0be857f10f2 0x50a06bc2f112fd 0xa141df40fb8b36) (w 0x52e01788788287 0x1a220a8c2030645 0x9f444641818b3a 0x21ec4438aff030b)) (q (w 0xbec08b842b0dc6 0x14820c3c181104e 0x3c9c2ce89f31642 0x4945c3895d1106) (w 0x210c4208b1d030e 0x2640ef83b5009e 0x45c21582fb0dc6 0x14640c088270eae))) (q (q (w 0x271c421404f89e6 0x21e404388950e16 0xbec4df8357009e 0xb42027c181104e) (w 0x6064b780998986 0x1dbc62c829f0f42 0x28ec1df89270e92 0x61e0db8d1304f6)) (q (w 0x221c0a5859d06d2 0x171a027c04f10f6 0x7c42c886630302 0x31643c587a118ae) (w 0x36ec1e283991636 0x13c440887b110e 0x385407a81c10afe 0x15fc1b483cb1cca)))))) (q (q (q (q (q (w 0x1abc386876b104e 0x15fc04d8be50e52 0x3d6043887906d2 0x16cc2d889cb1c01) (w 0x139429f81110ec6 0x21e20c0c04f1102 0x2f8444141938ede 0x1fa40108d670182)) (q (w 0x361c44281250682 0x221c5db85371812 0x220429d84e510f6 0x2641f141a7809e) (w 0x16443a485c9124e 0x64c3b087a1034e 0x31841e2829f04f6 0x210c0c08827038e))) (q (q (w 0x1bbc43c836901ea 0x21ec443888d010e 0x2a4204cc04f1102 0x15ec2b6827f0332) (w 0x33040e38eaf078a 0x3d638583691256 0x52a0c0c5950e91 0x221c43d809901ea)) (q (w 0x64e2d185d681eb 0x3e9444241a78132 0x1d8c2c88c8b15f2 0x69c43d823b0cca) (w 0x1b7c441856d0af6 0x44427285690a22 0x14fc04c8a8b1086 0x13c44080f5104e)))) (q (q (q (w 0x69c1b4814a834f 0x21e40e68d448297 0x4440a5872906d2 0x220407a88270a7e) (w 0x2a2c421870b009e 0x4f429140998132 0x10ac27286f708ea 0x13c440817d0a7e)) (q (w 0x156462b40f58132 0x45c15c80f50fbe 0x139404c842b0a7e 0x3d6017804f1102) (w 0x21c3968d33151d 0x52c44a88428297 0x52e07a88270132 0x9f4446869d0f71))) (q (q (w 0x13c440887b110e 0x13e0a588790132 0x172c016849d1959 0x2662bf87290e1a) (w 0x71c027884309de 0x3d4413814b10f2 0x221c13e404f90f6 0x3d6017887910f6)) (q (w 0x13c0a5c0c31115 0x69e375868e809f 0x21e2029c0530431 0x21fc07a80871c46) (w 0x13ec06c41bd809e 0x21e4027887f03bb 0x7fc2d1808683ff 0x177440641ff837a))))) (q (q (q (q (w 0x189c0ff420581e6 0x1154242824683ff 0x1afc2f9803508a2 0x18f420184eb0da2) (w 0x85464483ea842b 0x8560de859109da 0x202c1e281c30a25 0x81c3fb804306ae)) (q (w 0x374079806b0956 0x3c1c0a781531086 0x21c43c81bd0c52 0x13c43f882701ea) (w 0x14bc207812503fe 0x24a471e87e90806 0x6f42c882151b0e 0x1d8c07a888d0dde))) (q (q (w 0x52c0de8591042a 0x13c431887e8087 0x209c07a808710f2 0x2e3a0a5c0430a86) (w 0x1b460141c387c6 0x3c47558c5102a6 0x13dc23087d7008e 0x221c2cb814b0b7a)) (q (w 0x21e40e381bd10f6 0x150c41380f5010e 0x52e021804f10fe 0x13c43f849d10c5) (w 0x209c07a808710f2 0x52c0de80430a86 0x52e0db81b28087 0x10c440859d0379)))) (q (q (q (w 0x6ce3578e148087 0x6f62cb85a10295 0x11e2818479008d 0x1b4479c84cf0f81) (w 0x32d44858c470b66 0x18c421185431022 0xbc43c818503ff 0x388a0c2c87b110e)) (q (w 0x221c2bb897d037a 0x3c9c442888310f6 0x13c43f8043030a 0x3d404388791116) (w 0x26c7338a72810f 0x21a07ac57706d2 0x24645fd40878186 0x221c79385cb131e))) (q (q (w 0x173c027887f10f6 0x6160218883110a 0x61479384c50379 0x2fbc2c88811110a) (w 0x22340e380430aee 0x21e4061888b04fa 0x21ec027887f005e 0x10e0438827110e)) (q (w 0x152a043c7230a05 0x10c4408577005e 0x23ca017c04f10fe 0x254a021c11705f6) (w 0x13e09d85191326 0x2b9a061cf870495 0x200a0c2c435088a 0x129a10ac85d027e))))))) (q (q (q (q (q (q (w 0x87e6c586750b56 0x3cd2125cef5107d 0x252c10a406180c2 0x364788821592da) (w 0x852030c2fb00c2 0xcc382421585f6 0x20fc1c98aae8067 0x1c064424f8756)) (q (w 0x20c4142c83904ff 0xade003827c8537 0xc7a15fc2dd14f9 0x208c17d842b0d0e) (w 0x1ca41ab836f06d2 0x20c4385824f1056 0x15479a42c7850a 0xd740bf40558bf2))) (q (q (w 0xefa16dc82b000e 0xef416382db0b7e 0x20ac1c9891316ca 0xba163c70b049e) (w 0xa9c10a87f713ee 0x2804419868717d2 0xdb4125842b1046 0x145c1ab836f06ba)) (q (w 0x244c5b287b30952 0x1cb44158839000e 0x20ca10ac8370e16 0x85428b824b00c2) (w 0x1c1428831058e 0x1cb4127882b0726 0x8564c5802e80c3 0x20240fa83570f5d)))) (q (q (q (w 0x232c06c8f111b7e 0x96c0c288028497 0x248a0c2c40310ba 0x20cc4d180dd09f6) (w 0x19b441883ef030a 0x27e474181f91ba2 0x20dc7948f3500aa 0x20ac1c9861d0496)) (q (w 0x267c1d783b1049e 0x20120c2c061107e 0x262c01789b7057e 0x232c336820306fe) (w 0x48a125ce391046 0x8ca142c5cb135e 0x30bc142867b0e46 0x1ff43d082d10b9e))) (q (q (w 0xf0c1bb87610fce 0x9e441c81b7193a 0xd741d7824b106a 0x267c0c288371b7e) (w 0xe4c030883f0762 0x20ca119c24f1056 0xf04418885d00f2 0x208c1d889791082)) (q (w 0x26dc119424b85f6 0x36fc1b4824b005e 0x93c41583931c72 0x8ce0c28061107e) (w 0x20c40c685770245 0x9e2142c68704f3 0x135470f42798fb6 0x9e421583230c62))))) (q (q (q (q (w 0xf0c13187db050a 0xbc4db8805036e 0x208c125835706ba 0xe4c41c8e391b7e) (w 0x6144cf824f1056 0xbec030883f0cfa 0x20ac1c988cb0466 0x15dc5354061849e)) (q (w 0x8ce02e88aa830b 0x50c1bb8be91411 0x13140c087d308c2 0x23c20a1c70b0392) (w 0x1c166424b8016 0x24aa142c14504f3 0x236408b842b05b2 0xa9e1da824b050a))) (q (q (w 0x15a42bf8857109d 0xa1446c82490072 0xa9e15383b50496 0xe0c1bd8a391131) (w 0xae4215889707ce 0x163215fc1170dc2 0x59c3978caf0ab2 0x122c29f81170276)) (q (w 0x59a15cc2b90dc2 0x1d4c3ea42c7827a 0x96e12d802e85b3 0x103216dcd2d0329) (w 0x12c40ca84530bd2 0x20c09d85310022 0xb76174802e832b 0xd1a0fec1fd005d)))) (q (q (q (w 0xbfc19042e9839a 0xeac3ec43178206 0x3a3c3ec432d827a 0xd7e11587d88683) (w 0x259c0fd897718f5 0x150c04a864b1342 0xdee15382490966 0x234a1afc13d06bd)) (q (w 0xe2e2a18dcb126a 0x10447c835f054d 0xae615c82be86bf 0xafe2a1808d058d) (w 0xa9a163c13d0ee1 0x14d215fc113057e 0x234c09d899312ee 0x1afc36a831c8797))) (q (q (w 0x256c18d81030796 0x15821e5c041054e 0x25dc4ff81950dee 0x234c09d8993009e) (w 0xafc15382b90206 0x4ec469404f8082 0x264c0b34137826e 0xf2c1538137009e)) (q (w 0x38ca027c041057e 0x13b444c80cf10ce 0xe2c04181cd11a6 0x834136804f1326) (w 0xa9c15f81370796 0x1041bd835f0baa 0x13c1c08340809f 0x10415382bf026e)))))) (q (q (q (q (q (w 0x33e17e8354809f 0xcb415382d9009d 0x3b24486404f854e 0x1fb43128078826f) (w 0x1b3c18f41958fd6 0x694564426d8d76 0x18640278347054f 0xae617d89bf05d2)) (q (w 0x238a15fc42b12bd 0x2f2446b4137826e 0x207c1768e1309aa 0x3b2c0d581b510b2) (w 0x26fc486813711c6 0x3bfc02782fb0082 0x2d7450941378572 0xae6215850f0a22))) (q (q (w 0xe0474786590441 0x354c0274221826e 0x88409b838310b2 0x10409b83830c32) (w 0x18c10583428443 0xae45ae855b0f7a 0x51449d80971382 0x13cc1c1804f0a32)) (q (w 0x3a3c3ab82490856 0x88429583a90702 0x18e02082fb026e 0x1b6448681ab1d95) (w 0x10446b885912d6 0x18c2b88113009e 0x188c03c404f9dfe 0x206040802e80c7)))) (q (q (q (w 0xba09bc2fb0811 0x15fc39542218c92 0x95c017424986ea 0x10a4365882c84af) (w 0x79c24042b98b66 0xba609e875e85b3 0x3bfc0e68dcb1b6d 0xbf4545885885fb)) (q (w 0x37477f8b2d11de 0x86c12142fd809e 0x3b6076817a8437 0x4d4671819511a5) (w 0x198c23f8c3482f7 0x4941098dd2865b 0xd0e29f85d88683 0x1d221a3c4d51ef5))) (q (q (w 0x60461843558aa2 0x2a540174181989e 0xdee1d5849686bf 0x37021e5c923005d) (w 0xd0c3ff43d38dee 0xffe2a185d88687 0x158a204c64b005d 0x1b24193440d90be)) (q (w 0x102e0e5840a864f 0x18ba203c11b080d 0x134c33344218956 0xe361d6838c8853) (w 0x33aa1d6c3ad07b5 0x194453d43db85f6 0x10de25587b0886b 0x342221c3e70a9d))))) (q (q (q (q (w 0x194c4fa40d181a6 0x11163288b1281a7 0x39da224c3df13a1 0xf7c303446b8a86) (w 0x10e04b804287bf 0x3752140c76b0501 0x104410f44758c3e 0x1262e78048843f)) (q (w 0xe4222ec45d1875 0xd3c136436386c6 0xd3e36786bb0dc6 0xba16fc2df005d) (w 0x7dc01742e185c2 0x7d60fa802e83ef 0xba16ac2d5005d 0x190c01742e785ce))) (q (q (w 0x120631f802e88f3 0xba242c633005d 0xb5c01742eb85d6 0x24e049802e85af) (w 0xba04ac095005d 0x214017408b8116 0x7ee0fd802e810b 0xba10ec21d005d)) (q (w 0x8940174227844e 0x7e60fc802e844b 0xba047c08f005d 0x95401742238446) (w 0x94e129802e84ab 0x8ba017c259005d 0x8c4106422f8462 0x8261188208841b)))) (q (q (q (w 0xc92107c231041d 0x15b45d342318456 0x12ac0fe85f284b3 0x128c34b844a890f) (w 0x1712244c6e90a82 0xa44104448b837a 0x185a148c5f30bda 0xb74017448d844a)) (q (w 0x128e27d87f4892b 0x2fbc31181bd0fe9 0x1ea42438041031a 0x6c43fc89a91002) (w 0x5c3f680c90aee 0xf9c1f683dd0fca 0x6f6401863d07d2 0x234c1f6848914a1))) (q (q (w 0x12261f383e90c7a 0x6dc0d48443147d 0x1fd431e83e70a86 0x129e24481bd009e) (w 0x204c2c881b50b89 0x150c1a38fad0aee 0x12240de83e907ce 0xa4436f87ed0d72)) (q (w 0x18f41f383ed094e 0x150c04a84508523 0x12240de8291068f 0x6f61f483e70c7a) (w 0x14d2148cbf50e09 0x1fb414886b91486 0xfac1f483e717a6 0xfac52185388523))))))))) (q (q (q (q (q (q (q (q (w 0xfa420483471006 0x2fbc2c886f707ce 0x112c035853b0fda 0x10242e584c1089e) (w 0x312a244c3e707d2 0xa42253c4090126 0x1144225806b0982 0x12242bb87ed0a76)) (q (w 0x200c2538813038a 0xfa41f38409068e 0xa4633b8920838b 0xd1e45680971151) (w 0x1fd2244c6f10025 0x102422844a98446 0x57412d4451812a 0x73474783f282bb))) (q (q (w 0x7410e84a307e7 0x130440981f91d26 0x113c253825b005e 0x187c3f58487012a) (w 0xfa41f683e70c3a 0x88439044a38fda 0x32ea257c8d3094f 0x327451a44b38dda)) (q (w 0x1fac25988010c3e 0xb420685150112 0x17142e585990b26 0xf740e38c251a7e) (w 0x13cc1f483ed0fca 0xf9c1f5867f0856 0x83c228402d91a6 0x22604b85490dba)))) (q (q (q (w 0x187c0e280790ffd 0x128a107c7eb041e 0x188c27d87f505ba 0x6f431e87ff00f2) (w 0xfa404487ed041e 0x1ffa107c3e707d6 0x10360de81fd00c6 0x1bbc2a183a70a5d)) (q (w 0x187c1d3c0790ffe 0x13c3fa840d0fd6 0xf9c04487ed041e 0xfa4259880107d6) (w 0xfac1d3408987da 0x121c3f5420f87d2 0x83c30e861f0c46 0x20041f3804f0fea))) (q (q (w 0x83e1f683e90966 0x19b434b869100c9 0x3b9c22787f50d76 0x25427d85f30be2) (w 0x187430f86230fd6 0xfa4259880107ce 0x196107808907da 0x19403c83ff0ffd)) (q (w 0xeac3a8818280cb 0xda43fa80898de2 0x114430f839106ae 0x25c2a487eb0dba) (w 0x12cc40080650fda 0xfa41f583ed07ce 0x60e1d5818280cb 0x83e3788b630665))))) (q (q (q (q (w 0x1ffa1d3c57f1ea9 0xffe37087f513a6 0x90a206c3e70e61 0xe4c1e882c1187a) (w 0x25bc3ce89a50f8e 0xcb40f385750522 0x167c3f283dd0b9e 0x1faa148c70b0c46)) (q (w 0x73414884a3802e 0xd5c1b483610fea 0x10342b487291c12 0x1c2c2798a8b003a) (w 0x1142148c0650ff2 0x10361f383e90a92 0xe9a251c6250945 0x1ad417a802b04ea))) (q (q (w 0x265c4538235062a 0xbd6279814503ce 0x1052148c2910819 0x1940d487f90982) (w 0x152439885690c62 0x74148880107ce 0xd0c25182f506ea 0x7620680170fd6)) (q (w 0xffa0d4c2fb137d 0x13c1f589fd0ad2 0x121a00ec3e7003a 0x3a943fc42918902) (w 0x1943fc42f59352 0x1fb43f283dd0192 0x6f43ff401d803a 0xe9e37a848c8687)))) (q (q (q (w 0xffe00e854d11a5 0x3bfc206ca2f0fe9 0x1fb42bb874d0ff2 0xf9c1f584650d36) (w 0x234c1ff870708e2 0x7446981a7003a 0x74469864707fe 0x234c102886a803b)) (q (w 0xc541b487f500ba 0x7440180f303ce 0x10560de87ea87ff 0x81442543ff87fe) (w 0x234c07981e70c4a 0x200c1ff88010062 0x184a1ffc415003a 0x1fe41f6867d07d2))) (q (q (w 0x176c04384f0882b 0x712043c0f3040a 0x1d4c206420587fe 0x15a46338a370ff2) (w 0x8143f683e708ce 0x1f8c09143ff8c8e 0xfd45e687c300ee 0x2edc4008adb15fa)) (q (w 0x198c39185c50b22 0x1fac1c8836303ce 0x128c7c380170a76 0x7440182050fda) (w 0x8160e283ff11a6 0x1acc206c7230bbd 0x3d8a232c311062a 0x9e121823f004e)))))) (q (q (q (q (q (w 0x812121c21d15d9 0x81600e88030362 0x9d220ac4850829 0x9d61868cd70d6a) (w 0x7440187e509b5 0x35da102c2050ffe 0x1d943ae826300fa 0x3e1c3f988bf01c2)) (q (w 0x1f61b4807f1e3a 0x35dc168857b0fe1 0x1d6c3ae87670f46 0xd540f680ef01c2) (w 0x318414f81c706d2 0x1056376841483db 0x10145d48ecb0ff1 0x1fd40e38647040a))) (q (q (w 0x121e00e880300ba 0x12362438cc70fd9 0xccc138822f095d 0x11c436b87390e36) (w 0x1bac246874d07d6 0xfb424387ed05f6 0x81446984050062 0x1fe42218a6884e3)) (q (w 0x88450e8ba90fea 0x1ffc3748205080a 0xd0a221c8d304e2 0x104c401434384e2) (w 0x110c1388205003a 0x154423742718686 0x28821a1c5cb093a 0x6f4209444381ba)))) (q (q (q (w 0x200c1028519038a 0x1d746bb41bd803a 0xbd2238c049193a 0x188c330880107d2) (w 0xf9c25582910bda 0x1e430e820507da 0x6f43ff82710aee 0xbd620a87f88523)) (q (w 0x65430f8801190a 0x13cc03c82910fd6 0x1ffc138801d1006 0xfa41d34195837a) (w 0x128c30f88010523 0x1fb413883ed0c3a 0xfb414843e7832a 0x11245664291890a))) (q (q (w 0x1040db87f487d3 0x2b1c011815507db 0x9c400e8803040a 0x9bc1f68bcc882b) (w 0xfa400084151cd2 0x1f4c3d5878d0f7e 0x65410287e507ba 0x1c2c19685cf1bd6)) (q (w 0xf9c1488801043e 0x200c13881bd0ffe 0x2ff46084001803a 0x169435b86771226) (w 0x37ac00084df1a52 0x173c10287e50e16 0x200c1f382911002 0x60de87ff003a))))) (q (q (q (q (w 0x1fe4020802d0fe9 0x81400e88030002 0x6f43ff82710df2 0xb2000c1950fda) (w 0x6543f686f9040a 0x6f43ff801d1006 0x1fe402087f504e2 0x9ca016c271040a)) (q (w 0x1f4c6a084df17fa 0x1c2c2e7821f065a 0x19e210fc2690f3a 0x1ff410f859b182a) (w 0xe6c0cc87ad0f3e 0xf7402087f5036e 0x7440182050fca 0x413881bd0ffe))) (q (q (w 0x63f5802d0e16 0x40ca80170fd9 0x9dc18083368003 0xb601782d705c2) (w 0x2bac0de421f810a 0x6f201ac035037b 0x25401741bd8116 0x9ce04a825684d3)) (q (w 0x95c6f881f71d1d 0xcb637b8e868523 0x29221eec2230001 0x79c56d84f509f2) (w 0xfa6170825a87cf 0xfb617082d704ed 0x118c28c89931309 0x88c436441588da)))) (q (q (q (w 0x59c6db8425090f 0x123604a8543027a 0x4600885490c55 0x128e04a840908a5) (w 0x592257c225163d 0x4e400044b7820a 0x12da25cce8b02d2 0x1b4c48e44b7826a)) (q (w 0x49419883370726 0x12fe37a8225129a 0x132e25c80810001 0x2544187802903e1) (w 0x1e243ca836105e6 0xab408080008053 0x4f40e68d45162a 0x139e0848000855b))) (q (q (w 0xe7428b411b8236 0x88c0a0833089d3 0x308c273850e89df 0x3552273c4e50a76) (w 0x161412244f197a2 0x91652384f1196a 0x13d609c81350001 0x189427cc3690721)) (q (w 0x25fc1d8822e8a0b 0x425e830315d6 0x59c04680950106 0x186c2984507827a) (w 0x3e9421186d50da2 0xc12285c13d0dde 0x3224117417182e2 0x1b3c5a3877c860b))))))) (q (q (q (q (q (q (w 0x1bc46cc89810426 0x89c4cd450d8756 0x7ec3ab4227884e 0x2b5424780ba8a27) (w 0x1024175802f08aa 0xbae0ea84d108c6 0x123e09c82231b31 0x145624284230c71)) (q (w 0x125228bc2210e05 0xc04148451b844a 0xb7c16a821104ee 0x1214112802f04ae) (w 0x3e9411289a68523 0xc041f642d5827a 0x121a16fc32d005e 0x18f44f1448792ee))) (q (q (w 0x2b6425c452387f6 0x44c0fd831a8973 0x145e20285168a6f 0xca1f2ca0d07c9) (w 0x8940de4033806e 0x6f6159822e806f 0xcc419b8991005d 0xcc410e82768567)) (q (w 0x152e57f899f0602 0x153e09c813504e1 0x15461128485005d 0x1c422abc6251435) (w 0x305c186455986c2 0x157609a86928ab7 0x27b22afc6ab0e4d 0x88c10f45638442)))) (q (q (q (w 0x15be1108ba8843f 0x15e619982af04a9 0x24cc6458a5d1fa1 0x1c2c2e78af90e66) (w 0x19940f585de8afb 0x1154293844e83d7 0x14ac10e83da889f 0x23c22743818702)) (q (w 0xeac27743db8812 0x10241118494889f 0x19f411344ef810a 0x43c4cb42278812) (w 0x19f4117410f8a1a 0x260436783ad0e86 0x1bbc1d58ebf027a 0x149e0fa82548a1b))) (q (q (w 0x83e342821d041d 0x152a1c6c38f0719 0xb84354415b82b6 0x11d21c7c4810cda) (w 0x10e62c789330872 0x6c00c80150001 0xc0c0908eda802b 0x1c5424980148033)) (q (w 0x6e3a387450532 0x206040808b0409 0x7de15981f707b9 0x35a14cc3030101) (w 0x40c4f040d78726 0x1dec26542b3826a 0x44c1ee447585f6 0x1bc415989e111fe))))) (q (q (q (q (w 0x132e0fd83208927 0x162611181411379 0x26ca2c6cfaf1151 0xd0c2e2459383ea) (w 0xda42d2c5770b2f 0x5640ab84748b57 0x12ac1e584930566 0xfbc25241578de2)) (q (w 0x12040fe84370636 0x3c4238834882b3 0x38e52c8ebd01c6 0x22e430c83530b2d) (w 0xd4e52d83c481e3 0x20340c288290a05 0x56221bc57701e6 0x5662bb82150886))) (q (q (w 0x96a221c7bb0745 0x2bb2238c54b03ee 0x11d61d58183041e 0x1bbc72e87511046) (w 0x43424380648927 0x12962a185070202 0x285c08082eb048d 0xb840ae81f903ee)) (q (w 0x141c2a583d50812 0x254377813d1d32 0x6ec032415d8a86 0x17c41fd8403048e) (w 0x1962a186ef03f2 0x6ee0db81d70b55 0x29ac21b80871159 0x6ec41580f30aee)))) (q (q (q (w 0x36ea043c15d0812 0x3741b38d9301ae 0x4f42528507109a 0x4ac03d40d78a86) (w 0x55418a814f0046 0x2f0c025855a80f7 0x31445f0815303e2 0x1ec07080ef0eca)) (q (w 0x1e743b6878b0f22 0x12e14f83951636 0x314203dc0d71151 0xc540a787990046) (w 0x1d72011c1550ab2 0x2c6c0258c3f1cfe 0xa7c01180e101de 0xda46308a3b04f6))) (q (q (w 0x20c446f81c71172 0x192011c8a900f6 0xf542a5821f0cda 0x10243778543027a) (w 0x156421a80cc8097 0x1e2c0f8832e80cb 0x9ec3b78b1b086a 0xb44262806501de)) (q (w 0xefc14f80290f46 0xda40e3827b1926 0x237c02588310053 0x22a4011861f11b6) (w 0x3412011c08711ba 0x243c0158b6b09ee 0x22c40268441165a 0x22ac30f857709b2)))))) (q (q (q (q (q (w 0x8c0dd88af0b1a 0x1965fc854a8097 0x1ee42681c101e1 0x27bc60540879152) (w 0x28ec3a4876f077e 0x6dc689892704f6 0xda445c88df0b3a 0x31a066c8d911ba)) (q (w 0x35e68989d308f6 0x22e446f859d030d 0x12c45488d906d2 0x10646fe40238046) (w 0x3b2025c5cf0092 0x38c0a540f186de 0x127427b8d3f008e 0x285450b40e397de))) (q (q (w 0x2542a181570a0e 0x634245414b8dde 0x55e0db8beb0aee 0x4943af81f507d1) (w 0x5760aa814f00d6 0x55e03c860902ad 0x2eb43b7849d0385 0x20dc5e98bef031a)) (q (w 0x2314204814b036e 0x1e4304802302ae 0x44c08184a882af 0xbec2a18507065a) (w 0x1e4c3e6804a830f 0x13dc2d087d30fae 0x5645e98bef115a 0x61c41581b1175a)))) (q (q (q (w 0x18240ab88a5115e 0x10e20abc0790046 0x172c69f83ef19f6 0x30bc2bb84b5184a) (w 0xe447385cf036e 0x23a4011872d012a 0x55c204858d11d6 0x38c431418780f2)) (q (w 0x61c41981c70aee 0x163447488eb117a 0xdfa071c07902ae 0x7f410a8579043a) (w 0x3cd40abc2fb0902 0x1bbc071861d0296 0xd0c66441878046 0x3c34411857706de))) (q (q (w 0x38c30e81870296 0x20aa0c3c023000e 0x187401181870296 0x2fac0b7414b81c6) (w 0x14640db86090aee 0x1ac12d414b8296 0x3741e281550582 0x7f410a83cb06ae)) (q (w 0x61e2bb8a7082df 0x52c0acc1591f29 0x1d7a0a5c0e30046 0x6ee37887710b26) (w 0x7ec4d982d704b5 0x6ec09c8135032a 0x88c50c4195812a 0x152c4b88333019e))))) (q (q (q (q (w 0x9b418d81f5133e 0x12741ab804701ba 0x2fbc5e985910686 0x65479a8beb17b6) (w 0xbec0db81570aee 0x38c30e80230de2 0x1c2d240478296 0x6dc10a816f06ae)) (q (w 0xdbc79b8b68819f 0x18645f58bef0686 0x8c02381b7019e 0x8c0ac80e30c3a) (w 0x315421c404781c6 0x15ec23740cf86ee 0xd5452d896f01c7 0x33a0a5c1c71926))) (q (q (w 0x124617814b06da 0x236c3b785cf193a 0x129441881c702ae 0x22e446f88a90e5a) (w 0x8c377851911ba 0x33e0238087008e 0x236c01186ef02ad 0x11c46e80cf0c3e)) (q (w 0x1ee02388a900f6 0x2ed4270800317f9 0x1240968e530042 0x7d40fd80648007) (w 0xca4157825280cb 0x23642ce88a2819f 0x19412d82d71366 0x22a40118095036e)))) (q (q (q (w 0x196204807b008e 0x52e0db840902dd 0xc01084110711 0x187c45c817d025a) (w 0xe46d88d90092 0xf141df8a5b1635 0x37c074835b0eba 0x12464e8003109a)) (q (w 0x236c30f85cf02ba 0x19441881b70296 0x22e446e807b0812 0x8c02388a911be) (w 0x8e1738ed08007 0x24c0118243005d 0x3e140a7404785ce 0x249c0634065861e))) (q (q (w 0x1ee46f859d0362 0x19b412d8a610be1 0x16c42758abf03f2 0xb742a984bb002a) (w 0x31e37787510812 0x2542ae813d08e1 0x102424980df8de2 0x56c22840e985ba)) (q (w 0x157412d84e3051a 0xf642778409012a 0x52e16e87510756 0x1644260838f1899) (w 0x3cd43a88bef17a6 0x2c21780790296 0x10242a983b501d2 0x694378818309de)))))))) (q (q (q (q (q (q (w 0xb743a883ab07b2 0xa5c35440e98006 0x74c26a80930176 0xb742a980c7015a) (w 0x192063c7510812 0xd5c0d280e901e6 0x1bc41d5818307b2 0x3a6001875105ba)) (q (w 0x52a03dc07b1061 0x1dac41880df085e 0x60c1078aed109a 0x3a437883ab09de) (w 0x1d4420482dd0aa6 0xe00180410006 0xbc143899f15c9 0x894242809504e6))) (q (q (w 0x19f4112816a805f 0x121427d40e98006 0x2041f685508297 0x386c6f88135075e) (w 0x19f424282250bee 0xbc07a8e6a82af 0xc2bb814b0d2a 0xbc77c882a8297)) (q (w 0xc074814b1156 0x12bc36983a68297 0x1d0415c801482b3 0x20b20adc67d0ea2) (w 0x1c942e087090b22 0x1a8426086610aee 0x1d4433e84851866 0x52e0a5800305ba)))) (q (q (q (w 0x1af40fd85790c21 0x2bac2c4861505ea 0x19f424282fb044a 0x52c00186ed0e5a) (w 0x21404782f482bb 0xc6c0428fc482d7 0x267c0fa857904ae 0x89401783371be2)) (q (w 0xc24286ed05f6 0x12ba017c15d0296 0x2b4c0ad414b85f6 0xb743a8867d090a) (w 0x2d40978f6e82b7 0xefc13d839303da 0x103c0e38a3b06d2 0x37e430a883111b6))) (q (q (w 0x8940ab88a916da 0x22e446f86ed1456 0x236400184850cfa 0x149a017c02f01d2) (w 0x37c41d7899f07da 0x3a624282fb044a 0xefa017c003005e 0x5da0aec3c306b2)) (q (w 0x8b405c416f836e 0x2842a180910a16 0x32c2050c847101e 0x5720bbc3610e1e) (w 0x1d743b28f4b1636 0x554093812b00ea 0x25fa093c1b1029e 0xbec0db813d1312))))) (q (q (q (q (w 0x322408983ea82bb 0x150c3b185071c7a 0x12ac1c38150832b 0x1c6038875c82a3) (w 0x1ab427081e31d01 0xc4c2908525003e 0x6ee46f812517f2 0x29d20e1c3ab1efd)) (q (w 0x960f280f9004a 0x63471182591c1d 0xf141b6879d17d6 0xe644e98609036e) (w 0x5ba0f6c577072a 0x29541eb416f86da 0x22ea0f8cc6b0fa2 0x22bc41b88530ea2))) (q (q (w 0x39940f0834883ef 0x15dc4d58a730e56 0x6141a48502841f 0x8f40f2830b045b) (w 0xdcc1b08443054a 0x110a0f2c577041e 0x8d44a882a506e6 0x15dc0f281e71436)) (q (w 0x28ac0dc88ac83cb 0x9ce3d481f684db 0x1874311862504da 0xbc3968e5d03ca) (w 0x38d20f2c5190c12 0x2f2c5f7818d04b2 0x20ba143cbeb0362 0xa363a8888f1c76)))) (q (q (q (w 0x20ac152c13d0649 0x15dc0178287051a 0xa3628c86090dde 0x7960f6839303ca) (w 0x167448a819717dd 0x7960f681e50016 0x7b62bb8b5514e5 0x6162bb837d0309)) (q (w 0x3622116c5770459 0x11cc30242b983ca 0x140c35686b108fe 0x90465e830b09fe) (w 0x5dc5d08557047a 0x9062bb80e7004a 0x1824377802f051a 0x311a168c8a500f2))) (q (q (w 0x22bc33e80b5816a 0x9ca168c2b905a2 0xbc72e81d70482 0xa345e380790c12) (w 0x90615c86ef05a2 0x8f4107830b0459 0x940bb8ba10aae 0x22ba012c57701ce)) (q (w 0x6d426080250142 0x20ac2e285c1034a 0x15dc1468e5d0f52 0x1e4304802f114a) (w 0x16cc00a85910572 0x7da050c2410b62 0x75c72e87a9004a 0x1e43048025805e)))))) (q (q (w 0x16442e281a503e2 0x28414685770ea2 0x92050c2b90482 0x1ea4030813d10d2) (w 0x182012c0790c12 0x18240178287032a 0x96012817780f2 0x6d433780cb101d)) (q (w 0x5439f873d133e 0x13041d585b10b66 0x32e2c885c10b8a 0x7946c48577004a) (w 0x258142 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,1148544363044741160),(2,15089819494550180372486),(3,548888),(5,140202094542912),(6,391859900382445593),(7,1121517267924459668),(8,70126184003809827041116293),(9,139649050722388),(10,14631420108),(11,1876181),(12,534854479835150058086298845237),(13,2854842514304666340885296707169825369265381540),(14,84122438516868),(16,17593863946245),(17,7121298999745717608488),(18,631414407620312706504764817452),(19,2150192940042986813777729930002440),(20,3911160139326846992409),(22,9076843010648181899304),(23,140201960611880),(24,2040039),(25,9002984003701568512133),(26,968365190423847046),(27,8523364120095532040232),(28,1031441972680376372),(29,119687567144357779625836585),(32,12953002036),(33,9002984002598030458932),(35,8560158549393456373800),(36,4464575992126815543303),(37,443777058048177936718159668127329643921433),(38,6107619413),(39,12953264180),(40,38387305941924748576047180),(41,32039153918680209994088487),(42,7858997589071130058776),(45,972891332120027271),(46,2040001),(48,105013561991192),(49,544992185599828009),(50,77076031033425736365187092),(52,127008962699430),(56,119988322751631005075972100),(60,6980034645),(61,954846690799181908),(62,144294180267732051534781107871940708925465),(63,123615875086331373792002073),(64,689131016530862120),(66,9195020328),(67,116561118724180),(68,140203169161404),(69,84121834528808),(71,9195003944),(73,9731907624),(74,10268778536),(75,15369674905),(76,297273313561149469),(77,59379802447925),(82,8707854109071897763973),(84,972894630654926900),(87,136353804124255),(89,74961592143371466978656376),(90,9408911461311678439614),(91,83572547657752),(92,62871743399174749788635270),(97,21103644531931258745191346493158735878),(99,5172546821485159660133576420147240),(100,69826102599746),(101,9408843898519093477440),(102,69521130789125026478563381),(103,7047507506656709771304),(104,609140252142318316026823090323),(105,33551455035463848864268334),(107,477438191189106713),(108,15504023604),(109,17613995112394178078243426199903928345),(111,77077581258062845688619048),(113,27203708980218114674753568),(114,121510666313884),(115,50583239565331),(116,140203235115048),(118,46733270949913),(120,46733606494233),(122,55531041988661),(123,9371648620261259255829),(125,38387305874357558482206749),(126,1130533264211607716),(129,84122639949876),(131,86321663205428),(133,117107988783156),(135,348491516784211296907790381474310504489001),(137,84122639835188),(139,117108257234996),(140,86321663090740),(141,117108525670534),(142,67075779764269),(143,117107988668468),(144,5756068780064155664437),(145,1513260057431900176),(147,32038969482768518379413524),(155,127003861770292),(161,4685950419168110583825),(163,144295343829038384193987801877995967365126),(164,896314743211597958),(165,1148544911524921384),(168,8449410521610939695156),(171,1148544908840575016),(172,9408884439712303423528),(173,1148544913002471464),(174,9408807835628758007856),(175,117658012811350),(181,1040411787466358824),(183,262468980437430414392342945817),(184,7748474770410060284051),(185,986374640124461203),(186,986394433817002141),(187,5172564159296203750976231540695092),(189,614087176079375271230883004457),(191,38387490413870733156892716),(192,21103969149528885875603593227300864032),(193,9445881518899636740284),(194,1639365245648863252),(195,5704744980),(197,77380661164113053357498502),(198,5704884256),(201,1040443),(202,1148539965199818804),(204,69823350923296),(207,423372451980943379),(211,136904768684084),(212,117110606078004),(214,1153049061714567341),(217,67626139557933),(220,140203236565207),(221,64078713823362076272943188),(222,1035932928863944745),(223,8191322728968857239697),(225,9445881489758954397841),(226,968354193227153448),(235,5704802357),(236,689132665597231156),(237,125908847091925),(238,1044962122511589441),(241,8188051533),(242,9408794307239032119344),(245,468429893160837165),(246,1639365245648994348),(247,414364154623983636),(249,10773348927599370608644),(250,95118829191208),(251,9408875361585554751512),(252,125905692565544),(253,90718635196456),(254,125905154768936),(255,140203236450457),(256,1144031963297857621),(257,125905692565556),(258,80273342496821),(259,125905155432500),(260,774709854475821097),(261,14832754844),(262,1026915284114505769),(263,450406696008196137),(264,1026915284114505781),(266,125906698272808),(268,32038674249289998237229062),(269,88859885123836129285840932),(270,11745419304),(271,1108013061749399592),(272,16712015912),(273,11208286248),(274,15503515688),(275,140203235794984),(277,125907034955828),(279,1035923583015108649),(280,1108011415367761972),(281,136903559659584),(282,454914143926263849),(283,140204176105638),(284,463926292258299936),(285,8523710524),(289,869298643139797032),(290,9408825884671951413405),(291,119861197504711),(292,7248191517),(293,117656200593472),(294,136905574121625),(295,106115691118616),(296,10470162465),(297,792724804889280552),(298,1044931881714614312),(299,1044926384022028328),(300,745504),(301,1044931881580167208),(304,5704925204),(305,14905446628855839596585),(308,1044931881714524200),(310,9408884439713443512384),(311,802221719300356454291347898377),(312,80273342496888),(313,631418937181340938898055274524),(314,2109620688964945342835172097466404),(315,12483674284),(316,8523522072),(317,35737685041184),(318,69826102444097),(319,69826102599704),(320,572015433100795929),(321,69822545502228),(322,10268696661),(325,17114652865),(326,631414407620623464224902348852),(328,8523422688880852639784),(331,15906668685),(332,806228455133192232),(333,116558434131992),(336,1148555359436914878),(338,1108003718585065524),(339,10805280855),(342,972895729965310105),(343,12819341489),(344,968391028410196061),(345,9076897068137562923060),(346,1143997872598327320),(347,69826102435864),(348,9408794307239032135728),(349,6174498869),(351,9372053992060841263156),(355,1108003717578432564),(358,8523522114),(362,127008022667304),(363,11879702568),(364,3984965149812209393705),(365,294039692322463433646375127142949352169604),(366,12953460776),(367,8560257615390850482216),(372,1148536114023440436),(375,8523358261),(379,1130522268021588116),(380,65289632094028340084744325),(381,1466420),(382,7121132345117014687829),(383,12013690932),(386,69521425955105633276846121),(387,105558955261977),(395,1098968479300739124),(396,8523726935),(397,103365100077108),(398,1098981675118133300),(399,1098981675118002228),(400,1098976176620339252),(401,9002857882567748780084),(402,135252682129460),(403,999917328065257639),(405,136903425425432),(408,12752044182),(412,963856090687782965),(414,38386789261939053112442908),(415,468396903785209861),(416,968378385434992663),(418,9445877007603427811493),(419,864775247806234688),(420,490947339595644932),(421,1144050655263916085),(423,138000387440692),(425,31435797993671749508898848),(426,6107398176),(431,1044962115666501672),(433,65289853058611316842209321),(437,8523538479),(440,3837377684772436910085),(443,1842030526073380910),(444,51682348367887),(445,9445881489759759736977),(447,103915527053364),(448,1107991623889223720),(449,106115556941876),(453,74961333636718765817135156),(454,1148524019596886069),(456,65289853040595266313822249),(461,571992889958408224),(466,4381527881579736674460804709785641),(468,127006546477231),(470,1148555360443310255),(477,614061785242566088755213836320),(478,67074571878445),(480,5608481308422950846488),(483,140203236147375),(485,125904013918248),(486,69824827506767),(487,1144031961552691265),(489,968371787560828991),(490,1148538315999994006),(493,8228216245156708393000),(494,91819019894824),(495,32039855012066195602448405),(497,2150158271677774314969489882955825),(498,604184864838756036968402968629),(499,36573806527532013881565225),(504,6778691661),(505,7121235941655359758489),(506,1459212463857246212),(507,67076987781165),(510,954868679957807129),(511,9187446902900583858229),(514,16712114228),(515,8043753310768690602117),(516,1908776),(517,7969700589106730508421),(518,3837377684776262541348),(521,1026867997530464281),(522,8191322756456647934072),(524,1468220762757849094),(525,2150098844208105591414070947512326),(528,1031430429486719028),(532,923344037020311688),(533,16443416628),(534,1044962122311327879),(535,1035945575865442438),(536,73752592523266994566897812),(537,14647097636781151133702),(538,4021840609816753848364),(541,468430990793383983),(542,10805239888),(543,554003234286264358),(544,5839167556),(546,32946918338680239438708780),(548,32039855012066195602448388),(551,1148536115432579112),(556,15906349183),(558,38387305941925298331689004),(560,15053020595190753755202),(562,3837377682024798912532),(563,1121517267924459716),(564,5839167513),(565,7932996254342885589137),(567,27808614616386797918715936),(569,3689691127350883926025),(570,77380661402825824176152616),(572,136904835899432),(576,15638241320),(578,15638257704),(579,65289927048272686938619944),(580,135800760025172),(582,9150553420801753677864),(583,1148524018120319016),(584,963875879078240281),(586,1044941227563221032),(587,9445602264933595324561),(593,972891882010124328),(595,16711852072),(597,16443547700),(598,16711983297),(599,1148544911525953576),(601,140203236540614),(603,972894628239057043),(604,972894628239057032),(605,140752857964720),(606,127008022667411),(607,1040401339219894312),(610,5167644689),(611,4021840612566875078672),(613,9002812830076719497256),(621,7114252313),(622,869299194304921745),(627,8117535783463230349444),(628,572013232198787125),(631,12953116712),(632,972894631326097541),(634,10268893316),(636,65289853040595266649366569),(637,1044961013336121397),(640,77076142299432356880294033),(642,65289853117156460314665001),(643,1148536666664935572),(644,91269532475486),(646,77380661263193892078010409),(647,990910679573102740),(649,959350842195345448),(650,8523368657785120161832),(651,1121531561641410600),(653,1044962120096088104),(654,1040450275608535175),(657,125908578574472),(661,106115557081140),(664,999917878962077846),(667,846760851511083048),(677,140199276494888),(679,84122774044792),(680,127005405282344),(682,16711852185),(683,4464566958540355608614),(684,3959857172),(686,140200685805715),(687,7248568380),(688,76775866316508948531298454),(689,136905708183592),(691,116556286443604),(693,15053020596840490975298),(695,140204444647464),(696,86321931657268),(697,8188026940),(698,463926291520200745),(702,21103644626026188297274718012517597228),(708,118206560108584),(709,1098981675117879348),(710,963886881375584320),(711,544992186539229222),(719,69827176489039),(723,6107619353),(724,38387195144353520189653036),(726,140204444647639),(737,46733271146521),(745,15436906723),(748,7969961797884849471620),(753,7896161273952053141529),(754,8523579417),(757,2150158273189152981948456065581074),(762,6308929565),(765,4685945929314257789010),(772,876630),(774,35738154770449),(775,22541666271249),(776,134153036398644),(780,14228357213),(790,9408956492909435781240),(795,963886877013360705),(797,136900204724276),(807,801732003204415590),(810,140754200363060),(813,12885778485),(814,972894631258988697),(815,9408969986661927780404),(824,968391031631618195),(835,117108525670452),(837,17114800341),(838,17114800343),(876,140200685781044),(881,1098976177224319028),(883,73751559406502079957729332),(893,17614096554156082120668584334258864148),(894,140204444664021),(905,74962403673974731160092724),(908,628904371033766610350828535884),(910,4021845122763840700453),(919,7969952812676565639318),(923,69826371108911),(931,1153061708313116862),(932,6308978720),(939,117108995465268),(941,14499438108649850052614),(942,1787965337157812228),(943,140199276494900),(944,1751958533056086060),(946,1823994134176776196),(948,7748326147773932134452),(949,3557007385),(951,4362559520),(953,468429892825489444),(954,17181909208),(955,3318031),(957,73752444791660927054290996),(959,3318037),(960,1031422181135917108),(962,3318043),(970,1769972931565568044),(972,1783483730447679532),(974,1819512527466643500),(975,1842030525603495980),(978,6174416941),(979,127008023158934),(980,58279820959769),(982,67076987822125),(992,70126220901799928511389849),(993,3252549),(997,122060220809369),(999,3318087),(1000,1153061709118496958),(1001,14942340130748496445506),(1003,14610298737421724516418),(1005,3318097),(1006,118207835963539),(1007,73752518749803148616106132),(1013,1026900988382969956),(1020,1143994578694602878),(1030,414377898519330841),(1038,1040450275138650308),(1053,7248240693),(1056,959364588843016244),(1058,12751806599),(1074,864775251229179968),(1079,140203236368577),(1080,9408956488511254487160),(1081,136901949448244),(1082,972865490710994996),(1086,139652339589247),(1092,32040297616812779986280454),(1095,140202632290356),(1096,140200685994144),(1097,3984965149812410720297),(1100,968358592548855860),(1101,5839167517),(1103,628933389016856900706113454096),(1104,959348643239321652),(1117,140750441652377),(1123,1031422181739896884),(1126,1117012568181407864),(1127,108312164229252),(1131,1116976830361927800),(1136,127008022872199),(1142,1107991623152009366),(1147,468400752277233669),(1151,140198873841716),(1155,1107991622883573910),(1157,140203236311206),(1160,959351393092788276),(1161,8523595838),(1162,51682885672982),(1167,118211795263540),(1170,1148536666665402575),(1171,6308864032),(1173,8523579452),(1175,8117526774614909304884),(1176,5839044633),(1179,977386680309416000),(1180,119307280253012),(1181,119305065365528),(1182,959376132037197876),(1185,35737349365785),(1186,954848892909838389),(1187,977386682524008512),(1192,3959857188),(1194,8523358268),(1198,125904350126132),(1199,9372054009103271493684),(1201,9150287705672744869909),(1202,136905774579798),(1204,136905574121688),(1207,262470492037476332793191841836),(1209,1153061707239014572),(1210,117110606028852),(1211,118210855846020),(1213,1121523864993710215),(1216,140200686010518),(1217,8523481113),(1222,69823350874141),(1225,119307280253014),(1226,972894631258988691),(1228,414377898989232148),(1231,17114325164),(1236,140203236565190),(1238,136903425425472),(1241,783716505653289012),(1242,77078171616901607065583668),(1243,35738288988177),(1246,118208641286196),(1250,8187715613),(1252,74357940935342691024519315),(1253,972894631258988692),(1254,7932807100959311429777),(1257,6174728257),(1258,5756068781163868618805),(1259,8117540287063797563444),(1260,262474421489161483198283268100),(1261,7969714102104837128325),(1262,7822068051783042080809),(1264,9076897068137361604660),(1266,1044953875101622408),(1268,572007736049934361),(1269,864776894657568821),(1271,468430991934496847),(1272,1148544913941127250),(1277,69824827506758),(1279,17047478477),(1280,4095636594410358423596),(1281,140200685658164),(1283,8523538497),(1287,67626274054214),(1288,959348643239198744),(1289,116009483796532),(1294,1121531562716307508),(1297,1837513183423201296),(1298,9445602264932789231649),(1300,2150158271677700482956648545353745),(1301,140203303690433),(1302,1153052362330136752),(1303,69825162911797),(1304,140750441676957),(1309,35737685065760),(1310,47830903496712),(1312,50581561843732),(1314,614084758375580213839393767544),(1315,140202162692303),(1316,414377898519330836),(1317,9445804950009255690412),(1318,8523579424),(1319,7969961794035753451544),(1323,609131789255725618004038811783),(1327,4685941398223551012902),(1329,515041091276038775815627964552),(1330,1040378796412575769),(1332,8523579457),(1334,117108257243269),(1339,7969714102104837251158),(1343,8117414155484079988869),(1344,108307600261140),(1345,105563585519641),(1346,69825297104947),(1347,13429779179795036676140),(1348,968391028141424672),(1349,8523259933),(1350,51682751021085),(1356,81915763957782),(1358,1035953266741813289),(1361,136905640886422),(1362,69825163092000),(1364,74354472222288771794862100),(1367,1040446),(1368,1040449),(1370,9224480056518695886995),(1372,9150242661430939549736),(1373,8523522113),(1374,382841706011574301),(1383,69824693051421),(1386,13825794191),(1387,136905708437720),(1389,4464575992129231691817),(1390,9150287688078209990676),(1391,117657945956485),(1392,66497856833787026402869393),(1395,118761685827731),(1396,1117010915222388856),(1397,14429765779),(1398,106115557081245),(1400,164713781448911313975101715432678474448902),(1401,8523087901),(1404,314470321470415540720478142508),(1405,1148538315932745878),(1406,3837386660635610390535),(1409,968391028141875336),(1414,972865490979594373),(1419,136904567349401),(1421,1783483730917580844),(1423,140200686010534),(1427,8523538494),(1430,5839167508),(1439,1144019871287713966),(1449,69824693149725),(1458,8523726910),(1459,140754602934444),(1462,140203236565158),(1465,770077),(1466,69823350931488),(1468,16711983257),(1469,1144032512986611838),(1471,8560262111843518054532),(1477,972886384317628497),(1481,2150145887743429963707073643675673),(1483,486445941139406884),(1484,1148555359906676908),(1488,2150190453584585897409895756611588),(1493,69825095966752),(1494,6107602976),(1495,46731391868947),(1496,14831829024),(1498,207993875794555023565875363844),(1499,127008492937429),(1507,1148544913472233662),(1509,14647097636780345917465),(1511,968383331761438748),(1515,69824693149749),(1523,105016044560416),(1524,69827176046639),(1525,696387),(1527,6308929568),(1528,14965973024),(1534,51682885181459),(1535,32038895664264827462058000),(1536,1153061709118423233),(1537,32039854998555396720312336),(1539,16711983319),(1540,1108007568553975958),(1545,8523702366),(1546,69824827482144),(1553,118761685926023),(1554,6174548027),(1559,468430992672677920),(1560,21103644601263457654040081686669410348),(1566,1459212463857246217),(1567,262463238002884740209696759812),(1572,468430992873545735),(1574,1148553159809441964),(1575,69827176292384),(1576,1787965337627713540),(1579,122060220833945),(1580,1751958533525987372),(1581,136354073288824),(1582,14942434715137905098818),(1583,59929692446752),(1584,35738289086489),(1586,67075914219597),(1588,6308495389),(1590,14905541226988472623148),(1596,1040453574142926998),(1601,136903425990740),(1604,122060287959175),(1605,8523726942),(1609,35738154827801),(1613,35737148137504),(1614,3837386693622905561120),(1615,10404369013426366930965),(1619,50581091942429),(1622,6308765725),(1626,1148538315999994054),(1632,67077457584181),(1649,84122774044758),(1650,1040413),(1652,140204444549336),(1659,972865490711117959),(1660,17047404639),(1663,139652338778144),(1673,5839126593),(1674,17114800357),(1676,9076770979996407218326),(1678,7969952820925654245509),(1694,6107619360),(1699,9003002018649834406021),(1700,9187469459386929922181),(1706,990910679572783237),(1708,135255434215631),(1709,544991084745760809),(1710,8523538499),(1713,8523210791),(1714,1022438075987951764),(1717,1062977070777933988),(1719,9076770979996205965462),(1721,140204444647640),(1722,9002984002601856114836),(1730,9003002018649833971859),(1731,9076798002144061571207),(1732,4362584112),(1733,8523489359),(1736,7969858218942449000512),(1738,14314894102872073764880),(1743,35738289143833),(1746,968378385436033159),(1747,977398225181523992),(1751,617010742813704212),(1752,9187469458837173674137),(1761,9076798003793396162710),(1762,712771),(1763,1777731),(1766,118757994471559),(1779,136904768659609),(1781,572014334059495469),(1782,139652943814862),(1784,127006345150630),(1785,1049456374747553926),(1787,69823350775825),(1788,1148545463832068262),(1789,105007723020317),(1790,88859885128367218314510342),(1795,8043753302521682133125),(1796,67076383744045),(1800,1143997876692246613),(1801,720660063086346385),(1804,35735805804564),(1808,19948751844240868136501252),(1810,5839167553),(1811,136905574121687),(1816,14905446628856040955950),(1819,292749920375586836),(1820,4362584093),(1822,122060287959187),(1824,454892702778335252),(1825,69824827367449),(1829,118211661512857),(1830,15369609380),(1832,7969952794534623781000),(1833,47833118089236),(1837,414377898989232157),(1838,5704687645),(1841,120960574496901),(1842,50581561843748),(1850,21103644578973282912289126157457293337),(1852,35738289135648),(1856,262474421489161483201370275844),(1858,47832312815641),(1863,12953575596),(1866,1144000075715551317),(1868,972895727750684808),(1870,779210706197250184),(1874,8523710556),(1876,391859901187923993),(1882,35738289045529),(1884,46733606690841),(1887,118210252030105),(1893,69824827531296),(1900,15503843494),(1902,77077581316609641717039261),(1903,1144050652847726657),(1904,9150287691928849522753),(1905,70126184012817578937352326),(1906,572013783364001814),(1908,12396576851988689985569),(1910,1107994921686679684),(1916,47834460495897),(1918,51683221176337),(1919,16711688345),(1920,22541666254865),(1922,47834460299289),(1923,46731190542358),(1925,1116976830026424440),(1926,85772108046369),(1932,2576168108166656024956687278940204),(1934,391835709717291015),(1937,66498890031595290337804420),(1942,15235268758),(1943,9371981942711529709673),(1946,8486529178192438960152),(1966,6308470801),(1976,105563585773601),(1979,7674566190327676338225),(1982,8560248631284225745041),(1987,238713322386694149),(1991,15089733919008555704326),(1997,391842306787057683),(2002,127008023134361),(2005,15053020596840021196866),(2008,5838733341),(2012,17114800344),(2014,1121522215524745300),(2015,1144030859222327349),(2016,7822144653114787659792),(2018,963853893275656326),(2022,17114800281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7940128d890015 0xdcc732402580f2 0x28601781e10aee 0xae403c800b051a) (w 0x32c0bb41e5804a 0x2842bb81e50197 0x1e415c800b004a 0x10472e8272804b)) (q (w 0x1464304826d115e 0xbc31286230c3a 0x397477c81f68143 0xbc31188af0082) (w 0x22b20bbc0a10016 0x189430e8a2b13e2 0x28400584d9005e 0x9415c80a182ee))) (q (q (w 0x16841bc81a0804b 0xee40c681228343 0x1d843ed87ef03da 0x7962bb8c250f3a) (w 0x7dc5d0806f047d 0x3cc07c830b0866 0x2ffc3f7818503da 0x75c72e87990ec2)) (q (w 0xaec01287a501ce 0x7da037c577005e 0x15dc2e18729087e 0xc2c239823e830b) (w 0x1ac41308c6509fa 0x39c300843f0876 0x39e151829d0aee 0x206c4298501115d)))) (q (q (q (w 0xb140c2835701ce 0xb04037829d0546 0x397403c8609004a 0x39c1074185805e) (w 0x6141d5806f115e 0x1e43048025005e 0x1f6c0db812280df 0x79461283f104c6)) (q (w 0x1e430480e78aee 0x48e16482c3059e 0x1ada0c2c025005e 0xc240fb85cf07ce) (w 0x3994524880d0e3e 0x397403781e7172e 0xa32037c577005e 0x15dc03780cb8196))) (q (q (w 0xb24073406f830a 0x1bc00582cf0586 0x9401780790c12 0xb0c16481e480df) (w 0x5dc47e80e7859e 0xbc03786230c4a 0x9b4005406f804a 0x1e401780250246)) (q (w 0x5de03786270baa 0x16442e28a25041d 0x22b43a883ab178e 0x7fc41541858aee) (w 0x7943a88a2c83cb 0x79c5cb880d0cc2 0x1bc33e82c1030a 0x94091800b0aee))))) (q (q (q (q (w 0x32c0bb8079005e 0x9401781230016 0x2b82065c57700f2 0xba42b881cb06fe) (w 0x7740374123858e 0x39a037c0cb0c3a 0x32c312806f11ea 0x32c050802f004a)) (q (w 0x1be06e8150804b 0x6fc1b4860d1029 0xbc043813d032a 0x54a050c3b5004a) (w 0x38461f8b1b00e2 0x318413d806500e3 0x22e446f83691f0e 0x9441881c7005e))) (q (q (w 0x53c03a8c3e80cb 0x84c6d240cb82aa 0x81c060823d0002 0x23dc19180ff03e6) (w 0xbec25583c506ae 0x30ba060c0dd0baa 0x39e4b784350abe 0xedc073845701c5)) (q (w 0x1de43c380cb0182 0x146420985d518b2 0xe640e38259072a 0x5f445c88df0183) (w 0x71c64d83b5010e 0x3142071c02f004a 0x1d60aa814f00ea 0x3140cd85a10155)))) (q (q (q (w 0x2ae07f8c51033e 0x2ac19f83410041 0x37419181df15fa 0x146420984ab00ea) (w 0x1e643bb877f05f6 0x39e4161826306ae 0x38c1e189b71b3e 0x5f445c88df00ca)) (q (w 0x71c64d83b5010e 0x19601780251062 0xbec3cc806f00e9 0x318473c82c30826) (w 0x1941c9899f1b12 0x28441881c71936 0xed445c88df010e 0xbc012851911ba))) (q (q (w 0xda411c80e680cb 0xe4c1cc82a512de 0x48a037c1b704b2 0x26dc1df881506d2) (w 0x1bbc45c88df00de 0x1dbc1da8025010e 0x1be01781b71936 0x32c038cf8700e1)) (q (w 0x6dc64d83930182 0x68464f80748143 0x98c4b787990f0a 0x20c405083c30586) (w 0x9643b78c9b00de 0x17144938569195a 0x237c0328591036e 0x9446e802f1172)))))) (q (q (q (q (q (w 0x1be161807c80cb 0x1d601280650199 0x1bc4192859d0375 0x1f406b883080fb) (w 0x237446f839300ea 0x1f6012806511b2 0x72c2ce81bb1c25 0x1ec01288d90ae2)) (q (w 0x1f44db881500ea 0x236446e83b5010e 0x196012802f00ca 0x19f41df83930169) (w 0x1d60db806506d2 0x1d453281951061 0x94017806511b2 0x1f60f3827480eb))) (q (q (w 0x33041ca8927086a 0xe4c15087090b3a 0x9ec51d83bf0586 0xbc032836900ea) (w 0x642050c1b7004a 0xe4c14789b71f82 0xdfc1a782a11732 0x20c42b883c71366)) (q (w 0x237c4e9856909b6 0xbec012802f0cfa 0x19404380750142 0xb6203ac3b5004a) (w 0x18c446d86a30cc2 0xf1426982c10372 0x16cc2d881b7002a 0x183440a80650cfa)))) (q (q (q (w 0x286012802f06d2 0x1fbc24d8a0f150d 0x1dbc62c896f00fa 0xda41aa89270b92) (w 0x9ec1df83c50586 0xda42c888b911be 0x23640db8025005e 0x28601280750142)) (q (w 0x20c40ae812313b9 0xbc01288d914ca 0x5ec70940ab8dda 0x28a440a81cb14fe) (w 0x4dc2b883c706fe 0x1be43b784db1062 0x36401788b911be 0x9405581b705f6))) (q (q (w 0x249c2b4856d1936 0x2840db85c50b92 0xed404380750b22 0x1960128065005e) (w 0x6dc56a8f771475 0x107c5b680910396 0x13541da80871352 0x3641b4860d102a)) (q (w 0x188c46e862511b6 0x1d6012802f00ca 0x71c649827b00dd 0x3641b480751062) (w 0x6e446c88b911be 0x188c46e862511b6 0x196012802f00ca 0x2bb42c88b731099))))) (q (q (q (q (w 0x26041148067064e 0x4f428681831d7e 0xeac378802f0ea2 0x19e01280651152) (w 0x1dc46d812b15e1 0x205423b84bb0c1e 0x1a0c38a8497002a 0x1d1c3a282e3070a)) (q (w 0x1bc4017875116ce 0x6c403288a90756 0x294104406f804a 0x18f4726866b035a) (w 0x2b6c11c844880eb 0x15a4260807511b6 0x249c2e285c9002a 0x1bc2c885b30b62))) (q (q (w 0x21340d882591f0e 0x22a43a888df0ed6 0x104017802500ca 0x22a446e80671062) (w 0x17ba033c02500ca 0x9dc0ef82950c7a 0x1b04180830d075a 0x3cb446d82f10d9e)) (q (w 0x1d440dd810f1302 0xd5c02783ab005e 0x9437880651152 0x22a43a881830b3a) (w 0x236437888dd00ca 0x236403d802500ce 0xbe01288dd00ce 0x94032828b1151)))) (q (q (q (w 0x392c6114025805e 0xbe3a883ab0a1a 0x29b429a8b0312ed 0x14ec272813d012a) (w 0x7041b7809880cb 0xb04035825280cf 0x25dc4ca824680df 0x291c29d84f1048a)) (q (w 0xbfc4e487de80eb 0x25dc49e8075125e 0x247c6c3852f0ba6 0x1394377853b002e) (w 0x111441d407b8856 0x2a64411408784be 0x172c2b4857f0a1e 0x944260802518ae))) (q (q (w 0x1004047845509aa 0x38f4092820500ea 0x14ec6048d870a5e 0x9427286ef0812) (w 0x278449e85388133 0x132a050c42b09ca 0x28409f8001023e 0x223c21582fb0b12)) (q (w 0x26637780250132 0x367c09382c900e1 0x1c61b481c71926 0x1c41580671045) (w 0x214428288468143 0x2ae2828834814b 0x2d6052876b1056 0x279400d83571481))))))) (q (q (q (q (q (q (w 0x91c06e803d0ad2 0x1c5417b8d470066 0x31341d58c010d76 0x1d420080b50ea2) (w 0x361c2978e3d040a 0x315c29d8a47002e 0x9404c84e50dde 0x945db807a8037)) (q (w 0x45400e401b8036 0x3840958146803b 0xce0d8815502a6 0x365201ec2ed0385) (w 0x2544f2407b98b2 0x16c400a853f0812 0x266012801b0b66 0x38e41c980190669))) (q (q (w 0x112c29680751046 0x14ec1fc84cf07b6 0x9404c882b0812 0x16cc2d880150dde) (w 0x74c44840198036 0x2794225809300ea 0x102429d83f9099e 0x9400c82dd0132)) (q (w 0x6c2d985b1002a 0x24e1b489ea8033 0xe5416484350135 0x14141df83c50732) (w 0x25c23b80a50afe 0x5429f865d0126 0x9400d85b30b62 0x266211881c8127)))) (q (q (q (w 0x211c0f3857f194d 0x19742798093068e 0x16cc2d880150a7e 0x2aa049c0250036) (w 0x20ac012853b002e 0x62049c0190126 0x94049853f005e 0x161c20384e68137)) (q (w 0x20d41c883751046 0xfe429d8019002e 0x16cc2d880150136 0x20da052c0250036) (w 0x26c052862310de 0x16c400a80190126 0x3dc200cc01b0b66 0x4141024093836e))) (q (q (w 0x14b405c8163013a 0x244268844d084a 0x14fc1fc865d04a2 0x16cc2d88015004a) (w 0x81204dc1a50036 0x101c68c844d00ae 0x208c26880750ce2 0x6ac29d83f9100a)) (q (w 0x9400c809b036a 0x16cc2d880150dde 0x39452b40198036 0x275c3438a1112ee) (w 0x247c1fc8d750152 0x1bbc00c842b0a76 0x16c400a802509ca 0x37e200cc01b0b66))))) (q (q (q (q (w 0x102422a409b844a 0x143c06e815500d6 0x17142e485690982 0xfe429d80190b22) (w 0x6c2d985b1002a 0x8e4601409d804a 0x212442a8bcf10a2 0x14d403a876b0ada)) (q (w 0x3740a78f01024a 0x17242b481db0a1e 0x164427286ef0b8a 0x14ec04e801908ee) (w 0x16cc2d8801507f2 0x204ec0250036 0x1a1c072897714ae 0xfe46ba89d70152))) (q (q (w 0x274215853b123e 0x139437780190362 0x16cc2d88015004a 0x3a5447240198036) (w 0x40408687f88037 0x93c01180b6813b 0x7e412d40239056 0x2a6304827c814b)) (q (w 0x2a12055c1cd07a1 0x25ba05ac2f107a6 0x97405bcaf90e6e 0x542e980d08173) (w 0x29144e588cc8183 0x14ec4388925048a 0x2ba468c40c589ca 0x255448686ef00ea)))) (q (q (q (w 0x216429d8d550a76 0x203ac36911c6 0xbbc42d81091846 0x352436d85ad09ca) (w 0x32e2a084e5001e 0x32c177868d11c9 0x1d42bb85690afe 0x1d62b485770afe)) (q (w 0x32e41a811110a1 0x35bc0ed83f90181 0x352436d89d50242 0x1394233853d001e) (w 0xffa007c6e90062 0x1b6c0078d851846 0x26b427285691a92 0x22a2007c57700ea))) (q (q (w 0x150400740c18aee 0x3362bb88e4801f 0x238a068c53b1aa9 0x15fc42c85770562) (w 0x35c5748c0881af 0x3c37b857711c6 0x38e0b9824681af 0x14d46118a4512ee)) (q (w 0x27fc0688ae90a76 0x21642b486f701ae 0x15dc47184e50afe 0x672068c00f0e5a) (w 0x31442c40d782da 0x238c068890d0afe 0x3e00785690aee 0x35bc29985651199)))))) (q (q (q (q (q (w 0x39645d885881a3 0x238c42c8da70559 0x51428c85770afe 0x39e03a88b5001e) (w 0x3bfc03a857f108d 0x30207fc00f01ce 0x3bfc2b480ff1b62 0x3e03a800f01ce)) (q (w 0x2244227838d018d 0x216416e8ce5121a 0x161c2c2801480eb 0xd841b98798818f) (w 0x9142c3801481cf 0x31629d80c5148e 0x1bdc3a8815b08e9 0x6c40078a4c81ff))) (q (q (w 0x3fe07f890d021f 0x118c4ff84f10165 0x107470340b389ca 0x13c4047840108da) (w 0x20f407f8074822b 0x30244f2862c80eb 0x38dc0aa812500d6 0x71c29d898d121a)) (q (w 0x3fe37b80eb116a 0x3c07f899911c5 0x102407588b506ce 0x42433880e281d7) (w 0x308c57480010a6a 0x139429d81150dee 0x238a075c0eb10b2 0x20f445a80eb1d72)))) (q (q (q (w 0x1dac42c407580ea 0x1f7413840eb907a 0x3446f684f1148a 0x2cc37b8c091ade) (w 0x2ce272853b1846 0x10742648daf0899 0x49457484f10802 0x14ec06281b10166)) (q (w 0x8fa068c0eb107a 0x173c0f589511742 0x26430e806b1202 0x1074264844b1c0e) (w 0x2ba4278840108da 0x31447c81e70166 0x234448280170a76 0x3ac06880e101de))) (q (q (w 0x238a04cc075107a 0x31604c80b39cba 0x3cc780837b103d 0xd5c2f2890d0ea2) (w 0x1d400788b50b86 0x216441e809911c6 0x2644718eb9018a 0x24ac4864075907a)) (q (w 0x31617280ba8133 0x292068c1050101 0x16cc20a40a58902 0x3fe11a88f881e7) (w 0x1940b382fd11c5 0x254486813d0dee 0xb7406f80750a86 0x37e45a80750812))))) (q (q (q (q (w 0x22d406f802f0695 0x2a22017c0750a86 0x21640e08075001e 0xbe42c802f0166) (w 0x3e942b086d11ab1 0x108c3798543027a 0x1b4462d87c08167 0x37e259890b196a)) (q (w 0x5a40b281010101 0x48e3a88a308243 0x150c01782ad1169 0x1074251412780ea) (w 0x1d2095c5430992 0x23e209bc02f091a 0x113431e83ef0aea 0x150c264841d08a6))) (q (q (w 0x244235856100ea 0x4f437b8df7103e 0x1d42a1802f121a 0xbe0938901026e) (w 0x3fe1b4852301fd 0x3fc048860d103d 0xda403a8543001e 0x3cc1ea88cc81ff)) (q (w 0xbc07f813d028f 0x1d42a18127026e 0x3fe03a80b3005f 0x18c4211854301bd) (w 0xbe03a802f01fe 0x22da03ac46b0a69 0x37e017805d021e 0x129c07fceb91f7d)))) (q (q (q (w 0xbbc11a88fa821f 0x3fc087801706d2 0x37e017800f01be 0x37c4158a2f107d) (w 0x33a4017805d001e 0x3e01786470a82 0x3a643e581a517e1 0x158c38186bf1906)) (q (w 0x191c2a286e9012a 0x2a8c0de833681bf 0x4f44b4897b0d82 0x191c2a286e90062) (w 0x3e017800f01be 0xa42017c48502b1 0x12bc18180df82d6 0x5d413b40ff8e5a))) (q (q (w 0x73c1478e9c821f 0x1cc12d881f0422 0x7c077814d00d6 0x2ff407589271d02) (w 0x4b448289310b4e 0x10242ce883d0362 0x22d4477890105ba 0xfda039c017001e)) (q (w 0xc640c98af906e6 0x245447140eb8e16 0x167441e812d00e6 0x63a039c00f11de) (w 0x2bb474780d5051e 0x37c419b8109018e 0xc0c47188590752 0x23c55c8ecb19ca)))))))) (q (q (q (q (q (q (q (w 0x154476c8255121a 0x1cc37a82251456 0x23bc45a840905ba 0x1ce41e81b1001e) (w 0x125c35282bd15d9 0x249c23040d585da 0x1d4469e890d1dca 0x27c14b8e8f01aa)) (q (w 0xbb40e780bf017a 0x1fc035881f09aa 0x3a1442c81530c1e 0x240400688e3002e) (w 0x4b445a890511a2 0x23bc2ce883d0362 0x43a006c073001e 0x27c14b86a30d02))) (q (q (w 0x10a424c80bf119a 0x118426a82ed039e 0x183c03f806b103e 0x216400b892702a6) (w 0x3b2c6728d3d11c6 0x343188a2b121a 0x23440d8859d00e6 0x23bc09688b5120a)) (q (w 0x2ba006c83d001e 0x394c0064073801e 0x2be00788ef107a 0x3c4778edf0019) (w 0x1b442188d64817b 0x89448582370c2a 0x35620486f10cfa 0x26c48089271d01)))) (q (q (q (w 0x14943a48905081e 0x2f407080ef0812 0x4b405781c700e6 0x3c477800d107a) (w 0x172424d89308137 0x17142bd807f08c2 0x23440e387490136 0x1cc00788ef120a)) (q (w 0x3942006c00d107a 0x15dc04c409b8a92 0x2c3446b872e8133 0x238c49c8859039a) (w 0x34486809919ca 0x17142bf80e48133 0x1d4401e881f036a 0x22d4039800d0132))) (q (q (w 0x27c74783d080e7 0x3c2c25c409985da 0x2fa04fc549096e 0x24426a82ed0132) (w 0x238c76581b5103e 0x3c477890d013e 0xdd442c81cd06ae 0x48c00688b500e6)) (q (w 0x1cc1ba8859039a 0xb2039c00d116a 0x121411283370532 0x41400e402d8dea) (w 0x24341778072803b 0x59c10f801c8133 0x102400888d7013f 0x1bc4007809502ae))))) (q (q (q (q (w 0x2be00685490132 0x34741058df31ef9 0x13542a48e630802 0xd9c2bf8e64817b) (w 0x2bc0f3807310b2 0x205fc01711f2 0x107c21388cd02e6 0x1af4368851081cb)) (q (w 0x240446b80e50966 0xe442b486211cc6 0x2bc00b88f9046a 0x444039809906d2) (w 0x342a480bf0cba 0x3471288e2801b 0x36039800f11de 0x20fa039c1350101))) (q (q (w 0x22b204cc8b71dfe 0x20fa057c8351dfe 0x20ca05fc8fb16f2 0x21400040e582be) (w 0x3c1194085811e 0x43e1778105801a 0x43c47889650df9 0x43e007800d11b2)) (q (w 0x13cc00785e30209 0x129c4544105821e 0x412087c00d00ba 0x1492087c10f1df2) (w 0x3be07780e11d02 0x1d242e2814f0af6 0x237c0e3859d025a 0x1bac37f86db11ba)))) (q (q (q (w 0x3411081050062 0x43c0828ea9021e 0x43c50381048247 0x1d240778e18824f) (w 0x3be2cd8aa50af6 0x3ae409bc4a711c9 0x43c091874d024e 0x5c47d410f801a)) (q (w 0x17450388ae8247 0x49e082800d0062 0x30a00ac4d30029 0x28f2094c129025e) (w 0xfbc1f28ee300d6 0x514018800f0bc2 0x191c27989370db6 0x173c087862103ce))) (q (q (w 0x1740938017115a 0x4be0d88105001a 0x43c0e3812901dd 0x304c0978105024e) (w 0x3be082859b1aba 0x3bc00784911151 0x30a093c00d00ba 0x3c747cd88b911be)) (q (w 0x49c0e380ef17de 0x30e082810f0b36 0x17445b86fd1151 0x3be4061800d0dd6) (w 0x1bf446e40ef820a 0x13e2093c0311206 0x239409185470c42 0x1bac0618127021e)))))) (q (q (q (q (q (w 0x2762091c0ef001a 0x1a2c09141298af6 0x4a42e24123801a 0x34f47c3859d1f36) (w 0x43c0e3812311be 0x1bac061812701de 0x4147548105001a 0x379c41f40c381de)) (q (w 0x41600b883481df 0x43e02e85551055 0x43c177864701dd 0x1b6c6b980c3001a) (w 0xcac061893b001a 0x20d2077c0c3001a 0x174415864709f6 0x43e06180ef001a))) (q (q (w 0x48e2e28ee90b81 0x17441580f5021d 0x43e06180ef001a 0x43c0068b79015d) (w 0x255405f40af8186 0x3f340618369001a 0x2be087800d015e 0x211c0d2854d1b21)) (q (w 0x1740778acf1d96 0x30c087800f01ca 0x3f3404c400f801a 0x43c061800d001e) (w 0x3bc07a80ae801b 0x75c45c400d801a 0x17fc0298600801f 0x26610e833280a7)))) (q (q (q (w 0xd421686d311c1 0x121416e849504aa 0x644744035844a 0xaa406940af9206) (w 0x322c489856d1b16 0x168c2f2898303c6 0x17ac38e40c38e16 0xdcc332823a81cb)) (q (w 0x3d6329831881df 0x43e45b80191155 0x21a093c8fd09b5 0x20ec15d856d01ca) (w 0x2d92043c2f312a2 0x2422072c6770742 0x2352094c8eb0032 0x13a2097c8bd0032))) (q (q (w 0x16fc0cc414d800e 0x167c2b68c3112de 0xc0c47641518e16 0x7aa0acc6f7027e) (w 0x4744fd415b8b9e 0x358c2ab411d8e16 0x576385800d17d2 0x239a06fcaeb01bd)) (q (w 0x22e20b5c8fb0032 0x2b9c0eb80850a2a 0x23146e388bd0846 0x31c08d80d4810b) (w 0x31e1128ed9044e 0x14ec28a808f16f5 0x6bc73a408f8f4e 0x173c617804a81ab))))) (q (q (q (q (w 0x46e45e827c8097 0x14c6fe86750831 0x1e543c7879d0f9e 0x21604280c280a7) (w 0x2140b6c0f509b5 0x216c00c884e810b 0x89403480de82e7 0x9400b80fe80d3)) (q (w 0x2bc087806911e2 0x23c2034c00d010a 0x239206fc5e3018e 0x3ae406f8019011e) (w 0x1dac057817300d2 0x2392034c085001a 0x103c017408f804a 0x49c498865b1212))) (q (q (w 0xbe042806909b6 0x1a61da865b09b5 0x3e3a042c4811ad5 0x1184601828300da) (w 0x9642bd80b70066 0x17942d189830326 0x8642c7406d8362 0x2dc1f080091182)) (q (w 0x198416e86a28013 0xdcc077823b115a 0x19cc20480170012 0x9642bd8c8b0982) (w 0x3942d189830326 0x167c30481b10bca 0x26017870b001a 0x167c004800f00d9)))) (q (q (q (w 0x2601786090e16 0x19c408480e315cd 0x13bc08a81c516f6 0x23c12580190a76) (w 0x240b9810f0f52 0x26006876b0c12 0x187c2e78c2f010d 0x77c330808502d6)) (q (w 0x254441d80e10af6 0x23c09785590576 0x187c025406d801a 0x1e543e7878f0052) (w 0xa7c177806d0f3a 0x318432d8c9304f6 0xed41b481c71d72 0x26006802f0012))) (q (q (w 0x1722014c57b1f55 0x3822025c59913de 0xe8c0d1406d8366 0x38843ad80b10f6e) (w 0x53c20b8bfd0b92 0x99c13281530042 0x6c44988dc50b3a 0x240b684db025a)) (q (w 0x260048069005e 0x346ad8adb0185 0x300c03b8032805f 0x5c01788c10067) (w 0x3e1c2b684490b46 0x13cc2f2857b0362 0xbe30489831b16 0x15ec2b68d8b0065))))))) (q (q (q (q (q (q (w 0xce2f285a31306 0x24017800f0c12 0x357407a8032801f 0x183a007c009001e) (w 0x16843eb8c0318a2 0x1c8c33185c50b96 0x92c29d839106c6 0x18947c3825900e2)) (q (w 0x4bc094801702d6 0x2392017c1b1001a 0x4a401780250f52 0x3e0078009001a) (w 0xb6411a848300f9 0xbe1b4800d0c4a 0x79c11a877300f9 0x3a019c00d0c4a))) (q (q (w 0x1fc511406989b6 0x23242ce81b10b92 0x183c034845f08b6 0x260078009025a) (w 0x2400680190569 0xe7c2b9857c801f 0x56c11d89130cc6 0x1c01a88371e6a)) (q (w 0x20fc2d1870b1072 0x5c082800d0032 0x24007882b0012 0x1a60648830801f) (w 0x20fc41c8007001e 0x3e004800d0032 0x29c08480d70fb9 0x14c00088051892)))) (q (q (q (w 0xe4c1d084ef008e 0x3cd42e789130046 0x102441c8035106e 0x45400b81051056) (w 0x6441f85a30a76 0xd5c004800d1066 0x208c1b4836106e6 0x2011c00906ea)) (q (w 0x8c0344035827e 0x20fc41c8007001e 0x2400688330032 0x8e204835e801f) (w 0x31c0504053801e 0x24012801701fe 0x24029883f001a 0xda40a8892a80a7))) (q (q (w 0x1c60048839000e 0x20140da825901d5 0x208c038882b008e 0x2a2c1b5806103c6) (w 0x1542e7870b1bd6 0x20dc2048007020a 0x166c006800900a6 0x13642fd4047801e)) (q (w 0x20c203bc07900e3 0x20dc2cd8077008e 0x11e007800900a6 0xf143b7857b07c5) (w 0x274c689804b04b2 0x1c4158369036e 0x14c41b80551072 0x24023883f004a))))) (q (q (q (q (w 0x922025c00f001a 0x130441186a90cc2 0xf640c1843d1dba 0x184025875105ba) (w 0x5c02984090de2 0x24023883f004a 0xb4a007c00f001a 0x280410d8d8b1dfa)) (q (w 0x1e543c787610f42 0x79c4a880ef02ba 0x168c64580091072 0x11e006800f0c4a) (w 0x3904109813f0169 0x7c015823f0002 0x11c2ba83f5187a 0x308c33187230b46))) (q (q (w 0x1394282839106c6 0x1e7c3e484f30a76 0x79c4a8883902ba 0x3c41a862501de) (w 0x340048019107e 0x20fc41c800700d2 0x20cc00680090032 0x5c14d402b8012)) (q (w 0x20cc00c883f0056 0x1032015c00d0012 0x117402880470d62 0x20e4019837303ce) (w 0x78c3128079005e 0xac385800f0b36 0x33fa023c00d0012 0x9bc0bf8027036a)))) (q (q (q (w 0xc6407387c3008e 0x20e4003872d06d6 0xbc0f389510a32 0x189403c803306e6) (w 0x34004802b001e 0x130c1ef8892804f 0x17142e4872308ca 0x16740da84c504b2)) (q (w 0x20fc3a88497100a 0x79c41c8061004e 0x208c017882b06ae 0x189403c803306ea) (w 0x24006802b001e 0xf346328718804f 0x13642cd870b0c46 0x20c441f804d00f2))) (q (q (w 0xac0138105004a 0x26006800f0012 0x484671808b13b5 0x5140a6400f8012) (w 0x20412b40278012 0x55c0168013026a 0xae2428009044a 0x240b280d102d1)) (q (w 0x240a282b6808f 0x59a026c6090097 0xaa01bc13d006e 0x7401b402b89e6) (w 0xaa01bc53f0a3a 0x240a2800704fa 0x26a028c3b50cb6 0x8c0154053839a)))))) (q (q (q (q (q (w 0xde01b88aa8057 0xb424a808b19c5 0x1440158037090a 0x22aa015c2250012) (w 0xf3c45b4027804e 0x34015802511ca 0x17e401380230057 0x25428d40238056)) (q (w 0x9fa013c4850012 0x3a015c009028a 0x8a007c009039a 0x8e00482d5004e) (w 0x2425c8073008d 0x4447318f22804f 0x31a42e288470ad2 0x152425c81a50b3a))) (q (q (w 0xb600480950012 0x398c37d80dd1e45 0x1c23785690af6 0xda40048549028a) (w 0x1724261807a806f 0x196c14f80370b32 0x34f451d83bf04f6 0x9c0d28369012a)) (q (w 0xb601680090a92 0x27a01bc01d02cd 0x2542a4801116fe 0x10bc5c540478812) (w 0x398c2b4820b0b96 0x123c2ae80010802 0x69404a80530046 0x1460048549004e)))) (q (q (q (w 0x33e442d8f5d1041 0x152401381d100a2 0x24016809500a6 0x1bc40118046804f) (w 0x9e004802711e2 0x11e05582430661 0x13bc0088b7f006d 0xb42a480950812)) (q (w 0x12a008c0090046 0xb6008802711d6 0x22ac04a80530671 0x440138009005a) (w 0x216c1ba81ee8023 0x96c1f981df01ee 0x125416e821d014a 0x3cbc06684fb116e))) (q (q (w 0x239403c80950c3a 0x3401180110006 0xac46e40278012 0x1c42c6402d91fa) (w 0xb4177859b1152 0xde01380110046 0x9c00880230059 0x6ec023884c805b)) (q (w 0x4459383931516 0x9c004859b05ba 0x166c03b8037005a 0x23c2013c02d004e) (w 0xc016c009050a 0x9c00888d9001a 0x9f442340038046 0x460048145000e))))) (q (q (q (q (w 0x444c68a8d1151 0x19428c86090b46 0x25474c81a50dee 0x4600180090a86) (w 0x4040868487149d 0x150c04a8167028a 0x240088027827a 0x8741d940118006)) (q (w 0x13b45758171066a 0x2aa201bc6f70606 0x3a640b381a501ba 0xc004813d0dee) (w 0xc0138008808f 0x239429f8046804f 0xbc41818abd0102 0x3400180190012))) (q (q (w 0x37ec19a404786ce 0x9c0b98367008e 0x3428c8011021e 0xc004813d0dee) (w 0x9e2a180088023 0x241c19a83c90689 0x96c2b0821d0292 0xb74204812b05be)) (q (w 0x2540b38e990dee 0x1940b38945027a 0x340118019012a 0x3c004813d0dee) (w 0x9c00880030a32 0x1f744bb40038006 0x16e46f685651cc6 0x308c00e800f98ae)))) (q (q (q (w 0x35bc68c800d0032 0x1464026401189ca 0x4637b80108047 0xb6a013c009027a) (w 0x11e4ff85610962 0x85c05a80050621 0xb2c0f0823d0426 0x15ac05988af016e)) (q (w 0x17242e289270986 0x51400381b51756 0x1824004813d0032 0xc0c985a30a32) (w 0x2a0402d4005801a 0x4042b084d70bb2 0x11ac03a840b01ba 0x211c002880f139a))) (q (q (w 0x1bdc00c85a30bea 0x8c4548009027a 0x3a002c00d004e 0x1bdc2728d191ade) (w 0x3400c8009027a 0x17244938a28801f 0x6dc0048145000e 0x1f4c23b82468047)) (q (w 0x16442d085311b86 0xd947188bad0046 0xf0c1e28399072a 0x23944e68821059e) (w 0xc0a28007001e 0x1824004813d0dee 0x3400c8519036e 0x315c2c88c68801f))))))))) (q (q (q (q (q (q (q (q (w 0x6c72d40238012 0x5cc1b3802311ca 0x6428c81b7001e 0x11c644400f801a) (w 0x40408689770106 0x4f437b809d0222 0x3c00680190012 0xefc1cc841a8047)) (q (w 0x514003801d008a 0x146430480090006 0x266200ec36701ba 0xd9c00e88e50036) (w 0x3c06e802302e6 0x3400c8519036e 0x3428c8005021e 0x22002c0090a86))) (q (q (w 0x23f413e400f8106 0x1584379801b9206 0x109429884530962 0x187400c8145000e) (w 0x4ec001800d0c46 0x6a007c00f0012 0x6e0048145000e 0x240468001097a)) (q (w 0xc00686230032 0x34311801a803b 0x12c42b0401b8006 0x6c2118c7908a6) (w 0x64004800f003a 0x4f437b861d001a 0x242a180050012 0x640598008801f)))) (q (q (q (w 0xc0028623115e 0x2132002c00f001a 0x51400382cd1516 0x150c008400f8012) (w 0x3a008c009027a 0x240028543055a 0x39740b9400f8022 0x6428c800f11ca)) (q (w 0x142a182ad001a 0x23ea002c0110012 0x1834001400f812e 0xbe4278401186d2) (w 0x58c671801b8802 0x72c08885490122 0x213c0048011102e 0x2f5c4784011800a))) (q (q (w 0x34008802511b2 0x25c0044011800a 0x152453b8164803b 0x244558111039a) (w 0x8e0028011109e 0x2c011802d11b1 0x19a005c0050022 0x460048145000e)) (q (w 0x2a2c12540238016 0x2e01180050016 0x2404b802f1031 0x2c1b4860d00f2) (w 0x6c3f540238006 0x2440b181350272 0x1e4001802f0a92 0x240e581110016))))) (q (q (q (q (w 0xa011c023003a 0x9e0058079005e 0x9c011801d10a1 0x4742fe8a5e8047) (w 0x96460a896f01a6 0x51400381b50326 0x78c18c836b0012 0x2c38580030b36)) (q (w 0x6d462f83a4804f 0xd1c40789470066 0x167400180790012 0x2c34000402d8016) (w 0x4442a484b719ee 0x444016802f839a 0x2192016c0230012 0x251c04881630036))) (q (q (w 0x1e401781cb0222 0x8c01680090016 0x373404680008037 0xa9c2a484b70972) (w 0x214401983630e46 0xc03c8549012e 0x6e00d800b0012 0x27bc26340118022)) (q (w 0x16447ae85c11036 0xeac01e87450fa2 0x1c241a386f10ea2 0x2714019806d001e) (w 0xdd42bf82491516 0x6c00180790012 0x2392008c0110016 0x4446f80250096)))) (q (q (q (w 0x6e006800b00f2 0x13541e884590d45 0x1e401288e505da 0x4400d858d0016) (w 0x2052011c00d000a 0x19cc0e68023004e 0x2c9c18c884d0726 0x94472863d1516)) (q (w 0x1400d858d11be 0x2c03c80110012 0x137440a4023801a 0xe4c0138357039a) (w 0x2a2c5938033109a 0x2394001802311b6 0x2c03c88df004a 0x14008801b0b1a))) (q (q (w 0x239a008c009001a 0x18940028009012e 0x6e001800d0022 0x21440178a07068d) (w 0x189400d84f31516 0xc006801d0012 0x233c0b1401b8022 0x13547be81cb0802)) (q (w 0x214406588190122 0xd1c1b480670c1a 0x152400d800f1456 0x1874003801d153a) (w 0x34008862509e6 0x3e00481450006 0x137c06981971829 0x184c20789fb0a4a)))))) (q (q (q (q (q (w 0x1bd448981e30ce6 0x166c1b583190ba2 0x1c47288dd0e16 0x188c30e8009028a) (w 0x3c01280030022 0x227a00dc00b001a 0x33fc0da851f081e 0xfbc1a48ea519f2)) (q (w 0x2cb4220806d01f2 0x2c00d84d90aee 0x4431186250012 0x3400780250006) (w 0xac47d4005800a 0x9400288db11ea 0xc0088625001e 0x4f415f4003801a))) (q (q (w 0xc01c8832800b 0xbfc08583208013 0x11f4222400b8006 0x1bdc08b8004801b) (w 0xabc42240058006 0x3e111825504ae 0x6dc4a1806f02a9 0x6e240800e8023)) (q (w 0xa41ae80b906ed 0x29a45ba857b0ada 0x76385859f0b46 0x32011c543028d) (w 0x313c2e285cb0b2a 0x9e0e38eca801b 0xc82015c0030639 0xc192402d8006)))) (q (q (q (w 0xce001831e805f 0x1a1a01cc0030635 0xc081403d8006 0x11e001810a808b) (w 0x47a025c0030225 0xc202404d8006 0x14e001842a80a3 0xbea02ac0030955)) (q (w 0xc101405b8006 0x1a6001820680cb 0xdfa036c0030c21 0xc31d406f8006) (w 0x1ce001852a80e3 0x1b6203ac0030ca9 0xc37140778006 0x1f600186e680f7))) (q (q (w 0x1dea03fc0030e25 0xc3c040818006 0x216001865e8107 0x2ed2043c003111d) (w 0xc209408d8006 0x25e00188408123 0x21d204dc00310e5 0xc2c5409d8006)) (q (w 0x2860018898813f 0x231a052c0031141 0xc3b440a78006 0x2be00189108157) (w 0x2572058c003123d 0xc47f40b38006 0x2de001895e816b 0x26ca05cc0030781))))) (q (q (q (q (w 0xc4da40c38006 0x32e0018974818f 0x8aa068c0031405 0xc4f040d38006) (w 0x37e0018a1081af 0x26f206cc00301b1 0xc19e40e18006 0x3960018a1281c7)) (q (w 0x69a073c0030ead 0xc50e40eb8006 0x106001804081df 0x41a07bc00301f5) (w 0xc0ec40f98006 0x3fe001842081f7 0x45a080c0030ae1 0xc1c141038006))) (q (q (w 0x41e0018118820b 0x13a084c00303f9 0xc118404f8006 0x436001838a8217) (w 0x1d7a088c00303f5 0xc17441138006 0x10e0018042822b 0xb1a08bc00303e9)) (q (w 0xc18b41198006 0x47e0018214823b 0x6a2090c0030795 0xc29b41278006) (w 0x4ae00182b28253 0x162209ac0030a2d 0xc1c0413b8006 0x5260018512828f)))) (q (q (q (w 0x3a20a5c0030295 0xc15240e98006 0x41e08380008007 0x6bc1de876f01a9) (w 0x238a06ac70b073a 0x94478414d811e 0x9441f414f91de 0x43c45a4151907a)) (q (w 0x20c400d80fa821f 0x48408f8109002e 0x2cc08e800081f7 0x54208ec10900aa) (w 0x47c1ab80171256 0x20fa0abc13b023a 0x160c0ab8d1514d2 0x48409d811d0172))) (q (q (w 0x4740a8415781f6 0x1e430e8ecb001e 0x47c08480170df2 0x6c08e415b8012) (w 0x6e08f8109107a 0x2e468a8b53017d 0x6c23c800f023a 0x175407d815702b6)) (q (w 0x6dc090811f0212 0x23c30c892a8037 0x1ac240825a811f 0x4241e282c102aa) (w 0x48406e811f06ae 0x200dc01b036e 0x48402d80a701f2 0x1cc10e82548173))))))) (q (q (q (q (q (q (w 0x22a4240807385ba 0x6c08f8109002e 0x20ac0768846817f 0x4ec0a3811d0172) (w 0x6c08f83570dee 0x10441e40ed817e 0x22da090c82b01f7 0x2a0c01281559d96)) (q (w 0x2fc00b8121116a 0x22ac00780b9023a 0x47c240807301da 0x552090c01b0212) (w 0x4844158a831a2a 0x47405c80731156 0x47c0848481001e 0x3e07680bf0036))) (q (q (w 0x1e7c014800d1d49 0x22e42ea859f1936 0x23740cc839b0e16 0x3c0db80d9002e) (w 0x5c0a685190c12 0x345400e88e4801b 0x22e428c8609036e 0x5c00680d911ba)) (q (w 0x6e08080d6801b 0x2fac0c68c5d17dd 0x326c0cc839b0f3a 0x3428c8609036e) (w 0xdbc0b9401d801e 0x35c1c98101077e 0x1540598ce30006 0x7437b81b7076a)))) (q (q (q (w 0xec1e140298a32 0x326c5c98bcb0ede 0x34097802902a2 0x3c0db85190c12) (w 0x3b8200ec01d002e 0x2cc46b80d70202 0x3437b83b500aa 0x39e42d44029803a)) (q (w 0x36448088d1036e 0x160400782c9003a 0x2f2c007403b801a 0xec495835d0f32) (w 0x18240db82c30592 0x20f4468800d0a32 0xf0c00e800f0052 0x52014c39d036e))) (q (q (w 0xa4c1dd80bb099a 0x2164036836f055e 0x19457d805f00b2 0x3bb405a80010202) (w 0xc09580c7022a 0x16c02a80b311ae 0x1bdc0db83b5001e 0x5600e8029121a)) (q (w 0x15dc61282c901b5 0x18240db800f0053 0x74468800d0a32 0x7400a883d1d6a) (w 0x18240db8028802b 0x20f400788d10a32 0x1bdc00a83930006 0xf12014c00d003a))))) (q (q (q (q (w 0xc41e802902de 0x6dc00780150726 0x3428c86090dee 0x36603801d11a2) (w 0x560068a070011 0x36448180631219 0x7600b814d001e 0x5c00a8bef0299)) (q (w 0x34004859d036e 0x545f7832a802b 0x240db80170b3a 0x182406a4009801a) (w 0x236200ac00f0012 0x22f400a40299c86 0x5c00680090052 0x11a40a74015940e))) (q (q (w 0x3400b8015029a 0x5c7de40298012 0x16668a88f08077 0x3402c84690011) (w 0x2601480150076 0x36441b80631079 0x13c418400d801e 0x5600480171152)) (q (w 0x188c2c6402984f2 0x3402788af116a 0x3c06c80170a32 0x542006c0150012) (w 0x2400b810f009e 0x23a006c029001a 0x4053809f06ae 0x56437b802f0282)))) (q (q (q (w 0x236447180d301fe 0x16c00b80551152 0x229406440158012 0xa630480090082) (w 0x2ba405386191499 0x34c37b81b1005e 0x5c01488b511de 0x54006800900b6)) (q (w 0x5c02088a8802b 0x10445740298012 0x36401480790c46 0x238a014c009001e) (w 0x3400b802908d2 0x3c1c0b94015802a 0x18b433580fc8053 0x3641178087075a))) (q (q (w 0x1a40698333001e 0x5040008083007e 0x3fc0ac86f70216 0x29c014890d00b6) (w 0x42c09281410002 0x43c37b80ff02b2 0x34004805b029e 0x3e00b8015029a)) (q (w 0x1fc082896315b9 0x1bc445a810b01a2 0x3c00e84d9004a 0x5c02a8015029a) (w 0x3600681450012 0x2c5c06085e51055 0x22ac004800d002e 0x345445b400f8012)))))) (q (q (q (q (q (w 0x24006800f002b 0x2cc432801a801f 0x11a4765882b0126 0x3c00686eb00aa) (w 0x5400480171152 0x342568009001a 0x32c04f80008013 0x294288400d80a6)) (q (w 0x244526813b0ad2 0x139405480071b8e 0x3e00481b700a6 0x182400788b904f9) (w 0x11c0268000801f 0x134088802c802b 0x3c08d401780a6 0x4fc06b400f8c12))) (q (q (w 0x4ec00b8001008e 0x6e37b805300b6 0x1400d80911055 0x1cb400788a91156) (w 0x45c13b40058012 0x114050803906a2 0x382007c1290002 0x4642a18c79060a)) (q (w 0x2aec002401d8dee 0xa445282cc8053 0x2cfc0074005800a 0xee08880388053) (w 0x1bdc09d81470019 0x13401d400d80b6 0x41a01dc0cb0002 0x104002403f81f2)))) (q (q (q (w 0x168c5f788e2808f 0x13c41e800d0362 0x11c41e88ef0122 0x160048005009e) (w 0x1c405b81110069 0x1ba4028813b007e 0xcca006c72d000a 0x1cb404b821d10fa)) (q (w 0x22ac31b86eb00b6 0x389a006c005001a 0x1401ac22100a2 0x213c7868af2808f) (w 0x3402388ab02be 0x3ba006c0050df2 0x17400640478442 0x14456b400d800a))) (q (q (w 0x14026c5410dd2 0x16655d832a80ab 0x1be40af80911065 0x240028055001a) (w 0xb5c2048268800b 0x3602d8097043a 0x31b40bf87db0245 0x194c33a8deb03c6)) (q (w 0x173c4898c8b072e 0x156385859b0c3e 0x3b2c41a800d11b5 0x1c02a8851036e) (w 0x156004859b195a 0x16c112807d1be1 0x14c081800d10a6 0x2372006c59b195a))))) (q (q (q (q (w 0x6dc25f859b17de 0xcca006c00d0b36 0x89437a805b00c2 0x3602a800d106e) (w 0x102404a8b7f0085 0x16344a380530292 0x22b428c861f00f2 0x12fc45740438012)) (q (w 0x166c006882b0086 0x166c10e8508801b 0xcc405783dc8087 0x9dc04b807d069a) (w 0x49c03d854f0086 0x16c02981030292 0x10c76588e28087 0x3445a81b7107a))) (q (q (w 0x15b4601400d800a 0x313c4f485c90286 0x71c0f18d5d01ea 0x10e38580050b36) (w 0x25c03d82d71495 0x10244238673007a 0x16c2cd82811916 0x1400480531162)) (q (w 0x14006804307fa 0x129c006c72d0eaa 0x164126882a8087 0x9c46d405580a2) (w 0x1bc01940278012 0x26c199803f043a 0x1444268aaf0726 0x71c76586eb00b6)))) (q (q (q (w 0x88402a859b195a 0x88402a83fd000a 0x360068043000a 0x602019cbb11cc5) (w 0x1c2c0f1836b1936 0x3d40db80438b36 0x83202fc007000a 0x16c073807b1cc6)) (q (w 0x322c15480e30ad2 0x20ac081891301ee 0x166c003805f1162 0x240298005001a) (w 0x357407a804280bf 0x2ac41834043800a 0x10a02fc00500be 0x18942c64043836e))) (q (q (w 0x10c00488ad116a 0x34002851900be 0x10e03d820c801b 0x166006805f00b1) (w 0x159c2e2856d1e31 0x249c3d68ecb1172 0x142cd81c7004e 0x3402c870b0df2)) (q (w 0x11a402a402780be 0x17c01388a90c8e 0x3ea006c005001a 0x14006816d009e) (w 0x9e3758046800b 0x16006805d0009 0xf0c03582c10aa1 0xcdc09281b702a6)))))))) (q (q (q (q (q (w 0x1bd411283330726 0xdc000400d80b6 0xc08c8028806f 0xa6027813b0dee) (w 0x22240f48371047d 0xb2023c79d0eca 0x33a021c0090086 0x51c01d40558222)) (q (w 0x20cc00c883e8077 0x338c2a54019800a 0x40c00b807b11e2 0x1402d80530036) (w 0x94014814e8037 0x141da80190036 0x40428ab48037 0x88c04b80df0053))) (q (q (w 0x20fc3788333043a 0x16c00b805300c2 0x122406b4059800a 0x16408180e709ea) (w 0x16c2798053002e 0x3cbc03c4059800a 0x6c02c814d004a 0x242fc85d3076a)) (q (w 0xec404c401b800a 0xa202fc6f100b6 0x88c0084029802a 0x37401e801510b6) (w 0x13cc02d8013005a 0xa2008c00500a6 0x1f2014c6f100a6 0xcdc19981251532)))) (q (q (q (w 0x17c04b80290446 0x14c00b80110de2 0x16c2fc85d3076a 0x46004801b036e) (w 0x4ec01f8b7b006d 0xd5c1a9402d800a 0x4443ae80390f32 0x2ebc3b7802d003e)) (q (w 0x32740788173007e 0x1e4478813b0092 0x235447d8f2f0b9e 0x440a680251212) (w 0x6dc2fc83b50036 0x1b2008c009000a 0x15c4cf8117019e 0xa411183370666))) (q (q (w 0x16c0298017012e 0x3a00dc05f0de2 0x6dc41e800317ce 0x243402f813b0de2) (w 0x152a001c0050022 0x243408b811115d2 0x1bc01c400f800a 0xdbc0c3401f807e)) (q (w 0x2164001814512c6 0x53c09d800f003e 0x243400d814d00be 0xed42fc85d30022) (w 0x298a001c009000a 0x59c0b0825b088e 0x5e423680ad012a 0x39405582890526))))) (q (q (q (q (w 0x406180450072 0x44c1d78223022e 0x1bc446b802f016a 0x3e002890d00be) (w 0x4a4037889b10b1 0xc02f883d001e 0x44486801b029a 0x141da85f90ba6)) (q (w 0x6c0a684690012 0x17e42e98011121a 0x240028003076a 0x240c02c80248007) (w 0x3e00480050ba6 0x13d404580550251 0x8943278df100c2 0x3e002805b001e))) (q (q (w 0x174c481801b0049 0x3c0068009000a 0x33a006c3b50006 0x2c015800100ae) (w 0x2402000c05b00a6 0xc006890d01d2 0x153409a4003800a 0x1409b80028017)) (q (w 0x3600180510ade 0x1bac01a800b0401 0x15bc0028003001a 0x2432001c00300a2) (w 0x1400188b70082 0x267c08b80008017 0x1bc41128df1066e 0xea000c05b002e)))) (q (w 0x42e9801b01a2 0x24005814d0de2 0x51c0444001800a 0x9445a86f10296) (w 0xc005800109e6 0x3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2031656),(1,532520),(2,127),(3,548888),(4,229),(9,139649050722388),(10,14295408774),(12,83571004588056),(14,999917325045121065),(16,17593863946245),(17,77078171553879250164695160),(18,17114497145),(19,16711688232),(24,2040039),(25,959350842195689504),(32,1581177),(33,1098976175546466345),(34,10268876947),(35,1182081069936467849186037146511091053132660742),(37,10268876933),(38,2040023),(39,1581209),(40,2040053),(41,2007253),(45,179),(46,2040001),(48,105013561991192),(51,4429717533),(58,17181909224),(59,17114341526),(60,6980034645),(64,9002983983357046759557),(70,25389877308237277976117252),(72,125350097264665),(78,118757994471557),(88,14430150789),(94,64685390365003725356974213),(98,7674624737122832187528),(102,139652204839005),(104,17114341511),(107,1108019661637861524),(112,14429765782),(115,14295531673),(117,16712007896),(121,9408807865321478340728),(128,10537345173),(129,14295441557),(130,12953559197),(134,9150553422451021217912),(138,140202162356377),(147,14295728281),(166,136353669955668),(167,1117010369560166486),(168,1117009266022006808),(197,77380661164113053357498502),(279,1035923583015108649),(284,463926292258299936),(300,745504),(387,105558955261977),(610,5167644689),(621,7114252313),(643,1148536666664935572),(695,140204444647464),(774,35738154770449),(837,17114800341),(951,4362559520),(954,17181909208),(1171,6308864032),(1181,119305065365528),(1187,977386682524008512),(1209,1153061707239014572),(1225,119307280253014),(1300,2150158271677700482956648545353745),(1386,13825794191),(1391,117657945956485),(1423,140200686010534),(1534,51682885181459),(1537,32039854998555396720312336),(1613,35737148137504),(1673,5839126593),(1762,712771),(1800,1143997876692246613),(1810,5839167553),(1833,47833118089236),(1841,120960574496901),(1922,47834460299289),(1925,1116976830026424440),(1934,391835709717291015),(2008,5838733341),(2012,17114800344),(2018,963853893275656326),(2022,17114800281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755963 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4028856f116d 0x2001c0050006 0x39a000c003004e 0x1441f88e50026) (w 0x5347e688308007 0x6441e400b800a 0x344c12c8a28801b 0x18341ae81c9098a)) (q (w 0x249c601400f8002 0x752008cd1304b2 0x4e7318189017a 0x4e409e8549013a) (w 0x40c09380d70086 0x1bc402d8053009e 0xca006c00d0002 0x14c02181b70b3a))) (q (q (w 0x5e000805b0206 0x5c4a380130101 0x4e4093800d0a32 0x14c02780d70086) (w 0xc378800b0206 0x42009c00100b6 0xaaa007c59d001e 0x11c10982c30732)) (q (w 0x4cc09886b10676 0x126c292851f024a 0x3c11c84a1093e 0x16c2ce876f1a26) (w 0x20ac0db8c9b0002 0x20e4020862500c2 0x34009883d106a 0xc378800b000e)))) (q (q (q (w 0x3ee2003c0090002 0xc00386f91276 0x24448484da8007 0xc0048001000a) (w 0x845fe808c800f 0x4b4005c59d1ca6 0x19c00081c71e3a 0x2400080030122)) (q (w 0x400180911b8a 0x24402083070012 0x3600480010006 0x23440e38f1d0015) (w 0x24409680070d16 0x5f400480010006 0x2c7d888588017 0xc04881c70d16))) (q (q (w 0x340048001000e 0x10c0588ade8017 0x22d403b80d1002a 0x402d80530d16) (w 0xc0a2800d0016 0x1d3403a4003800e 0x53447280078c8e 0x22da001c0050006)) (q (w 0x2e002883f009e 0x4006c0090121 0x462798002801f 0x742c880cd0b89) (w 0x4441f81b7027a 0x22dc0078001000a 0x23ec3128079029e 0x140088003121a))))) (q (q (q (w 0x312004c0090002 0x3c2c0ea80a309a2 0x12c0228ad5021a 0x38401180f30202) (w 0x264c09e81150a0e 0x94477800f107a 0xa007c0110012 0x9400788b51c4a)) (q (w 0x134004c0110012 0x3ac2a68e10801f 0x2400788f10c8e 0x2400380050006) (w 0x1a004c3b5000f 0x3f14021400f809e 0x9ac4b9852915be 0x3443ba8b1f045e))) (q (q (w 0xc4028805b00ee 0x400581510e9e 0x140048007001e 0x10400340098022) (w 0x62a002c005121a 0x2c7c1d580d10ea2 0x414003800500b6 0x34004400b800e)) (q (w 0x2c42c8f050002 0x440018005004a 0x3805d0012 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h48 h58 h59 h62 h64 h81 h91 h92 h100 h112 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,(R u100 Z1753 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z175,Z4024,Z175,Z175⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3101 u92 92)⟩,⟨Z677,Z1537,(R u62 Z2346 62),Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3917,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u100 Z1798 100),Z2651⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,(R u21 Z1132 21),(R u37 Z1962 37),(R u120 Z2907 120)⟩,⟨Z506,(R Z1338 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 Z3168 62)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1573 15),(R u48 (R u15 Z2391 15) 48),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1855 100),(R u100 Z2687 100)⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,Z1182,Z2011,(R u121 Z2934 121)⟩,⟨(R u91 Z558 91),(R u21 Z1456 21),(R u100 Z2257 100),Z3258⟩,⟨(R u48 Z793 48),(R (R Z1630 u64 64) u160 160),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z462,Z4119,Z462,Z462⟩,(R u120 Z1221 120),(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨(R Z612 u92 92),(R u62 Z1507 62),(R u101 Z2313 101),Z3323⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3898,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z930 u81 81),Z1757,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u100 Z180 100),Z4029,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z2850⟩,⟨⟨Z492,Z4160,Z492,Z492⟩,Z1294,Z2152,Z3105⟩,⟨Z713,(R Z1548 u126 126),(R (R Z2376 u112 112) u126 126),Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z979 91),Z1808,Z2675⟩,⟨⟨(R u15 Z309 15),Z4068,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u120 Z2911 120)⟩,⟨Z516,(R u91 Z1384 91),Z2203,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z780 15),(R u91 Z1584 91),(R u15 Z2398 15),Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3947,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1019,(R u100 Z1862 100),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z415 1),Z4091,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1193,(R u120 (R u100 Z2043 100) 120),(R u121 Z2938 121)⟩,⟨Z567,(R u85 Z1475 85),(R u100 Z2264 100),Z3262⟩,⟨(R u48 Z797 48),Z1642,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,(R u120 Z1226 120),(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨(R Z616 u92 92),(R u62 Z1513 62),Z2329,Z3328⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2583,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),Z1782,Z2639⟩,⟨⟨(R u100 Z185 100),Z4036,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u120 Z2888 120)⟩,⟨Z498,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2166,(R u57 Z3117 57)⟩,⟨Z723,(R Z1552 u126 126),Z2382,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u100 Z1846 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z360,Z4073,Z360,Z360⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨(R u15 Z525 15),(R (R u91 Z1388 91) u92 92),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u91 Z1597 91),Z2420,Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1031,(R u100 Z1868 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1205 u56 56),(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u37 Z2278 37),(R u120 Z3299 120)⟩,⟨Z820,(R Z1653 u92 92),(R u121 Z2516 121),Z3651⟩⟩,⟨⟨⟨Z149,Z4006,Z149,Z149⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R Z2804 u126 126)⟩,⟨⟨Z474,Z4132,Z474,Z474⟩,Z1235,Z2112,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z650,Z1517,(R u62 Z2335 62),Z3382⟩,⟨Z906,Z1729,Z2590,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z957 u27 27),(R Z1787 u36 36),Z2645⟩,⟨⟨(R Z272 u5 5),Z4042,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1128,Z1958,(R u120 Z2901 120)⟩,⟨Z502,Z1334,Z2170,(R u121 Z3150 121)⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),(R u48 Z2387 48),Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,(R u100 Z1850 100),(R u100 Z2683 100)⟩,⟨⟨Z401,Z4081,Z401,Z401⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u121 Z2930 121)⟩,⟨(R u91 Z546 91),(R (R u91 Z1392 91) u92 92),Z2222,Z3241⟩,⟨Z788,Z1620,(R (R Z2432 u79 79) u112 112),Z3609⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,(R u57 Z2067 57),(R u121 Z2974 121)⟩,⟨Z595,Z1501,(R u101 Z2304 101),Z3318⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1657 u92 92),Z2553,Z3666⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4019,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1076,(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,(R Z1256 u27 27),Z2126,Z3052⟩,⟨(R (R Z668 u69 69) u79 79),Z1521,(R u48 Z2342 48),Z3412⟩,⟨Z922,(R u100 Z1749 100),Z2594,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,(R u100 Z1754 100),(R Z2617 u179 179)⟩,⟨⟨(R u100 Z176 100),Z4026,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u120 Z2840 120)⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3102 u92 92)⟩,⟨(R Z697 u142 142),Z1538,(R u62 Z2348 62),Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z970 91),(R u100 Z1799 100),Z2656⟩,⟨⟨Z289,Z4049,Z289,Z289⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨Z510,Z1339,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u62 Z3178 62)⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1575 u27 27),(R u48 (R u15 Z2392 15) 48),Z3546⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1857 100),Z2688⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u48 Z2020 48),(R u121 Z2935 121)⟩,⟨(R Z560 u79 79),(R u21 Z1458 21),(R u100 Z2258 100),Z3259⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R u62 Z2770 62)⟩,⟨⟨Z463,Z4121,Z463,Z463⟩,(R u120 Z1223 120),Z2086,(R u121 Z2982 121)⟩,⟨Z613,(R u62 Z1510 62),(R u101 Z2316 101),Z3324⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),(R (R Z2566 u58 58) u178 178),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3900,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z931 u81 81),Z1758,Z2627⟩,⟨⟨Z181,Z4031,Z181,Z181⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z2858⟩,⟨⟨Z495,Z4161,Z495,Z495⟩,Z1305,Z2156,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z718,(R Z1549 u126 126),(R (R Z2378 u112 112) u126 126),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z980 91),Z1809,(R u100 Z2676 100)⟩,⟨⟨(R Z323 u5 5),Z4069,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1154 u151 151),(R u37 Z1974 37),(R u57 Z2923 57)⟩,⟨(R u15 Z517 15),(R u91 Z1385 91),Z2204,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u91 Z1586 91),Z2399,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3948,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R u100 Z1865 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1194,(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨Z570,(R u85 Z1478 85),Z2265,Z3263⟩,⟨Z814,Z1646,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨Z471,Z4127,Z471,Z471⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z617 u92 92),Z1514,(R u48 Z2330 48),Z3351⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),Z2586,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1783,Z2641⟩,⟨⟨(R u100 Z186 100),Z4037,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u120 Z2893 120)⟩,⟨Z499,(R (R Z1313 u58 58) u154 154),Z2167,(R u57 Z3118 57)⟩,⟨(R u15 Z725 15),Z1553,(R u48 Z2383 48),Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R u100 Z1847 100),(R u120 Z2680 120)⟩,⟨⟨Z369,Z4074,Z369,Z369⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨(R u15 Z530 15),(R (R u91 Z1389 91) u92 92),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z785 15),(R Z1603 u79 79),Z2425,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1036 u92 92),(R u100 Z1869 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u37 Z2281 37),(R u120 Z3308 120)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1654 u92 92),(R Z2537 u81 81),Z3661⟩⟩,⟨⟨⟨Z152,Z4011,Z152,Z152⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2806⟩,⟨⟨Z475,Z4141,Z475,Z475⟩,(R u57 Z1242 57),Z2117,(R u121 Z3039 121)⟩,⟨Z651,(R u62 Z1518 62),(R u62 Z2339 62),Z3385⟩,⟨Z908,Z1732,Z2591,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z962 u27 27),(R Z1788 u36 36),Z2646⟩,⟨⟨Z284,Z4043,Z284,Z284⟩,Z1129,(R u37 Z1959 37),(R u120 Z2903 120)⟩,⟨Z503,(R Z1335 u92 92),Z2181,(R Z3155 u126 126)⟩,⟨(R (R u15 Z745 15) u143 143),Z1562,(R u48 Z2388 48),Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1851 100),(R u120 Z2684 120)⟩,⟨⟨Z402,Z4082,Z402,Z402⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨Z547,(R u91 Z1393 91),(R u100 Z2251 100),Z3246⟩,⟨Z789,(R (R Z1627 u28 28) u160 160),(R (R Z2433 u79 79) u112 112),Z3610⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u37 Z1876 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R u120 Z1217 120),(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨Z598,Z1503,(R u101 Z2307 101),Z3319⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1658 u92 92),Z2560,Z3668⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4020,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨Z480,Z4147,Z480,Z480⟩,(R u121 (R u91 Z1265 91) 121),Z2135,Z3090⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R u62 (R u48 Z2343 48) 62),Z3415⟩,⟨Z923,(R u100 Z1750 100),Z2600,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z928,Z1755,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u100 Z177 100),Z4027,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨Z489,Z4156,Z489,Z489⟩,(R u121 Z1280 121),Z2144,(R Z3103 u92 92)⟩,⟨Z698,Z1540,Z2362,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z971 91),(R u100 Z1800 100),Z2662⟩,⟨⟨Z291,Z4065,Z291,Z291⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u120 Z2909 120)⟩,⟨Z512,(R Z1340 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z777,(R u91 Z1580 91),Z2394,Z3547⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z1016,(R u100 Z1859 100),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1188,(R u48 Z2026 48),(R u121 Z2936 121)⟩,⟨Z565,(R u21 Z1462 21),Z2259,Z3260⟩,⟨(R u48 Z795 48),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u101 Z1890 101),(R u62 Z2771 62)⟩,⟨⟨Z465,Z4123,Z465,Z465⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u121 Z3026 121)⟩,⟨(R Z614 u92 92),Z1511,(R u101 Z2317 101),Z3325⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3901,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z932 u81 81),Z1763,Z2630⟩,⟨⟨(R u100 Z182 100),Z4033,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u120 Z2886 120)⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2164,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z719,(R Z1550 u126 126),(R (R Z2379 u112 112) u126 126),Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z982 91),Z1811,Z2677⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4071,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1156 85),(R Z1983 u167 167),(R u57 Z2924 57)⟩,⟨(R u15 Z519 15),(R u91 Z1386 91),Z2214,Z3211⟩,⟨(R u15 Z782 15),Z1588,(R u15 Z2400 15),Z3557⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1022,(R u100 Z1866 100),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u120 Z2047 120),(R u121 Z2940 121)⟩,⟨(R (R Z587 u44 44) u140 140),(R u85 Z1481 85),(R u100 Z2269 100),(R u120 Z3295 120)⟩,⟨Z815,Z1647,Z2488,Z3645⟩⟩,⟨⟨⟨Z146,Z4003,Z146,Z146⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R u120 Z1228 120),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z618,(R u62 Z1515 62),(R u62 (R u48 Z2332 48) 62),Z3353⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),Z2588,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z1784,Z2642⟩,⟨⟨(R u100 Z187 100),Z4039,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u120 Z2894 120)⟩,⟨Z500,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2168,(R u121 Z3143 121)⟩,⟨(R u15 Z727 15),(R u15 Z1556 15),(R u48 Z2385 48),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u100 Z1848 100),(R u100 Z2681 100)⟩,⟨⟨(R Z375 u136 136),Z4076,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨(R u91 Z541 91),(R (R u91 Z1390 91) u92 92),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u48 (R u15 Z786 15) 48),Z1606,(R (R Z2430 u79 79) u112 112),Z3601⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1037 u92 92),(R u100 Z1870 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R u120 (R u100 Z2056 100) 120),(R u121 Z2944 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1496,(R u37 Z2290 37),(R (R Z3313 u112 112) u126 126)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1655 u92 92),Z2541,Z3663⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,(R u57 Z1245 57),Z2122,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z654,(R u62 Z1519 62),(R u48 Z2340 48),Z3386⟩,⟨Z920,(R Z1734 u36 36),Z2592,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3913,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 Z967 91),(R u100 Z1796 100),Z2647⟩,⟨⟨Z286,Z4044,Z286,Z286⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R u120 Z2905 120)⟩,⟨Z504,(R Z1336 u92 92),Z2188,(R u62 Z3166 62)⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1563 15),(R u48 (R u15 Z2389 15) 48),Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3937,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1853 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨(R u91 Z548 91),(R u21 Z1449 21),Z2252,Z3247⟩,⟨(R u48 Z790 48),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u48 Z2437 48),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R u120 Z1218 120),(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨Z602,(R u62 Z1504 62),(R u101 Z2310 101),Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),Z1659,(R (R Z2562 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3099⟩,⟨Z671,Z1529,(R u48 Z2344 48),Z3417⟩,⟨Z924,(R u100 Z1751 100),Z2613,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z929,Z1756,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2849⟩,⟨⟨Z491,Z4157,Z491,Z491⟩,Z1288,Z2147,(R Z3104 u92 92)⟩,⟨Z709,Z1543,Z2373,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3922,(R u1 Z40 1),(R u1 Z40 1)⟩,Z972,(R u100 Z1801 100),(R u120 Z2674 120)⟩,⟨⟨(R u15 Z305 15),Z4066,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u120 Z2910 120)⟩,⟨(R u15 Z513 15),(R u91 Z1381 91),Z2201,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u15 Z778 15),Z1583,(R u15 Z2395 15),Z3548⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,(R u100 Z1861 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1190,(R (R Z2034 u36 36) u56 56),(R u121 Z2937 121)⟩,⟨Z566,(R Z1470 u157 157),(R u100 Z2263 100),Z3261⟩,⟨(R u48 Z796 48),Z1635,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u62 Z2773 62)⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,Z1225,(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨(R Z615 u92 92),Z1512,Z2325,Z3327⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2574,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z933 u81 81),Z1765,Z2636⟩,⟨⟨(R u100 Z183 100),Z4035,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u120 Z2887 120)⟩,⟨Z497,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2165,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z722,(R Z1551 u126 126),(R (R Z2381 u112 112) u126 126),Z3500⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3927,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z985 u81 81),Z1817,(R u120 Z2678 120)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨Z521,(R u91 Z1387 91),Z2217,Z3231⟩,⟨(R u15 Z783 15),(R u91 Z1592 91),(R u15 Z2401 15),Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u100 Z1867 100),Z2700⟩,⟨⟨(R u65 Z437 65),Z4094,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R u120 (R u100 Z2049 100) 120),(R u121 Z2941 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1482 85),(R Z2272 u112 112),Z3297⟩,⟨Z817,Z1648,(R u57 Z2490 57),Z3649⟩⟩,⟨⟨⟨Z147,Z4005,Z147,Z147⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R u120 Z2795 120)⟩,⟨⟨Z473,Z4130,Z473,Z473⟩,Z1229,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨(R Z643 u5 5),(R u62 Z1516 62),(R u48 Z2333 48),Z3376⟩,⟨Z904,Z1712,Z2589,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,Z1785,Z2644⟩,⟨⟨Z247,Z4040,Z247,Z247⟩,(R u85 Z1112 85),Z1957,(R u120 Z2899 120)⟩,⟨Z501,Z1331,Z2169,(R u121 Z3144 121)⟩,⟨(R u15 Z730 15),Z1557,(R u48 (R u15 Z2386 15) 48),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R u100 Z1849 100),Z2682⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z542,(R (R u91 Z1391 91) u92 92),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u48 (R u15 Z787 15) 48),Z1608,(R (R Z2431 u79 79) u112 112),Z3608⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1215 120),Z2064,(R u121 Z2945 121)⟩,⟨Z592,Z1500,(R Z2299 u173 173),Z3317⟩,⟨(R u21 (R u1 Z836 1) 21),Z1656,Z2548,Z3665⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1905,Z2824⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,(R u57 Z1254 57),Z2124,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 Z1520 62),(R u62 (R u48 Z2341 48) 62),Z3388⟩,⟨Z921,(R Z1735 u36 36),Z2593,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3915,Z35,Z35⟩,Z968,(R u100 Z1797 100),Z2649⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u120 Z2906 120)⟩,⟨Z505,(R Z1337 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 Z3167 62)⟩,⟨(R (R u15 Z747 15) u143 143),(R u15 Z1569 15),(R u48 Z2390 48),Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1854 100),(R u120 Z2686 120)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,Z1180,Z2009,(R u121 Z2933 121)⟩,⟨(R u91 Z554 91),(R u21 Z1455 21),Z2253,Z3257⟩,⟨(R u48 Z792 48),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u48 Z2439 48),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,Z1219,(R u57 Z2076 57),(R u121 Z2980 121)⟩,⟨Z604,Z1506,(R u101 Z2311 101),Z3322⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4023,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u120 Z2838 120)⟩,⟨⟨Z484,Z4149,Z484,Z484⟩,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3100 u92 92)⟩,⟨Z674,Z1532,(R u62 (R u48 Z2345 48) 62),Z3418⟩,⟨Z925,(R u100 Z1752 100),(R (R Z2615 u59 59) u179 179),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

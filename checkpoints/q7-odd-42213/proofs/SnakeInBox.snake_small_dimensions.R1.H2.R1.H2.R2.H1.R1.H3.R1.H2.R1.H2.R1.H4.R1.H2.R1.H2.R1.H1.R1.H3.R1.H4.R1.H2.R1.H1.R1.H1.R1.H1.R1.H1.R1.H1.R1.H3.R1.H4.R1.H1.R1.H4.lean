import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 7315628109) (lf 8389615707)) (node (lf 11611021453) (lf 106114751783057) (lf 1843415) (lf 3326223)) (node (lf 10268893319) (lf 136902151184565) (lf 1062977070778040516) (lf 3162443)) (node (lf 123708011454617) (lf 141300197744801) (lf 139104127393965) (lf 3383707))) (node (node (node (lf 4630585349) (lf 1597547) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 1712209) (lf 139105067180253)) (node (lf 82208726765350394861289480) (lf 1466419) (lf 1810525) (lf 3277083)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 9076870068535266164902) (lf 3473751)) (node (lf 55528894275589) (lf 1614019) (lf 1080995317913796814) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 123709085556881) (lf 141303956250817)) (node (lf 14161191059) (lf 101716973625493) (lf 16980386013) (lf 3162411)) (node (lf 990895282853150860) (lf 12953559221) (lf 16712081641) (lf 3424613)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 9445818464107210014928) (lf 14362591318))) (node (node (node (lf 9731907719) (lf 16644866148) (lf 9731907719) (lf 9731907719)) (lf 26941189333009) (lf 8043744303020015894674) (lf 3318163)) (node (lf 10268876933) (lf 1107989974287270054) (lf 17248821469) (lf 3277119)) (node (lf 53330676293649) (lf 12953575599) (lf 68727060930637) (lf 3482023)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 2056419) (lf 16107462768)))) (node (node (node (node (lf 9518817198302440767492) (lf 125357211287616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 15906480269) (lf 16846119099)) (node (lf 13758734477) (lf 97318390276241) (lf 16711868569) (lf 3522835)) (node (lf 14429642899) (lf 9150449853405299277976) (lf 1062977070777794724) (lf 3293515)) (node (lf 1351843) (lf 106115288670369) (lf 1957999) (lf 3539327))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307602444) (lf 62128917192721) (lf 1139548160517701820)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 68725987057749) (lf 3195173)) (node (lf 14698143899) (lf 68723839311925) (lf 128108608659625) (lf 3342685)) (node (lf 95119098552453) (lf 1613893) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 16644751446) (lf 11208351879) (lf 11208351879)) (lf 91277957943850287122137102) (lf 16174948497) (lf 1157563659344281792)) (node (lf 14161240211) (lf 828761849185206420) (lf 9298167940976811344076) (lf 3309867)) (node (lf 105014032031887) (lf 16980123837) (lf 9150666052579048063144) (lf 3408231)) (node (lf 56627600613383) (lf 15503843527) (lf 9445818463007429755056) (lf 11275624488))) (node (node (node (lf 92918464454789) (lf 2031723) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688721) (lf 1531270608053633044) (lf 3449251)) (node (lf 14295670933) (lf 1107989973884518550) (lf 6913040483) (lf 3440961)) (node (lf 12953329823) (lf 12819226783) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 1333091880732508196) (lf 1925325) (lf 1859763) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 647239) (lf 68726792364093)) (node (lf 87420906365063) (lf 132503030833297) (lf 1843353) (lf 3326231)) (node (lf 14429642887) (lf 12819341499) (lf 1612345298024710182) (lf 3375445)) (node (lf 1351717) (lf 9445602264933595545760) (lf 7584211023) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 16174948559) (lf 210014909087806)) (node (lf 7674638256168252833928) (lf 1482805) (lf 12839492374438441861196) (lf 3227943)) (node (lf 12684845197) (lf 11658900734477227950124) (lf 136904835915945) (lf 3473761)) (node (lf 125905424130181) (lf 11953940561512599404548) (lf 13577312605488510795824) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 15033262176) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 6107603027) (lf 3162371)) (node (lf 46730922074131) (lf 12819308711) (lf 794711) (lf 3408175)) (node (lf 855771900802187414) (lf 16980091053) (lf 1007723) (lf 3178861)) (node (lf 11342766215) (lf 127008023109831) (lf 811091) (lf 14228414548))) (node (node (node (lf 11342520453) (lf 16913465468) (lf 11342520453) (lf 11342520453)) (lf 62126769446957) (lf 14832804037) (lf 3383707)) (node (lf 47830433718279) (lf 16711622837) (lf 59930162520101) (lf 3547567)) (node (lf 106113677910161) (lf 35738356260897) (lf 132507057823949) (lf 3375485)) (node (lf 128104984289447) (lf 1794243) (lf 2040055) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 16040714439) (lf 14020088513050138345532)) (node (lf 113811198828687) (lf 132504104607889) (lf 761947) (lf 3473689)) (node (lf 1261025489527685140) (lf 12550824091) (lf 131407143297191) (lf 3490133)) (node (lf 55528894308389) (lf 565315) (lf 132507192058063) (lf 10604445720))) (node (node (node (lf 1543577607) (lf 16644735060) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 132505178595473) (lf 141304224686305)) (node (lf 82814444134824463330082835) (lf 1387141674136125460) (lf 14832853205) (lf 3424553)) (node (lf 990879889287708812) (lf 12685107381) (lf 132506789388457) (lf 3228003)) (node (lf 125906229436549) (lf 15369543813) (lf 141303419363565) (lf 12080889908))) (node (node (node (lf 22541666164741) (lf 138553498501216) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 14295916691) (lf 3252619)) (node (lf 46732801122309) (lf 16577405079) (lf 1843297) (lf 3473717)) (node (lf 1318945) (lf 4362592303) (lf 1941613) (lf 3375473)) (node (lf 15503581351) (lf 1712325) (lf 2056439) (lf 15033720928))) (node (node (lf 11342651529) (lf 62126769446929) (lf 1540278906820018198) (lf 3326217)) (node (lf 118207768879251) (lf 12416524441) (lf 1603336999258325028) (lf 3293509)) (node (lf 15100813465) (lf 1441187619047604256) (lf 132507057627309) (lf 3473789)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 17249018041) (lf 13087703092))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (lf 385069) (lf 15906513101) (lf 8389615675)) (node (lf 13758505101) (lf 132504104607919) (lf 16711950551) (lf 3440913)) (node (lf 118207768879239) (lf 136901614280857) (lf 1062977070778040484) (lf 3195211)) (node (lf 303139) (lf 106115557171377) (lf 8855504637150434525356) (lf 3408255))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 62128917192783) (lf 1153060609606910172)) (node (lf 82209907429036952849072136) (lf 3959857203) (lf 53332555817045) (lf 3293467)) (node (lf 155037179789339) (lf 68723839311931) (lf 132506789404901) (lf 3539287)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 1080995317913796782) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 132505178579089) (lf 141303956119745)) (node (lf 10403111059) (lf 103915996881045) (lf 139103053717709) (lf 3195179)) (node (lf 105014166282391) (lf 139101174472885) (lf 136905372803241) (lf 3457381)) (node (lf 1368103) (lf 12027664488512300269574) (lf 9445818464107210014896) (lf 15033679968))) (node (node (node (lf 92919001325703) (lf 138553766936676) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688745) (lf 1744981) (lf 3326211)) (node (lf 12147957909) (lf 1107989974287270038) (lf 15101304993) (lf 3350935)) (node (lf 1297089473536073744) (lf 12953575583) (lf 68727060930605) (lf 3539313)) (node (lf 22542605918217) (lf 1695949) (lf 2056403) (lf 2031651)))) (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 8707854109071898083468) (lf 1135045110511911098)) (node (lf 918828891648401540) (lf 132503030833321) (lf 1843413) (lf 3227927)) (node (lf 10671546503) (lf 1531963) (lf 1892455) (lf 3342667)) (node (lf 1368227) (lf 141300197695665) (lf 7584211047) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 12396644407632502292496) (lf 1153060608667254972)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 68725987057741) (lf 3227941)) (node (lf 14698111123) (lf 68723839311917) (lf 136905372803303) (lf 3318163)) (node (lf 125905692598437) (lf 55531042086981) (lf 62129856946225) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 132506252353681) (lf 1157563659344150720)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 6510305367) (lf 3326251)) (node (lf 105014031999119) (lf 12685058221) (lf 893035) (lf 3424615)) (node (lf 10846892702916925472774) (lf 15503909063) (lf 1007715) (lf 12080930868))) (node (node (node (lf 9731907717) (lf 2031851) (lf 9731907717) (lf 9731907717)) (lf 35737416605737) (lf 12544200348022960848916) (lf 3482023)) (node (lf 7822230218758660702340) (lf 12953526453) (lf 106993846205060452603936802) (lf 3473729)) (node (lf 15100813471) (lf 864796144299262110) (lf 110016824881924623630434348) (lf 3449251)) (node (lf 1333088032240467976) (lf 1695939) (lf 1728691) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 909391) (lf 1711436586065690716)) (node (lf 96217938927759) (lf 106114751733905) (lf 16711950489) (lf 3375385)) (node (lf 7895918115861830975622) (lf 12685107355) (lf 1612349146650951718) (lf 3391829)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 7584210991) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 14027448465) (lf 141304224751857)) (node (lf 1204243) (lf 33538661834789) (lf 12839492372788973043788) (lf 3309863)) (node (lf 14832328845) (lf 106115557187765) (lf 15638257833) (lf 3490145)) (node (lf 99517413499013) (lf 15369609413) (lf 13577312605488510795824) (lf 16644243480))) (node (node (node (lf 13745036271623) (lf 15772418144) (lf 13745036271623) (lf 13745036271623)) (lf 12819226791) (lf 5704933395) (lf 3187075)) (node (lf 29138736029701) (lf 12819308695) (lf 794703) (lf 3375413)) (node (lf 855771900802187406) (lf 9298023808194401697964) (lf 1941739) (lf 3309933)) (node (lf 15503532199) (lf 1630405) (lf 811059) (lf 14362001443))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 990909030104334484) (lf 3178761)) (node (lf 1252047976952643590) (lf 12953526441) (lf 59930162274341) (lf 3178821)) (node (lf 123705863954577) (lf 35738221944865) (lf 132507057823917) (lf 3391869)) (node (lf 101716705222821) (lf 1925339) (lf 16577781975) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 13893165199) (lf 14020088513050138345532)) (node (lf 927837190414786694) (lf 8855301943827497320616) (lf 745555) (lf 3490073)) (node (lf 1261021641035644936) (lf 16845856923) (lf 9076870068535266394310) (lf 3539285)) (node (lf 55528088969221) (lf 581699) (lf 132507192058031) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 138552693194836) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 15101206733) (lf 141304224686273)) (node (lf 10134659219) (lf 1387137825643986964) (lf 16980353243) (lf 3457321)) (node (lf 990895282853200020) (lf 139100906021045) (lf 16712016101) (lf 3309923)) (node (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 141303419363505) (lf 12886196288))) (node (node (node (lf 22541666230281) (lf 15301697636) (lf 22541666230281) (lf 22541666230281)) (lf 16040452239) (lf 14698602707) (lf 3260675)) (node (lf 10268876947) (lf 12013854871) (lf 6510321745) (lf 3506485)) (node (lf 35736342700049) (lf 1432179870104240174) (lf 68727060930661) (lf 3408241)) (node (lf 15503515783) (lf 1908933) (lf 2023651) (lf 15302156388))) (node (node (lf 1207006482650996740) (lf 106114751783081) (lf 14430036119) (lf 3178765)) (node (lf 87421443301511) (lf 16711622825) (lf 1603340847750348836) (lf 3211591)) (node (lf 12953329809) (lf 1441187618913386528) (lf 139104127590605) (lf 3506557)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 1153058410315186360) (lf 117659824472116))))) (node (node (node (node (node (lf 548869) (lf 117660629778496) (lf 548869) (lf 548869)) (lf 483375) (lf 15906480325) (lf 16980599003)) (node (lf 11610988677) (lf 132503030849681) (lf 2040023) (lf 3522833)) (node (lf 10671546515) (lf 106115288604825) (lf 1044961022799544484) (lf 3244363)) (node (lf 319523) (lf 141300197728441) (lf 9298240007368015970476) (lf 3441023))) (node (node (node (lf 10000343173) (lf 2031683) (lf 10000343173) (lf 10000343173)) (lf 4094009357) (lf 62128917192781) (lf 1153060609606910140)) (node (lf 82209907429036952849055752) (lf 3557187603) (lf 68725718605909) (lf 3277089)) (node (lf 10671579283) (lf 68723570860085) (lf 136904835916005) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 1080995317913600174) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 15772336214) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 16175079633) (lf 141303419248833)) (node (lf 12013723795) (lf 846777897163571364) (lf 16980353237) (lf 3244331)) (node (lf 87421577519247) (lf 12953559213) (lf 16175145129) (lf 3539301)) (node (lf 25841275035655) (lf 12027736546106338197510) (lf 8892402629997261095088) (lf 16107421808))) (node (node (node (lf 10268778631) (lf 16644882534) (lf 10268778631) (lf 10268778631)) (lf 35737416622097) (lf 1531274456545771588) (lf 3350935)) (node (lf 99516071190661) (lf 1107986675349635222) (lf 1153045214430625952) (lf 3375425)) (node (lf 10805829785) (lf 106115691307167) (lf 68726792429645) (lf 3359091)) (node (lf 26940786663433) (lf 1679555) (lf 2056371) (lf 2031779)))) (node (node (node (node (lf 1204357) (lf 16644571200) (lf 1204357) (lf 1204357)) (lf 1417379) (lf 1695823) (lf 2072701)) (node (lf 1216014781417381894) (lf 106114751766673) (lf 2040021) (lf 3277079)) (node (lf 118208171532423) (lf 4228358203) (lf 1612349146651181126) (lf 3178833)) (node (lf 1466531) (lf 7121298999747529801888) (lf 62129856897103) (lf 10604380176))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 12396716465226540220432) (lf 1007727)) (node (lf 7674638256168252850316) (lf 1532083) (lf 68725718556749) (lf 3309861)) (node (lf 102815008776339) (lf 68723570810925) (lf 16175145191) (lf 3408225)) (node (lf 99517145063557) (lf 55531042021381) (lf 1657386792662171728) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1728595) (lf 1157563658807279808)) (node (lf 1220629) (lf 846777897163456660) (lf 794715) (lf 3522861)) (node (lf 7010483411371519295630) (lf 139100905971885) (lf 909419) (lf 3457383)) (node (lf 10847144907794593103878) (lf 14430036103) (lf 1007699) (lf 12886237248))) (node (node (node (lf 92919001325701) (lf 16644964464) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 1531274456545656852) (lf 3514795)) (node (lf 1237015) (lf 12416622761) (lf 15504023779) (lf 3506497)) (node (lf 106113677910169) (lf 1581121) (lf 110016824868412175078228012) (lf 3187075)) (node (lf 1333091880732508168) (lf 1794255) (lf 1126035161941164210) (lf 116559507521576)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 16040730831) (lf 1711436586065690684)) (node (lf 113810124972175) (lf 132504104607913) (lf 2039961) (lf 3408153)) (node (lf 1253401) (lf 16845873339) (lf 128108608413863) (lf 3424597)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 7449927759) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 15772319828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 132506252353743) (lf 141304224751841)) (node (lf 1543675923) (lf 29140480991253) (lf 139103322218715) (lf 3375401)) (node (lf 14832378005) (lf 12953559227) (lf 136905372803301) (lf 3514795)) (node (lf 125906229502117) (lf 13758931077) (lf 1657386792661942320) (lf 138548666662936))) (node (node (node (lf 22541666164743) (lf 131956428636256) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 5839151123) (lf 3195139)) (node (lf 46730922074117) (lf 16577454265) (lf 745559) (lf 3391797)) (node (lf 855771900802154638) (lf 1564735) (lf 1958123) (lf 3342701)) (node (lf 127004935774343) (lf 1712327) (lf 679987) (lf 14362632278))) (node (node (lf 10268844169) (lf 62126769446953) (lf 1761367) (lf 3211529)) (node (lf 87421443301523) (lf 12953526425) (lf 1603340847750594628) (lf 3227973)) (node (lf 123708011454623) (lf 1441187619047702576) (lf 139104396091597) (lf 3416479)) (node (lf 128105521160357) (lf 1053962173398220994) (lf 2023655) (lf 16644374568)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 16040714383) (lf 1711436585126035516)) (node (lf 44532435656713) (lf 8855234388183685070992) (lf 14698569883) (lf 3522841)) (node (lf 1261025489527685128) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3359063)) (node (lf 29140078338053) (lf 680003) (lf 132507191861423) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 16174948557) (lf 141304224555201)) (node (lf 10403094675) (lf 1387141674136010772) (lf 139103322218701) (lf 3506473)) (node (lf 990895282853200012) (lf 16980091067) (lf 136904835899561) (lf 3375461)) (node (lf 8412490009117514285188) (lf 1630279) (lf 141303419347121) (lf 1597598))) (node (node (node (lf 9740061023700435124228) (lf 15772450916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 14430134419) (lf 3285391)) (node (lf 99516071190675) (lf 16577454247) (lf 6510321697) (lf 3522869)) (node (lf 53328528744465) (lf 12953575611) (lf 62129722662989) (lf 3441009)) (node (lf 8486285992611741450374) (lf 1613961) (lf 2023635) (lf 15436374118))) (node (node (lf 1207006484530044932) (lf 97318524493969) (lf 1108003719927611542) (lf 3211535)) (node (lf 10671562903) (lf 16711622809) (lf 130307766132901) (lf 3227975)) (node (lf 15100813457) (lf 106115691389105) (lf 139104127590573) (lf 3539325)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 2056315) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 123158187999296) (lf 155655) (lf 155655)) (lf 876591) (lf 15906611405) (lf 16980598971)) (node (lf 13758472325) (lf 106114751766697) (lf 1761433) (lf 3358995)) (node (lf 118208171532435) (lf 136902151184553) (lf 1062975421309026468) (lf 3260747)) (node (lf 811043) (lf 141300197728433) (lf 9298226494919463764140) (lf 3473791))) (node (node (node (lf 11074084997) (lf 2031811) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 53331750395921) (lf 1153060609606779068)) (node (lf 6493974569610265067656) (lf 1482931) (lf 53332555767885) (lf 3326241)) (node (lf 12550660251) (lf 35738221977645) (lf 15638257893) (lf 3277149)) (node (lf 99517413531813) (lf 1859779) (lf 1076488969238724782) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 15101206673) (lf 1157563659344281824)) (node (lf 14161207443) (lf 846777897163571348) (lf 16980353229) (lf 3260715)) (node (lf 105014032031895) (lf 139101174472877) (lf 16712016041) (lf 3359079)) (node (lf 56628003282983) (lf 14430101703) (lf 9445818464106941382832) (lf 2031774))) (node (node (node (lf 11342520455) (lf 138553901154406) (lf 11342520455) (lf 11342520455)) (lf 62126769446959) (lf 1531274456545771540) (lf 3416479)) (node (lf 12147925125) (lf 1107989974287171734) (lf 1859683) (lf 3408193)) (node (lf 10805829777) (lf 12819325087) (lf 68726792429613) (lf 3391859)) (node (lf 10920688686960707141640) (lf 1794253) (lf 1859795) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 138551351017536) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 663631) (lf 68727732019293)) (node (lf 1216014783430647814) (lf 132504104607917) (lf 2040033) (lf 3293463)) (node (lf 14429708439) (lf 8254890043) (lf 1612349146651181094) (lf 3211601)) (node (lf 1859747) (lf 9445602264933595545776) (lf 62129856897071) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 15101206735) (lf 909375)) (node (lf 7674638256168252850312) (lf 1466515) (lf 12839366271999406669900) (lf 3211559)) (node (lf 10403094669) (lf 11658630518499585720364) (lf 16712016103) (lf 3440993)) (node (lf 125906229469349) (lf 11953868503918561476612) (lf 1657386792662171696) (lf 15771828248))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 5839167571) (lf 1157561459784024256)) (node (lf 29138736029715) (lf 12416606375) (lf 6510272591) (lf 3359023)) (node (lf 720663361889681550) (lf 16980091061) (lf 876643) (lf 3539303)) (node (lf 11745435815) (lf 15503777927) (lf 1007667) (lf 1335363))) (node (node (node (lf 10268778629) (lf 138554572243056) (lf 10268778629) (lf 10268778629)) (lf 35737416605713) (lf 14295916741) (lf 3547567)) (node (lf 47830433718291) (lf 12416622745) (lf 1876069) (lf 3522881)) (node (lf 123705863954585) (lf 35738356260913) (lf 139104396091621) (lf 3219847)) (node (lf 1333091880732491784) (lf 1925327) (lf 16712130791) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 14027448463) (lf 1711436586065559612)) (node (lf 96217938911367) (lf 132503030800529) (lf 1117015867253227672) (lf 3424537)) (node (lf 18143619768329) (lf 16845889723) (lf 127008828350631) (lf 3473749)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 7449927727) (lf 16644177936))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 123709085573265) (lf 141304224751809)) (node (lf 5570224147) (lf 1387141674136125476) (lf 15101305051) (lf 3408169)) (node (lf 846764701211852940) (lf 139101174472891) (lf 16175145189) (lf 3539297)) (node (lf 125905692565637) (lf 15369674949) (lf 1657386792527724592) (lf 1335454))) (node (node (node (lf 13745036271621) (lf 16644833376) (lf 13745036271621) (lf 13745036271621)) (lf 16040452263) (lf 14698586323) (lf 3227907)) (node (lf 46732801155093) (lf 12416508055) (lf 712783) (lf 3424565)) (node (lf 855771350710796430) (lf 4362592315) (lf 2056427) (lf 3285391)) (node (lf 11745419399) (lf 1630345) (lf 1666398938913718322) (lf 15033172003))) (node (node (lf 11342585993) (lf 62125695639569) (lf 5839052823) (lf 3293449)) (node (lf 10268893331) (lf 16711688377) (lf 1603340847750594596) (lf 3260741)) (node (lf 12953329817) (lf 1441187619047702560) (lf 139104396091565) (lf 3441021)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 2023639) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 1071971074416623758) (lf 141304224768237)) (node (lf 44533509398537) (lf 8855301943827497320592) (lf 1126020867820241050) (lf 3195163)) (node (lf 1261025489527668744) (lf 1548349) (lf 9076843046387410583718) (lf 3408215)) (node (lf 55528894341157) (lf 811075) (lf 131407143362735) (lf 98966247473176))) (node (node (node (lf 1543626759) (lf 125358687682646) (lf 1543626759) (lf 1543626759)) (lf 3288719399) (lf 14027432081) (lf 141303956250849)) (node (lf 12013707411) (lf 103916265447589) (lf 15101305037) (lf 3522857)) (node (lf 990895282450497676) (lf 106115557138605) (lf 15638241449) (lf 3391845)) (node (lf 8412526037914533249156) (lf 56630687948871) (lf 141303419117745) (lf 14228373588))) (node (node (node (lf 92918464454791) (lf 131956697071716) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622121) (lf 14698569875) (lf 3293443)) (node (lf 12147925139) (lf 855785096216887446) (lf 1585320401323032608) (lf 3178813)) (node (lf 53330676293657) (lf 106115691405471) (lf 62129722662957) (lf 3457393)) (node (lf 1384489) (lf 1044949476048404616) (lf 2023603) (lf 1335403))) (node (node (lf 9731940485) (lf 132503030849705) (lf 1761493) (lf 3260687)) (node (lf 118208171548823) (lf 106115288703129) (lf 130307497435301) (lf 3342663)) (node (lf 15101075617) (lf 141300197744817) (lf 130307497500845) (lf 3359103)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 1024123) (lf 16644472884))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7e16f85df05cd 0xb9e34b876b0e5d 0x39c0d9834b0599 0x21ce15382e28e5f) (w 0x21d607381ad0599 0x21de1188233026d 0x21e630985cd08c9 0x1cfa43dc53307bd)) (q (w 0x21fe3ad887d8eea 0xb1a440c0d70571 0x1c72441c34105fe 0x1dd43b9471d8f02) (w 0x15402c8008910b 0x177c2f4851c910f 0x222e2c586309113 0x119a446c71d0d25))) (q (q (w 0x1e043bf488f889e 0x3d407d801a9123 0x18dc31a88069127 0x2164321880e912b) (w 0x17643114895912a 0xd7c1b28216912f 0x2266274850c86cb 0x2034401c48d1005)) (q (w 0x227624888569137 0x123c3d5489f892a 0x2032450c89f0f66 0x228e42b87c702ea) (w 0x1c0a452c7750dcd 0x23c1f0867d0ede 0x175a000c0050002 0x1b5a002c6710eca)))) (q (q (q (w 0x1dbc361408f8ed6 0x1d343b087208d87 0x1d963ba87128e43 0x1b52399c7350e65) (w 0x17dc17148a7914a 0x199c36a82ba9153 0x22b63b587149157 0x1c6433686db0575)) (q (w 0x199c39684de915f 0x17fc31848b18e26 0x197632e867e9167 0x1a7a33fc7810dc9) (w 0x1b941bc469f8ede 0x18c4338c77f0ce2 0x1ba404782bc916b 0x22e62ef82c6916f))) (q (q (w 0xde245dc287042d 0x156431448bd86aa 0x1e043ac48bf8942 0x230e2b7862a9183) (w 0x1d6a330c6610d1d 0x1cac384468f8eea 0x231610483e10d92 0x6a463c2ab058d)) (q (w 0x199436548c9879a 0x74416f46cb8412 0x23361a786269197 0x22f2467c607042d) (w 0x1da434548bd8dd2 0x1a4633286908d17 0x1b52468c22b042d 0x209c00d48d38eea))))) (q (q (q (q (w 0x15d431548278fca 0x1cd436d48d5898e 0x22bc23448d78e32 0x121c24a884891b3) (w 0x1d0c3b0871691b7 0x237e27c846911bb 0x74c290c5f50a41 0x238e1a782c691c3)) (q (w 0x238a472c1cf05bd 0x239e07488e3854e 0xdea33fc67f0efd 0x22c423648e9914e) (w 0x23ae39a87189163 0x7f2464c3a31191 0x18aa476c1890316 0x1e043a348ef8ab2))) (q (q (w 0x17742f582e491e3 0x23d625d83f491e7 0x82247bc5d508d1 0x23043bf46c98d92) (w 0x7fa460c6310eff 0x233247cc53303aa 0x4ac24f48fb8982 0xa2c100412b88be)) (q (w 0x19c6338888a91fb 0x1ef63db87bd0035 0x3e607f810301f2 0x1f5440a88930f81) (w 0x17dc17240f981f2 0x40e0c5818d01ff 0x1dda047c08f0eed 0x23a415e48938ed6)))) (q (q (q (w 0x185a474c19904ea 0x17fc30b48ff8eee 0x229645287729203 0x1dd435b490386ee) (w 0x1ae43b586e8920b 0xede1db8504920f 0xae2484c6090bd9 0x1da432b490b8baa)) (q (w 0x243e00486c5121b 0x140428282350b09 0x1ae63b586b89223 0x243438249138eba) (w 0x1c12486c3e10012 0xa9c16449158ed2 0x4a425d849e922f 0x246e2bd85009233))) (q (q (w 0x85a48ec57b0a05 0x23d219ec33d06a2 0xc420548f5898e 0xfd410b801b0b02) (w 0x4f40948127017a 0xc647a833d0282 0xfd400d86050255 0x23d4018808300fe)) (q (w 0x66427c40bd82ce 0x198e3328662923f 0x13d2332c2ab0195 0x1cfc490c4650ba2) (w 0x85a39fc6670e26 0xb2416383670462 0x6a491c2a710e6 0xab42f6492581be)))))) (q (q (q (q (q (w 0x24a638e8770924f 0x238a463c0df118d 0x6640f4492b81be 0x24be1568216925b) (w 0x1ea2498c0e711c5 0x17fc30949338796 0x24de2e88468926b 0x181c1fa8581042d)) (q (w 0xcf431586270c0a 0xd741c848f591ea 0x24ce26889329273 0xae449dc8a706ed) (w 0x24fe4528614927b 0x20b24a0c32906f6 0x12343f64943891a 0x251e2b18614928b))) (q (q (w 0x250a4a4c25d06f5 0x19bc34e494b89a2 0x252e1e5894a8d3b 0xe5c1ca834506c9) (w 0xcd41c8494d82d2 0x254612e892c929f 0x1dda4a9c5ef0bf5 0x184c2368955915a)) (q (w 0x140c28285590752 0x185c2e6846692af 0x19a433687770e32 0x224acc6d70db6) (w 0x119a4adc6590cae 0x1ddc2ea86690e2a 0x25764ac86170572 0x20144afc2f70bf5)))) (q (q (q (w 0x134441f496189a2 0x156c0c8850912c7 0x1b6c30982bb0ab2 0x1c64334866d0eee) (w 0x17fc25484670e2a 0x156c280883e8cdb 0x255c41f47158ab2 0x1b5c15d81910332)) (q (w 0x1c5430987770cd2 0x17fc254866d089e 0x17bc1e589608cdb 0x17fc4ae83290a2a) (w 0x241438946d78952 0x94c125838e8e33 0x255e2ea8466920b 0x258636a87130576))) (q (q (w 0x252c49980d70dad 0x259609381508daf 0xf2c4b3c4d10ff5 0x1c5638a884692d3) (w 0x1b5c2fd82f112d1 0x1f0236bc5150bde 0x116c484496989a2 0x35c194895c92d7)) (q (w 0x25be1ff861292db 0xb8a492c02f1249 0x25c60c581d9125e 0xb124b9c0cd08d9) (w 0xc5c2f64975854e 0x1afe33786be92ef 0xd54318497983da 0x25ee12e85ab071a))))) (q (q (q (q (w 0x1b724bec127042d 0x243c104466f8cde 0x25fe2ac8612921f 0x245a4c0c1b512e9) (w 0x35c4b0498385e2 0x6441d48504930b 0x35c389898508da 0x173c4ac82b8930b)) (q (w 0x25b419480d712b3 0x1b16362820892db 0x261e309895508cd 0x1dc423385cd0c25) (w 0x17544c349898e22 0x1c141f0498b8b9e 0xcce1998216931b 0x263e1a58339042d))) (q (q (w 0x1cc43afc7610ebd 0x264e26f85b71323 0x265646685e50595 0x265e36a87750d29) (w 0xb1a4ccc2751259 0x8c4163499b805e 0x267e06b82ba933b 0x25d24d0c0810475)) (q (w 0x1ba41bc49a385e2 0x269e1788872934b 0x1a524d4c57d0a05 0x26b623489ab8eca) (w 0x194632986510011 0x119a329c12502a1 0x26be34a86670e26 0x263c4d18925058d)))) (q (q (q (w 0x24960ec82a705e2 0x1a644d8c7610d75 0x223644684789367 0x26d61e584d11095) (w 0x26de23389ab0231 0xf4c38a898b0cd9 0x145c28a81d30fde 0x2014320884701ae)) (q (w 0x1b5c26884a912da 0x2492336c9330796 0x2114027818b0746 0x26d4268866d0ff6) (w 0x5a43e0466d8796 0x1c5626888048daf 0x1fee33686370796 0x26144b08199107d))) (q (q (w 0x2f43c9492581ae 0x137c02d84210f82 0x199c34a872d023e 0x7643f783c9124a) (w 0x13c0c583a303a6 0x35c0af85170a2a 0xfd205ec4d1108a 0xc409e843f0252)) (q (w 0x1a5a018c33d02ce 0x258637489258ed6 0xc43e049858232 0x2114059801b00fe) (w 0x1c1426983e08063 0xc444386570cb2 0x210c1d1805b0f26 0xc72018c8130fa6))))))) (q (q (q (q (q (q (w 0xfd410b8129055a 0x140c48e89a90c3e 0xd540c8883f0f82 0x1aec1bc81e71332) (w 0x1a64334866b0dd2 0xf24018811f0d2e 0x7643f7833d04ea 0x1344422884703a6)) (q (w 0x2f425084a70946 0x70c0c583a301ae 0x18cc28b8515009e 0x24c400d403182be) (w 0x62c1d182f11256 0x1fec0188967009e 0xc649983cb0cda 0x211205ec19103cd))) (q (q (w 0xe8c0ec88f509a2 0x19b401883c90316 0xbdc40240318796 0x47c4cb82ba8a2b) (w 0x195e1d985008a2f 0x252a32cc4d11059 0x34c08f40318062 0x19ae04080ac8cd3)) (q (w 0x1dcc15c85cf0c2d 0xdda333c6670daa 0xa44056466d8dce 0x1b5626887ee8d77) (w 0x1862382c1250195 0x1e0435a46198bfe 0x1fee31985c68d6b 0x119a443c1290275)))) (q (q (q (w 0x24ec15b48f5819a 0x24ce2ad8612923b 0x17b2018c4950061 0x185218cc31b0632) (w 0xd4a18dc563065a 0x95404d43138626 0xd4e07684788137 0xcca49dc27306f5)) (q (w 0xd1410b4333867e 0xbc42fd494b866a 0x14142028502936b 0x26ee4aa84649373) (w 0xdea4dec6bf03d1 0x4b40ab49bf930a 0xb8a096c367020a 0x13da0abc2fd01fa))) (q (q (w 0x270e15d89c18ba6 0x1bc43b586dd0e82 0x16ba36ec77d0eee 0x4c08948c19182) (w 0x174428649c5802e 0x8ac16249c788f2 0x272611786250bca 0x2ba47fc76b11fd)) (q (w 0x1dac3c249cb8126 0x82436186ae8f0b 0x83c1b546c3839a 0x13b428f49cd8416) (w 0x44a4e7c5ef0a4a 0x1d024e8c00d0016 0x266c4d148939126 0x424413499b854e))))) (q (q (q (q (w 0x27562e5861293a7 0x1c8423c49d789ea 0x6f416247218a26 0x1d224ecc20f0552) (w 0x13c17249db8eea 0x10642d249dd809a 0x16542cb88c493bf 0x2786276851c8b2b)) (q (w 0x1d2c2d7876b0eb9 0x162c2ad875d8a1e 0x21fc2d749e389d2 0x279e2c5850c93cb) (w 0xe541cb83611295 0x85c4a5893893d3 0x24e64f4828f0506 0x186a4f5c58b0b5d))) (q (q (w 0xeac2b2846b12aa 0x186e3b5874088d7 0x13d23a0c89309ed 0x1e143a5489391ba) (w 0xe5c14783648f0b 0x1d843a648dd8722 0x14444ed87128e9b 0x1ad635a874693b7)) (q (w 0x1d0a3a3c55b0c29 0xa341b247438ec2 0xb8a3b0c391072e 0xb824f6c35501da) (w 0x130431349ef83b2 0x27ce1ae821693e3 0xb324fac1270639 0x4ea4fbc025004e)))) (q (q (q (w 0x15bc31249f9824e 0x234612688d093f7 0xe5c16382cd0552 0x27fe2f482c493fb) (w 0x22500c5e90591 0x8bc28346638cc6 0x28160ed82e49407 0x552503c447015d)) (q (w 0x2440574a098126 0x2836188836a9417 0xb82507c1b90591 0x94c1724a1184ae) (w 0x143a129c2a710e6 0x17d44f74a1389d2 0x285e2fa8872942b 0x283643982531419))) (q (q (w 0x1c4e2d7868f0e25 0x16ba4cec99d0591 0x1bba347c7730d1e 0x9540aa46ef8de2) (w 0x28661b482df0ee7 0xa6a50dc44b0161 0x248c5064a1d8456 0x287e15382c704a6)) (q (w 0x1a5a510c095083d 0x124053469791fe 0x12c17048ff808e 0x1d2e3b5874a9447) (w 0x85a32bc5710cad 0x146a3b5c347066e 0x245437a4a2589da 0x158437ac3b107c2)))))) (q (q (q (q (q (w 0x178428349158ab6 0x17942a98624944f 0xd0c1c882c713fa 0xb411981bc93fb) (w 0x26e024809a9453 0x182a514c1891451 0x15542d3460b8aae 0x16862aa85a08b4f)) (q (w 0x11822d1c5550b45 0xe841dd4461874a 0x7760c581dc8777 0x160a2d2c5550b49) (w 0x154c2c245838aa6 0x154e2a985868b0b 0x6ea0dec1890379 0x6240df41bb8312))) (q (q (w 0x7060c481c0837f 0x26d22c3c5f1134d 0x62446849a78be2 0x15562aa89de91a3) (w 0x15b2441c0e31105 0x152c2b5456d8a96 0x15a62a585688ad7 0x7320e5c1850395)) (q (w 0xe641d841cd830a 0xf0e1cd83c28763 0xeba1e2c39b0789 0x153c27543af8732) (w 0x68e0c181a289d7 0x23e20d2c1830349 0xbc44cd454f80ce 0x55e2f8815691f3)))) (q (q (q (w 0x25c21a6c34d1391 0x8544ec49718bea 0x1d860b887609337 0x2452235c4ad08d5) (w 0x15342ca49158a96 0x248e12989228b2b 0x2232fc65f0011 0x196c00446558caa)) (q (w 0x196e34380b88013 0x82205cc6890171 0x1b1c10446878d82 0x8a636682288413) (w 0x922344c6cf0491 0x1c041f042498da2 0x1b1e38183e08d83 0xf82366c70707c1))) (q (q (w 0x1c2c1f046cf8e12 0x1b4639c84ea87c3 0x175a275c73b09d5 0x1e0432d45d78ece) (w 0x1a263c086888cb7 0x1a6a2ebc7750bad 0x1bc4342469b8e6a 0x2e637880b88d0b)) (q (w 0x1a1a114c6f10451 0x1db436046878eda 0x1aa63b786a88d83 0x1b1a32ac76f0ca9) (w 0x1da435546c78ede 0x1ac63b486b08d57 0x1b42378c7690df9 0x1d5c37b46d18ed2))))) (q (q (q (q (w 0x263ab80088def 0x1b32104c7570411 0x1cac33b46cd8eae 0x1a8e39586a28cef) (w 0x197a37cc72b0df1 0x1cac367465f8e56 0x1a0637186808d9f 0x1a9a33cc6e30cf1)) (q (w 0xfac00d46a78dc6 0xe961d2801a87d7 0x6a1d0c3a10035 0xe8c00d46e39042) (w 0xe9e1d3801a8747 0x6a1f2c3e50035 0x1fac00d43f187e2 0x1c0640e801a8dfb))) (q (q (w 0x6a381c8110035 0x20ac00d47079002 0x1c2e411801a8e13 0x6a395c8150035) (w 0x1e9400d4735903e 0x1cee40c801a8e73 0x6a3abc7f90035 0x641fa401b8f22)) (q (w 0x4600883f48033 0x1b8a00ac01507e9 0x63c1d343f58fbe 0x13ae0c384ea874f) (w 0x1bf20c3c1870da1 0x1f6c38046d18f92 0x1bf63e887028dc7 0x1c22380c7cd0e0d)))) (q (q (q (w 0x1f8438547038fce 0x1c263ea872a8e0f 0x1ce2385c7dd0e69 0x1f6439d472b8f36) (w 0x1ce63e587568e6b 0xb7a00dc78f0035 0xe6448a473b92e2 0x1d9e0cc89c28eaf)) (q (w 0x1da615282a3121d 0x1db615e82b9032e 0xb244ce80270379 0x5400c88268edf) (w 0x209a3bac86b0022 0xada07bc10101ee 0x1ddc337861b1382 0x6642ad86150efa))) (q (q (w 0x1e3e2fa851e8f03 0xffc462479183a6 0x13dc27c854b043e 0x1f6e0d682c88f4b) (w 0x1fae47981d10749 0x10a40f789130b6d 0x13da3fcc27700b6 0x172c400c6d90e86)) (q (w 0x156c0cc8781056e 0xa0414689f29023 0xe5240ac3970722 0x173c408481986c2) (w 0xbc16247818f02 0x20764cd82a91023 0xe441a6824d042e 0xeba40fc9fd072e)))))))) (q (q (q (q (q (q (q (w 0x13d4360819b0de6 0x12a4255842309ee 0x18742db85cb0c02 0x21f4442875f0e8e) (w 0x156c1bd86e70dd6 0x13a436143af84ea 0x7bc27b83590076 0x1afc30d837903d2)) (q (w 0x1b0e3be87770dde 0x184a410ca290281 0x13da361c5ff0d86 0x208e43e888513aa) (w 0x9d42ad87e30d85 0x57c1d783230656 0x2432361c869104a 0x1b2a415c45308a2))) (q (q (w 0xf841bc85af048e 0x1c5c30086ef0ebe 0x26ac23648f38e36 0x10944c9490d823e) (w 0xc3446249138aba 0xde42288195048a 0x119c0f781ed06f6 0x24943b289b10dd2)) (q (w 0xc3608f86950d32 0x20aa228c15f075d 0xd04402491580aa 0x204c1a7884b08a2) (w 0x12228c31f1086 0x154415846711e6 0x26244c5830d00b2 0xae2479c55b04ea)))) (q (q (q (w 0x25c6469876511ee 0x18ac313822f119d 0x25664ac895c919f 0x243e0e381c9121d) (w 0x6f240fc343103d 0xb14163802f046a 0x257631586270bca 0x2076154881d058d)) (q (w 0x26261468281042d 0x262e211842507c1 0xb2c2c185e50c51 0x50451480810106) (w 0x26ae2ae85ac9337 0x22fe26f88bf0b6d 0x16d24dac2a913e9 0x1b7c19849c18c5e))) (q (q (w 0x7a40ca83318d0e 0x270e13a837a8d0f 0x27262a5854d0b5d 0x60e0c2818303d1) (w 0x49415586050639 0x24c4138775042e 0x20c0408091012a 0x1f9405880af00fe)) (q (w 0x116c48c418590d6 0x10fc3ba445b8c0a 0x1a743b149198866 0x117408380ca93ab) (w 0x32e06f81250556 0x6140358061104d 0x26243cb41858842 0x26224ecc7e510d6))))) (q (q (q (q (w 0x6124efc38b103a 0x1d8c2d741858196 0x27063b189c093e7 0x2607980090d19) (w 0x7b406a80d10082 0x60c34e811f023a 0xbac1c6468d8d7e 0x1b3c3a9856c93fb)) (q (w 0x129c26983e08adb 0xb8a515c98b09be 0xbac0878a2d86c6 0x28be3e385f7054e) (w 0x7a2518c3630f81 0x12844774a33839a 0x28de26f85b7146b 0x212251cc2eb12e9))) (q (q (w 0x6441654a3b945e 0x128447a4a3d819a 0x23d650e88cf0596 0x27ca51fc6070c4d) (w 0x28ac365855f0c5e 0x21a43f18737099a 0x1a1c1bd49f3904a 0x70c4f986ef0d7e)) (q (w 0xd643e3810f05d2 0x1834158835506ae 0x17dc0af88690fc6 0x2452343c2a71092) (w 0x7a40f688f5003e 0xba40c281c30496 0x16a40ef810f02ce 0x21ac43487e30fca)))) (q (q (q (w 0x108c15385f7104a 0x6162148797084a 0x8bc3ba80950159 0x59c3138625098e) (w 0xf2c43248f58102 0x178c2fe847d1116 0xd9c1b4821711ea 0x1f1c087845b030a)) (q (w 0x28dc21084290f2e 0x1d9435c875f0e66 0x1ba437586ed1122 0x1a1c1bc86e50dce) (w 0x1f942d484d90c9e 0x17dc406815f10d6 0x129c48941859092 0x47c51e81ee8d0f))) (q (q (w 0x218247ac6b9124a 0x61641c8a3b030a 0x2122489c22b0379 0x279a0c2c18508fe) (w 0x27542d8491589d2 0x6161a781848b63 0x2c24f3c07f0161 0x282a4f9c07f00d6)) (q (w 0x10cc0584a0b80c2 0x28ae03f806b0022 0x39c51584c71335 0x24404080a69337) (w 0x290617582e2946f 0x137a4fec36313f9 0x24640574a43884a 0x266c41380610122)))))) (q (q (q (q (q (w 0x5c422d80cb10d6 0x9742d481df0f8e 0x20341a182770f2e 0x6160c2884904ea) (w 0xcba48cc4a909bd 0x1b2c4c5432f8dbe 0x184c26f8601061e 0x12a441146df8c3a)) (q (w 0x1b0419748238ab6 0x108c2128601061e 0x6542db861d0c26 0x272444288230ab6) (w 0x91c36f432f8952 0xcbc0ca85af06f2 0x272444288230ab6 0x154430942478952))) (q (q (w 0x15463018616865f 0x1b7e13a8a3b1019 0x266e4f98a0b104d 0x203249ac55b1269) (w 0x91a4e4c15f145e 0x26c439b87630dd6 0x7140f6868d0d6e 0x1b2c068866300aa)) (q (w 0x1b0c19588f30336 0xc3c4c58a3b101a 0x187430985cb0c02 0x209443487e30562) (w 0x27244c984230d0e 0x91e438855b1092 0x28bc406862f06f1 0x1de4377875f0b5e)))) (q (q (q (w 0x21244e482470efa 0x209a123c8710ab6 0x274a083c107021a 0x11fc41c410d8222) (w 0x21844248247061f 0xc3a123c6df030a 0x21c4123861d8952 0x18c20c2c1851092)) (q (w 0x1192121c2410486 0x238a123c39d0732 0xa9c165468785d6 0x47402081ea8d87) (w 0x1b7e35f869d00aa 0x10b621686c10e19 0xb1a386c21f0ad5 0xcba479c2a705d6))) (q (q (w 0xeac39f432f8a96 0xc8c2a8473f8aca 0x15941fb89d69327 0x16406a811e9393) (w 0x11b41d5882a93a7 0x1432123c24708ce 0x6f24ebc4110826 0x13a427a4a0b805e)) (q (w 0xbac1a18974945f 0xff420084fa948b 0x1c9c06884b2948f 0x12ce4c686cd12b6) (w 0x1d52524c5e50c4d 0x292e2a5870d0d96 0x146a526c40109e9 0xd5c1bb4a4f8796))))) (q (q (q (q (w 0x183c278800494a3 0x29061538a4089e3 0x47a529c0330741 0x1a7402a86df147a) (w 0x34405b84668dbf 0x6400a86e2816f 0x1640f74a3d8022 0x1a6c08c419b8336)) (q (w 0x295e2fb8a4094ab 0x296634c89b103d9 0x47c52dc9b303dd 0x208641086c294bb) (w 0xba2529c18914a5 0xd044794a5f821e 0x298e269824694c3 0x914362868b01e5))) (q (q (w 0x60c37783791326 0x1afc0f68041065e 0x1a7408e811f016a 0x25421c80ac816b) (w 0x16641e8841e8307 0xe8a197c0950872 0xfec43c43d18032 0x1d4c2b4468b87ee)) (q (w 0x1bc44c647538d9e 0x299630389f490f3 0x1b22528c32314a1 0x1472533c25f04d6) (w 0x212a534c59b03b2 0x543844a6b898a 0x29b642280190022 0x29be1758363071d)))) (q (q (q (w 0x2914537834d1415 0x1f041a182eb0d0e 0x282e30e8848869b 0x25f2522c1671335) (w 0x266c0a88291050a 0x16c3cb844902ce 0x1f1c05a80cb021e 0x2214424886b0fca)) (q (w 0xde41aa832b0e5a 0x2d639b86ef06f6 0x266c0a8829112f9 0x25f643587e502ce) (w 0x1bbc39f8a511189 0x2482537c7370e5a 0x184c3bb88ad0c36 0x137c216856507ee))) (q (q (w 0x1f8c23f883914de 0x15962ff882510d2 0x24864c988a514a1 0x9cc12f826b0ac9) (w 0x7b24c9c4cd09a6 0xd640e28379120e 0x24044ad832b118a 0xc343be80d101aa)) (q (w 0x2634216805b0d1a 0xd642b241c59242 0x1b9c1bd83790656 0x20e40e284270e7e) (w 0x1f8c05a847f09be 0x134c436882510d2 0x2d64248993099a 0x2d20e2c31f1201))))))) (q (q (q (q (q (q (w 0x203443081851416 0x24943748376816b 0x25f41b382168acb 0x59c4cd8291050a) (w 0x1a3643587e50892 0xd64112800100f9 0xde41bd80a50146 0x2f2000c6e90d06)) (q (w 0x33425982cb0082 0x1ae408e811f13a6 0x16c1398001124a 0xd3c065868d0f2e) (w 0x136c25386c10cf6 0xa9c41288690fc6 0x20e408784cd09a6 0x643887c708fe))) (q (q (w 0x1f608780cb0d19 0x212402d80a58f2e 0x28a05ec7c710da 0xfc03e879704e6) (w 0x4744e980b70012 0x1cb434e86850eca 0x20943f184df0e6e 0x21b203ec7c71092)) (q (w 0xfc08e40a3814a 0x89435e80a10d36 0xd640c8833103de 0xdec165895b06ae) (w 0x33406880d506f2 0x23d418686e90d06 0x1f8c1a782730562 0x20e4153882510d2)))) (q (q (q (w 0x47a01fc87108fe 0xfc4c640a192c2 0x2f403e80a3084e 0x1f1c23f88390002) (w 0x209443484d3099a 0x1dd2000c86d1092 0x18a201fc4c70976 0x4430407d8c0e)) (q (w 0x28ec4068185016a 0x146c12b82168003 0x15dc2f086070a3e 0x1dd2051c62b0c4e) (w 0x10f43ba40a58b32 0x1fc05640b58862 0xa64224899a817b 0x20343e387970196))) (q (q (w 0x40ac815f02ba 0x60c2884910da 0x182c0c2c3151039 0xc364818900844b) (w 0xbc44ba88f90379 0x1a0e05083788967 0x161c50689cd0965 0x1a3600a8a528d0b)) (q (w 0x1cfe26984cd0d9d 0x207626984cd1319 0x472481c76508d1 0x70c07681ed1366) (w 0x241e15382e110e6 0x50e0a581430151 0x52e1478283042d 0xa3e0c681890589))))) (q (q (q (q (w 0xf341e8497d8682 0x22941bd43cd878e 0x264e49289a487a3 0x19c2408c811058d) (w 0x7842d746718bfe 0x7863af84f71426 0x2b24cdc4850001 0x27ba4d2c2850126)) (q (w 0x263c16349b386d2 0x13a43d249ef81d2 0x186c420823d06f6 0x133401881dd0dde) (w 0xb843be877709a6 0x294c0a1861707be 0x4140c88a29063e 0x248c4c182c70216))) (q (q (w 0x204c3e987d5108a 0x12a449085ff054e 0xbc42f8848d105a 0x27242164143907e) (w 0x1d0c396877709be 0x91c38b8765115a 0x50c06684d3099a 0x16a422484a90f82)) (q (w 0x269c246864d105a 0x204c3e981df09b2 0x2014425815f1086 0x1640288001107e) (w 0x266c02d879300aa 0x20b4411875a8287 0x278c24685af03c6 0x210413a855b0b16)))) (q (q (q (w 0x50c2a0852f108e 0x441f88051096 0x1a5c08e41439336 0x248c16380ed063e) (w 0x1d945314697854e 0x1c241d68695006e 0x39c06f890d023e 0x12a43e08697019a)) (q (w 0x210c3e987d5108a 0x50c4a185ff02be 0x17c4402883f1096 0xde000899b05e2) (w 0x2ec170804b0e11 0xa9c2f88685139a 0x244053414385e2 0x50c49581670e12))) (q (q (w 0x268c163822b1452 0x211c22884b311f2 0x20fc0ef89a70c66 0xdc00082f1054e) (w 0x266c02d879300a2 0x284c3a586e88287 0xb941aa81c306f2 0xbc415385f10b0e)) (q (w 0x1c2422888f88d2f 0x1f0434b810b020a 0x211c42082750b16 0x57c41f85410a5e) (w 0x1a5e4cd8001100a 0x9d447a88bd120d 0x50c319884708a2 0x20fc01b8697134e)))))) (q (q (q (q (q (w 0xa9c2f8880502be 0xde000899b05e2 0x19042a089a70001 0x91a0a1c001006e) (w 0x1a7436f88ad13a6 0x3343be877709a6 0x114425488f30c26 0x210c3e9848d105a)) (q (w 0x1a5e2ff855b054e 0x1e4c1a089df13f9 0x21140ac815d0f82 0x211c0ef86970faa) (w 0x266c01b883f0286 0x28c41c746978002 0x114425989a30456 0x20fc0a1884703be))) (q (q (w 0xdc18086971336 0x18dc1a641438002 0xdc0ef81431096 0x1692000c99b0002) (w 0x10c1e14037882a 0xc0620784de8287 0xb821a6c26f06f5 0x3542364451839e)) (q (w 0x162428744b3875a 0x1b7e19486148d2f 0x11823a5c3170c15 0x17fc46047a5818e) (w 0x15bc31148458ab6 0x23062fa8a04917b 0x772479c5710b91 0x13e02782570a32)))) (q (q (q (w 0x14662da899109bd 0x1bce32886f30761 0x23d6164899d0379 0x18a2483c57d0c51) (w 0x6d42814921845e 0x14ac2fd49238ae6 0xc428e492b8bde 0x13b428140318a36)) (q (w 0x266e29a85fa9323 0x272629284ed0a01 0x277e049824b014d 0x273a502c2591421) (w 0x288c2c34a0b83b6 0x266a506c2a70be2 0x12c0ee4a118c66 0x288e0e182de8097))) (q (q (w 0xcd619a89891299 0x28ee2f785250bf5 0x225e2b788971421 0x298e0bd8989072d) (w 0x1d823bfc77f0b59 0x26241c64335866a 0x23c44e3476182e2 0x92c0ee49c78e3a)) (q (w 0x1e163c2863094df 0x2602449c89308d1 0x39c50749818696 0x29ce27484f694e3) (w 0x126e24c849b08cd 0x1e0252aca550db5 0x235c15c4a758652 0x29e60dc82ca94ef))))) (q (q (q (q (w 0x55253dc3c90a35 0x8d40dd4a7d8132 0x2a061a4862a94ff 0xae227fc4ff08e5) (w 0x26f43a24a838cde 0x2a16377837a937b 0xb1a543c66f0e89 0x1b4c15c43038606)) (q (w 0x39c53c4a89800a 0x13d443f85ac94f3 0xe7406b846889eb 0xafc281487f8732) (w 0x2a361b2838c9517 0x1612547c44509c9 0x13b42824a918472 0x29de53b84689527))) (q (q (w 0x188a54ac8d30571 0xcac4a34a978bc6 0x127e25b849e928f 0x261a54cc2750b69) (w 0x16ca54dc0d70bfe 0x20c0584a9d8ebe 0x7540fe44438886 0x141453f850083ab)) (q (w 0x7f254fc5e714ff 0x17dc1744aa183a6 0x2a9631985fa9547 0x2092553c1d305c9) (w 0x5e40904aa9892a 0x2aae35881cc82f3 0xb1a556c2330375 0x1c40fe4aaf85da)))) (q (q (q (w 0xca41bb4ab18a66 0x4400c86fc9567 0x22ea41ac835002a 0x17d417048bb84f6) (w 0x100424c83e0956b 0x249e2fa8926956f 0x8c455cc0330375 0x2af62818abb8a02)) (q (w 0x15bc46186230bc2 0x13b43c84abf8c66 0x28862198a209583 0x1e623c6c1610f19) (w 0xcf403e4ac382be 0x64395407d842e 0x1ebe3d78011002a 0x2b16017802503ed))) (q (q (w 0x4823b4c7690571 0x14a4560407580ea 0x134424287d29583 0x159408c47d38fae) (w 0x1f4e24787d28acb 0x1a0e02d82730d05 0x27823e9c7d30fc5 0x5ec1c647d783b2)) (q (w 0x278602d811e8fc7 0x293a563c1b51351 0x9442aa4a4f89da 0x2b2e254888e9593) (w 0xb82546c16d1519 0xc7c4774acd855a 0x102411c8582959f 0x1e603c812095a3))))))))) (q (q (q (q (q (q (q (q (w 0x17ea521c4a71485 0x2b4e2f882fb0a8e 0x272a56ac66f0e9d 0x17d43eb4ad784fa) (w 0x10041fc85b68faf 0x2b6e15689f495b3 0xdea56ec22f0b05 0x235c2334adf82be)) (q (w 0x2b8e254895895c3 0x170c2e484150b4d 0x169e55487a2882b 0x61a275c39f09d5) (w 0x10245484187873e 0x170e1788a0c873f 0xc22d3c87f0b4d 0x17d44d940318bde))) (q (q (w 0x21fe31988968f47 0x15b244bc54b156d 0x56c341456d8a96 0x1a1617886848d07) (w 0x1a2a4d9c535157d 0x17c4342468b895a 0x1fd403b87968d0b 0x1fd40338826941b)) (q (w 0x128c25383e09523 0x247e274891e9553 0x18ac4ca85e309fd 0x3a41a784c50c4e) (w 0x167400c868c89ff 0x7d40f983d90b8e 0xcc20281bd0b06 0x8d423982c7042e)))) (q (q (q (w 0x179430386050312 0x265431585570bc6 0x1314074834f119a 0x7d60d082ba83e7) (w 0x7260e4805503d5 0x17ea2abc7d30de5 0x1722346c5f105f6 0xaf2379c5770522)) (q (w 0xc7c23388d791ae 0x2ade31186250942 0x233255fc5990061 0x11e2466c6050976) (w 0x1a3222ac45501de 0x2a1c27c4ae58a86 0x217451e4a878576 0x18c0e881fc90bb))) (q (q (w 0x12b44b78464947b 0x21224b7c8850eca 0x13043144ae789a2 0xd8c17982de95d3) (w 0x2bb643e876695d7 0x16b42da821f0ad9 0x2abe1538aae95df 0xd32578c32b0c2d)) (q (w 0x5cc0a7434d82b6 0x1bfe37f83c495e7 0x1f4c26a84d71189 0x1df4377837495eb) (w 0x2206151888095ef 0x2be622084370021 0x1db22cac7d30b29 0x1f4c487476d8fa6))))) (q (q (q (q (w 0x19463e98650921f 0x20aa32ac7d30ca9 0x1f4c331482b8fa6 0x256e3e9895a8cc7) (w 0x1b2232fc7d30cbd 0x1f4c36546c98fa6 0x1b163e986c48d97 0x91a104c7d30411)) (q (w 0x1f4c00442478fa6 0x23163e988c48013 0xcc2533c7d314cd 0x1f4c52543318fa6) (w 0x1da63e987689497 0x1f4e03181d103fd 0x293a57dc63315c9 0x197c3644a4f8a4e))) (q (q (w 0x10b413788c495fb 0x2c0644482e495ff 0x13b40e985290a39 0x20fc0cc87ee9607) (w 0x13dc1ff856a960b 0x2c1e0cc84e9123e 0x194602e86510ce5 0x19ce0d1865f0d59)) (q (w 0x1ab636286b10395 0x6400880150e69 0x198c1f04b0990a6 0x131c25d87ae9617) (w 0x2c360cc82ba8f5f 0x2c3e0ff802703f1 0x94a311c5e50c45 0x1c942574b1185de)))) (q (q (q (w 0x8bc1c944af8d82 0x6dc2844725846e 0x2c5617689749627 0xb7c17181cf125d) (w 0x283a497c2fb0be2 0x2a9a58bc0e505de 0x123c4294aa78bea 0x2c662fa8b0290a7)) (q (w 0x2c6e4c686f10789 0x224458ec5ff1115 0x2c862c58844963f 0x2c8e268848514d9) (w 0x2c8a592c5631189 0x21ac1f983ef07d2 0xb8a1f4c86b10a6 0x13da025c2e10096))) (q (q (w 0x198c37f43ef937a 0x1bfe2ad85ae87e7 0x214e2818ab90a01 0x1b2a070c0e10241) (w 0x4ea435c321064e 0xdd24dec13d0056 0x3f41b548a7914e 0xa8c152890e9647)) (q (w 0x2ca6254896c964f 0x184a595c15f06f1 0xb12300c601094a 0x163c4624b2d8bbe) (w 0x1ad635a8a12965f 0x17c42fd4b31925a 0x2c8613a8b209667 0x1de4478861b03c1)))))) (q (q (q (q (q (w 0x78627487710eee 0x1d1c2d7836f1115 0x1d3444287590f0e 0x162c2ad874911e2) (w 0x1e1e48a874d8bfe 0x270215bc199056d 0x19fc1ba49158dde 0xa940044b35963a)) (q (w 0x3bc068811a966f 0x2cee26b83e09673 0x293a59ec0b70011 0x16442da4a4f8be6) (w 0x3c4331440f881e 0x1644ad4b3f81de 0x180c19286149683 0x2aca5a2c8c51687))) (q (q (w 0x1c9c2584ab382be 0x2d261fe8b478d9a 0x1b225a5c44709c9 0x25ba5a6c35906ae) (w 0x13045404b4f889e 0x172c2874a818c7a 0x1b603680e096a3 0x46a070c2af0e09)) (q (w 0x2d325a9c05501e2 0xf0423c4b558cbe 0x23ea5abcb3f0cc6 0x293423248fb8c72) (w 0x111c1ef4a4d8756 0xf7c222849696b3 0xf8433c805c96b7 0x2d7626a83e08cf3)))) (q (q (q (w 0x20861a784c11041 0x7325afc5670c29 0x7360f581ef047e 0x7aa11fc05b03dd) (w 0x70c28f4b618086 0x180e301861496c7 0x2d960b4817f0f85 0x1bd22abc3fd0aad)) (q (w 0x11e408d84110042 0x2da6093814c96cf 0x11a41fe849b16cd 0xaf224dc44f08ce) (w 0x2d7a5b3c327033e 0xbbc50b4b5f8656 0x38c17788e296d7 0x2db6191860291c7))) (q (q (w 0x2dbe1df81c71189 0x147a555caab0d89 0x62c10b4b7183b6 0xb8c172835d06c2) (w 0x1abc0e64b7387d2 0x64c19382bc839b 0xaf4113856a8d5f 0xe422b5c1990ece)) (q (w 0x1bdc1d84b7586c6 0x1bde1fe84b10e4e 0x1b12275c4eb0009 0x2632136c26d04c6) (w 0x11a2393c4ad094a 0xb322abc4670aae 0xf45b04b7785fe 0x10401c81ea96c3))))) (q (q (q (q (w 0x2a3a020cb6108f2 0x2b645a34b6182d6 0x2ab60168aac95b3 0x103e207849915b1) (w 0xb8256cc2b30009 0x12c25bcc18d0316 0x13aa258ca470932 0x1402275c62d0b16)) (q (w 0x148c2804b7b8bc2 0x2dfe2be81ba96fb 0x85a5bec4ed16f9 0xfa41b2421787d2) (w 0x1cee1f4873a86cb 0xcf24a6c3e91299 0xfa44c7433d87d2 0x24461f48910931f))) (q (q (w 0x252a199c3e90665 0xfa44f4494b87d2 0x23761f488dc93d3 0x1daa468c3e911a1) (w 0xfa450f476b87d2 0x461f48010943f 0x205240fc3e9103d 0xfa4467481587d2)) (q (w 0x26261f48988919f 0x6200ac3e90029 0xfa4051401987d2 0x28ae1f48a2a8147) (w 0x52a4f7c3e913dd 0xfa449c414b87d2 0xf361f483cc9273 0xcd23b0c3e90ec1)))) (q (q (q (w 0xfa4531433587d2 0x22ee1f488ba94c7 0x2be203ec3e900f9 0xfa45464af987d2) (w 0xfa61f4892e951b 0x7a2497c2211465 0xd0446e4a3384ba 0x42c16f4b818c8a)) (q (w 0x2aae1228aaa9707 0x14225c2c16b1041 0x2e1e29c81ab0ae6 0xd945c4c8bb0719) (w 0xe441ae88ba9717 0x22ec40c4b8d872e 0x20665c683370ed6 0x1ee63cc80d70f71))) (q (q (w 0x11e25c7c07f0069 0x14a45494b91807a 0xc8419386c88a53 0x1eac06b87fc9527) (w 0x6340c482c89727 0x10cc1e4887a972b 0xa5c2a281fe90f7 0x13ee2ad84fa972f)) (q (w 0x27160c589c505c9 0x232a5ccc093014d 0xa2c10b48cb8202 0x49c10b4b9b84fe) (w 0x50409d8081173b 0x6bc58a4b9f867a 0x22e40d38b729743 0xd9c10b4ba3859a))))))) (q (q (q (q (q (q (w 0x49c5c44ba586d2 0x2c560d38b149713 0x2e9e06f80e70e55 0x21325d4c0230aad) (w 0x7da5d5c84f1582 0xc9c3394bad808a 0xd7410b46738046 0x2ec61d68b0a975f)) (q (w 0x85a2c7c58f0b69 0x1e424fcc33d13f2 0x2ece2998aa70bd2 0x2e2a5dac1d31569) (w 0xa1c09d8b8b824e 0x7445c14bb7871a 0x2e6e5cd81fe9773 0x18e03180fb0241))) (q (q (w 0x2eba5ddc28706c9 0xa9c3ed4baf86c2 0x4140858734977b 0x2f062c98630977f) (w 0x23925e1c34f1741 0x15545814bc586d2 0x2e6a581c5f51582 0x2ecc55383d7055a)) (q (w 0x2ece2a28b9b83a6 0x2d3431885ab06e9 0x17fc19486150636 0x18e421a84e48b57) (w 0x2f1e3228938886b 0x2f265d28965042d 0xdd25c4c94b1711 0x2e940a84bcb8486)))) (q (q (q (w 0x16ba5e6cb87024a 0x1dac1c84bcf8b26 0x63455387dc97a3 0x2a9e2b78b7a8fbb) (w 0x28f43e9836711a1 0x52c1c947d39196 0x28f613d894a9197 0x1f925bdcb8d13d2)) (q (w 0x2e360c487cb1306 0x26744c78ba508a1 0x114615385f1058e 0x2f4e0858105104d) (w 0x69c45c8ba510e5 0x2f4c50c898f059a 0x14725decbbd08a2 0x123c3e34bd58aaa))) (q (q (w 0xd61cf803497af 0x2e345eb816b1779 0x11441a087ba977b 0x287a5ecc2a7058e) (w 0x2f6e153899d16e6 0x2ef45eec4d110ad 0x2f7e5e987c6977b 0xda45d2898f1629)) (q (w 0x2f7c16f87c7162b 0x37c073882703a2 0x1f0a5dec7e5177a 0x11445eb8be189a2) (w 0x2eb40894451971a 0x73c1708b15049a 0x2eb62f882a7131e 0x2f8e268848f0e69))))) (q (q (q (q (w 0x2f9624784d1177d 0x2f9e268848f0f85 0x2ef422880e717ca 0x1fac1d3897688a3) (w 0x2c5406f80e706d6 0xb940c581d117b6 0xa9c228858704a6 0xdae5de85f106da)) (q (w 0xb0e06f82c31759 0x2f7a228c63f15c9 0x2e8a3f5c34110ea 0x69c5d74977854e) (w 0xb9416f8b2d162b 0x25dc06f882703a2 0x20341a088750fd6 0x2f623f5c2a70fca))) (q (q (w 0x42c3dd4875971a 0x2f9408949778e02 0x11d44bb8baf0b86 0x11d416189a3034e) (w 0xb0e07380df01c6 0x1c023e6c97d0f99 0x263c0e889a3162a 0xb0c2c3825305ca)) (q (w 0x21d406f80e70f9a 0xdac15387eb0be2 0x123c26887fc8587 0xb0e16187ff06d7) (w 0x1e4412c8bb30aa9 0x17a416f85311112 0x1ff23e6c5f105ca 0x2f0c43047eb891e)))) (q (q (q (w 0x6ac4d4487590e2 0xbec17687fe92ef 0x2e5a161c2c312fb 0x3ec4134b1580ee) (w 0x166c28e40fb81ea 0x2e8e25b8774972f 0x2eb621b84410ee9 0x5540928097104d)) (q (w 0x18e45474bb382a2 0x2d1a5dec16b10e2 0x29cc4324bc38756 0x17e02f8a3697b3) (w 0x28de2b785390a05 0x7525f2c57d042d 0x263c16641d58a66 0x90c5e74be981c6))) (q (q (w 0x2fb609180b897d7 0x85a0eac06703a9 0xb1c16682a9034e 0x17e144805e97df) (w 0x2c925f8c4a9136d 0x37c39a4b258ac2 0x12dc25f801897e7 0x2ef62608bbc97eb)) (q (w 0x1f1a5fbc1290ee9 0x264c08e4bf982d6 0x1c861e087209327 0x2e8a5bdc17f16f5) (w 0xad427c4ba3897e 0x1d9443e85d708d2 0x135c5ab8896856b 0x1c440d084f1054a)))))) (q (q (q (q (q (w 0x11a446f88930e3e 0x13a42ff844f056a 0x1c454842b581ae 0x2d5c1de80b316b6) (w 0x20940ef847508f2 0x13cc36f44f18f66 0x19bc44284f3857a 0x13e619487230e3e)) (q (w 0xeb427c84f11675 0x11ac25282b50752 0x118c3d980d712da 0xb0c1948825089e) (w 0x136444f84f18bfe 0x1c8e59f8b3a8baf 0x11ac46f84a50342 0x12443d980d712da))) (q (q (w 0xb0c1948825089e 0x2cea449c4e90bfe 0x1ecc4b68b3f094a 0x224c1d683ab0922) (w 0x175e41282c30bae 0x2c6a449c4d9113d 0x46c23c84d7007a 0x2d6e22786950e3e)) (q (w 0x234c44284f312e1 0x25b423584a516b6 0x224c3d984f381ae 0x17fc1948825089e) (w 0x2fec0768b9a97f7 0x1f9416185d710ca 0x2f2a2ebc54510c2 0x6843b48b9b86b2)))) (q (q (q (w 0x1c6c33782bd16ce 0x13ca0d0c6e70f06 0x113c17c87b309e2 0x17fc1618329104a) (w 0x25c40d044f18a8a 0xeb439141a188d2 0x3c423584a50342 0xbe43d980d712da)) (q (w 0xca4412844f09e2 0x21842eb82c30bfe 0x13c61b688710c92 0x2bd4279c267179d) (w 0x2d6a2ebc2b90546 0x17fc2358971056a 0x2cea15ac4a5089e 0x1c8e2278b5b16ae))) (q (q (w 0x1f32278c48f09e1 0x2b64388476983a6 0x1c8a56cc46911be 0x19bc44047238e3a) (w 0x8641338789118a 0x2e9459a8b1d09ae 0x1294256832906aa 0xa94541478992da)) (q (w 0x16f42844a838e36 0x1c40d883b90402 0x56c3cb45bd8a72 0x2cee12e8297137e) (w 0x2e1c0d583dd11f9 0x14e450c8bc911fb 0x1f1c2de8bd302d6 0x1f94278836d0c92))))) (q (q (q (q (w 0x6c41dc850896b7 0x6c40fd4bcb8a7e 0xb5c5e98b3b00e2 0x14fc17c87b301da) (w 0xb4432988269677 0xa2c5e4465383a2 0x2f34548427f84fe 0x77c32981fb07ba)) (q (w 0xa2e3f2827f0a7e 0x7ec5c381cf1791 0x14fc14580710772 0x209a13fc7e504fe) (w 0x2ecc5e4428b824a 0x9fc0d881ab174a 0x1f1c59d816b0fca 0x1ecc06b836d0c92))) (q (q (w 0xca42788b5b05f2 0x2f2a13fc2c310e2 0xd60d883b9006a 0x1c7434d88eb0935) (w 0x1b7a24dc6d30db6 0xea42ac846912aa 0x46a278c5050a06 0x8c00f89710d2a)) (q (w 0xfa65d283e88ca7 0x1df42d584d70d9d 0x234c33788910dce 0x8c4b845ab8da6) (w 0x1434393874912b6 0x9fa4aac47709ae 0xdb4325427f891e 0x70c4ed464b84fe)))) (q (q (q (w 0x2cee24a864a93b7 0x6440ad8a550579 0x16fc22482010f2a 0x13e423c83bd07be) (w 0x2efc15a80710752 0x19345f085430bfe 0x205c194836d089e 0xbec161896d04fe)) (q (w 0x284a15ac0ed0c96 0x2e9410c85950f0a 0xb9417181c306aa 0x13a454482a10546) (w 0x1da42ff884f0f86 0x17c43ec88170652 0x12b422782b505f6 0x9fc325896d094a))) (q (q (w 0x2e4c42687ab0586 0x2cec161827f0562 0x134442c42b589a2 0xad613f82b509f3) (w 0x2efa2dfc4770a21 0xdb43268be10b7a 0x9fc32582b505f6 0x1f0c47e83e88b7b)) (q (w 0x14f417d836d0c9a 0x276c23447858fb2 0x17a427383a905ca 0x1e1247ec5030a12) (w 0x9fc32582b50b7a 0x252c1c6427f89a2 0xad61f488e5050e 0x51e5db81470275)))))))) (q (q (q (q (q (q (q (w 0x186c0c8853317b1 0x73c3bb81f7161e 0xc7c1c3894b0c2a 0x156c4c384a1028e) (w 0x21b43f2803510c2 0x4f201acbd300e2 0x7de14383871716 0x2b141c681cf1295)) (q (w 0x16f427081f68b7b 0xd8c5e980350056 0x1ecc06b86450fca 0x20343e388a30bfe) (w 0x227c13f82c3089e 0x12b425288c4806b 0xd6247803489c3 0xd417d82f31019))) (q (q (w 0x73c587403584fe 0x7da2dec3871296 0x16f40a3838d0056 0x1f644c38b650942) (w 0x51e3e18bbf06c6 0x15642ad8bcb1099 0x151c3e18bbf028e 0xc1c32088550bfe)) (q (w 0xd442b88071726 0x9fc16182b1089e 0x2e240a84035913e 0xbcc0bf836311ca) (w 0x123c3f2880d0f8e 0xd8c15a414784fe 0x201c3e18b65060e 0xd40a388570fb2)))) (q (q (q (w 0x2254438403584fe 0xd6268827f006a 0x137a0a3c0fd0f89 0x2b320fbc15d0852) (w 0x1eca13fc8bb06fe 0x2d8215ac4d1113a 0xb0c3e3896d0942 0x1d7c0cf85d68b7b)) (q (w 0x1df43bc86dd0cde 0x35c194855b0e8e 0x175e4b684ad0bfe 0x1b7c3b888850e45) (w 0x2f2c15c8559054a 0x742eb88610936 0xca441280ed17a6 0x12b43e385ff01ae))) (q (q (w 0x192e161896d094a 0xba2391c5db09e1 0x74c581874786d2 0x70c390895a8f0b) (w 0x1e2426b82e90e4e 0x1c8c3c288650b16 0x64432982a1054a 0x209424d82bd0572)) (q (w 0x17fc06b83290fca 0x113c3e382c312da 0x209a390c86110da 0xf3c15784f10362) (w 0x17d456084ed0f0a 0x2552278c53f0bfe 0x16ac15e82b90ba6 0x3c427888650b16))))) (q (q (q (q (w 0xca4412872101de 0x12b422787c701ae 0x21b4161896d094a 0x192c2eb88610a7e) (w 0xb0c41285bd10da 0xad4438803510ae 0x203415a8b29101a 0x2dea15ac8710586)) (q (w 0xad401a87e505e6 0x9bc57a42b597ba 0x15944df835706b2 0x286050837684df) (w 0x2b4a278c53d0d19 0x7e201ac2b5006a 0x7fa15ac1890316 0x15960e9879107ae))) (q (q (w 0xefe1e083bf1615 0x2c64581825905bd 0x1f4c41345ab83a6 0x59403c806d01b6) (w 0x15143e3806d81fa 0x36e449836d0c9e 0x1dac1c681f100d9 0x5b41b18aeb11ca)) (q (w 0x20343e387e501fa 0x11a2036c03501b6 0x1d9415d85570046 0x9e41bc40db91a6) (w 0x1b43d941f182c2 0x11a45e1846680db 0xeac5d845bd8eca 0x1ecc17c806c8baf)))) (q (q (q (w 0xa2413e821680db 0x203431e8bdc84fb 0x1a7c5f6865485f3 0x19bc0fa805d0cea) (w 0x11a453b871b0642 0xeac1d686788c97 0x46408d815b0c96 0x192e06b85bd0d2a)) (q (w 0x174c2e78ad90341 0x13ca33cc2a50bae 0x256c1f086c50aba 0xc8433781f50cc6) (w 0x11a453b871b064e 0x1d6c07784f38bae 0x113c33c85bd0c96 0x35c01a860d03be))) (q (q (w 0x2e4408d45d78586 0x192e07886950e3e 0x183422785d70b7a 0x1b417c80d7104a) (w 0x135c31c886d0586 0x1c8601a885709aa 0x1740d186a90ce9 0x46408d815b003e)) (q (w 0x119c00186f68ceb 0x1a543b280db08d2 0xae44cf83270cea 0x19d606b849b089e) (w 0x28845e98bf702a1 0x168c1d983b906aa 0x219456b83df1116 0xef43cb8ac1088e)))))) (q (q (q (q (q (w 0x46c23c815b00a2 0x1a7438e88910232 0x5ac436871b0e22 0x2d2423345a38a7e) (w 0x168c37bc4690d53 0x77c22786750b9e 0xbe406b88250c1a 0x135c31c82c300da)) (q (w 0xd442b87c709aa 0x26822d1c72110c2 0x2b5c5e4857d0512 0x77c3cb8a0d088e) (w 0x2d52391c16b0fca 0x9e408f837900ae 0x267c0c8872302b6 0x1c6c18f83270cde))) (q (q (w 0x35c412846914ee 0xae4339899e8e47 0x23ac354467381ae 0x1a5439186730db6) (w 0x77c22780db0dce 0xbe406b88250c1a 0x135c31c886d0586 0xd442b87c709aa)) (q (w 0x3bc076872110c2 0x1e1206dc06d0b46 0x1d9437b46738bea 0x162c28687490d53) (w 0xa842e9867310ca 0x168c076847701b6 0x35c412860d089e 0x18e443682c300da)))) (q (q (q (w 0x215c3e384d509ae 0x36e3908861006a 0x135406d86a90c95 0x2094306844f09ae) (w 0xb0c036803501ae 0x1d6c279406d89a2 0x125a06dc6790b7a 0x118c08a847509b2)) (q (w 0x168e26888a089e7 0x103a2dec31f0281 0x3c408c89b713aa 0x1e5c2eb815b04f2) (w 0x2a3c272886d088e 0x183422784d709aa 0x168c06b806d104a 0x5ac01a84c10586))) (q (q (w 0x1304547467390ae 0x19cc3e3472182d6 0xab45cb82168ce7 0x17d45d282e90bd2) (w 0x168c27986728e47 0xc7c54287628ce7 0x18142c586270b6a 0x9e4560877510ca)) (q (w 0xf54217843b02b6 0x2d2c27287970842 0x1c84436816b0982 0x19cc43085a300da) (w 0x10863e38857006a 0x1d944b88ba90579 0x19ce1bd86e711a6 0x10862d184f30841))))) (q (q (q (q (w 0x13ce30283490c4d 0x1f9417981691031 0x1b4210880d0f8e 0x6845d5406d806a) (w 0xef41b9862d0b16 0x192c23c840f0b5a 0x1c5c3b2871d0ebe 0x11a41fc84010e22)) (q (w 0x205c2278b49168e 0xac45c984d509ae 0x18cc42a84950f56 0x183403688950c6a) (w 0x19420d0c2c3006a 0xae415e82a50ca6 0x192c337881703be 0x1c6c34e811b0eca))) (q (q (w 0x12545c984670f56 0xd431a82c30562 0x222a1b9c44f00da 0x175c5d586750b9e) (w 0x11e41de837306e2 0x1d9438e88910c96 0x113c0d084670e22 0x135426b881703be)) (q (w 0x1eac0ad82b11726 0x22543198855092a 0xd431a82c30c1a 0x1dc10041a180da) (w 0xa24426853d0356 0x3bc07883e901b6 0x56c3ca81a101da 0x135c40b87d9089e)))) (q (q (q (w 0xac45c982fb09aa 0x21543e184950f56 0x1b444a86350c66 0x68616180350c1a) (w 0x26dc34a8b491205 0x15f447e43738232 0x213c426853d0356 0x11dc3b483e901b6)) (q (w 0x113c07680ef01e2 0x135426b88170fb2 0xac45c985f105f6 0x21543e184950f56) (w 0x1b444a86350c66 0x16b616180350c1a 0x205c22781a106e5 0xac45c984d509ae))) (q (q (w 0x1b431a84950f56 0x16b416180350c1a 0xbec3b4403589a2 0xd4569806c8343) (w 0x271c34981188b5b 0x22622ebc0f10782 0xd4569462d8e92 0x62451b87e0806b)) (q (w 0x25345dd83908ca3 0x934467465382d2 0x28ec42646758722 0x22bc2334721909e) (w 0x19d633a89e88ed3 0x1e1631b852f12bd 0x25723c4c15d13c1 0xa3c343881f026a))))))) (q (q (q (q (q (q (w 0x4d617b86370686 0x1fc21a1c5d311bd 0x2b545094687891e 0xb7c15081c3133e) (w 0x3b43e1836305c6 0xe5419b89888fa7 0xcde1b18171102a 0x16c13b8a5b0235)) (q (w 0x1f4c3e183370f2a 0x2154426858b0332 0x150429d87d9109e 0xbdc2fd80d7091e) (w 0x2de45e843378c6e 0x1a1c3c283368fa7 0x1ff429d8134866f 0x123c31b82f70bf6))) (q (q (w 0x168c01a84d1066e 0x1d0c3b340358be2 0x4d638d87170cde 0x8f419e433788ce) (w 0xa8c48747858eda 0x23c4002855f1426 0x20562748711026a 0x206615e8acf0ecd)) (q (w 0xd4268848f100d 0x207e2688806806b 0x1344449c48f10a1 0x16642904035806a) (w 0x22664fa82168a43 0x46a44ec1d90e45 0x16642e348af932e 0x23f62cc85c091cb)))) (q (q (q (w 0x7d2481c775016a 0x85a4aac0d915c2 0x96c0aa4097812e 0x257e17a87b292bb) (w 0x276e3e3816d16e9 0x3641d6834312a9 0x3ec032812092ab 0xd8c3e34a21904e)) (q (w 0x14045bf8504946f 0x196032882694ab 0x296e1dc81b90a09 0x14a61dc81b10a51) (w 0xd44af89db0f65 0x257e1a4803505f2 0x1f1a4edc06d0fe9 0x181c156831d024e))) (q (q (w 0x29de3f2837d0296 0xe4c542c1690f8d 0xd453b8ac5946e 0x160c21d84e4959b) (w 0x215c2608a810e4a 0x1d9a2c1c4ef09a2 0x1d9443e8467146a 0xe242c1472591a6)) (q (w 0xd45668ac506fa 0x94612887d686fb 0x233c26884c110ad 0xe2629387e504a2) (w 0xb442c1cbd50a3d 0xe24542839306c2 0xdf4430852709da 0xd443285f5159a))))) (q (q (q (q (w 0x2a1451b839086fb 0xdf601a837d0713 0xdf23b3c42f0ee9 0x76444c437d8692) (w 0x85a44cc5f505d2 0xab4167888912ba 0x26d61af89b492bb 0xdf61be803505f1)) (q (w 0x16c1de8b590f2d 0xea408d847900a2 0x1c9446f86950e3e 0x152443084e90332) (w 0x35c0ef850b089e 0x15ec3b345498ffe 0x130454084f309ca 0x18b22a4c54909e7))) (q (q (w 0x13cc430462d8e4a 0x162c2a484770c5a 0xd8c1c98a7710da 0xe2426888570f8e) (w 0x1ffc06b844f150a 0x2dd21c4c95f006a 0xbac26887c71146 0x21a44ed8389006a)) (q (w 0xd41be82f9006a 0xd8c5bc42f98692 0xe264cb82bc86fb 0x148223bc4a1135d) (w 0xecc48d44f38792 0x152621888e48a43 0xd601a82f91019 0x166410b87af147d)))) (q (q (q (w 0x28ca17cc79b0b36 0x13cc2a486bf0386 0x189c27b87af0e8a 0xbe401885e109ce) (w 0xbe624a85590aee 0x18943d785e1157d 0x1e7c0cc82f90c56 0xf2405142f9892a)) (q (w 0x1f9430286210eea 0x97427383ee8c5b 0xf242a4851b0386 0x12ec3ba859909e6) (w 0x23542ac862d0c4e 0x18ac25d89028a93 0x6642fa88d50a92 0xbe645082f90ffe))) (q (q (w 0x13ca2a4c5d90c59 0x12ec44c8b0905ae 0x1c6c337899f0542 0x15d4250862108ce) (w 0x18863ec8577174a 0x28c30283c91611 0x1f642ba86210c4e 0x2c2421888fc8147)) (q (w 0x28c312860511aa 0x1ff45c981990f86 0x17bc4a9848f09a2 0x27c2051c115089e) (w 0x2922a4c5750a92 0x18ac2e084bd096a 0x134442b84450a92 0x2e9444c40a38146)))))) (q (q (q (q (q (w 0x28e05182f8814b 0x213217cc577042d 0x218424784b589a2 0x28e29680a3097b) (w 0x15263ec859b0679 0x1e5422489490ff5 0x1b6c34d811f00b6 0x188615e88d30dce)) (q (w 0x112419e82850ff5 0xc7c310815b0f2a 0x2e4c0cc85490fb2 0x125401a84d10ffa) (w 0x152629685a3091e 0x12842688b6110ad 0x1b6c47584670f8e 0x66422780d7057a))) (q (q (w 0xd4407e889c8c43 0x18b63f287c7067a 0x1eca3b3c2851395 0x15243ff86210c5a) (w 0x28c25e831f0a5a 0x12f62fa8b008147 0x18cc2a4c63917b9 0x19603780648c43)) (q (w 0x29ea037c6210145 0x2b6c10b40a38b32 0x18b6247884e8c43 0x1d0c5ab87550ad5) (w 0x1c6c38b82a50cde 0xeac1d684670ed2 0x113c0cc84e911be 0xa8c57e456b81ae)))) (q (q (q (w 0x19bc00286af054a 0x85c3a2873d047a 0x15dc2fe860709ee 0x128431586270ab2) (w 0x1c7c32583ad0ad6 0x664274872511be 0x213c40b87d910a2 0x16a4306844f109a)) (q (w 0x123c06b80350c66 0xdac03784d11142 0x15643a18a728e7b 0x66415e8ab70db2) (w 0x1fee2ce85c08f3f 0x15ac5ab87290961 0x2a2438e8743054a 0x1b4c36c8399075a))) (q (q (w 0x1e7c15e88df0bfa 0x1834227819909d2 0x2132258c0d7063e 0x228431684b1091e) (w 0x18cc03785a909a2 0xfba258c36b0e7a 0xa9432f890f14ce 0xaf4357899f0642)) (q (w 0x156453987450cde 0x18342b584a10c56 0x10427488df075a 0x1c9435b81990e3e) (w 0x1eca020c44f006a 0x16a402083ef8922 0x10642b882510d2 0x1041f7c0d707dd))))) (q (q (q (q (w 0x288a020c4d110ae 0x1c3410c81e9174a 0x3b459f8755160e 0x564547456b8332) (w 0xc243e3856b0232 0x16a41b6860d022a 0xeb401a87e5104a 0x13a422788df0756)) (q (w 0x22843ff819914e6 0x1a6c47584670942 0x1b6436d89b10e86 0xc7c0cc844f057a) (w 0x152402084d110ae 0x1ffc430806f10ca 0x134442b83ef0962 0x1722020c4b10ffe))) (q (q (w 0x140c1ec806f8456 0x2af44fd43ef90a6 0x18cc2b785d90bb6 0xfbc28044b18a6a) (w 0xc7c3c243ef8a6a 0x21441f785e113f6 0x15bc24788170fb2 0x22845a986af0c66)) (q (w 0x1c6c34e866f09a2 0x26cc250844f08ce 0xcf22b5c041006a 0x17842e089fb0b3a) (w 0x1e6c3d783ef0862 0x15bc17e856b01ae 0x18cc2588a111366 0x12c61b580410a6a)))) (q (q (q (w 0x2d4429806f0a05 0x18ac31284bb0bc2 0x140a037c5370ade 0x1dd22b5c8530456) (w 0x131c25d80b50ff6 0xcf442985e1117a 0x1f942b7806f06a2 0x152425880410a6e)) (q (w 0x11d436a40418962 0x12c6247806f8fe2 0x85a020c0410fea 0x15262f0860714d2) (w 0x2642386c6af0ed9 0x3bc06d47298a46 0x6640f787ab0076 0x214413a84951332))) (q (q (w 0x135442a884d102e 0x113c23c84d109ae 0x1c6c35f80350c1a 0xcda01dc7110e3a) (w 0x14bc5b140db889e 0x178426888551332 0x17bc06d85590c4a 0x113c233871b0d7e)) (q (w 0xec25a8035077a 0x2e4a01dc44f08ce 0x1eb20f7c4d1092a 0x213424a827515be) (w 0x19bc15e819910be 0xec38d831f0dde 0xd422781ef08ce 0x173c15288148077)))))))))) (q (q (w 0x6644aa87690b16 0x213440b8851109e 0x113c23384d110aa 0x168e06b85a2866f) (w 0xcda39ec4330151 0x104250803b0b46 0x36c56782bc8077 0x1c6c33784b50332)) (w 0x6dc44f08ce 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,1860053722890649650),(4,3173137230899041058820),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(24,9187550532977523703905),(26,139094060081216),(27,131957436063918),(29,2854839792544090064700673391957956470721912873),(31,139104865722574),(32,9335137967774550909013),(37,74357424264358696855126184),(39,131404995559591),(47,6383334645812132192391),(49,55616823422433217687486599),(50,136349710696585),(54,1116985623434682453),(55,123156577312808),(58,6789122479188201341073),(60,6789163015433339715732),(62,9335115471767049961634),(71,3121461),(75,6862963503626974257287),(77,113260906021007),(80,19647332235236435579535368),(81,9076883579334148505807),(82,619039842045550389301737676950),(90,136355616866513),(91,12544200348019135275027),(92,130869245464505973024653331),(94,7674638256168252850309),(101,118209647992979),(109,348491185187351737815471559505607664148500),(112,945843342989754515),(123,136349710737540),(124,84122774044758),(125,1116980129031184516),(127,968375086901149846),(129,118209849352342),(131,1117010915759415428),(134,136353871487108),(149,137453719216275),(150,102815008710798),(154,12581165902558564524052),(161,1468220762757849127),(163,131951664226416),(165,1085473625552068770),(171,1121500772766572697),(188,8301863579623441465480),(193,72845418376549429549342860),(194,9261292448533922095272),(195,218259904036963),(205,10920927381589449711621),(208,1121523312150986902),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,1026915284316102788),(223,1026919682362613892),(224,1026919682631049348),(226,208919893876828),(228,10920936384940078211079),(229,1324083581899038726),(230,118485651254114999571906566),(234,1040432680335081607),(238,1035923583082487942),(240,115154353777909426801123369),(247,9187487453985773363221),(248,11806425167262682431505),(249,1153060608130326709),(250,11363649242107861958661),(251,12987016787981905371153),(260,1806001728584532012),(267,102266259734690),(274,76171587928187214358814888),(276,130870204740245898366582796),(287,10920688686960572833809),(289,210014908588079),(291,6896281739058667973788143892611076),(292,125732343802867218601263118),(296,1044962122512343215),(297,1107986675551035542),(310,14610330271413866733609),(311,144294180470558627078559607024630735470609),(318,837766848812695697),(319,636375536251863733093839192226),(325,1116980129165262980),(327,103366442524835),(346,1044936280432255139),(347,11363649245956354228265),(353,11342110772),(367,104465954029718),(371,2892057),(380,9335137999111840972962),(384,1585320401323024416),(385,9187325324955051303060),(390,4612100385331395133472),(391,16644759636),(393,9298023808193998979227),(396,1108009767241474203),(397,14020088513050473570349),(407,8892371093253319286929),(408,37480611392548597437677612),(409,869298644079460514),(410,9445602261633315627153),(414,139100905914530),(417,30528513261094473547677716),(422,11806208974138261053457),(425,1540314091527749702),(434,869299742987010207),(437,136901277966388),(441,1382790497985034689441634664727666757965365268),(446,1107991623554588831),(452,1265544484197007380),(463,138554573168781),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(471,20771479608898340437291402634765606944),(472,1459221259950268420),(475,1044961022799683748),(477,1026937276964839556),(479,2150190460839210870385628521054212),(481,1468220762757849094),(482,1468229558850871302),(486,8043748802220791185540),(488,1715907196182986784),(496,15053020595190753755202),(498,923326993851793540),(500,9187253260762869915798),(501,932334193106534532),(503,633900564638779330363789836456),(504,986377388634980484),(505,30830486412040401280090116),(506,80273342496875),(519,911161349783889530831831056432),(522,77380144848956866029813934),(528,9150346227176918655041),(534,277330608654923736974124138512),(538,9335137992517053178016),(545,8892253978219376681096),(552,136905372737705),(554,1540278906014343187),(557,139102919516319),(560,981902380739747986),(565,309521885785468468857410125844),(571,1265632997030903828),(589,6267527041043050268294787979460628),(591,1126023616599310490),(599,262472305979671137239970709570),(600,136900472660008),(601,12544240884268098854917),(602,125359358771287),(606,8781695141205238923414),(624,2535563671855448907461402672087084),(629,124836496353389807105884210),(632,140754200338601),(633,1085495069048955046),(634,34156213174253781957345348),(636,138553498501207),(637,13134644792563807584292),(639,1153060608197435573),(650,1121513967375269952),(651,16020111946448387969286152),(652,34156213124709237045723168),(656,1139538264443338957),(660,127008962322565),(676,626473529050466816413817733282),(679,1040432680804884615),(680,1711436584052031547),(681,1135037413527748780),(682,131957435981998),(683,6896266878942124250284575321800708),(690,8560329705972317946025),(692,13429734148748914294828),(693,71335183677961894102442152),(694,307042076661112988414421516332),(705,74357793388417197140197542),(706,1135039063399170220),(707,136901949825174),(711,13577312601638340788271),(714,33551491928950896100589612),(720,131957436235982),(721,47834460495893),(722,131957436039342),(723,186922681524277),(725,8855477612800938156182),(726,92915846799445),(728,10367579136663048814640),(734,990879888884990013),(735,13208332681419566661655),(737,136901949825159),(747,33249260460512247917215751),(768,1711436585126027349),(769,1711436585125773371),(773,138555311210682),(780,1711436585126035516),(781,3449189),(782,1117010913477271645),(784,75564874335434732050071711),(785,1153060608667254963),(790,136904633532512),(805,15348082927575582801927),(808,9335083949867857633392),(809,77378373745326615426252959),(810,1769950938648330244),(811,1085495068914893005),(812,117661972045908),(813,124824616366432827151122451),(814,3285263),(815,1823994134176776196),(816,3318039),(817,1842008532686258180),(818,7748447747163028619411),(819,15385147558008749203476),(820,10330415389651463372805),(821,7674638263316085088398),(822,1873533183275270176),(823,3547445),(824,37783101291024319976439840),(825,1115152969557210032933933118475665126310690822),(826,633901772789642016570379354272),(827,3318025),(828,1182076984553898246082989165493461736971468806),(831,3137857),(832,3350799),(833,2398355975300804935697),(834,75264044851098923214028950),(835,136900472733736),(836,124825649438156246720233486),(837,14021056788617746849869),(838,140754200363177),(839,1715933587817988144),(840,3350807),(843,1612420065151172646),(845,3514649),(846,3547417),(847,3219739),(849,3318043),(851,3350817),(852,69288524561551898551211666176337264660),(853,3252517),(854,32038674249289998237229062),(855,11363487112520941248532),(856,3252519),(858,1337629569381605414),(860,3449129),(861,72845455256526777146785932),(863,3547433),(864,14352044320389790793794),(865,103366241058964),(866,1783483730447679532),(867,14499618272979467206722),(868,1819512527466643500),(869,1842030525603495980),(870,14794766178158820032578),(871,14942340130748496445506),(872,756685010740740136),(874,117659019255848),(875,117660697501782),(878,14056905428455328612372),(879,14020088513050138124341),(881,1026900988382969956),(887,3547457),(888,3252551),(889,77380587593332631719485585),(890,262473514794756239832709087236),(891,56494705102122083274512523221138948116),(892,3318085),(894,954843394345042004),(895,13577366650333441073200),(896,864771401797632064),(897,1134987379439861884),(898,7748434239112925577363),(899,1080944183911415920),(900,963850593599782998),(901,1035908187637710950),(902,51177427936564980627948449157118853126),(905,1535789602723168304),(906,117660629868608),(908,2793769),(910,3383639),(912,77380439942792452984569952),(913,596757225156261413453569450134),(914,69291202203601757821288934124799991828),(915,119688268305299409180672066),(916,1085497268072390820),(917,684627416702812184),(919,101167217877125),(921,3514721),(922,1008886589873487968),(924,810728206269186100),(925,1040435979876663446),(926,7637672702180257267848),(927,1824016129711505474),(928,1715930838434856996),(929,3481957),(931,9076599821217180147862),(933,138555311210687),(934,13245325257006199382081),(937,2271899778577775274351287710793772),(939,37783101318059662709923844),(942,34156213174254881468710950),(943,3481969),(944,477902286077402023408285507729),(946,3416405),(947,72845455265533977341075592),(948,27808430166953311500271636),(949,1139516821281816738),(950,51177427936563469212387987541813526534),(951,68915560935102388437680265),(953,7010550969764379091094),(954,136354073264332),(959,1724940787072729168),(960,4612194980714644938793),(963,4612194981816908169281),(964,10330613552982870097937),(966,711647912471830561),(967,1044962122311188646),(968,1044962122311188649),(977,1040432680939151519),(978,981902380739747991),(988,810734804546527253),(990,86871217586308),(998,75264155495527971248423062),(1001,633901773748872709502787764384),(1003,1071984270167023791),(1005,6789217068525546537093),(1006,828755251108692070),(1009,7121298999747529801873),(1013,136901278040116),(1020,34156139337704901708029969),(1024,1391671665264181284),(1025,136902083248192),(1032,846777897163571333),(1036,59156893428488453847937601113900220436),(1038,1783483733065171010),(1039,123158187925568),(1040,76472970819332340091977876),(1041,126035128889805808591347748),(1043,136349240836228),(1045,262468981064678267941168398340),(1050,981901280825409620),(1058,4612194985665198800944),(1065,71335183677961894102401192),(1070,1026940575633997924),(1077,15089914069593136472110),(1081,1107989974287294614),(1082,1116992224732610660),(1083,779213455983067284),(1084,12064648055249806393410),(1085,8523328114940160647304),(1086,3416421),(1087,9335174030110769250488),(1088,11363577188362718978073),(1089,106115020243097),(1090,3416445),(1091,8117553784115428581524),(1092,1071984270166614182),(1093,1720442135448969278),(1094,1265559329550417942),(1095,1531274456680013844),(1096,3383679),(1097,16710983776),(1098,1157562001754161216),(1099,1837528577592639554),(1101,12885590080),(1103,1253472),(1104,786456),(1105,136350247157824),(1106,3121473),(1107,1391648023146627120),(1108,968378385838784662),(1109,1878030185027371028),(1110,3449173),(1111,1391626030229389320),(1112,29319845709414273399390228),(1113,210015110414398),(1114,4501500985682430394400),(1115,1445688469291827220),(1116,1112492474403037332),(1117,869296994543542434),(1118,9445872513900143747292),(1119,61151627840759840220177419432091844640),(1120,1040432680938946695),(1121,9445872508951536042172),(1122,262470492037476332793191841836),(1123,103366442524819),(1124,968383332164452484),(1125,633898145016045481903791554720),(1126,140754468692149),(1127,77380587498732848208527522),(1128,105015844151461),(1129,3416373),(1130,1153060609002676412),(1131,1535760461839237140),(1132,25692699239112873404039188),(1133,1253462),(1134,633898145016036472503902929055),(1135,30528992889958886600376340),(1136,1071984270166769833),(1137,16980025497),(1139,139102516609205),(1140,279804976653788186213557207060),(1141,3514709),(1142,1044936279962443912),(1143,1153060607593250925),(1144,3383655),(1145,77380144830940816776732848),(1146,68915560935102388437680260),(1147,1531270607113969684),(1148,136901815607429),(1149,1139548160853287093),(1151,6494006103054195196039),(1152,208915598639164),(1154,9445602263833815408807),(1155,9335178527112722612397),(1156,9076816018191502762162),(1157,1387154318989631508),(1158,27808430103891370167140360),(1159,2150190453584585897409895756611588),(1160,76171182117838041390874820),(1161,1026918033095172228),(1162,1445717608162123824),(1163,101167217803412),(1164,12987070831176964505632),(1166,19647332235247982129479712),(1167,13134545706772720951337),(1168,9335178522162772713645),(1169,8892375604550803300525),(1170,3449113),(1171,1126026915603955899),(1172,3121495),(1173,1153058409979633848),(1174,10920927384338698674214),(1175,6004321182253853368238137487466502),(1176,139100570427525),(1177,14020088513050473963612),(1178,1711436585461653596),(1179,1531278304836354068),(1180,9445818439364708155552),(1181,11806208974137992675345),(1182,19647332235247982129446932),(1183,1445724208050831420),(1184,37783433354935644281241632),(1185,136903559659604),(1186,136900472635432),(1187,14020088513050473668653),(1189,106115557081250),(1190,9445602261634255175839),(1191,9445602264933528436896),(1192,10921269684298993442854),(1193,1153058409375654072),(1195,1531274456545517588),(1196,4612100396326377136148),(1197,1787965337157812228),(1198,38552297584854138202389104219282202774),(1200,2629913),(1201,125358687682657),(1202,855786744276312214),(1203,117659824562228),(1204,14362591329),(1205,9076816018191838306482),(1206,4612100396326712680473),(1207,15385147574503101579341),(1208,15384967400829514850324),(1209,1531305793096949828),(1210,103366442524836),(1211,9335097462319832473769),(1212,1950085029682266120),(1213,7748358370276404903083675552161841),(1214,12416524340),(1215,1711498158918287452),(1216,125906430894253),(1217,136901345706132),(1218,1445673074249875476),(1219,37783433354950489835978772),(1220,869296994543485073),(1221,123314603042287727034376258),(1222,14610298737421724516418),(1223,103915996954786),(1225,19647332181193240051105800),(1226,77380587498732848476881044),(1228,89464680070542517336350758),(1229,9445854497302611009720),(1230,828761849185280148),(1231,11363577184513824161817),(1232,8707709976289488437393),(1233,136901815607460),(1234,72845455265533977341075596),(1235,140754200363189),(1236,9335097462319832473764),(1237,13577312605488041033805),(1238,1265558230038773780),(1240,3481897),(1241,76473745654667421699965096),(1242,9224241334949502165151),(1243,27808430166941764950343700),(1244,1044961022799618212),(1245,1715922041267961924),(1246,990895282853200005),(1247,19647258394216945212899348),(1248,1945617166800248880),(1249,11806425149670160670752),(1250,74356833941523440843604120),(1251,15237506057473788264470),(1252,1121526065091354820),(1254,105565935476894),(1255,1121523316177813670),(1256,963857191877664901),(1257,10330559509787811454981),(1258,3023129),(1259,196819494387791),(1260,1116998822943662096),(1262,1107994922089595015),(1263,52896666541324006669254792),(1264,10330361346455935025169),(1265,4612194981816907989030),(1266,1607847196761096240),(1267,7674638256168252801157),(1268,9445602261634255175840),(1269,1657386792527913008),(1270,1107986675348791319),(1271,7859141737249454276770),(1273,936845490254913669),(1274,9224227824150620029087),(1275,846777897163235461),(1276,626464157218722869561577955476),(1277,9445872513900143747260),(1278,7121289988699447361695),(1279,1022420481855627428),(1280,1022418282630906004),(1281,8449626707038779580580),(1282,1108016912322150575),(1283,8301827554674377605256),(1284,7010550965916021211281),(1285,1121523316177813639),(1286,136348636086288),(1287,8449437547608159715461),(1289,1612349146651205670),(1290,1040435979876712623),(1291,1040435979876737174),(1292,828758549442322582),(1293,72846082459336082153635976),(1294,8855301943827497287845),(1295,74356022284785846823600276),(1296,614073875976925149342383358084),(1298,9076870068535266418886),(1299,1130533264211607716),(1300,125355601207437),(1301,8043699247229109936261),(1302,9076667380160198336662),(1303,1603340847884836932),(1304,117660697747542),(1308,106115490029732),(1309,1153058409308528824),(1310,869298643810984098),(1312,1107991623957389462),(1313,12987016787981436035104),(1314,9150521906050125414545),(1315,1603336998922854436),(1316,1153060607593250995),(1317,307042983687456031321362907180),(1318,107606942186589563183054925),(1319,130857387729111),(1320,1441220604597854240),(1321,108312969494662),(1322,626467786025566774630070681732),(1323,968380035508904086),(1324,1265537886321950728),(1325,1044961022799421573),(1326,14508622630536774728974344),(1327,9076766462650535428255),(1328,12953493652),(1329,77378373745327715944513681),(1330,9334908288592877338783),(1331,14905446628855839596585),(1332,9076883579334148505775),(1333,995413179688255574),(1334,981902380337037398),(1335,1035925232349929606),(1336,1031425481885761669),(1337,1603340847884836900),(1338,4612194980714980483113),(1340,1031427680909017221),(1342,7637807826662960914582),(1343,70126147164355531113824388),(1345,1535760461839106067),(1347,30528992813381748808515604),(1348,36875853429412795251048468),(1349,71335183677961894706487477),(1350,477901681466873220910678270105),(1352,1116972981131706408),(1353,14905446628856040955950),(1354,1878034033519509524),(1355,1153060608667254995),(1356,13577312605486631624745),(1357,37782916774054983438344217),(1358,15680241429891399680048),(1359,70126147096801536703266948),(1360,8560329682881567031432),(1361,968378385436033174),(1362,9335174032860353724600),(1363,9335183037310225391812),(1364,123314344747336099095494722),(1365,32040297639337375192899590),(1366,98967322140813),(1367,103366241099924),(1368,8523224517305122979973),(1369,96718677692073663508422681),(1370,1040435979876712614),(1372,887308094182588581),(1373,584377824689863841435209760933),(1376,127008962560169),(1377,711652310518341665),(1379,9335097462319832539309),(1380,131957435982001),(1381,12544348973408069525524),(1384,131957302001805),(1390,1080994217999302833),(1393,4612122914324513988628),(1394,140754200436905),(1395,16644751457),(1396,1139548160517742780),(1398,126041880375618785197236244),(1399,61147003104704680988997221355635703874),(1400,14020088513049064382509),(1401,8301750990182512992398),(1402,32039744295566358048260140),(1403,1715907196317302832),(1404,1013429776952729733),(1405,139104932995241),(1407,152464114477142015958780054190553332850734),(1409,1080990919531282601),(1410,8412679160296561352741),(1412,1008926177124515936),(1414,11363649242107862130708),(1415,8560118009301034123397),(1416,1107985025880760470),(1417,8707908163811694452869),(1418,1085468676608802961),(1419,1031423832416788613),(1420,130857387729065),(1421,262474119257666047147430658054),(1422,1720443784716410942),(1423,1860055373164896318),(1424,37783101291044111387181097),(1425,7084410014099555164311),(1426,2535581007852476998544656895000622),(1427,2150190453584401461496005454520324),(1428,4612122914324849532953),(1429,11806353092076257017881),(1430,1112492474403037348),(1431,18777597050402363529304283675741339692),(1432,33249260523574189116170278),(1433,140754200363192),(1434,37783101291024319976538160),(1435,25994340330651076257693700),(1436,10330568541175852195848),(1438,6896247072203837819571025601413124),(1439,15089828501747556081668),(1440,119988322751631005075972102),(1441,1711436585125765173),(1442,517249969098023311461261407400700556984364),(1443,307041169819187842248950251586),(1445,1153045214430232721),(1446,1819512527936544812),(1447,15385147574503235821645),(1448,1612356293946564646),(1449,10330568516986596392967),(1450,262463238002884740209226858500),(1451,8296352310013454361379438493581316),(1454,15053020593541486313538),(1455,14020088513049668362285),(1458,12953329760),(1459,11363649248705133256724),(1460,7010605009111549657230),(1461,1040435979675181206),(1462,1711436585125814331),(1463,144296839210555928168030771995941166981159),(1464,9076843046387410583687),(1465,9076667380160198443158),(1467,7121289988698641997972),(1468,135252682408099),(1470,1085497268072390852),(1472,596755108134178589692453453983),(1473,855785095411523719),(1474,76472970819332340091969684),(1478,10939957300),(1479,7231862348606625349765),(1481,8264952076524132671509),(1482,101167217795220),(1483,74357830281905344559308966),(1484,53199193144132843315757192),(1485,14094753691269427855407),(1486,783720904035393691),(1487,626464157218677832465725423761),(1488,125906699329705),(1489,136354543149262),(1490,105014904504479),(1491,815235105438089240),(1494,1117016417277452433),(1495,106115691282594),(1498,1040435979876712617),(1500,855785095612850311),(1502,9335169526510872944764),(1503,1008893737839919200),(1504,1720442135448633391),(1506,828758550046302358),(1507,8892344059559383679136),(1508,6420241645858012258454),(1513,136350113390724),(1515,1843358),(1517,9076626846113210744980),(1518,16644833367),(1519,16644235396),(1521,1121476580557750359),(1522,9335119980315284979874),(1523,16711401559),(1524,6789217066326187851929),(1525,14094969864054763257903),(1526,8782981583767186716637715365003283),(1527,56826302738953897734586516),(1528,309514329408786528776199782420),(1529,8264956578477043122272),(1530,123709890871443),(1532,16644841633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d4392875b081d 0x134442a881710a2 0xcde01a860d089e 0x21544288275081d) (w 0x1d7c47585a709a2 0xc7c15e86d90db6 0xd43068199066e 0xec02080db096a)) (q (w 0x36e3ad85ae8077 0xee24785a30075 0x1d7219bc9e514e5 0xec25844b58386) (w 0x2a4127829a8077 0x2e9439d424f8162 0x169c5d2895c8b4f 0x56c52e4725814a))) (q (q (w 0x1c64234475580b6 0x19e238cc3ad0336 0x119c3b487650c96 0x19e626a84d7089e) (w 0x2d1c3ad887d148d 0x135c26a8679081e 0x205c207c0350c1a 0x66401a827510a2)) (q (w 0x197c549467990aa 0x1e1624a87aa8ed3 0x18d4268884d0cf2 0x1bc2d1803b0082) (w 0x1b9a01dc03b0c6a 0x19cc1bd839912e2 0x19ce3038be480df 0x26fc07880ef00dd)))) (q (q (q (w 0x2e94310406f889e 0x2d32310c6290afa 0x123c42a46798d9e 0xde44e98b548f3f) (w 0x1ebe34e86ef04ea 0x2b431285e10ad5 0x53c5d281330afa 0x2c24219809502aa)) (q (w 0x15ae3ec84c70976 0x85c2c487d7109d 0x181c2be86311116 0x15ac313862b0bfa) (w 0x5640ad83710f2a 0x1c6c38887af1122 0xc7c42887d9102e 0x92604682488ad7))) (q (q (w 0x2a4c33e858b121e 0x7432f865507e6 0x2efc0ad837108f2 0x113c2b587af01da) (w 0x214440b87c304ea 0x1c6c01a8321064e 0x15ae388871d0eca 0x197410484eb0491)) (q (w 0x48c1b886a10d46 0xaec05c837303c6 0x2ce415280ef00b6 0x1a74337864b0ad6) (w 0x1bdc38d87110eca 0x183422783270642 0x205c01a827509de 0x2e626a84d710a2))))) (q (q (q (q (w 0xdd435783590ed9 0x1d94377866f0c96 0x135405c86f70e36 0x123c40b885109ae) (w 0x113c29d879f04ea 0x228426880350c1a 0x1a1c020803b09a2 0xba205cc5a309a2)) (q (w 0x26a43924209896a 0x173c2fe82bb0322 0x65c0f3424989da 0x147454981c30cbe) (w 0x92431885890b26 0x9d407680ef022e 0x2fb208bc4ed063e 0x1bec1f9869f054a))) (q (q (w 0x11e408d83c500b2 0x1a74190850b022e 0x1bbc1bc866f0d7e 0xfec2b6411784ea) (w 0x162c124ca990b5e 0x1d7c3258117109e 0x1c5c3b2871d1122 0x1bdc0b3871b0e22)) (q (w 0x13bc306844f064e 0x9d442887d9102e 0xd434187950f86 0xdd435486e6822f) (w 0x205c306844f022e 0x45e01a827510a2 0x1c6c07880ef0f5d 0xc9c1b886f706e6)))) (q (q (q (w 0xdc601a860d089e 0x1d94337864b0e19 0xd641b886f70e36 0x17c424a87ab022e) (w 0x214440b860d089e 0x135c26a853b006a 0x18d426888550fe2 0xec05c863503de)) (q (w 0x15408e403b8082 0xee01d836a8173 0x18aa08bc2a31189 0x7be19e86270ce6) (w 0x19bc3af86af0491 0x1bdc13a871b0e2e 0x1d1a124c4d709aa 0xab40ab436b83b2))) (q (q (w 0x2a4a0abcba5042e 0x13040f7437184ce 0xf162c68b2e83df 0x131c21f80830815) (w 0x103a1f9c57b0766 0x1ecc0cc803504ea 0x1fd4434882509a2 0xec3ff804110da)) (q (w 0x2812207c4d1113e 0x7bc31387d70bca 0x3aa25ac5f50982 0x8cc0a0813d024a) (w 0x267a075c9a9036e 0x1f5c50281910542 0x126c1dc86210a0a 0x214c0768bd30c3e)))))) (q (q (q (q (q (w 0x17d425a80eb0b4e 0xdb423187b30612 0x13b43f2882510d2 0xc7c20788610a4e) (w 0x134442b816b0982 0x227c01d87ff006a 0xd44075449b89a2 0x27cc128829a81d7)) (q (w 0x111c07585a717a6 0x5640ad87970982 0x118c3d9830900de 0x21b413a87e506da) (w 0x1fd401a84d110ae 0x149c27680410ffe 0x126c01d840f10c2 0xec3e384d1113e))) (q (q (w 0x1834227824880df 0x13444128869006a 0x21942c587f50ffe 0x10401d886d00de) (w 0x15641044041881e 0x139c3108ae906d2 0x13042ed85e10bd2 0x1ffc2d1804080df)) (q (w 0x17d41b540418076 0x32424e846081d7 0xab4493831d0413 0xc261538b168493) (w 0x21ea18ec52d09e5 0x63c328436b80ee 0x126e2fa8a68881f 0x20aa051c52d0145)))) (q (q (q (w 0x87c525439d873a 0x12d60c689c4893b 0x2fba275c17f178d 0xe6437a428f851e) (w 0x13ce1cd8b1a8733 0x159213fc38b04fd 0x152c59245658a66 0xefe1cd83be8ad7)) (q (w 0x287a1e2c54d0789 0xe6c5b7454d972a 0x7ce27f81f28737 0x188202fc16700bd) (w 0x277450544ff867a 0x168e2a08aa48b1b 0x2fca2d3c52f134d 0xb1c5df82e503b6))) (q (q (w 0x18d43e1834f11f2 0xbc415385f10b4e 0x7a22d3c03b09a2 0xb940c881c30d6a) (w 0x24c41a78bbf12ea 0x213413a858b054e 0x168c24788550f86 0x134431685f105e2)) (q (w 0x2e942c345a3806a 0xbc44988981177e 0x18aa30fc7c30fb2 0xd3c260897509fa) (w 0x168c30f8635134e 0xec2d384d105e2 0x99c595403b8962 0x18ac30382f88963))))) (q (q (q (q (w 0x171a17cc33d0c4e 0x85a218c4310b3a 0x13fc2f0860712ee 0x134442885ac89fb) (w 0x13fc31a868c89ff 0xe5a27fc03b0a8e 0x14422cec62515ba 0x179417443bf877e)) (q (w 0x108402045118bb2 0x168e27f8869006a 0x13fc2318475092d 0x125c47185a2892f) (w 0x1f1c3068bbc892f 0x24ba2d3c4ff092e 0x1afc3d7837b0406 0xcda2d6c2750dde))) (q (q (w 0xdec2af82210b16 0x9d437787af0b5a 0x16b438d84688b5b 0x197c1f086b30756) (w 0x1c6407780f1167e 0x113c1b9844f04ea 0x2a40978af286e7 0x209c5e980610122)) (q (w 0x2e1406f844701ce 0xdcc0ac815b0f2e 0x1fd43e384d709aa 0xd441288690c1a) (w 0x21b424b84d90b46 0x13bc27f87b30b4e 0x13fc01a88690842 0x85c303824886e7)))) (q (q (q (w 0x3ac563834f174a 0x155a210c2a709da 0xdec4e982270e26 0x9d4377869d0f5e) (w 0x8452e45ad8b16 0x1c6c23485570046 0x10822abc2750b5a 0x28245e444218a4e)) (q (w 0xf6c28345ad974a 0x16b40da857d158e 0x1084432858b00de 0x2f4a037c34f0fca) (w 0x1e5c1a7806f14f2 0x9d4153815902b6 0x113c077855687b7 0x19e2283c58b0bae))) (q (q (w 0x16bc1bc83fb044e 0x1a6c3af86ed1532 0x141c08c89bf0d32 0x135426b82750b16) (w 0x108452d8bd28a0f 0x141c43284ed0a4e 0x21d43fa87c707b6 0x21a4231860d08ea)) (q (w 0x168c01a87e5104a 0x1ecc2d3886d092e 0x238c27f837310c2 0x56c4c940358b46) (w 0x238c020437380b6 0x108601d8bdc87b7 0x139224bc0950e79 0x10dc272450782d6))))))) (q (q (q (q (q (q (w 0x3345fc8820886f 0x10401d8421006a 0x2645e981548aaf 0x1dd43e3816b174a) (w 0x265431581b90af6 0x1ffc105834f119a 0x1ecc06b84c103de 0x1f942108035019a)) (q (w 0x2661ed85570076 0x1444045857b15d1 0x2f4c5d281d700de 0x85c0b5834f0fca) (w 0x5040928127104e 0x1f9423a816b0276 0x1f1c1a784c104ea 0xd3c36181b50372))) (q (q (w 0x155c01a80cd08c6 0x21b43fa863d101a 0xec21080990c72 0x2d4444540358082) (w 0x7fc156827c8077 0x99c365404185c2 0xd3c147406f84e2 0x21a403680348133)) (q (w 0x2aec394403589fe 0x96458141ef89da 0xf6e246882e851f 0x123437e442190ae) (w 0x123c245883889ff 0xd426884210aaf 0x145e0cc85168843 0x664469887d1031)))) (q (q (q (w 0x168e4698aec8afb 0x123c41740db81b6 0x18cc2b783ee8b4f 0x166c2e345d789da) (w 0xbe414183928c3f 0x62c17246218692 0xdc41bc462d831a 0x2a21b8cb4d06ee)) (q (w 0x516094814515f2 0x20ba31ac09502a9 0x14c4346464b89a2 0xbec3ee87cc8ca3) (w 0x85a32ec1d30a16 0x3ac19e4673849a 0x19f61388b4c8cf3 0x1a1e1d383a30f21))) (q (q (w 0xb4c5d281a91541 0x1a7e08581050d0e 0x512147c28f1631 0xdea0a2c07f02d6) (w 0x12d233ec3770cfa 0x80c549437d86fa 0xae21b8c3710cfa 0x86c1bd44b58546)) (q (w 0xbe233ec327057a 0xb7a351c18b03b2 0x122c327404d809a 0x1ace5a68b2a8d53) (w 0x73235ac17f0ce9 0x3c405c41cd8caa 0xd2431e86b48173 0xd5c53346558982))))) (q (q (q (q (w 0x6235ac37b06ee 0x9143b4412b8256 0x11ce54b84728deb 0x197a37bc167173d) (w 0x24405446fb854a 0x18e18280628e1b 0xada389cbaf0e75 0x148c0f742b7914e)) (q (w 0x17742f582e083df 0xe261c4811e8e33 0x230c4d985e11515 0x14d42b788bd10fe) (w 0xd6412f83788e4b 0x1cf6142821684bf 0x19a23a3c059167d 0xbbc2a6466980b2))) (q (q (w 0x1db608582e88ed3 0x1ebe07883c1138d 0x1db211fc277047d 0x17e4473476d83b6) (w 0x1f7633f86308f9b 0x210a3fdc5991449 0x28b23fec869090a 0x242c233481585ee)) (q (w 0x13f629e84fc9033 0x462415c2fb178a 0x5cc5a5485f81ae 0x15dc1a3862a90eb) (w 0x21ee43e8a2e868f 0xe4417084e31491 0x21fe31e8361120a 0xe3c3e984e3119d)))) (q (q (q (w 0xd24518887f0c7a 0xe3e3ea85f105ee 0x18f6281823310a5 0x21223e9c8011619) (w 0xe3e2ab8035071e 0x15f458684a112ad 0x155e34a88d30eca 0x4f409d802b0115)) (q (w 0x22e240838e8057 0xe3e53680351069 0x35408f802108d9 0x1cb43b287370d3a) (w 0xcac1918af49003 0x112414880b0906b 0x47c01c824690ff 0x18aa123c4b30232))) (q (q (w 0xd8c45444b38c9e 0xe4010839c9133 0x46408f846d08ce 0x994133842c913b) (w 0x10b621289aa84cf 0x141244fc0fd16d5 0x96425e48a78a4a 0x1cee10581d90e76)) (q (w 0xe421bac32906e9 0x44a454c17f1296 0x56c49d41138176 0xbec2988aa0917b) (w 0x62c0c7851e9187 0x23363ea85f30796 0x18b2467c53514fd 0x17c417e8b791646)))))) (q (q (q (q (q (w 0x1e6c3f282150422 0x1ca62b78728842b 0xeda472c45308cd 0xede0c781890a6e) (w 0x1ef247ec0fd0f79 0x4c007801706c6 0x240c47e82de9207 0x4c007801705ea)) (q (w 0xbd610a879b0316 0x16140c781891371 0x297c3db479b8a06 0x6361aa818b031a) (w 0x1e6a3dbc10f0f79 0x63e0c78189041a 0x1f7c3e788790785 0x143c0a1850c8787))) (q (q (w 0x5c00788268287 0x14ec0c7479b8026 0xad403b829e831f 0x121438442b583fa) (w 0x13fe01a84fe8f7b 0x1e6c0098017001e 0x62410682b490f3 0x2972106c2110316)) (q (w 0xdf2108c15f04ea 0x17c417b862d0f6e 0x1e6c009800f002e 0x268c3e542b5822a) (w 0x1ede0c4831f0652 0x1f242a382fb0419 0x1f7c3e787b7075e 0x63c37187e70e02)))) (q (q (q (w 0x3c00b85a90f36 0x1dc00d418f8026 0x5c12e827903f6 0x62c0c48013001e) (w 0x1c040af818e83f7 0x4c0078017056a 0x1f242a381fa831f 0x23320fdc79b04ea)) (q (w 0x8363cd852f10f2 0x143c21280430785 0x172c26885b50a1a 0x1334269888b0b16) (w 0x23c40c7820d0e16 0x1bac3af86e51122 0x5c38081fb1656 0x10e15a8013001e))) (q (q (w 0x10c0c684ff0fa9 0x3c00b818f0be2 0x10e17a879b0026 0x10e021848f0fb1) (w 0x63613c815b06f5 0x209a0c7c15b13c1 0x4c00b800f0086 0xe7c2de86148087)) (q (w 0xd8c17441fb8ab2 0x16b2106c5f7021e 0x19e431542b5821e 0x121441342f58c46) (w 0x34406a865e875f 0x146c12b85a48787 0x1545a044ff8a3e 0x7ac15282a304da))))) (q (q (q (q (w 0x7ae0cc8b0d125a 0x9b64c686f10285 0xe5a286c0931295 0x4da2dec39111a2) (w 0x14ec48845cb8102 0xfc424787748c47 0x19e602183e507d6 0x1b8c233855b0269)) (q (w 0x35c38186230952 0x1bf41c7872b089e 0xe9c2d4848d092a 0x2c241d78a6d0742) (w 0xfc41f283eb0cf2 0x209a33cc8270086 0x188c03646e3891a 0xfd41d385a910ba))) (q (q (w 0x1bf433c86d10742 0xebc371838f14da 0x10c1f583e507e2 0x29b41fa806c8e03) (w 0xf941f883af0dfa 0x2a6a036c04307d6 0x1254584872b0952 0x1c042ad806d091e)) (q (w 0x29b422786790da2 0x1b8c1c787030dfa 0xfac1f283f1075e 0xb0c536406d8086) (w 0xf941f583f1075e 0x17b2161c06d0086 0x17c417882a7044a 0xe9c2d487750c46)))) (q (q (q (w 0xfac1f883a50742 0x1b439c804307ca 0x1dd2036c60d0586 0x1b4381838f091a) (w 0xf941f583f1075e 0x8ac501406d8086 0x6ec01383de844b 0x244428082350806)) (q (w 0x5e607181788587 0x270a030c0610e19 0x19321d7c619114a 0x12ac26f40998132) (w 0x8ac11a841487eb 0x19044cd44158416 0x1402255c5f105ee 0x247230cc5350ae2))) (q (q (w 0x28f432946798652 0xab410b4653929a 0x13a454346d196e6 0x2ec06181368dc7) (w 0x4e418981408dfb 0xc4e0cc86e28273 0xaf2371c4ed114d 0x4210dc21d0436)) (q (w 0x138210ec3cd078e 0x96410b43c78b22 0x290c4eb826c879b 0x1cec2aa84bc84db) (w 0xbdc599447b88f6 0x171c11b83cc897b 0xe4a1e6c3110b92 0x43c40a45c79296)))))))) (q (q (q (q (q (q (q (w 0xa0c4a547018be2 0xa0e4a6816911ba 0x1fac3ff848512cd 0x10f447947038ffe) (w 0x1c2e2b88b7c887b 0x1ce608785f708f9 0x1e6e087816902a1 0x14361c6850d02a5)) (q (w 0xb6e2f582db08f9 0x13b429382570a3d 0x16842d285f30796 0x9b6266826c84af) (w 0x102a091c1230cb5 0xed61da8087810e 0x279a15ac1670569 0xe7423245a180d2))) (q (q (w 0x21ec3ad465b81aa 0x1f264a5813a8f6f 0x16ba3e5c2590b49 0x1e23dbc58b0f6e) (w 0x1b3a03cc30502da 0x185c26b8b4d0802 0x1df426a86310c2a 0x17fc369866f1122)) (q (w 0xc441168672860b 0x1f3e21f80608ce7 0x59c4c4835f16d1 0x17d41e78b7086bf) (w 0x1f9e22f89088fbf 0xb1c16887cb0a39 0x1fae15385f50492 0xa9c16382d70cc9)))) (q (q (q (w 0x1f5c12c82e88ccb 0x1faa3ffc5f503b2 0x106418880190cae 0x13b42fa878f05d2) (w 0x117422c85e3054e 0x1fae22f80c70182 0xa9c18882d1058d 0x1614051801885a3)) (q (w 0x28e2828503080a 0x92450b833b057e 0x178c10784ed0bea 0x117c063845d08b2) (w 0xb443f5851c8493 0x13b42fa80c10492 0x155432b80188493 0x18243c7851d0832))) (q (q (w 0x13b415382490bda 0x28a168c2130bea 0x199405d8a170582 0xc54304831705a2) (w 0x9242f683190c0e 0xa9c27685f5041e 0x8dc06f82ca8147 0x76410b81b50a06)) (q (w 0x28c00b82a709da 0x140c2b987ca8493 0xba417282170582 0x5c15380bb0ffe) (w 0x14743c784190146 0xb062fa84ed0492 0x6d428182370595 0x1484302801885a3))))) (q (q (q (q (w 0xc561e989108623 0x17b4188860b07ce 0x85c5cb87ff018e 0x147420c82c105a2) (w 0x5c05182490f1e 0x28e15384ed0bea 0x1f82124c4ed0fbd 0xb060c480430e52)) (q (w 0x62c0ed8a5b0745 0x13b42fa851d0a36 0x269c413418b8146 0xe8427f85010b72) (w 0x17d412483a307d6 0x296c0c580a309da 0x269c3f240a389da 0x10c3f085030b72))) (q (q (w 0x13b40c580a30312 0x10c1db87e08147 0x92603687068317 0x28a168c0430fc1) (w 0x4a457940a38a4e 0x182c1f685a48623 0xcee2618628862f 0x28e21dbc5f50ed9)) (q (w 0x10665d78333036a 0x922080c1011181 0x1ea222cc0df01ce 0x1fba22ec7a7006a) (w 0x212222fc7ed006a 0x182a261c839006a 0x1b2290c5550426 0xb340dc82c70556)))) (q (q (q (w 0x15bc29b85028557 0x196e32d846c8caf 0x11a213ec27d015d 0x49c0a9466591ae) (w 0x10e021840e8e0f 0x18a0b9c1730c69 0x17c440a406382da 0x1ca60878898881f)) (q (w 0x10f2291c5230ff5 0x17dc52f443d8a6e 0x10661b084188edb 0x1e6a1e6c6730799) (w 0x2e545ed478f86c6 0x15262ec85488f37 0x1022d6c1670b59 0x9cc3aa404191da))) (q (q (w 0xdce13983728eab 0x20aa310c63b0c41 0x10c27e47cb8086 0x2bfc10382668087) (w 0xe8c0628ab4840f 0x16ac0e9828f0fbe 0x31616884ed1582 0x99e15785290491)) (q (w 0x13f65d782f31769 0x141a2d5c3b30e15 0x441244507896e 0x20fc01a88308e17) (w 0x2242bc840a8fc3 0x13041a781408113 0x15e61dc85048817 0x3945bb47eb8a4e)))))) (q (q (q (q (q (w 0x1f3e04187ce8ff7 0x2ed23ffc2f71271 0x1a7e4e8869f05f6 0x11821a1c34311b1) (w 0x2a7c311800d07ce 0x1f6a006c53b0bce 0x127a176c2a705da 0x1904572449f8252)) (q (w 0xab445d85648c47 0x21c23edc2fb0bd2 0x6c41004815891e 0x13e640a84f89057) (w 0xfb42cf84c90f91 0xa9c07f459f87c6 0x7cc3e686a881ff 0x4643a3811e8d53))) (q (q (w 0xf844c583f48e8f 0x154a1fac4cf0996 0x2bd211cc2390812 0xd5c442896f16be) (w 0x1bfc422875b06b2 0x180a204c44f0bfe 0x132e191835715ee 0x1cf2267c15f1231)) (q (w 0xf445af45538522 0x2ac2301c32b04d6 0x2224174473d8352 0x1aee04086ba8f93) (w 0x20aa3e6c63b1195 0x49c3b0481580e2 0x13cc22a482b826e 0x4c44d24007800e)))) (q (q (q (w 0x4c6049816702a6 0x221a22ac5dd0ed1 0x2f043a944b98972 0x104e3188413118a) (w 0x2ad2279c1670f9d 0x922147c1d3051e 0xd0438140f581ea 0x23d406e82488ed3)) (q (w 0x20c626888468f9f 0x13e4425484590aa 0x21e6246883690bb 0x123c42a84851061) (w 0xd141b289689063 0x12143208395072e 0x221e06b8ae290f7 0x21ec0a5835d129d))) (q (q (w 0x17c41be435d8c82 0x125417b848506ba 0x1f643ff435d9062 0x20c41ae8641091e) (w 0x1a542ea88aa86bb 0xdf606b885f17e2 0x12f62a086410979 0x12f41ae81690f89)) (q (w 0x1e403180f486bb 0x91a031cb77035a 0xe1c5cc40798602 0x1ac03f882b1296) (w 0xbac38140f5866a 0x444084824885d7 0xc061ae886c8213 0x116023804505bd))))) (q (q (q (q (w 0x1f0a0d9c1b30ff5 0xd43df4335977e 0x19042d247c58f82 0x1b7c04782bc8fff) (w 0x101c0ac8138811f 0x15641cf8585075e 0x20ae381832910a6 0x1ad2418c3211101)) (q (w 0x217235ac25f1526 0x16ec2b2487b890a 0x13c627682fb09e2 0xd540ed804d1415) (w 0xa84157867914a6 0x1360c880a30e06 0x4fa0edc5ef0b19 0x41406187bf08e2))) (q (q (w 0x1f74559458d8176 0xe842c682e306aa 0xcc2ff804d03b6 0x140428181ef0c7a) (w 0x16242f785b90bf2 0x1494276803109e2 0x28c381815f1652 0x28c27883ee8067)) (q (w 0x13629284ed0062 0xe820edc7e70031 0x15c410b81db0772 0x126c2f7804d0ae6) (w 0x149427680310b32 0xcc29284ed0fbe 0x17b422b8658809b 0x4410b896b0c12)))) (q (q (q (w 0x272446786190ae6 0x166424d85ef009a 0x1494276803109e2 0x13605187031652) (w 0xfba0edc1670f81 0x13415682170ae6 0xc4278849b0066 0xce051852509da)) (q (w 0x2ca4019818b0fa1 0x1ea2019c0a30e06 0xcc268804d890a 0x28ea019c49510f6) (w 0x1614429418b8c9a 0xe7c11b813e83df 0x18f4118813e8743 0x13240f783a10a06))) (q (q (w 0x32400680c10766 0x1944246852509da 0xdb426c80330c9a 0xf8c0f743a18146) (w 0x182c290820f09fe 0x28c2f783a10bda 0xabc29284ed0062 0x1364019864d0ca2)) (q (w 0xc5427f43a186da 0x9241d083ed07ce 0x149427685ef0fbe 0x20da18ac4850066) (w 0x25021d0c86f1652 0x1ec21f3c15f0bfe 0x20ac3ce43a18742 0x1c0c1b684a91652))))))) (q (q (q (q (q (q (w 0x1fb413a83e687df 0xbc2ac83ef0f4e 0xe8442e89c9036e 0x14a424283b90fd6) (w 0xcc18a8495091a 0x28c381852509da 0x10a42d8818e8067 0x76c3c9431584ea)) (q (w 0xf5412780d7062a 0x35c18a879306da 0x16920edc589105a 0x147c1ef81d90866) (w 0x35c18a879303b6 0x121422f845d105a 0x2ab40db80270ab2 0x17bc1dc87eb1392))) (q (q (w 0x149421080310b12 0x28c38184ed0066 0x2b60b380ac836f 0x133445884010ad9) (w 0x2b43c98429062a 0x8644d48aad0456 0x103420e812d042e 0x41407585a5006e)) (q (w 0x204c0af80d70f82 0x13bc22f845d105a 0xb04306858909da 0xabc05187030842) (w 0x295412483a9090a 0xcc01880a3036e 0xde27685250fbe 0xdc17d85290189)))) (q (q (q (w 0x13c23d40378a4a 0x3162428846815b 0x12540198421006e 0x2bec2eb4037891a) (w 0xce0518033006e 0x12ac01bc4850e29 0xcc01b40eb8066 0x1e4c0ae837c8067)) (q (w 0x64405584d1105a 0x11ec371885d07ae 0x3b42028403073e 0x1cec42981ef139e) (w 0x82c12881d904b6 0x1c0c17b8a3b0c6e 0x13b4018848d0146 0xe042cf40378a4a))) (q (q (w 0x324055c0c105c6 0xfac15785ed018e 0x18dc26c85ef0772 0x13b401882f71476) (w 0x244410783170a4a 0x15541f18a0b03de 0x28c24680370ffe 0xb4429284ed0062)) (q (w 0xbdc51d863701d6 0x1f6c14740378066 0x1e62060c2f705a2 0x2aa063c4890e02) (w 0x31c23087a50412 0x7bc10783170bda 0x28143ff83e307da 0xb4426c80a30bde))))) (q (q (q (q (w 0x13b401880c1091a 0x149417b8a3b0c6e 0x125426887a88157 0x2b416d851e818f) (w 0x30401b80ab018e 0xc4075803305ee 0xce29284ed0bde 0x6ec18c802f027d)) (q (w 0x101c1cf857f042e 0x27243718911001a 0x1f5c28d894b07a6 0x28c29284ed0bde) (w 0x28ec31b84ab05a2 0x24a40fd400d85ee 0x2744017847902d2 0x1c4c0dd83bd01da))) (q (q (w 0x2444203857f0586 0x149427689c90dc6 0x28ec31b84ab05a2 0x103a01bc0a305ee) (w 0xc5c2f687c30f4a 0x82c10783ed055e 0xee40f784ff0492 0x3401b83b307a6)) (q (w 0x17bc417844f0fbe 0x18dc255852509da 0x4541b688950bfe 0x190c41e80a31142) (w 0x121424682f71476 0x1b9c2e78a94801b 0x9d44e180379282 0x173c36f40ab8652)))) (q (q (q (w 0x140c15c8559015b 0x23ac0c8866f0ef6 0x113c23486650e36 0x2f22060c32901ae) (w 0x156411a80ab02b2 0xf4c5c989c90dc6 0xb5c3e1848d105e 0x2154403864d0e42)) (q (w 0x13bc285848f0fe2 0x28c381800d05a2 0x149428e851b0fae 0x2162055c4ed0bde) (w 0x93c3ca40c7891e 0x25040ac815b07ae 0x7bc2ac839f0806 0x13b42aa820b10a6))) (q (q (w 0x1fc413a87030a4a 0x31c2ff880710aa 0x20bc23785ec8193 0xea410780c1062e) (w 0xb3c1f1891103de 0x32428f84ff03b2 0x201c3d5864d0e42 0x17bc28580ab091e)) (q (w 0x31c29284ed09de 0xcc0518703001a 0x326247883c8157 0x2ae01984850156) (w 0x2ac17e84930315 0x20f2055c033001a 0x108406440eb806a 0x2ae01984850156)))))) (q (q (q (q (q (w 0x1f0a096c0a30bad 0x19bc15e8b9302ae 0xca42ff86df0efa 0x4fe3818807105e) (w 0x1efc3dc85ff011d 0x23e3dd87030652 0x1c1c008841b0a45 0x4e20abc4e3096e)) (q (w 0x23c5d2815702d6 0xbc10b813f0926 0x15cc0c48191155a 0x1b8c46786190ab2) (w 0x3405185ef1392 0x31c27685250936 0x2282017c48d025a 0x20bc292883d0182))) (q (q (w 0x1234247880709da 0x31c01783a9001a 0x12140518703025a 0x99a006c0330156) (w 0x2c64278828f0fbe 0x13b4292800d05f6 0x14745648564801b 0xbec29885ef0f22)) (q (w 0x4141d3402f83a6 0x1cf411589cd03aa 0xce2f48bb503a6 0xa7c4e883bb06d5) (w 0xb4413f8033174a 0x2ed42d283e303a6 0x702019c5e9140a 0x23e16884fd0132)))) (q (q (q (w 0x8cc11883810df9 0x41405d808f139a 0x2c3c0fc854f074e 0x12340e98a050066) (w 0x1a3424784950bde 0x17a45da84850cba 0xce17d8531005e 0x2ec115824d011d)) (q (w 0x1a7c34388c303fe 0xcc47083cf07ae 0x197401785e9176a 0x1a3424a848f090a) (w 0x74c17d853105a2 0xce4c28b2a805f 0xdc2017c00d005d 0x66c03d408f8e7e))) (q (q (w 0x1df40ad86bf0452 0xcac4a38603032a 0x164c36088c50cf6 0x17fc20484cb0b22) (w 0x1294256855b04ea 0x1e8203dc03509f2 0x1b204cc2fd05ee 0x39406e80f91182)) (q (w 0x1a1438140ab854e 0x2b605682b88183 0x1c6c475866f0ef6 0x42c46040dd8652) (w 0x263c47c88c70492 0xa9c17882d10f46 0x3940a3879a81f3 0xbc415381010f9e))))) (q (q (q (q (w 0x2852080c7b10bde 0x442a412d86c2 0x2112080c1010fe6 0x21e2080c10108ea) (w 0xc044054139806a 0x51e24a83a0827f 0x4e424683011016 0x123c080870310aa)) (q (w 0x316062800d005e 0x1ea453a84210f69 0x251204cc7ad0132 0x1fbc21087f71652) (w 0xbf4017879d0fd2 0x406178870305ee 0x29d409cc42110b9 0x1c0c06b89430e06))) (q (q (w 0x198c1fa415785e2 0x1bb449287330172 0x218c19489c30dd2 0x55c42d883f0842) (w 0x1c0c06780d302be 0x1084414415785e2 0x1c0c40d881314ea 0x1ccc3a383f48317)) (q (w 0x270c37486ed124a 0x4e453a832910b6 0xbc40c5815f0e06 0x234c59b8b0c8273) (w 0x2aac4cc41958dce 0xa9415d86d91362 0x4640ca83790012 0xc9c19087fd04ea)))) (q (q (q (w 0x15402c815f11d2 0xa9437a41958422 0x1bb458681eb06f2 0x1a6434d88d31362) (w 0x16447482750d2a 0x1ff4108819500aa 0x2c1441f819582be 0x142c0c581570272)) (q (w 0x1c0c062802f001a 0x226a09cc10105e2 0x203c2ad81351596 0x202428a8421018a) (w 0x4041788703001a 0x200a0abc13905ee 0xbdc09c815701ae 0x40404c82f10e06))) (q (q (w 0x1c0c17e80c5001a 0x1c0a04cc48505e2 0x4b419941018002 0xada09cc2a711f2) (w 0x55e151832106ae 0x62e4028a751095 0x2e0a0cdc0fd0f81 0x65440241b786c6)) (q (w 0x254c3d4863701ae 0x664297850b092a 0x204c00680c512c6 0x121404c848d105a) (w 0x3d4092806c832b 0x261c0b880cd0a1a 0x9dc4b483550f26 0x162437f863104ba))))))))) (q (q (q (q (q (q (q (q (w 0x174427387df0062 0x1e0c3bb861b09ee 0x12a441189350eb6 0x62c42e855b0bfe) (w 0xb44268882d032a 0x258c0cc848d0a5e 0x340628099090a 0xc6242802f0daa)) (q (w 0x261c49a85d10e81 0x21742ff855b0952 0x64429789a70c6e 0x23d419980cd1346) (w 0x20b41538139025a 0x66c2a6406d907e 0x1b400087a90156 0x1b5424684d10bde))) (q (q (w 0x1214018870305a2 0x314017800d0132 0xc622789868003 0x256a036c0f90f85) (w 0x2d4c26b8727000e 0x13ec1d68485107a 0x1a5442888170a16 0x12b430085a30e3e)) (q (w 0x156c0cc86dd126a 0x2f041e34007909a 0x70c17083550c62 0x19bc4cf81eb0542) (w 0x17fc49a80070e8a 0x1e0c3c08b43065a 0x2e4c2d186dd0d6e 0x17bc2ad84950f56)))) (q (q (q (w 0x1c0c0cc8851102e 0x1e3f8884d00da 0xd4036c4851079 0x3141ed800710b2) (w 0x4247800d005e 0x2164210806c800f 0xbdc381880714ea 0x21343f8800705e2)) (q (w 0xbc24780c50002 0x22dc45e4001801a 0xca4450800781ae 0x1234417803509f2) (w 0x1c8a017c4490f2a 0x8e404085c5009e 0x1f644f980b1177e 0xd4c2d6404f82ce))) (q (q (w 0xf7c1de804f0522 0xd422787d9001a 0x732027c0010a56 0x13c028811b01de) (w 0x26c434d8b530f86 0x1b6c1d483ad0e3a 0x19943ca86d30db2 0x1e1406b8007057a)) (q (w 0xd427c844f0652 0x77c40b850b105e 0x664242883d005e 0x1234000800d109a) (w 0x1c25e8806800f 0x11ac13740078002 0x205c3d58b9302b6 0xca42ff82b110a2))))) (q (q (q (q (w 0x20bc3ca8495089e 0x31c0e9848d162a 0x3b441e82fb15f6 0x3442684850342) (w 0x1c3f887d90002 0xbc3118806805f 0x1e00080070fe2 0x23e44c787a30f85)) (q (w 0xbc415387d9066a 0x2fca017c0070e06 0x17bc2a688c101ce 0x190401782a705e2) (w 0x14ac0038703134e 0x12dc00840078002 0x123c003402f897e 0x134c3658aa8800f))) (q (q (w 0x1bb4357846704be 0x1a5434d88d30eca 0x145c08f85d50546 0x2c32027c15f01ae) (w 0x1bb436d86b50df6 0x1a8c2cd87c880db 0x1284313833d079a 0x1ccc42f80ed00f2)) (q (w 0x1524036869b11d6 0x16c3c984490de6 0x57c027805900aa 0x204c416851501ae) (w 0x117c3ea87fd107e 0x121442e842108ba 0x1c00685ef091a 0x194429589a70e06)))) (q (q (q (w 0x13e000892b05fa 0x1c28a8b291285 0x269c381804f1256 0x13424280010a56) (w 0x136000892b05fa 0x134027c4d1000d 0x12140278804809b 0x13e000804d0c82)) (q (w 0x20b43d48b290201 0x18b40d084d10daa 0x12542f7804f000e 0x134319848510ba) (w 0x34178848d0002 0x13440738708801b 0x1e8c4b4406d8176 0xac41638b8d131e))) (q (q (w 0x42c4b44079854e 0x1214006807900da 0x1ea2006c00705e2 0x1e6268806d91b6) (w 0x121442e86591652 0x40268633000e 0x12340068703009e 0x1e18d8b448003)) (q (w 0x1c0a006c0eb105d 0x38c381404d8606 0x26600a870a809f 0x2ae25f8bf5096e) (w 0x24ca04cc0190131 0x2ee25683ab1376 0x1fba062c98f0e05 0x121441640e3890a)))))) (q (q (q (q (q (w 0x131c04c40eb891a 0xc8449e40f58976 0x4b6594882c81f3 0x7da09cc43b0131) (w 0xf120b8c78905ce 0x62e2d785b707f2 0x9c42af819f066d 0x66e1178b12832b)) (q (w 0x38a0cfc5530179 0x38e24787f109a2 0x6860da833f0589 0x9b20ddc3411369) (w 0x1a4c34e88f10e6e 0x204438141cd8b16 0x3a6074870283ab 0xae20ecc5870e05))) (q (q (w 0xdec120867d022e 0x23e4381411786ee 0x7ae31d834683b7 0x1c0a0f7c2ff0e05) (w 0x69c38141fb8696 0x8261628702834f 0x1c0a108c2c90e05 0x21cc38142298e5e)) (q (w 0x8e616387028467 0x1c0a120c2f10e05 0xb2c381424d867e 0x9461668702849f) (w 0x1c0a073c0e70e05 0x39438140df81be 0x6b60d6870281cb 0x1c0a12dc2ef0e05)))) (q (q (q (w 0xaa43814267854e 0x9c619c870284df 0x1c0a0d7c1af0e05 0x6e438141b5836a) (w 0x6fe15881be8373 0x1c0a0e0c2b10381 0xd3c381427f857e 0xa7e4ba8702851f)) (q (w 0x1c0a150c9a30e05 0x269c38142a79306 0xade4fb87028553 0x1c0a15fc99d0e05) (w 0x94c38142c18a9a 0xb0e507870284a7 0x1c0a162c9ff0e05 0x32c38142c79402))) (q (q (w 0xb263b787028197 0x1c0a165ca410e05 0x1b0c38142cd94ae 0xb6e4fe8702859f) (w 0x1c0a173c9ef0e05 0x260438142ef8b86 0xbf6538870285e3 0x1c0a17fc2b11365)) (q (w 0x2abc3814301922e 0x7ce0f987028607 0x1c0a18ac2b11571 0x2c443814317965a) (w 0xc2618487028633 0x1c0a199c8e30e05 0x1e6c381433591f6 0xac61588b928673))))) (q (q (q (q (w 0x1c0a19fca170e05 0x2e9c38143419106 0xd2e4638702868f 0x1c0a1a7cba10e05) (w 0x22e4381435394c2 0xdae5f4870286c3 0x1c0a1bec8e70e05 0x296c38143819042)) (q (w 0xe865c08702873f 0x1c0a1ddc89f0e05 0x5e438143bd96ee 0x6160c2870282f3) (w 0x1c0a1e2c4190e05 0x116438143cd9246 0xaae1558702879f 0x1c0a051c0a30e05))) (q (q (w 0x3fc38143d58816 0xf5e3fd870281ff 0x1c0a176c2ed0e05 0x18c38143db8d52) (w 0xf8e22a870280c7 0x1c0a0d9c1b30e05 0x6ec38141a18342 0xeb447b81f48377)) (q (w 0x11a42ea899e83eb 0x20ca1f3c021003e 0x50a1f6c8390002 0x1a1f7c4e90b16) (w 0x8941c643f597d6 0x8962768713068a 0x1c221a2c1930579 0x27ea201c10b020a)))) (q (q (q (w 0x1452202c535154e 0x194c3e0440786da 0x1bbc04744098faa 0x4e621781388817) (w 0x56c13c80370319 0x95405740378652 0x956062817d0496 0x2b2163c2c70a09)) (q (w 0x922056c8d3110a 0xd427c440f824a 0x106e2ef82108833 0x108646987651031) (w 0x105c04980f50ded 0x1fc2d08069014e 0xd442e5406982ce 0x1c24201812507d2))) (q (q (w 0x1a60b387d500d2 0x15a2053c32914d5 0xca430b86df0802 0xe860ba83a087d3) (w 0x163a053c0a71009 0x11fc573440184c6 0x122c20bc48d10ae 0x11565738856885f)) (q (w 0x27543c444578916 0x116613b84290b6e 0xaea084c1090599 0x93a166c1e3164e) (w 0x1df418d445d836a 0xc162ff866f060a 0x1c92071c0e30fe9 0x39c0a0445f8c66))))))) (q (q (q (q (q (q (w 0x3541cc446180fe 0x1196232846707ee 0x11ae23683f71139 0x9b2237c973049d) (w 0x7d2136c8f10e66 0xa3c31540d981b2 0x2b4409e41f58c72 0x19a432f86b488f7)) (q (w 0xd2c0ea88268913 0x99c3f28bc5018a 0xbb224dc97d1772 0xbb624d8bd301ce) (w 0x4440eb83691545 0x23c4448803a8937 0xd3c071403b8b16 0x21c425483ec869f))) (q (q (w 0x12721f6c50b0002 0x1d9443e85a3149a 0x1754151827704c2 0x145c52e86950ba6) (w 0x4040cc80d70f12 0x18343f0815d00b6 0x2e941714261905a 0x76c0da87c50806)) (q (w 0x17c43ea8267053e 0x189213bc28f0482 0x14d431985030bc2 0x35c075429f8ade) (w 0x29b224ec8db0f52 0xbe430282850862 0xa1646a87d50c4e 0x156416689510b91)))) (q (q (q (w 0x1c6c09a86bf0cde 0x12ec536840d048e 0x1e4c22482850942 0x204c421811f031e) (w 0x1274000884111aa 0xc9c319854101d6 0x236c3d4815f063e 0x3ac2ab848f107a)) (q (w 0xc52123c633093a 0x414f8405082a 0x29c41642858c66 0x234c3b2857d01b2) (w 0x91c06986690d2a 0x57c18f8285107e 0x15043d4848f107a 0x236c319836d03be))) (q (q (w 0x34c02c8388814f 0x1afc0e4848881a7 0x11ca06cc6ef0d3a 0x247c53983a90ab2) (w 0x20fc58280d90e8a 0x33c41684c505fe 0x204c42180cd01ae 0x20f40af80011082)) (q (w 0x18cc0ef87a9091e 0x284c1d840d991b6 0x1be425388d90b2a 0x114c1ab826b03ca) (w 0x1ad426682a5016e 0x34c244837706f6 0x1b4c478838900aa 0x46446986e711d6))))) (q (q (q (q (w 0x57c15e86db0d36 0x2104409884301d6 0x1ea4247883d0002 0x34e06c80a711b6) (w 0x1d240f186970b81 0x20b4210890d07b2 0x12841d4847109ce 0x15bc22f85090a06)) (q (w 0x3640698191160a 0x18cc0008841014e 0x77c247883d02be 0xaa42a088db0f52) (w 0x38a053c5410c66 0x2012053c0a715f6 0x29e05380d3897a 0x101c31b853b1665))) (q (q (w 0x298c303859c81b3 0x364130879302f6 0x236c3d484c5098e 0xd2431b80e3014e) (w 0x101c3ea8655107a 0x36436b867481b3 0x101c31b87d50692 0x157439f86c881b3)) (q (w 0x6545988337038e 0x204c421858b02ae 0x20fc0808b0504ea 0x211c07180011082) (w 0x201446d87a9014e 0x102c3b1415781b2 0x129c26d81e39532 0x22720f2c58b02be)))) (q (q (q (w 0x1b9c3748765124a 0x14642128423011e 0x3ac13b80d703ca 0x210c0ab858b091a) (w 0x9d400088411026 0x57c053884701c6 0x36440288db0f52 0x1dfc31840c98192)) (q (w 0x924082811281b3 0x1f020abc2ef03b2 0xc0c0d38157174a 0x236c3ea82a103b6) (w 0x79614780c9014e 0x101c31b84090191 0x1cfc3ac842c848f 0x162c54986ad0076))) (q (q (w 0x9b4376403b8642 0x986274858b0dca 0x23a01dc4b10075 0xdbc356875d0aba) (w 0x162c190803b06b2 0xee0af803909d2 0x634079800300b9 0xdc433b86610076)) (q (w 0x217c08f803904c2 0x162c2748195039a 0xb8a01dc0d702be 0x100c1248069017e) (w 0x1f043c988151772 0xdec0c6835504ba 0x17c40af854706ee 0x3ac01d883f05f6)))))) (q (q (q (q (q (w 0x91c402848f107a 0x211c06481df03ca 0x210446d87a9014e 0x1a642188130002) (w 0x10cc04a870704f9 0x1040e7804301ea 0x1dc17d85f10a8e 0xa24100404182ce)) (q (w 0x2e9402040438356 0x151c17d80770086 0x1cc41ff8a9c8083 0x23c5548a431162) (w 0x7c41ac886b09a6 0x1043c9842904f2 0x162c3ea80690f82 0xec41f80d702be))) (q (q (w 0x2014247883d01d6 0x3240ef81e5048e 0x236c3d480a7108e 0x210c40980011082) (w 0x2425080b68083 0x3b401c83e70f96 0x249442f811f0f82 0x1b9c37488d30eca)) (q (w 0x35c01d883f0082 0x123c41e815f01d6 0x442088131086 0x3240ef80a7108e) (w 0x1ea40f28247100a 0x804071403b91b6 0x10e1e281088083 0xef2034c1af01c5)))) (q (q (q (w 0x6ca053c04f0ed2 0x6e41eb40bf849a 0xe4413788d08193 0x5dc0538341072e) (w 0xdf426140a783de 0x3ae46d81ef08ea 0x3d60f7816d1441 0x69c03182951519)) (q (w 0x18e1de818903de 0x191c0a581850375 0x3241b28a8d0722 0x18c0f7816d017e) (w 0x18e07583bd0312 0x7bc031834b01e9 0x29c24a864680c7 0xd41be87be817f))) (q (q (w 0x2fe46d81ef017e 0x2fc05386430f8d 0x13602687c6814f 0x29c248849500c5) (w 0x125403187c6814f 0x16f4137804c80c7 0x18c0c086450742 0x7bc1de8189014e)) (q (w 0x38a026c04f0ed2 0x9ac365406383fa 0x21ac1bb837b06ae 0x24414540a784be) (w 0x1f0a05fc15502a2 0xafc5d240c99586 0x8ca075c267008a 0x8a40138ba50836))))) (q (q (q (q (w 0xf8c07080eb104e 0x96c07e849302f2 0x13c1b68115042a 0x3d424987c681eb) (w 0x3f424a87c681eb 0x5b63c687c28213 0x9c20d831906d5 0x96c0ac80e50242)) (q (w 0x4241b68115042a 0x3ac070873481cb 0x96c027812107c6 0xce20bbc115042a) (w 0x5dc3e141798be2 0x42407a836d02b2 0x96c03a417781ca 0x3ac070801a80eb))) (q (q (w 0x4841f1807502da 0x5640bb8161009e 0xdb408a821504b6 0x6e072810901ea) (w 0x5409784410e19 0xb740238173029a 0x2442ee85d9093e 0x396223806080eb)) (q (w 0x1fc15b8145026d 0x3d6023870c81d7 0x4263c5815f0f29 0x4de0ad81610f55) (w 0x1cd415088d111fd 0x39c06f80c50102 0xb941298ba506ce 0x215c2f881d902f2)))) (q (q (q (w 0xa820a2c2670fb2 0x20402f88ff1226 0x39c1a380c505e2 0x5e41728253174a) (w 0x8543d985f103b2 0xdb4133814502be 0x4dc08480c902b2 0x277c17041458036)) (q (w 0x1fc5d280c5004e 0x9e15f82390422 0x1ecc1a3872b0be2 0x9a0b6c267042a) (w 0x215c5df85f101ce 0x4140b6815f0fb2 0x4dc08481450216 0x5641b682670192))) (q (q (w 0x111c05e40278036 0x123c5e940bd8126 0x2a20a2c24b017a 0x39c161807f0592) (w 0x127c5e98bad05da 0xb8438c85d90be2 0x99c1b48093028a 0x3ae07380ea828b)) (q (w 0x17b41c7874b0095 0xe9c00085f108a2 0x9241d283e507d6 0x3140758bd307e2) (w 0x42c087826705ce 0x123c3f2404b820a 0x9a025c1450096 0x564013804b17ae)))))))) (q (q (q (q (q (q (q (w 0x6c24787b28097 0x123c3cb40eb804e 0x12c075c0eb02b6 0x3ac013404b804e) (w 0x74450e8a0681d7 0xdb412480470092 0xa8406f80e702b2 0x28a407a4047818a)) (q (w 0x11444cd81dd0182 0xa84023844b0c7e 0x18b41728253018a 0x99c00085f102f2) (w 0x12c013815906da 0x1aec2d6404781d6 0x112c3f280910183 0x2694041877481eb))) (q (q (w 0x17642ee81dd093e 0xcfc16f817305da 0x51607a844b0466 0x314114834b104d) (w 0x5140b6c369174a 0x5b207ac7e501ea 0x2f441341458fca 0x17740ee8a6f01c2)) (q (w 0x8cc19f82df05da 0x2f607a83cf028a 0x11403a825506c1 0x82203ac23305be) (w 0xbc402f866b1226 0x1d41b48ba5018a 0x2c0488311175a 0x11c3e387e5017a)))) (q (q (q (w 0x99c013804b01d6 0xa4411d400b82b2 0x15dc0fa40278966 0x6c3d940478982) (w 0xf3a00dc00b0482 0x1e5c37b808101ca 0x6c0ad800b0482 0x564023820b0982)) (q (w 0x14442bd833a808f 0x27e453e81d70132 0xa3c26180e90972 0x12e5d2810b0982) (w 0x2440a6812f01c9 0x42c02583810f2e 0xb4207404b974a 0xf3c1ea82cf0276))) (q (q (w 0x2f22016c4c1051e 0xb4085804b0936 0xe8c39c402d84ce 0x441c78019002a) (w 0x178c302857503e6 0xcd40fa8639086a 0x25f40ac8047005a 0x6c0ad800b0482)) (q (w 0x2c12087e50982 0x5245d1813c805b 0x20414886bb0306 0x112c1b48ba5018a) (w 0x11845e980be808f 0x4c4062404b808e 0x1c1c0cf405f8896 0x2e8c0b9809517a6))))) (q (q (q (q (w 0x37c09d40758896 0x1d40254099824a 0x11e3cb804700be 0x12e0a982d3029d) (w 0x90400d815b008d 0x9043f281590016 0x1ac1f540478016 0x49409980a900c2)) (q (w 0x111c04a84370096 0x12c05584e48097 0x19241688159088e 0xb40058241008e) (w 0x2c120879706da 0x90442b801b02b6 0x1f1c00d815f0016 0x38a005c00b0482))) (q (q (w 0x111409c401b8a8a 0x11e0878402805b 0x382025c1370211 0x1341f1405f820a) (w 0x1d65a7841880c3 0x67a054c62d0da1 0x152c3a940ab801e 0x2b619480ac817b)) (q (w 0xca05fc5ff1735 0x3541f3403382be 0x3962a180e281c3 0x38a074c28701c5) (w 0x6a407140eb8512 0x4260d380e281eb 0x38a097c27b01c5 0xa5407141338526)))) (q (q (q (w 0x4e629e80e2826f 0x38a09dc54701c5 0x14fc07141458a72 0x53629980e28293) (w 0x38a0a7c2fb01c5 0xbcc0714153860e 0x5de14b80e282db 0x38a039c07301c5)) (q (w 0x19c071407780ee 0x5e60d680e280cf 0x38a0c0c97d01c5 0x74c0714185839e) (w 0x6360d880e28313 0x38a038c07101c5 0x7e4071419583a2 0x38e0ff80e2833f))) (q (q (w 0x6f20d3c1df03b9 0x77c0df41a983be 0x6b60ef829c8357 0x104a0d7c1df0535) (w 0xf1416541b18a96 0x6ee0c2894a8367 0xd8c08182df071a 0xe52081c16d021e)) (q (w 0x209a09bc13702da 0x6f641387bd17c6 0x1fc0bb817d1435 0x2ad407a8bae82fb) (w 0x197a07ac16d00c6 0x11f20dfc3c311ca 0x142428185db07a6 0x41e28483b9020e)))))) (q (q (q (q (q (w 0x119c2ea85d10fa5 0x69a09ac199026a 0x2f7c16f41cd8122 0xa9415d41cf832a) (w 0xab407a40cf819e 0x3a409781c1042e 0x5340c480e300c6 0x49c04b81bc81eb)) (q (w 0x25e0a88155024a 0x215a0e0c58b0609 0x1a418041d1892a 0x77619284b483a7) (w 0x8ca0efc41108f1 0x5e40848bbf174a 0x19cc0cf41e58fb2 0x165c45941ef85c2))) (q (q (w 0x22bc15e41f186b2 0xa9459383be83e7 0x159c252860f1512 0x1d0c4758a7308ce) (w 0x1b4c36c86db11e2 0x237c15e83ab075a 0x106422784e90332 0xf044468b5283eb)) (q (w 0x3a410b41f981e2 0x7fe0bf85c683fb 0x6400a80110379 0x5604981cc8023) (w 0x6611782350081 0x6040ca811101fd 0x1be03783e08127 0x2e3a07fc0950021)))) (q (q (q (w 0x17a423741118772 0x73628485030752 0x1f8a100c1490a01 0x6ec071420b8266) (w 0x5b409980770416 0xe5409788a881c7 0x7443d5413382fe 0x85613782088377)) (q (w 0x59c04080eb0161 0x8be0fd845c81d7 0x44211ac3cf0555 0x8d2035c1b900d6) (w 0xc942a841118ed2 0x3c00981bc846b 0x634020400f802e 0x2ba009c0710292))) (q (q (w 0x5e0b3844301fe 0x10e400840ff82ee 0x8ee0bb8443002e 0x2482123c00f05e9) (w 0x1c4c394838d0bca 0xad2124c00f06c6 0x302126c00f06a2 0x59c0878439012a)) (q (w 0x29c55440c1801e 0x1f32053c4d309ba 0x3c0b4834912ca 0x3e615180f884a7) (w 0x15642c5824710c9 0x1bac3af85b70b6a 0x134c26d808f00de 0x209432787c7021e))))) (q (q (q (q (w 0xdb425080f9090a 0x1ff425384a309b2 0x91e0af80d708ea 0x23143cb82190569) (w 0x11d43fe84230852 0x245212ac00f104a 0x954269808f00de 0xd6424288250f8e)) (q (w 0x129c251824706ae 0x91e0af84750ffa 0x121412ac4870f65 0x21b2123c24704c3) (w 0xe62123c247090a 0x19bc33e426b8046 0x1bb408b426d8dde 0x45e34a869b11a6))) (q (q (w 0x1f1c039845b0475 0x1ecc0ac81610f2e 0x2d9c135407382be 0x5864698971057a) (w 0x5e50680170f2d 0x1b9c1bd834d04ba 0x2aa4462886b02c2 0x209443484a70946)) (q (w 0x116c26980b501ae 0x9841ab83590f8e 0x8ee123848500e6 0x231443581610cd9) (w 0x3e425384a31552 0x209443484d304d7 0x1cc13080d70476 0x5a137c247090a)))) (q (q (q (w 0x5e05a825d04ca 0x87446485750769 0x2cc23483a907be 0xe407080f3073a) (w 0x1d94492811f00a2 0xcc37386e911a6 0x116c05a80171656 0x6c039886908ea)) (q (w 0x1a443e3800f01ae 0x21a425384a11552 0x9bc2698261104a 0x5e12384850476) (w 0x2d450680ff0f2d 0xcf447785b28037 0x1bac11e85930ebe 0x136c047826b00de))) (q (q (w 0x128c25080f909a6 0xc3a019c00f094e 0x21c200bc485002e 0x121400b80738c3a) (w 0x85c15682e2802f 0xc3a047c00f174a 0x3fe25480f9890a 0xcf403e81ab004d)) (q (w 0xcc31781e2804f 0x21a426c836d0c9e 0x136c43684a7104a 0x11fc41c80d702be) (w 0xce00b80ff10e2 0x20c1da89a5004d 0x59c19787750aea 0x13bc0cc87550f2e))))))) (q (q (q (w 0x3c22d80b506da 0x16ac2918010804f 0x17cc22d802710c2 0x35c26c87c70796) (w 0x4f409281bc8023 0x15d404184f3076a 0x112422d81670eea 0xcc0088864804f)) (q (w 0x3fc438847f1072 0x1a22008c4a1002e 0x2d3402a82cd011a 0x63c2ca8a67118a) (w 0x20c43578669023e 0x2aa446989250d02 0x1cfc37286e70dd2 0x21a400b80a709a6))) (w 0x129c251815f104a 0x4423f883901ae 0x1184aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,1860053722890649650),(3,4237311749177297981555786200275051154778791982),(4,3173137230899041058820),(5,4362502177),(6,1139533865390080096),(7,163),(8,9150553387812377862197),(9,1031425481549848616),(10,8486254462465070981161),(12,8744801627218558124072),(13,9150670547927571955728),(19,5132063720829256333436026719821969),(21,66498447197157976790220944),(22,15101280465),(23,123709890871429),(24,37783433354950489970221076),(26,16979255381),(27,309519165960538665034744758289),(29,139104932773974),(31,139104865722574),(32,8560118009300698333224),(33,72543998754043543086465076),(34,104465953792135),(35,87421308928086),(37,1008889889078911009),(38,12953264180),(39,10268876852),(47,115459392438419),(48,950343644082241588),(49,8560118003803140194344),(50,136349710696585),(51,9195020328),(52,125905154768936),(53,1031405688260173876),(54,14362001432),(55,2292174755704676234238833057022001),(56,9195003944),(57,1135043459968409693),(58,1878068120661958733),(59,9731907624),(60,14362091544),(61,18777495625971922452900379875065798681),(67,8707854109071898083461),(68,8892321549808993599661),(69,16980385985),(71,9076626842265591210134),(73,118206560108584),(75,57430322841327353120080004),(76,8117414157133750100020),(77,113260906021007),(80,19647332235236435579535368),(81,15504023604),(82,619039842045550389301737676950),(84,9076667380159930007702),(85,72845455315073572302602373),(86,15385147566805177770004),(91,12544200348019135275027),(92,10330568516987066195975),(93,37783433377473435775156301),(94,277331515718263861816842534956),(95,14094753692918695297071),(96,1085485721589112977),(98,103915527094324),(99,138555176222816),(100,1008893188150665249),(101,118208171499572),(103,1387137824704372755),(105,1121528812728401984),(108,4501514521223411400766),(109,279807698323486957053413761044),(110,12581242467601325924372),(111,10000425012),(112,102770058244427991996243973),(113,8560158549393791918120),(114,136905372803112),(115,10000310324),(116,106114751766568),(117,7674624744819614875688),(122,571997214042835684719245828136),(123,136349710737540),(124,1761364),(125,1116980129031184516),(128,8412152194057900466201),(129,7932969243190951665704),(131,614089594669226572198767263903),(132,95118829191208),(134,136353871487108),(136,72543998654959401602785332),(137,7895918115861831000198),(139,382494994515688989014953727337641728540692),(145,8377333391694153308158770339282963),(149,1126020866947776659),(150,529902414494705247877689942041),(151,106114751782952),(152,72845455333103915744092305),(153,77379554359468630515925032),(154,32644723786275775565864980),(155,9445818439365110792232),(156,136904835899432),(157,16712015912),(159,16107044928),(161,108210888628097960200814670),(162,132506789388328),(163,623997044287494649296032636981),(164,15638241320),(165,1085473625552068770),(166,15638257704),(167,16711622696),(169,136902151184424),(171,616566683009358485700018733108),(176,567608602120696844904411353793161001803796),(182,12953526312),(184,34155733486817281222803473),(185,8301967182756440096913),(187,132503030603816),(188,90718635196456),(190,8892344033167883149352),(192,12415565864),(193,72845418376549429549342860),(194,11745419304),(195,218259904036963),(196,15503515688),(197,61146779985817524549330004855967055916),(198,125905155432488),(199,10330469437794794242065),(202,11208286248),(205,8560320682279919001733),(207,8560118009300832780328),(208,8449478081654073696308),(209,10773348923201055662084),(210,10773348927599370608644),(211,1035923583015108649),(212,1026915284114505769),(214,8855234388183684874281),(215,8855301943827497320489),(216,63473111522602533465408017477864472620),(217,9076829514693512183860),(218,125905692565556),(219,869295894293635207),(220,125905155432500),(221,15033171992),(222,9798992004),(223,1002834193910409017964586123268),(224,51343966918199321262849399550065999925),(226,208919893876828),(228,10920936384940078211079),(229,1324083581899038726),(230,6896603643066257636832965005320244),(231,9150440845653268529192),(232,15033639008),(233,1031425479670136872),(234,846777896961876020),(236,136901949571124),(237,136901815214132),(238,1387177408666705940),(239,1540278906820091926),(240,115154353777909426801123369),(242,609134205963450514965401075752),(245,1139543211641413805),(247,4990047223805073521080934774095912),(248,1720443784045010991),(249,18135842811234582790307848),(250,17614360282429496646496306924706144276),(251,12987016787981905371153),(252,31133049957863237821300743),(253,12684992564),(254,7121280979301035163688),(255,77379554359468629979152546),(256,1062975421309026344),(259,18611342099260499994968268333807779889),(260,846777896962129972),(261,7121298999747529547816),(262,968380034703474847),(264,828760198978109492),(266,846779546632224820),(267,102266259734690),(269,1387137825576951828),(270,981902929958592674),(274,4685803654226015032212095436587158),(276,101166680678452),(279,1031422182813761588),(281,1107989974287040564),(282,1711436584052023349),(284,846777896961998900),(287,10920981420936351916049),(288,16711622708),(289,210014908588079),(292,42041521148075012186112427717809135766),(294,1139528915909599377),(295,846774597487591476),(296,846777896022474804),(297,9335137974922853474454),(299,1080995317578129614),(301,12416393268),(303,1441187618040913952),(307,1466420),(310,15975173130948329078804),(312,12685107252),(319,103916265316404),(321,9445818439364708155551),(327,16980090932),(336,136901815468084),(339,136900204724276),(340,140754200363060),(344,8264825944947502260245),(346,968368488757584017),(351,828760199582089268),(352,9076662876558691827764),(353,8449437545956878884916),(354,1022420481855488052),(355,70126147029240944149037108),(357,1107991623957135412),(365,7121289985949594542132),(367,104465954029718),(373,12953526324),(375,136901949448244),(376,125906430828596),(382,1031425481684066356),(388,125904350126132),(390,4612100385331395133472),(393,31133566403653505653219348),(395,1112492474402897972),(397,14020088513050473570349),(398,132506654990502),(408,37480611392548597437677612),(409,16979796020),(411,34156213174254881670037540),(417,30528513261094473681895444),(418,11363464594522804396052),(423,125906698272808),(425,12953223220),(430,16711688304),(431,58337201673478511736791182),(432,1112492474402766900),(434,869299742987010207),(440,122113314206249757130006560),(441,2398355975300804952081),(442,11806479192865823432752),(460,32040223973969267557703684),(461,17614360255194815450199064448174727207),(463,1044961022799028276),(471,309519165960660268824102510624),(475,1040435979473903751),(477,1040435978198786100),(481,14942245541958624911366),(482,1031430430359044148),(483,20771479621279251839931340023090495532),(486,8892375604550803234868),(487,131951395651636),(488,1715907196182986784),(493,1139542661415829556),(496,15053020595190753755202),(500,7708216907519667890909367100678188),(502,1135034113918247005),(503,108210888641608759284252750),(505,139103590523025),(506,34897589233779443760299203435465136777009732010037),(512,13577312601638340780073),(515,1121513967912951894),(523,1835221),(524,8322211925),(528,15384998935372755279892),(535,213),(536,9445818460806728515759),(542,1153054011127603376),(554,16644833494),(555,16644751573),(556,34156139337704900969791505),(557,139102919516319),(560,8117414157132810461236),(562,56494340003892728147200714242853027865),(565,56497869158019043824793587025449263124),(571,1265632997030903828),(573,72544293960510362747142298),(587,7637672709877039988872),(589,968371788164882567),(597,136905372770497),(599,262472305979671137239970709570),(606,16712081601),(609,139104865665236),(613,563009331411771440),(615,106390084249001693230407705),(624,2535563671855448907461402672087084),(629,1085491218207932578),(634,34156213174253781957345348),(643,1153045214363517087),(652,34156213124709237045723168),(681,1085469776657268881),(692,13429734148748914294828),(693,309519165997544756919495245870),(700,1044961022799282309),(705,74357793388417197140197542),(706,1135039063399170220),(714,33551491928950896100589612),(722,131957436039342),(723,136903425523796),(726,774708207021113489),(735,13208332681419566661655),(769,37783433323410446352719904),(783,77380144830941916288123055),(784,76473450412166856949645472),(794,7637807818416556523665),(805,123159530102868),(811,1139543212245663908),(813,6896281736338326593711902633959430),(815,1823994134176776196),(816,3318039),(817,1842008532686258180),(818,25692699239116721896062996),(819,15385147558008749203476),(823,3547445),(824,37783101291024319976439840),(825,105016045478050),(827,3318025),(830,96725429056282854917668884),(831,3137857),(833,2398355975300804935697),(837,14021056788617746849869),(839,1715933587817988144),(845,3514649),(846,3547417),(851,3350817),(853,3252517),(856,3252519),(857,1000352269719303060980098236441),(860,3449129),(861,8892267487368991350926),(863,3547433),(864,14352044320389790793794),(866,1783483730447679532),(867,14499618272979467206722),(868,1819512527466643500),(869,1842030525603495980),(870,14794766178158820032578),(871,14942340130748496445506),(887,3547457),(888,3252551),(898,7748434239112925577363),(899,855786744276312206),(915,119688268305299409180672066),(916,968380035106226335),(921,3514721),(924,118211594469535),(927,1824016129711505474),(931,1012719580152844817852717539348),(934,13245325257006199382081),(939,37783101318059662709923844),(942,34156213174254881468710950),(943,3481969),(944,477902286077402023408285507729),(946,3416405),(947,72845455265533977341075592),(948,12953559092),(949,1139516821281816738),(950,968378385436033183),(953,7010550969764379091094),(954,136354073264332),(960,4612194980714644938793),(963,4612194981816908169281),(964,10330613552982870097937),(967,118210453299354),(975,136905304703072),(983,15237506057473787895815),(987,4169450606049742061616),(1007,127558852821127),(1020,34156139337704901708029969),(1022,876630),(1024,13023815693936053395461),(1038,1783483733065171010),(1039,123158187925568),(1043,136349240836228),(1048,11363577191111498047513),(1050,309517049565640635083299201070),(1070,16913186940),(1071,10330559516384881221654),(1082,1153045214430224529),(1083,779213455983067284),(1087,8892109854234201129096),(1090,3416445),(1091,4612122914324513988633),(1095,1531274456680013844),(1096,3383679),(1097,16710983776),(1099,1837528577592639554),(1105,136350247157824),(1110,3449173),(1112,29319845709414273399390228),(1113,210015110414398),(1114,4501500985682430394400),(1118,11806208974137992618001),(1119,61151627840759840220177419432091844640),(1122,262470492037476332793191841836),(1129,3416373),(1133,1253462),(1141,3514709),(1144,3383655),(1152,208915598639164),(1155,9335178527112722612397),(1170,3449113),(1178,1711436585461653596),(1179,1531278304836354068),(1183,1445724208050831420),(1187,14020088513050473668653),(1189,106115557081250),(1190,9445602261634255175839),(1195,1531274456545517588),(1196,4612100396326377136148),(1197,1787965337157812228),(1200,2629913),(1202,855786744276312214),(1206,4612100396326712680473),(1212,1950085029682266120),(1213,7748358370276404903083675552161841),(1215,1711498158918287452),(1219,37783433354950489835978772),(1220,869296994543485073),(1222,14610298737421724516418),(1229,9445854497302611009720),(1231,11363577184513824161817),(1232,8707709976289488437393),(1238,1265558230038773780),(1240,3481897),(1243,27808430166941764950343700),(1246,990895282853200005),(1247,19647258394216945212899348),(1248,1945617166800248880),(1249,11806425149670160670752),(1257,10330559509787811454981),(1260,1116998822943662096),(1265,4612194981816907989030),(1268,9445602261634255175840),(1269,1657386792527913008),(1270,1107986675348791319),(1273,936845490254913669),(1274,9224227824150620029087),(1289,1612349146651205670),(1292,828758549442322582),(1299,1130533264211607716),(1301,8043699247229109936261),(1313,12987016787981436035104),(1314,9150521906050125414545),(1319,130857387729111),(1320,1441220604597854240),(1324,1265537886321950728),(1330,9334908288592877338783),(1345,1535760461839106067),(1348,36875853429412795251048468),(1352,1116972981131706408),(1370,1040435979876712614),(1395,16644751457),(1399,61147003104704680988997221355635703874),(1400,14020088513049064382509),(1402,32039744295566358048260140),(1414,11363649242107862130708),(1422,1720443784716410942),(1423,1860055373164896318),(1424,37783101291044111387181097),(1428,4612122914324849532953),(1429,11806353092076257017881),(1434,37783101291024319976538160),(1438,6896247072203837819571025601413124),(1439,15089828501747556081668),(1446,1819512527936544812),(1449,10330568516986596392967),(1451,8296352310013454361379438493581316),(1454,15053020593541486313538),(1458,12953329760),(1462,1711436585125814331),(1473,855785095411523719),(1486,783720904035393691),(1489,136354543149262),(1490,105014904504479),(1495,106115691282594),(1503,1008893737839919200),(1508,6420241645858012258454),(1513,136350113390724),(1518,16644833367),(1523,16711401559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4200bc47511b5 0x17541a14011890a 0x22f2019c1990626 0x15e203ec18f12c2) (w 0x215a046c139031a 0x4624280110902 0x7ac0b483650c41 0x162c06c40a7801e)) (q (w 0x3661968344816b 0x158c18d821b0d1d 0x6ae1b2809681ff 0x61410b876b120d) (w 0x1ca416f85e5055a 0x3c0b68363021e 0x4440684a10f8e 0x11ec31441e3890a))) (q (q (w 0x6aa0f5c607024e 0x28640fe41ab8102 0x5a4087810303d6 0x3c0b683490f8e) (w 0x78c008880d0942 0xe6449b41e3890a 0x1d9447889d30286 0x1d8c3ad87590d3a)) (q (w 0x95a0a1c58b15de 0x50c4328a4f083a 0x2094434847509de 0x33c004414390da) (w 0x1afc337885f0392 0xfbc1d6874f0d3a 0xce0cc80d70066 0x6f422c8a2b0f2d)))) (q (q (q (w 0x2942ac85810716 0x17ac3148627076e 0xf2c12487390bc6 0x50c430803310ca) (w 0x43c3c78155024a 0x1bc40b4845b06c6 0x1374269881d0f8e 0x21a4250847509b6)) (q (w 0x129c251860d104a 0x20e41a487b301ae 0x11fc43681e3101a 0x3c242801110ae) (w 0x43c31a87748067 0x2960bd845b06c6 0x276409e81251489 0xd2405281eb0106))) (q (q (w 0x1f1a041c79702f6 0x20342508033014e 0x40a008c011090a 0x44039403382d2) (w 0x46240848510ae 0x892039c593078d 0x940148141070a 0xe2c0544025801e)) (q (w 0x940588281051a 0xa603f817f09ca 0x3c4f480e9175d 0x4600b801080ff) (w 0x43c074812f011d 0x1f1c0b685f70066 0xce21288c4802f 0xaa053c19505c9))))) (q (q (q (q (w 0x1cfa015c00f173a 0x1bb439b83711486 0x7da054c69b0d3a 0x2dc02e87650e5a) (w 0x19dc33080f30006 0x38459e40038072 0xdc437388d30eca 0x47c42f80390006)) (q (w 0xe06b815f0152 0x1cb440087651679 0x11fc00188388073 0x21a4008847510da) (w 0x1ecc00b880d104a 0x81c359400390ae 0x133426983f70e7e 0x19f4418846d09be))) (q (q (w 0x234c3b286ed0e6e 0x57c34a869b0d3a 0x1cfc359405d81ae 0x109c04f86ef04da) (w 0xe405b84df0e36 0x47c02980570012 0x116c00d805d10be 0x2094434801108ea)) (q (w 0x21c406b85a902be 0x11fc41c87c71652 0x215c3d98003101a 0x255c5864003802e) (w 0x256a004c8d30eca 0x134c40e846b1506 0x47c52184df00aa 0x108434a872d13a6)))) (q (q (q (w 0xfcc041401781ae 0x1e5c05284c7087e 0x20e406b81710f8e 0x11fc42b886d0022) (w 0xe63d98003101a 0x14e430855b0269 0x16941068a4f034d 0xa0415680950122)) (q (w 0xd8c1c9898906be 0x1f1c007817b021e 0x191c443831f00a6 0x5c43cb803910e2) (w 0x21b4008883901ae 0xc406847f10ae 0x9640d740398f66 0x125c0aa80af0102))) (q (q (w 0x87404a8433083e 0x14e00781670eea 0x18ac43085590269 0x14a02bc4c707e6) (w 0x14402b87c708b6 0x217c08f831f01da 0x21a432780a9002e 0x2ca4438836d104a)) (q (w 0x57c06b81710f2e 0xc008886d10ae 0xe43d9847f1072 0xd8c0878252802f) (w 0xfdc26980bc8073 0x11b430984df099a 0x1a743b288850e6e 0x6aa029c5ff0d2a)))))) (q (q (q (q (q (w 0x112414c80b113e6 0x47c076879700a2 0x5a406b885f0f12 0x240294057801e) (w 0x209400880570d2a 0x221c19680d70b52 0x2914092878e80a7 0x1e5c224880d0532)) (q (w 0xe4438805302ba 0x20e442b80170006 0x1f1c40687b308fe 0x30401f80268073) (w 0x1f43cb824d004f 0x267c0c88106807f 0x1d9423385d5089a 0x14e06b801111a6))) (q (q (w 0x1a543c480270f2d 0x2ca4438803f063e 0x15bc029402781ae 0x9c00488610a6e) (w 0x44594887101ae 0x11fc41c80390f8e 0xc42b87b3002e 0x14240cd85848007)) (q (w 0xee40c681490026 0x4600782168013 0x253200bc00f06c9 0x3c0624027801e) (w 0xfe007894a8073 0x1d82029c00f0295 0x3c5d74057801e 0x20e0078ba480bb)))) (q (q (q (w 0x2f22048c00f09d5 0x3c2d6409f801e 0x2a600782b4814b 0xd7a057c00f0789) (w 0x3c33940b1801e 0x3060078552816f 0x6ca062c00f0505 0x3c04b40cf801e)) (q (w 0x10e0078042812f 0x38a070c00f0265 0x3c0ff40e3801e 0x3d600780f481e7) (w 0xa007c00f03dd 0x5c1c840038902 0xe2438002802f 0x9c0b480e9002d))) (q (q (w 0x5fc03f80e0802f 0xe242800280ff 0x219a070c2910149 0x20ba081c8331652) (w 0x540aa413392da 0x22c5ee401585ae 0x2034001884910e2 0x5060018ae6826b)) (q (w 0x2214448875f07e9 0x17fc34a86930d32 0x1ebc0e5850e8287 0x1ac4003877111e2) (w 0x91458f414b931a 0x9a40c5875d0eb2 0x17fc0a582050406 0x52e25284ad0b16))))) (q (q (q (q (w 0x2f4c21d83b3010d 0xe34074809f0056 0xa8c462823d007e 0x156430885631512) (w 0x35c2ff84a10296 0x1e5c0b6817f089e 0x12943e3836301c6 0x21242178839095a)) (q (w 0x52441288690006 0x77407f88c48057 0x21e003877d0cde 0xaec23480230345) (w 0x1d8c3ad866f0eca 0x81410182690316 0x12944c686ab010e 0xea41004023895a))) (q (q (w 0xae436d88eb08d2 0x139c01185590c22 0x38c3cb802b0ba6 0x162c2ff87c706c6) (w 0x20e422780d70292 0xc42484ef085e 0x203442b882510d2 0x7741ad8b1c8047)) (q (w 0x1df43b8866f1122 0x1b3437085ff000e 0x2f4c09389bc8057 0xe34074809f0022) (w 0x3fe1b1816d007e 0x4bc50c801317a5 0x3fe0b687c701fe 0xc42484d70045)))) (q (q (q (w 0xff41fc84f48047 0x82c1aa80b48293 0x52c0b687970856 0x35c043823d007e) (w 0x209436384af0e1e 0x17fc001884910d2 0x162c2ad84e90292 0x8c43084d709aa)) (q (w 0x8e40680031092 0x215c250817f01fd 0x21dc0cf40878282 0x1741bf81130186) (w 0x19c55a82e506c6 0x3d40388a91055e 0x5b40c4807f0bea 0x21c0bf814d0006))) (q (q (w 0x504011886510ae 0x1ecc4368135101a 0x17621788388047 0x58c3b1805b12f1) (w 0x98c0e387470316 0xac0a182050406 0xae36686a507c2 0x58c1cc8197047d)) (q (w 0x1a6c475874708d2 0x35c36c86db1362 0x1b3435283e1089e 0xa940cb895a80e3) (w 0x184403882b9057a 0x35c0fc84d10056 0x12b4252898d089e 0x10bc41c84d700e3))))))) (q (q (q (q (q (q (w 0x2124434882509de 0x98c003407f8006 0x12640f08149066e 0x156c27484d70332) (w 0x21942c5807f10c2 0xc4248869104a 0x2bd203fc5ff10da 0x1df433781dd01b2)) (q (w 0xf7a003c5ff000e 0xa4012809b0792 0xb41dc808509ca 0x5440928129104e) (w 0x17d40bf8155013e 0xd8c27685270fbe 0x66c0938010804b 0x2f4c1c683b9137a))) (q (q (w 0xfc2c1802505ae 0x17d40bf84ed0a4e 0xa8c544402586c6 0x8f400386110ad6) (w 0x128443687c7004a 0xc424844f0bfe 0x26340c383ed10ae 0x12b44128869094a)) (q (w 0x142c306842f1072 0x10bc41c80d709de 0x1e001884909ae 0x36a012c00308ad) (w 0x35c03984e104c6 0x21a441280251072 0x1e0419683250ab6 0x1fc003886109ae)))) (q (q (q (w 0x1ecc40681350046 0x1e001884910da 0x8e438842f0985 0x1c7c5ab40298006) (w 0x2cd45a68161033a 0xae415e806f054a 0x35c19481c11062 0xb61f086cf089e)) (q (w 0x35c01b88750f2d 0x1ecc41c8b2910ae 0x6c433f8374806f 0x2d3454482a300de) (w 0xdc2ad8563030e 0x129439386cf005a 0x20e406b844f095a 0x12844348825004a))) (q (q (w 0xdb430686490bfe 0xc42483290f8e 0x21b400380290f66 0x1e001884909ae) (w 0x9641c80d7111d 0x2d4c0f380590cc5 0xa9415985830312 0x61c12280050bea)) (q (w 0xf840d8823d0486 0x8d430b88c5131a 0x1dec276852709ae 0x218434e86bf1122) (w 0x158c38d871111d6 0x113c4c384670ab6 0x2094217883901ae 0xc42487b310d2))))) (q (q (q (q (w 0xa42ff886d000e 0x35c018400590ca 0x142b0842f1072 0x1c3d980031092) (w 0x1601485ff10da 0x1400184d51091 0x22b42178024800b 0x9600188490eee)) (q (w 0x3a404f800917a5 0x5b407f838d097e 0x7b404e81628013 0x2420080318e8e) (w 0x8f412182450d4a 0x15ac36683e106aa 0x22443af84d7163a 0x1c4438b869d0d7e))) (q (q (w 0x215c3e388a30e36 0x35c268844f08ce 0xc7c2b0842f1072 0x8d430b861310c2) (w 0x21a44128025126a 0x20342ff860d0f66 0x21240038029000a 0x212426a886d0006)) (q (w 0x9448040058006 0x1c01480050652 0x77c1cc40058f66 0x1a5438f811b0042) (w 0x35c06e80ad08d2 0x25b425284ad089e 0xfc1c640078832 0x2594029400982d2)))) (q (q (q (w 0x1dd2012c16906c6 0x218429b843d0862 0xe4c079831f03ea 0xc4248869104a) (w 0x11dc4de40298c8a 0x940768bd30236 0xe0c3cb812700b6 0x141c014829900a6)) (q (w 0x191409b84450122 0x20e422780d706c6 0xc42480050916 0x187c07940298f66) (w 0xc7401740378c8a 0x49c5e982d7137a 0xdc02980250706 0xa4432852d0122))) (q (q (w 0x50442b88a3088a 0x1f1c406800506c6 0x225c10f86ca804b 0x18540f88a5106f6) (w 0x221444886ed1202 0x17fc34a86930d36 0x88c05f86ca8053 0x224437681dd112e)) (q (w 0x1a6c4698667015a 0x46c0f986950d26 0x5845a6402f8652 0x35c08f80a10d2a) (w 0x14e1948116806f 0x2cfc00f80210cc9 0xca401b80530232 0xf84367844f01ae)))))) (q (q (q (q (q (w 0x2182010c96d095a 0x8dc11883ad144e 0x22409e86650256 0x1dc1ee8125032e) (w 0xa4443f8183148a 0x3b459f80a50102 0xf8422780d70652 0x1e5c4b684a1095a)) (q (w 0x122c41c802102b6 0x215c22287c702d6 0x8c26a84d709a2 0x21a40018849000a) (w 0xde01287b3104a 0x4a40418bd302a1 0x1e5c00d80eb02fa 0x14426a802102b6))) (q (q (w 0x35c26b8037005e 0x1f1c0b5848b1072 0x21242688857088a 0x9400180050046) (w 0x6e41288690f66 0x304369830b0245 0x2cc1528a450572 0x6c02a805912b6)) (q (w 0x56c3cb8037005e 0x1c9c36686a10042 0x35c227896d095a 0x1f1c222848b1072) (w 0x134426a84d710ae 0x1ecc4248869104a 0xc00280230652 0x4bc01f4005804a)))) (q (q (q (w 0x4200bc027002e 0x1244002401b93ea 0x15aa002c14110ae 0xec425402389ae) (w 0x9e2468004804b 0x1401284190c96 0x3344df402f8006 0x123c0174037863e)) (q (w 0x123c002402f800a 0x24074808e8077 0x261b181691432 0xfe170810b034d) (w 0x213a028c12d1079 0x743ab40538206 0x22140048613008e 0x22c439684d3099a))) (q (q (w 0x1e4c0ae842903ee 0x17fc3e0836301c6 0xbc09d85f10952 0x101c013882d01ae) (w 0x23a02ac0050006 0x83c10982ad007e 0x1f042f8836300ae 0x5c44438793063e)) (q (w 0x35c254840700aa 0xc41e882d100a 0x9c01780050002 0x2bd202ac4d1007f) (w 0x3a400d4057895a 0x17842f4812f070e 0x54c00b808d0026 0x156c274814a8027))))) (q (q (q (q (w 0x245df8013109a 0x54c428881709ae 0xd8c07187950be2 0x4ec000884f0f86) (w 0x4c5df8008802f 0x5c4c3855b109a 0xac42ff87c306c6 0x17c40a9844f022a)) (q (w 0xac2ad80708013 0xc2009c4a5095a 0x16d40e383e10d4e 0x1d7c4bd8af509aa) (w 0xc9434e86bf1122 0x1c5c2b18561063e 0x261c4ac871b0e22 0x2d9426b801308ce))) (q (q (w 0xbdc22785ff0b16 0x20bc40382b10012 0x154427881710a2 0x140008115007e) (w 0x1e2004c027005e 0x24009c1bb0006 0xc26880508013 0x5e0178009004e)) (q (w 0x129425684d70059 0x205c428882f12da 0xc0288053002e 0x9c30680050002) (w 0x26009802f0012 0x2442a8147027e 0x9c017860d000a 0x8c4f540098076)))) (q (q (q (w 0x4e3bc875f09aa 0x14004800301a5 0xc013882c802f 0x5c24780508037) (w 0x118c0018005004a 0x12f400440178036 0x207c00b401b800a 0x17ea00dc03b0036)) (q (w 0x2407285f1029e 0x27b408c4023800a 0xae373869506ee 0x8c319800310b9) (w 0x5a016c0050012 0x135c010402f89a2 0x12344178133094a 0x6c017881710a2))) (q (q (w 0x2400280230c7e 0x23a010c02d002e 0x27cc0758767177e 0x12c0bb844900ee) (w 0x840ac815f0192 0x8c31f801b022a 0x140a785f10012 0x9c2d380048043)) (q (w 0x123c0294023805e 0xd401380050002 0x9e00b80230036 0x19bc10c877d07d1) (w 0x65c5df82bd014a 0x15a200ec329003a 0x2cfc33280070326 0x1d441f0844f0732)))))))) (q (q (q (q (q (q (q (w 0x256425284ad0d82 0x7420c80d70652 0x1f42d487c30f2a 0x12b4360875103ea) (w 0x256425285ff09ae 0x123c20c80d70652 0x840178009000a 0x5c011801b004e)) (q (w 0x1c2478816800f 0x1e01780051126 0x1c03684d10375 0xe002848f0006) (w 0x140a002c6450189 0xfec05e4007858a 0x18c05b80448013 0xc0ca8181033e))) (q (q (w 0xc14788be802f 0x8b400c80068037 0x1e00180690082 0x134c26f84cd0011) (w 0x22144bf81cc8013 0x184a00cc0030eca 0x179c08340098012 0x268200ec56f0cae)) (q (w 0x9c410a40218ae6 0xf3c16340238006 0xc034806707ba 0xb6001806a804f) (w 0x1c031824b0021 0x1a401180270082 0x106401240078006 0x9e00187688047)))) (q (q (q (w 0x822017c00303f5 0xc10840318006 0xee0018228806b 0x8e201fc0030465) (w 0xc17540418006 0x146001824e8097 0x99a029c00304a1 0xc0d240558006)) (q (w 0x18e00181b480b3 0x9fa033c0030371 0xc147406b8006 0x1c600182a080df) (w 0xe203bc00303b1 0xc15340398006 0x1f600181da80f3 0xafa03fc0030551))) (q (q (w 0xc16140818006 0x21e00180ca810b 0xcc2044c0030595 0xc16d408d8006) (w 0x2460018100811f 0x75204dc00305dd 0xc178409d8006 0x28600182fc813f)) (q (w 0xc22056c003062d 0xc19940b38006 0x2de0018352816b 0xe7a05ec00306c1) (w 0xc1dd40bf8006 0x2be00180ae8183 0xf32061c0030581 0xc05140c58006))))) (q (q (q (q (w 0x32600183da8147 0x37a030c00300c1 0xc0d040cb8006 0x35e001825a81a7) (w 0x13a06cc0030481 0xc1e7404f8006 0x37600180e681b7 0x1a206fc00308c1)) (q (w 0xc02640698006 0x33e00180ce809b 0x5e2071c00302ad 0xc04c40e78006) (w 0x2e001800a8133 0x422074c0030301 0xc1a740eb8006 0x3d600181d281e7))) (q (q (w 0x792021c0030085 0xc04940ff8006 0x40600181108127 0x6f2001c003045d) (w 0x177402780fb0e0a 0x71400c40fb8bbe 0x6f200cc5ff110a 0x1d441a410381ba)) (q (w 0x135c2ff86950052 0x31e06388708053 0x8e42e80230985 0x41e309856115e9) (w 0x3cc217806f1075 0x3cc03788708213 0x3c0c2803880df 0x17dc0378139001f)))) (q (q (q (w 0x3cc074806900aa 0x8e21781090046 0x1a402a8145001d 0x1be2fb80e901e6) (w 0x21b409c864d00fd 0x8c306836d00de 0x120c037886c8047 0x17c400740238046)) (q (w 0x3a4034802308aa 0x3e079814500aa 0x3c4368139000d 0x32c0de400781d2) (w 0x3a407a80550142 0x8e0a2800f802e 0x123c079806910da 0x1a40114007800e))) (q (q (w 0x1e003813f01e6 0xe406d8369039d 0x3d402a87c70142 0x1c2d480f301d2) (w 0x1c09c800e800f 0x63a003c0f300d2 0x72007c05b14b2 0x2994008401d8a6e)) (q (w 0x15404381bd0936 0x20c171806b0023 0x43c00e806300ce 0x21c42fb80550f8e) (w 0x136c232401d90da 0x1d943af87330036 0x1bb42fe85cd09a6 0x22d426686e70dd6)))))) (q (q (q (q (q (w 0x1ff400584ef1656 0x162c13a80f908ea 0x1ecc00380a310ca 0x1e5a00dc857016a) (w 0x443fc80dd005a 0x23410c82270442 0x1c43884750ffa 0xf41cc865a8023)) (q (w 0x7b44e98a4309b6 0x27042698513099a 0x1d9435c89250e66 0x1ba437686ef11e2) (w 0x1c27786e50dce 0x443e340238b16 0xd5442b80b50f66 0x21c400d835706b2))) (q (q (w 0x8c4e1831f003a 0x6c1aa876d0386 0x11d43fe800b00aa 0x2d43d987c701f2) (w 0x1c13a885710e2 0x120400e80a310ca 0x3dc02780c28023 0x17dc1b680b301ae)) (q (w 0x2a403180208037 0x1c12e82730f2e 0x133c3458594803b 0x1bb43b288850e66) (w 0x741bc88b50dce 0xc3418f832b0646 0x17fc412800b099a 0x12a400d87b30f8e)))) (q (q (q (w 0x28c43280f90022 0x59c00a401b90ae 0x1db400382730f2e 0x21b400d835505c6) (w 0x1f1c08785f700aa 0x1ccc004401d8146 0x17fc35b86bd110a 0x7b400f80588013)) (q (w 0x1b14355800903d2 0x2bc2004c00709de 0x2400fc32b07a2 0xd5c3b681c3003a) (w 0x1f1c00d835506b2 0x2c02a88570952 0x209407c84750ffa 0x120443680110bfe))) (q (q (w 0x134c26680328013 0x215c2548519003e 0xd5c24085ff104a 0x9d42c5867106b2) (w 0x1ff400580070012 0x219400880f908ea 0x33400140098146 0x374028401180aa)) (q (w 0x27c041401b80ce 0x1214004401d80ee 0x7200fc8490013 0x334015401d81b2) (w 0x1f40428019063e 0x12a400e804700ce 0x266c29a863f107a 0x7c2f880d9004a))))) (q (q (q (q (w 0x1b441688470f82 0x240058055085e 0x11407d80c28033 0x13c04081210106) (w 0x7443e380f702de 0x2cc1b6805509a2 0x8600c87b301ae 0x25a011cbdd0031)) (q (w 0x31404b402582d6 0x176c16a82d9017e 0x262015c53702d6 0x1e5c0b98a451746) (w 0xce0b5825d04e6 0x943cb8011001d 0x70c0b580a3002a 0x1f1c019805505d2))) (q (q (w 0x15400d400f800e 0x1e5c1488a44802b 0x4400186830196 0x1c02a83550106) (w 0x5400740038f8e 0x3c3b98038801f 0x11140b5805505d2 0x22f2007c7c70056)) (q (w 0x1e5c18f8559127e 0x37401680150a12 0x3c5e980670772 0x1c29b84450006) (w 0x2f4c012400f8f8e 0x3c00180a1013e 0x1f1c2ff8055088a 0x6420c802310da)))) (q (q (q (w 0x6f2001c02100ba 0x42c007c1050142 0x2845df4011803a 0x18fc26887c3003a) (w 0x3642f880551336 0x1e7a00ac0190006 0x64001801509a2 0x251c02b81068007)) (q (w 0x19c41ac83570026 0x106413a800b0bfe 0x1744328869104a 0x1c00180a3003e) (w 0x1f401b80848027 0x740768047002b 0x2c02a806d0f82 0x1c00182750012))) (q (q (w 0x6ea004c01301b2 0x2400984d1091e 0x245f380128033 0x41400a81bc8013) (w 0x2400e80ed0216 0x9d400580550032 0xc00980d9000e 0x10a004c7bb0007)) (q (w 0x28408640138142 0x2bc02585f70112 0xc02a880d1092 0xe001880c802b) (w 0x543e3800517b9 0x6b200cc0030096 0x42c0eb80490162 0x9c080838d036e))))))) (q (q (q (q (q (q (w 0x15406980af000e 0x21b45ee81750096 0x1f1c00180150032 0x36402a80108007) (w 0x211a003c0090006 0x12ac06c80550026 0x12ac0808003000e 0x1c057809b01b2)) (q (w 0x44c05b40098006 0x26c0048475009a 0xc2f880cf015e 0x17c4067800f000e) (w 0x15400380af0136 0xd2001c00301b2 0xec041400781ce 0x43c04382e3037a))) (q (q (w 0x24c07485f700aa 0x3e46d87b28013 0x3c04880090f8d 0x26424800310ae) (w 0x22007c0cb0205 0x20c03b4011890a 0x1c403e80eb008e 0x6141b482e08027)) (q (w 0x17c43e080130072 0x240a7801100aa 0x4e11581a88013 0x2446d80910f51) (w 0x260018011107a 0x3a40c2836905bd 0x3a40ca8b828023 0x48402f8064802b)))) (q (q (q (w 0x35c0b280fd00c2 0x663d9804f0f8e 0x16fa00dc4d10011 0x15407682e50386) (w 0x7647885f101b2 0x1e40388017001d 0x36442a80e501fe 0x6c3e188570be2)) (q (w 0x20c0988038802f 0x1e5404080410892 0x47408c805b019a 0x22440f8801d0052) (w 0x15442a8851102e 0x1f0c00584e901b2 0x20bc20c81bb100e 0x213c00b8009082e))) (q (q (w 0x6c42688570002 0x6fc364401d8006 0x97c4e980b909c2 0x1b94349871114a2) (w 0x135c00b8603003a 0x205c0dd88070016 0x10642ff884d10a2 0x6c0048417105e)) (q (w 0x6c42b835d0006 0x4ec1aa8b20802f 0x3642f8807f05c2 0x1d3450981c300aa) (w 0x11d400688070c9a 0x213c2c585a90832 0x105c41788570002 0x5c00d884d0012))))) (q (q (q (q (w 0xd8c07140018006 0x9c3e180b700fa 0x5c2d488570002 0x2423a801b03a2) (w 0x2184004c48f0003 0x1204000400d8006 0x5c2478848802f 0x39c5e940178002)) (q (w 0x3c05e8053007e 0x1c5e9401b802a 0x6c00780390022 0x3a003c055002a) (w 0x2b40298bd3014e 0x20c075802f0076 0x3a43e38055000e 0x160258004800f))) (q (q (w 0x198c03a84d716b9 0x35406880f10dce 0x9cc341837306f2 0x2912007c4190bfe) (w 0x37c04c8bd301c2 0xe41b481308023 0x1c1c0558bd2802b 0x25435d8083014a)) (q (w 0x1e5c00a80111746 0x2c4128869001e 0x1114002880d02d6 0x26b44e9400f8002) (w 0x3bc1e1865f075a 0xf0a008c44f01e2 0x1d44db86950172 0x4426b8af509c2)))) (q (q (q (w 0x113c1ac8357169a 0x5c20c85ff0c06 0x10bc41c800f001a 0x1f1c002880d0016) (w 0x1c43488250032 0x424780170002 0x16000848f10da 0x1ca006c5a90191)) (q (w 0x22cc4a3893516da 0x1b943738891110a 0x3e002855b0bfe 0x2740188013011d) (w 0x46001804b00aa 0x1364063808b0019 0x400b84191072 0xeac1cd400d800a))) (q (q (w 0x1e1c4f187b709aa 0x10bc41c8869002e 0x132c2ff800b0c06 0x142ad800704ea) (w 0x4e0018861001a 0x2094434800f06f1 0x10bc41c800d10c2 0x1400382750016)) (q (w 0x20d41d7400f8006 0x3043d9807b0176 0x2194007835506b2 0x2094434800b0026) (w 0x14006855b0bfe 0x20e4227800710c2 0xc3e38017085e 0x228c01380108007)))))) (q (w 0x1c3e38003101a 0x4800109b2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4066,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨(R u78 Z287 78),Z1216,(R u108 (R u100 Z2254 100) 108),Z3390⟩,⟨(R u91 Z546 91),Z1433,(R Z2588 u122 122),Z3661⟩,⟨Z822,Z1642,Z2799,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z2011,Z3192⟩,⟨Z374,Z1235,Z2329,Z3446⟩,⟨Z612,Z1501,Z2645,Z3721⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),(R Z2853 u127 127),Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),Z2052,Z3308⟩,⟨(R u65 Z441 65),Z1328,(R u78 Z2371 78),Z3517⟩,⟨(R u78 Z723 78),(R u78 Z1538 78),(R u100 Z2690 100),Z3778⟩,⟨Z934,Z1785,Z2906,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4145 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1188,Z2112,Z3326⟩,⟨(R u78 Z496 78),(R u91 Z1389 91),(R u108 Z2473 108),Z3610⟩,⟨Z797,(R u91 Z1584 91),Z2767,Z3830⟩,⟨Z990,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨(R u78 Z293 78),Z1220,(R u108 Z2259 108),Z3410⟩,⟨(R u91 Z554 91),Z1446,(R Z2593 u122 122),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),Z1649,Z2806,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1102,Z2031,(R Z3209 u122 122)⟩,⟨Z401,(R u121 Z1268 121),Z2341,Z3489⟩,⟨(R u78 Z648 78),Z1513,Z2677,Z3749⟩,⟨Z921,Z1712,Z2859,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4130 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1154,(R u100 Z2056 100),(R Z3312 u127 127)⟩,⟨(R u65 Z450 65),(R Z1338 u122 122),Z2376,Z3524⟩,⟨Z764,(R u78 Z1542 78),Z2695,Z3786⟩,⟨Z946,(R u100 Z1797 100),Z2911,Z3982⟩⟩,⟨⟨⟨Z179,(R Z4156 u60 60),Z179,Z179⟩,Z1192,(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨(R u78 Z504 78),(R u91 Z1393 91),(R u57 Z2490 57),Z3616⟩,⟨(R u78 Z806 78),(R u91 Z1596 91),Z2776,Z3854⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1892 101),(R u121 Z2943 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u47 (R u37 Z1969 37) 47),Z3178⟩,⟨Z331,Z1224,(R u108 (R u100 Z2267 100) 108),Z3430⟩,⟨(R u91 Z558 91),(R u85 Z1475 85),(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z883,Z1655,(R u63 Z2814 63),Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u100 Z2043 100),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z405,Z1288,(R Z2353 u14 14),Z3501⟩,⟨(R u78 Z705 78),(R Z1525 u14 14),Z2682,Z3761⟩,⟨Z925,(R Z1735 u36 36),(R Z2882 u52 52),Z3936⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z3317⟩,⟨Z463,(R u91 Z1372 91),(R u63 (R u47 Z2388 47) 63),Z3538⟩,⟨(R Z773 u111 111),(R u78 Z1546 78),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨(R u91 Z970 91),Z1808,(R u57 Z2926 57),Z3996⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4165 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1197,(R u108 Z2154 108),Z3341⟩,⟨Z521,(R u91 Z1424 91),Z2548,Z3620⟩,⟨Z811,Z1609,Z2791,Z3873⟩,⟨Z1022,(R u101 Z1898 101),(R u121 (R u91 Z3029 91) 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1996 101),(R Z3182 u64 64)⟩,⟨Z346,Z1228,(R u47 (R u37 Z2278 37) 47),Z3436⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1490 85),Z2639,Z3713⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),Z2838,(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4121 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z2047,Z3304⟩,⟨Z429,(R (R Z1311 u28 28) u58 58),(R u78 Z2362 78),Z3510⟩,⟨(R u78 Z719 78),(R u78 Z1532 78),Z2686,Z3769⟩,⟨Z929,(R u100 Z1754 100),Z2887,(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z155,Z4139,Z155,Z155⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z3322⟩,⟨Z479,(R u91 Z1377 91),Z2435,Z3568⟩,⟨Z777,(R u63 Z1562 63),Z2753,Z3826⟩,⟨(R u91 Z980 91),(R u108 (R u100 Z1855 100) 108),(R u121 Z2935 121),Z4000⟩⟩,⟨⟨(R u100 Z187 100),Z1202,(R (R Z2194 u44 44) u59 59),Z3359⟩,⟨Z542,(R u91 Z1428 91),(R (R Z2565 u52 52) u58 58),Z3639⟩,⟨(R u78 Z816 78),(R (R Z1631 u28 28) u64 64),Z2795,Z3877⟩,⟨Z1037,(R u37 Z1907 37),(R u108 Z3097 108),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1044 21),(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨(R u78 Z288 78),Z1217,(R u108 Z2255 108),Z3394⟩,⟨Z547,Z1436,(R Z2589 u122 122),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1643,Z2802,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z2019,(R Z3205 u122 122)⟩,⟨Z378,(R u57 Z1242 57),Z2330,Z3447⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1504,Z2674,Z3724⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R Z2854 u127 127),Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2053,Z3309⟩,⟨(R u65 Z443 65),Z1331,Z2372,Z3519⟩,⟨Z756,Z1539,Z2691,Z3780⟩,⟨Z936,(R Z1787 u36 36),Z2907,(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z175,Z4146,Z175,Z175⟩,Z1189,Z2117,Z3327⟩,⟨(R u78 Z497 78),(R u91 Z1390 91),(R u108 Z2474 108),Z3613⟩,⟨(R (R Z801 u14 14) u15 15),(R u91 Z1585 91),Z2768,Z3832⟩,⟨Z992,(R u101 Z1889 101),(R u121 Z2940 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4075,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z1957,(R Z3155 u127 127)⟩,⟨(R Z296 u69 69),Z1221,(R u108 (R u100 Z2260 100) 108),Z3425⟩,⟨(R u91 Z555 91),Z1447,Z2594,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),Z1650,(R u63 Z2811 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R Z2033 u36 36),(R Z3210 u122 122)⟩,⟨Z402,(R u121 Z1271 121),Z2343,Z3491⟩,⟨(R u78 Z651 78),Z1515,Z2678,Z3756⟩,⟨Z922,Z1729,Z2863,Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2057,(R Z3313 u127 127)⟩,⟨Z455,(R Z1339 u122 122),(R u47 Z2383 47),Z3525⟩,⟨Z767,(R u78 Z1543 78),(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨(R Z957 u27 27),(R u100 Z1799 100),(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4157 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1193,(R Z2142 u58 58),Z3335⟩,⟨Z509,(R u91 Z1421 91),Z2511,Z3617⟩,⟨(R u78 Z807 78),(R Z1603 u127 127),Z2777,Z3861⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1894 101),(R u121 Z2944 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u47 (R u37 Z1972 37) 47),(R (R Z3179 u58 58) u64 64)⟩,⟨Z334,Z1225,(R u108 Z2268 108),Z3432⟩,⟨Z560,(R u85 Z1481 85),(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨Z894,Z1656,(R u63 Z2815 63),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u100 Z2044 100),Z3301⟩,⟨Z406,Z1293,(R Z2354 u14 14),Z3505⟩,⟨(R u78 Z706 78),Z1527,(R u100 Z2683 100),Z3762⟩,⟨Z926,(R u100 Z1750 100),(R Z2883 u64 64),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z146,Z4136,Z146,Z146⟩,(R u85 Z1166 85),(R u57 Z2074 57),Z3318⟩,⟨Z473,(R u91 Z1373 91),(R u63 (R u47 Z2390 47) 63),Z3563⟩,⟨(R Z774 u111 111),Z1548,(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u91 Z971 91),(R u108 (R u100 Z1846 100) 108),(R u57 Z2927 57),Z3997⟩⟩,⟨⟨Z184,Z1199,(R Z2168 u122 122),Z3351⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1425 91),Z2560,Z3632⟩,⟨Z812,Z1620,Z2792,Z3874⟩,⟨Z1026,(R u101 Z1901 101),(R u121 Z3039 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R Z3183 u58 58)⟩,⟨(R Z349 u69 69),Z1230,(R u47 (R u37 Z2287 37) 47),Z3437⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1493 85),Z2641,Z3715⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),Z2839,Z3921⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u100 Z2048 100),Z3305⟩,⟨(R u65 Z434 65),(R (R Z1312 u28 28) u58 58),(R u78 Z2365 78),Z3512⟩,⟨(R u78 Z720 78),Z1533,(R u100 Z2687 100),Z3773⟩,⟨Z930,Z1763,Z2894,(R Z3966 u15 15)⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3323⟩,⟨(R u78 Z486 78),(R u91 Z1381 91),(R u47 Z2437 47),Z3569⟩,⟨Z794,(R (R Z1574 u15 15) u27 27),Z2764,Z3827⟩,⟨(R u91 Z982 91),(R u108 (R u100 Z1858 100) 108),(R u121 Z2936 121),Z4002⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1213,(R u108 Z2205 108),Z3372⟩,⟨Z543,(R u91 Z1429 91),(R (R Z2567 u52 52) u58 58),Z3644⟩,⟨(R u78 Z817 78),(R (R Z1632 u28 28) u64 64),Z2796,Z3878⟩,⟨Z1038,(R u37 Z1908 37),(R Z3100 u122 122),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4069,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨(R u78 Z290 78),Z1218,(R u108 (R u100 Z2257 100) 108),Z3399⟩,⟨(R u91 Z550 91),Z1437,(R Z2591 u122 122),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),Z1645,Z2803,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4097 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1084 21),Z2025,(R Z3206 u122 122)⟩,⟨Z379,(R u57 Z1245 57),Z2335,Z3472⟩,⟨(R u78 Z645 78),Z1507,Z2675,Z3742⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),(R Z2856 u127 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u100 Z2054 100),Z3310⟩,⟨(R u65 Z446 65),(R Z1336 u122 122),(R u78 Z2374 78),Z3521⟩,⟨Z761,(R u78 Z1540 78),(R u100 Z2692 100),Z3783⟩,⟨Z942,(R Z1788 u36 36),Z2908,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4151 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1190,(R (R Z2138 u44 44) u58 58),Z3328⟩,⟨Z499,(R u91 Z1391 91),(R Z2485 u111 111),Z3614⟩,⟨(R u78 Z804 78),Z1587,Z2770,Z3833⟩,⟨Z995,(R u101 Z1890 101),(R u121 Z2941 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1061 85),Z1958,Z3158⟩,⟨(R (R Z322 u5 5) u15 15),Z1222,(R u108 (R u100 Z2263 100) 108),Z3427⟩,⟨Z556,(R u21 Z1449 21),(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1653,Z2812,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R Z2034 u36 36),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z403,(R u121 (R u91 Z1274 91) 121),Z2346,Z3495⟩,⟨Z656,Z1518,(R u100 Z2679 100),Z3759⟩,⟨Z923,Z1732,(R (R Z2880 u52 52) u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2064,(R Z3314 u127 127)⟩,⟨Z459,(R Z1340 u122 122),(R u63 (R u47 Z2385 47) 63),Z3534⟩,⟨Z771,Z1544,(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨(R Z962 u27 27),(R u100 Z1800 100),(R u57 Z2924 57),Z3988⟩⟩,⟨⟨⟨Z181,(R Z4162 u60 60),Z181,Z181⟩,Z1195,(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨Z512,(R u91 Z1422 91),(R u121 Z2516 121),Z3618⟩,⟨Z809,Z1606,Z2778,Z3866⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z335,Z1226,(R u108 (R u100 Z2269 100) 108),Z3433⟩,⟨Z565,(R u85 Z1482 85),Z2630,Z3710⟩,⟨Z896,Z1657,(R u63 Z2823 63),Z3909⟩⟩,⟨⟨⟨Z87,Z4119,Z87,Z87⟩,(R u85 Z1109 85),Z2045,Z3302⟩,⟨(R u1 Z408 1),Z1296,Z2358,Z3508⟩,⟨(R u78 Z710 78),(R u78 Z1529 78),Z2684,Z3763⟩,⟨Z927,(R u100 Z1751 100),(R (R Z2884 u52 52) u64 64),Z3938⟩⟩,⟨⟨⟨Z149,Z4137,Z149,Z149⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3319⟩,⟨Z474,(R u91 Z1374 91),(R u63 (R u47 Z2394 47) 63),Z3564⟩,⟨(R Z775 u111 111),Z1553,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨Z972,(R u108 (R u100 Z1849 100) 108),(R u57 Z2928 57),Z3998⟩⟩,⟨⟨(R u100 Z185 100),Z1200,Z2170,Z3352⟩,⟨Z539,(R u91 Z1426 91),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨Z813,(R (R Z1628 u28 28) u64 64),Z2793,Z3875⟩,⟨Z1030,(R u101 (R Z1904 u69 69) 101),(R u121 (R u91 Z3040 91) 121),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z371,Z1231,(R u101 Z2320 101),Z3439⟩,⟨(R (R Z590 u28 28) u44 44),Z1496,Z2642,Z3716⟩,⟨Z900,(R u37 (R u1 Z1677 1) 37),Z2842,Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u100 Z2049 100),Z3306⟩,⟨(R u65 Z437 65),(R (R Z1314 u28 28) u58 58),Z2369,Z3514⟩,⟨(R u78 Z721 78),(R u78 Z1536 78),Z2688,Z3775⟩,⟨Z932,Z1765,Z2900,(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4143,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1182,(R u121 Z2106 121),Z3324⟩,⟨Z488,(R u91 Z1385 91),(R u47 Z2439 47),Z3570⟩,⟨Z795,(R u91 Z1580 91),Z2765,Z3828⟩,⟨Z985,(R u108 (R u100 Z1859 100) 108),(R u121 Z2937 121),Z4004⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1214,(R Z2222 u111 111),Z3384⟩,⟨(R u91 Z544 91),(R u91 Z1430 91),Z2580,Z3645⟩,⟨(R u78 Z818 78),Z1637,Z2797,Z3879⟩,⟨Z1039,(R u37 Z1910 37),Z3105,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4070,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨(R u78 Z291 78),Z1219,(R u108 (R u100 Z2258 100) 108),Z3401⟩,⟨Z551,Z1438,(R Z2592 u122 122),Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),Z1647,Z2804,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4098 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z2026,(R Z3207 u122 122)⟩,⟨Z400,(R u121 (R u91 Z1265 91) 121),Z2340,Z3475⟩,⟨(R u78 Z647 78),Z1511,(R u100 Z2676 100),Z3746⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),(R Z2858 u127 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u100 Z2055 100),(R Z3311 u127 127)⟩,⟨(R u65 Z447 65),(R Z1337 u122 122),(R u78 Z2375 78),Z3522⟩,⟨Z762,Z1541,(R u100 Z2693 100),Z3784⟩,⟨Z943,(R u100 Z1796 100),Z2910,(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4152,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1191,(R (R Z2140 u44 44) u58 58),Z3331⟩,⟨(R u78 Z502 78),(R u91 Z1392 91),Z2488,Z3615⟩,⟨(R u78 Z805 78),(R u91 Z1591 91),Z2771,Z3835⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),(R u121 Z2942 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4077,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u47 (R u37 Z1960 37) 47),Z3166⟩,⟨(R (R Z326 u5 5) u15 15),Z1223,(R u108 (R u100 Z2266 100) 108),Z3428⟩,⟨(R u91 Z557 91),(R u21 Z1456 21),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),Z1654,Z2813,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u100 Z2042 100),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z404,(R u121 (R u91 Z1277 91) 121),(R Z2351 u14 14),Z3500⟩,⟨(R u78 Z702 78),(R Z1521 u14 14),(R u100 Z2681 100),Z3760⟩,⟨Z924,(R Z1734 u36 36),(R (R Z2881 u52 52) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R Z3315 u127 127)⟩,⟨Z462,(R u91 Z1369 91),(R u47 Z2387 47),Z3536⟩,⟨(R Z772 u111 111),(R u78 Z1545 78),(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨(R u91 Z967 91),(R u100 Z1801 100),(R u57 Z2925 57),Z3991⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4163,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1196,(R u108 Z2145 108),Z3339⟩,⟨Z516,(R u91 Z1423 91),Z2541,Z3619⟩,⟨Z810,Z1608,Z2790,Z3868⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1896 101),(R u121 Z3027 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z343,Z1227,(R u108 Z2272 108),Z3434⟩,⟨Z570,(R u85 Z1488 85),Z2636,Z3712⟩,⟨Z897,Z1658,(R u63 Z2824 63),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u85 Z1111 85),Z2046,Z3303⟩,⟨(R u1 Z421 1),(R (R Z1310 u28 28) u58 58),(R u78 Z2359 78),Z3509⟩,⟨(R u78 Z718 78),Z1530,(R u100 Z2685 100),Z3764⟩,⟨Z928,(R u100 Z1752 100),(R (R Z2885 u52 52) u64 64),(R Z3962 u15 15)⟩⟩,⟨⟨⟨Z152,(R Z4138 u60 60),Z152,Z152⟩,(R u85 Z1168 85),(R u121 Z2096 121),Z3321⟩,⟨Z475,(R u91 Z1375 91),(R u63 (R u47 Z2399 47) 63),Z3566⟩,⟨(R Z776 u111 111),(R u63 Z1557 63),(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨(R u91 Z979 91),(R u108 (R u100 Z1853 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩,⟨⟨(R u100 Z186 100),Z1201,(R u47 Z2188 47),Z3357⟩,⟨(R u91 Z541 91),(R u91 Z1427 91),(R (R Z2563 u52 52) u58 58),Z3637⟩,⟨(R u78 Z815 78),(R (R Z1629 u28 28) u64 64),Z2794,Z3876⟩,⟨Z1036,(R u37 Z1906 37),(R u121 (R u91 Z3041 91) 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R Z2009 u111 111),Z3186⟩,⟨Z372,Z1232,(R Z2325 u111 111),Z3443⟩,⟨(R (R Z591 u28 28) u44 44),Z1500,Z2644,Z3718⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),Z2851,Z3923⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1130 21),(R u100 Z2050 100),Z3307⟩,⟨(R u65 Z440 65),Z1325,(R u78 Z2370 78),Z3515⟩,⟨(R u78 Z722 78),Z1537,(R u100 Z2689 100),Z3776⟩,⟨Z933,Z1782,Z2905,(R Z3970 u15 15)⟩⟩,⟨⟨⟨Z173,Z4144,Z173,Z173⟩,Z1187,(R u121 Z2109 121),Z3325⟩,⟨(R u78 Z491 78),(R u91 Z1388 91),(R (R Z2461 u44 44) u64 64),Z3598⟩,⟨Z796,Z1582,Z2766,Z3829⟩,⟨Z989,(R u100 Z1867 100),(R u121 Z2938 121),Z4007⟩⟩,⟨⟨(R u78 Z284 78),Z1215,(R u108 (R u100 Z2251 100) 108),Z3386⟩,⟨Z545,Z1432,Z2586,Z3651⟩,⟨(R u78 Z819 78),Z1641,Z2798,Z3880⟩,⟨Z1040,(R u37 Z1911 37),(R u63 (R u57 Z3106 57) 63),(R Z4047 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
